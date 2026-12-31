from __future__ import annotations

import datetime
import multiprocessing
import queue
import subprocess
import sys
import threading
import time
import tkinter as tk
import traceback
from pathlib import Path
from tkinter import filedialog, messagebox
from typing import Callable
from urllib.parse import unquote, urlparse

import customtkinter as ctk
from PIL import Image, ImageTk

try:
    from tkinterdnd2 import DND_FILES, TkinterDnD

    _DND_IMPORTED = True
except Exception:
    DND_FILES = None
    TkinterDnD = None
    _DND_IMPORTED = False

from audio_engine import (
    AUDIO_EXTENSIONS,
    VIDEO_EXTENSIONS,
    AudioPreviewPlayer,
    CancelledError,
    ClipPreviewData,
    ExportSettings,
    MediaInfo,
    PreparedAudio,
    app_base_dir,
    export_video_with_music,
    extract_clip_preview,
    extract_video_thumbnail,
    find_ffmpeg,
    format_time_ms,
    format_time_short,
    inspect_media,
    load_settings,
    parse_time_str,
    prepare_audio_for_preview,
    save_settings,
)

if sys.platform == "win32":
    try:
        import ctypes

        ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID(
            "DuLabyrinthe.MontageAudio"
        )
    except Exception:
        pass

APP_TITLE = "Labyrinthe Montage Audio"
THUMB_SIZE = (192, 108)
RULER_H = 22
MAX_ZOOM = 64.0
CLIP_PREVIEW_SEC = 3.0
CLIP_PREVIEW_FPS = 12.0

VIDEO_FADE_LABEL_TO_TYPE: dict[str, str] = {
    "Aucun": "none",
    "Noir": "black",
    "Blanc": "white",
    "Flou": "blur",
}
VIDEO_FADE_TYPE_TO_LABEL: dict[str, str] = {
    v: k for k, v in VIDEO_FADE_LABEL_TO_TYPE.items()
}
VIDEO_FADE_LABELS = list(VIDEO_FADE_LABEL_TO_TYPE.keys())
VIDEO_FADE_DUR_VALUES = (0.0, 0.3, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 5.0)
VIDEO_FADE_DUR_LABELS = [f"{v:.1f} s".replace(".", ",") for v in VIDEO_FADE_DUR_VALUES]
VIDEO_FADE_LABEL_TO_DUR: dict[str, float] = dict(
    zip(VIDEO_FADE_DUR_LABELS, VIDEO_FADE_DUR_VALUES)
)
VIDEO_FADE_DEFAULT_DUR_LABEL = "1,0 s"


class _DummyStream:
    def write(self, _data: str) -> int:
        return 0

    def flush(self) -> None:
        pass

    def isatty(self) -> bool:
        return False


if sys.stdout is None:
    sys.stdout = _DummyStream()  # type: ignore[assignment]
if sys.stderr is None:
    sys.stderr = _DummyStream()  # type: ignore[assignment]


def log_error(context: str, details: str) -> None:
    try:
        log_path = app_base_dir() / "erreur.log"
        stamp = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        with log_path.open("a", encoding="utf-8") as fh:
            fh.write(f"[{stamp}] {context}\n{details.rstrip()}\n{'-' * 60}\n")
    except Exception:
        pass


def _install_global_error_hooks() -> None:
    def _sys_hook(exc_type, exc_val, exc_tb) -> None:
        log_error(
            "Erreur fatale",
            "".join(traceback.format_exception(exc_type, exc_val, exc_tb)),
        )

    def _thread_hook(args: threading.ExceptHookArgs) -> None:
        tb = "".join(
            traceback.format_exception(
                args.exc_type, args.exc_value, args.exc_traceback
            )
        )
        log_error(f"Erreur thread ({args.thread.name if args.thread else '?'})", tb)

    sys.excepthook = _sys_hook
    threading.excepthook = _thread_hook


def _find_icon_file(filename: str = "icon.ico") -> Path | None:
    candidates: list[Path] = []
    meipass = getattr(sys, "_MEIPASS", None)
    if meipass:
        candidates.append(Path(meipass) / filename)
    if getattr(sys, "frozen", False):
        candidates.append(Path(sys.executable).resolve().parent / filename)
    candidates.append(Path(__file__).resolve().parent / filename)
    for cand in candidates:
        if cand.is_file():
            return cand
    return None


def _short_name(path: Path, max_len: int = 34) -> str:
    name = path.name
    if len(name) <= max_len:
        return name
    half = (max_len - 1) // 2
    return name[:half] + "…" + name[-(max_len - half - 1) :]


class WaveformCanvas(tk.Canvas):
    """Forme d'onde / frise interactive : zoom, panoramique, poignées D/F, fondus et curseur animé."""

    def __init__(
        self,
        master,
        on_range_change: Callable[[float, float], None],
        on_seek: Callable[[float], None],
        on_view_change: Callable[[float, float, float], None],
        height: int = 128,
    ) -> None:
        super().__init__(
            master,
            height=height,
            bg="#151a24",
            highlightthickness=1,
            highlightbackground="#2c3548",
            bd=0,
        )
        self._on_range_change = on_range_change
        self._on_seek = on_seek
        self._on_view_change = on_view_change

        self.peaks: list[tuple[float, float]] = []
        self.duration: float = 0.0
        self.sel_start: float = 0.0
        self.sel_end: float = 0.0
        self.playhead: float = 0.0
        self.video_kept_dur: float | None = None
        self.fade_in: float = 0.0
        self.fade_out: float = 0.0

        self.min_selection: float = 0.1
        self.wave_color: str = "#4ea1f3"
        self.flat_mode: bool = False
        self.empty_message: str = ""
        self.placeholder_text: str = (
            "Chargez une vidéo ou une musique pour afficher la forme d'onde"
        )

        self.view_start: float = 0.0
        self.view_end: float = 0.0
        self._drag_mode: str | None = None  # "start" | "end" | "seek"
        self._enabled: bool = True

        self.bind("<Configure>", lambda _e: self.redraw())
        self.bind("<Button-1>", self._on_press)
        self.bind("<B1-Motion>", self._on_drag)
        self.bind("<ButtonRelease-1>", self._on_release)
        self.bind("<Motion>", self._on_motion)
        self.bind("<MouseWheel>", self._on_wheel)
        self.bind("<Button-4>", lambda e: self._on_wheel_linux(e, 1))
        self.bind("<Button-5>", lambda e: self._on_wheel_linux(e, -1))

    @property
    def zoom_factor(self) -> float:
        span = max(0.01, self.view_end - self.view_start)
        return self.duration / span if self.duration > 0 else 1.0

    def set_enabled(self, enabled: bool) -> None:
        self._enabled = enabled
        if not enabled:
            self._drag_mode = None
            self.configure(cursor="")

    def clear(self) -> None:
        self.peaks = []
        self.duration = 0.0
        self.sel_start = 0.0
        self.sel_end = 0.0
        self.playhead = 0.0
        self.view_start = 0.0
        self.view_end = 0.0
        self.min_selection = 0.1
        self.wave_color = "#4ea1f3"
        self.flat_mode = False
        self.empty_message = ""
        self._on_view_change(0.0, 1.0, 1.0)
        self.redraw()

    def set_timeline(
        self,
        peaks: list[tuple[float, float]],
        duration: float,
        sel_start: float = 0.0,
        sel_end: float | None = None,
        min_selection: float = 0.1,
        preserve_view: bool = False,
        wave_color: str = "#4ea1f3",
        empty_message: str = "",
        flat_mode: bool = False,
        playhead: float | None = None,
    ) -> None:
        self.peaks = peaks
        self.duration = max(0.0, duration)
        self.min_selection = max(0.01, min_selection)
        self.wave_color = wave_color
        self.empty_message = empty_message
        self.flat_mode = flat_mode

        target_end = self.duration if sel_end is None else sel_end
        self.sel_start = max(0.0, min(sel_start, self.duration))
        self.sel_end = max(self.sel_start, min(target_end, self.duration))

        if playhead is not None:
            self.playhead = max(0.0, min(playhead, self.duration))
        elif not preserve_view:
            self.playhead = self.sel_start
        else:
            self.playhead = max(0.0, min(self.playhead, self.duration))

        if preserve_view and self.duration > 0 and self.view_end > self.view_start:
            span = min(self.duration, max(0.01, self.view_end - self.view_start))
            vs = max(0.0, min(self.view_start, self.duration - span))
            self.view_start = vs
            self.view_end = vs + span
        else:
            self.view_start = 0.0
            self.view_end = self.duration

        self._emit_view()
        self.redraw()

    def set_audio(self, peaks: list[tuple[float, float]], duration: float) -> None:
        self.set_timeline(
            peaks=peaks,
            duration=duration,
            sel_start=0.0,
            sel_end=duration,
            min_selection=0.1,
            preserve_view=False,
            wave_color="#4ea1f3",
            empty_message="",
            flat_mode=False,
            playhead=0.0,
        )

    def set_selection(self, start: float, end: float, redraw: bool = True) -> None:
        self.sel_start = max(0.0, min(start, self.duration))
        self.sel_end = max(self.sel_start, min(end, self.duration))
        if redraw:
            self.redraw()

    def set_playhead(self, pos: float, auto_follow: bool = False) -> None:
        self.playhead = max(0.0, min(pos, self.duration))
        if auto_follow and self.duration > 0:
            span = self.view_end - self.view_start
            if span < self.duration - 0.01:
                if (
                    self.playhead > self.view_start + span * 0.94
                    or self.playhead < self.view_start
                ):
                    new_start = self.playhead - span * 0.10
                    new_start = max(0.0, min(self.duration - span, new_start))
                    self.view_start = new_start
                    self.view_end = new_start + span
                    self._emit_view()
        self.redraw()

    def set_overlay_params(
        self,
        video_kept_dur: float | None,
        fade_in: float,
        fade_out: float,
    ) -> None:
        self.video_kept_dur = video_kept_dur
        self.fade_in = max(0.0, fade_in)
        self.fade_out = max(0.0, fade_out)
        self.redraw()

    def _emit_view(self) -> None:
        if self.duration <= 0:
            self._on_view_change(0.0, 1.0, 1.0)
            return
        first = max(0.0, min(1.0, self.view_start / self.duration))
        last = max(first, min(1.0, self.view_end / self.duration))
        self._on_view_change(first, last, self.zoom_factor)

    def zoom_by(self, factor: float, anchor_ratio: float = 0.5) -> None:
        if self.duration <= 0:
            return
        target_zoom = max(1.0, min(MAX_ZOOM, self.zoom_factor * factor))
        new_span = self.duration / target_zoom
        cur_span = max(0.01, self.view_end - self.view_start)
        anchor_t = self.view_start + anchor_ratio * cur_span
        new_start = max(
            0.0, min(self.duration - new_span, anchor_t - anchor_ratio * new_span)
        )
        self.view_start = new_start
        self.view_end = new_start + new_span
        self._emit_view()
        self.redraw()

    def reset_zoom(self) -> None:
        if self.duration <= 0:
            return
        self.view_start = 0.0
        self.view_end = self.duration
        self._emit_view()
        self.redraw()

    def scroll_view(self, *args) -> None:
        if self.duration <= 0 or not args:
            return
        span = self.view_end - self.view_start
        if span >= self.duration - 0.001:
            return
        action = args[0]
        if action == "moveto":
            frac = float(args[1])
            new_start = frac * self.duration
        elif action == "scroll":
            amount = float(args[1])
            unit = args[2] if len(args) > 2 else "units"
            step = span * (0.08 if unit == "units" else 0.75)
            new_start = self.view_start + amount * step
        else:
            return
        new_start = max(0.0, min(self.duration - span, new_start))
        self.view_start = new_start
        self.view_end = new_start + span
        self._emit_view()
        self.redraw()

    def _time_to_x(self, t: float, width: int) -> float:
        span = max(1e-6, self.view_end - self.view_start)
        return (t - self.view_start) / span * width

    def _x_to_time(self, x: float, width: int) -> float:
        if width <= 1 or self.duration <= 0:
            return 0.0
        span = self.view_end - self.view_start
        t = self.view_start + (x / float(width)) * span
        return max(0.0, min(self.duration, t))

    def _hit_marker(self, x: float, width: int) -> str | None:
        if self.duration <= 0:
            return None
        xs = self._time_to_x(self.sel_start, width)
        xe = self._time_to_x(self.sel_end, width)
        ds = abs(x - xs)
        de = abs(x - xe)
        if ds <= 9 and ds <= de:
            return "start"
        if de <= 9:
            return "end"
        return None

    def _on_motion(self, event) -> None:
        if not self._enabled or self.duration <= 0:
            self.configure(cursor="")
            return
        hit = self._hit_marker(event.x, self.winfo_width())
        self.configure(cursor="sb_h_double_arrow" if hit else "hand2")

    def _on_press(self, event) -> None:
        if not self._enabled or self.duration <= 0:
            return
        w = max(1, self.winfo_width())
        hit = self._hit_marker(event.x, w)
        if hit in ("start", "end"):
            self._drag_mode = hit
        else:
            self._drag_mode = "seek"
            t = self._x_to_time(event.x, w)
            self.playhead = t
            self._on_seek(t)
            self.redraw()

    def _on_drag(self, event) -> None:
        if not self._enabled or self.duration <= 0 or not self._drag_mode:
            return
        w = max(1, self.winfo_width())
        t = self._x_to_time(event.x, w)
        min_sel = min(self.min_selection, self.duration)
        if self._drag_mode == "start":
            new_s = max(0.0, min(t, self.sel_end - min_sel))
            if abs(new_s - self.sel_start) > 1e-4:
                self.sel_start = new_s
                self._on_range_change(self.sel_start, self.sel_end)
                self.redraw()
        elif self._drag_mode == "end":
            new_e = max(self.sel_start + min_sel, min(t, self.duration))
            if abs(new_e - self.sel_end) > 1e-4:
                self.sel_end = new_e
                self._on_range_change(self.sel_start, self.sel_end)
                self.redraw()
        elif self._drag_mode == "seek":
            self.playhead = t
            self._on_seek(t)
            self.redraw()

    def _on_release(self, _event) -> None:
        self._drag_mode = None

    def _on_wheel(self, event) -> str | None:
        if not self._enabled or self.duration <= 0:
            return None
        w = max(1, self.winfo_width())
        if event.state & 0x0001:  # Shift : panoramique horizontal
            self.scroll_view("scroll", -1 if event.delta > 0 else 1, "units")
        else:
            ratio = max(0.0, min(1.0, event.x / float(w)))
            self.zoom_by(1.35 if event.delta > 0 else 1.0 / 1.35, ratio)
        return "break"

    def _on_wheel_linux(self, event, direction: int) -> str | None:
        if not self._enabled or self.duration <= 0:
            return None
        w = max(1, self.winfo_width())
        if event.state & 0x0001:
            self.scroll_view("scroll", -direction, "units")
        else:
            ratio = max(0.0, min(1.0, event.x / float(w)))
            self.zoom_by(1.35 if direction > 0 else 1.0 / 1.35, ratio)
        return "break"

    def _pick_tick_step(self, span: float) -> float:
        for step in (0.1, 0.25, 0.5, 1, 2, 5, 10, 15, 30, 60, 120, 300):
            if span / step <= 11:
                return float(step)
        return 600.0

    def redraw(self) -> None:
        self.delete("all")
        w = self.winfo_width()
        h = self.winfo_height()
        if w < 20 or h < 40:
            return

        # Fond règle temporelle
        self.create_rectangle(0, 0, w, RULER_H, fill="#1c2331", outline="")
        self.create_line(0, RULER_H, w, RULER_H, fill="#2c3548")

        wave_top = RULER_H + 4
        wave_bot = h - 4
        mid_y = (wave_top + wave_bot) / 2.0
        half_amp = max(8.0, (wave_bot - wave_top) / 2.0 - 2.0)

        if self.duration <= 0 or (not self.peaks and not self.flat_mode):
            self.create_line(0, mid_y, w, mid_y, fill="#273145")
            self.create_text(
                w / 2.0,
                mid_y,
                text=self.placeholder_text,
                fill="#7f8da6",
                font=("TkDefaultFont", 10),
            )
            return

        span = max(1e-6, self.view_end - self.view_start)
        step = self._pick_tick_step(span)
        show_tenths = step < 1.0
        tick_t = (int(self.view_start / step)) * step
        while tick_t <= self.view_end + 1e-6:
            if tick_t >= self.view_start - 1e-6:
                tx = self._time_to_x(tick_t, w)
                self.create_line(tx, RULER_H - 5, tx, RULER_H, fill="#6e7c96")
                self.create_line(tx, RULER_H, tx, h, fill="#1e2533")
                self.create_text(
                    tx + 3,
                    RULER_H / 2.0,
                    text=format_time_short(tick_t, show_tenths=show_tenths),
                    anchor="w",
                    fill="#95a3bc",
                    font=("TkDefaultFont", 8),
                )
            tick_t += step

        # Ligne zéro centrale
        self.create_line(0, mid_y, w, mid_y, fill="#2b364d")

        # Point de coupure effectif (si la vidéo est plus courte que la sélection musicale)
        eff_end = self.sel_end
        video_cuts_music = False
        if self.video_kept_dur is not None and self.video_kept_dur > 0:
            video_cut_t = self.sel_start + self.video_kept_dur
            if video_cut_t < self.sel_end - 0.01:
                eff_end = video_cut_t
                video_cuts_music = True

        if self.peaks:
            # Barres de la forme d'onde (résolution 2 px)
            n_peaks = len(self.peaks)
            bar_w = 2
            for px in range(0, w, bar_w):
                t0 = self.view_start + (px / float(w)) * span
                t1 = self.view_start + ((px + bar_w) / float(w)) * span
                i0 = max(0, min(n_peaks - 1, int(t0 / self.duration * n_peaks)))
                i1 = max(i0 + 1, min(n_peaks, int(t1 / self.duration * n_peaks) + 1))

                mn = 0.0
                mx = 0.0
                for idx in range(i0, i1):
                    p_min, p_max = self.peaks[idx]
                    if p_min < mn:
                        mn = p_min
                    if p_max > mx:
                        mx = p_max

                tc = (t0 + t1) / 2.0
                if self.sel_start <= tc <= eff_end:
                    color = self.wave_color
                elif video_cuts_music and eff_end < tc <= self.sel_end:
                    color = "#7a5b32"
                else:
                    color = "#323d52"

                y1 = mid_y - mx * half_amp
                y2 = mid_y - mn * half_amp
                if y2 - y1 < 1.5:
                    y1 = mid_y - 0.75
                    y2 = mid_y + 0.75
                self.create_line(px, y1, px, y2, fill=color)
        else:
            # Mode frise plane (vidéo muette ou piste audio en cours d'extraction)
            rx0 = max(0.0, self._time_to_x(self.sel_start, w))
            rx1 = min(float(w), self._time_to_x(eff_end, w))
            if rx1 > rx0:
                band_pad = max(10.0, half_amp * 0.45)
                self.create_rectangle(
                    rx0,
                    mid_y - band_pad,
                    rx1,
                    mid_y + band_pad,
                    fill="#1b302b",
                    outline="#2b5e50",
                    width=1,
                )
            if self.empty_message:
                self.create_text(
                    w / 2.0,
                    mid_y,
                    text=self.empty_message,
                    fill="#8fa0ba",
                    font=("TkDefaultFont", 9),
                )

        # Courbes visuelles des fondus (sur la durée effectivement utilisée)
        eff_dur = max(0.0, eff_end - self.sel_start)
        if eff_dur > 0.05:
            fi = min(self.fade_in, eff_dur)
            fo = min(self.fade_out, eff_dur)
            if fi + fo > eff_dur:
                r = eff_dur / (fi + fo)
                fi *= r
                fo *= r
            if fi >= 0.05:
                x0 = self._time_to_x(self.sel_start, w)
                x1 = self._time_to_x(self.sel_start + fi, w)
                self.create_line(
                    x0, wave_bot - 1, x1, wave_top + 2, fill="#f5b041", width=2
                )
            if fo >= 0.05:
                x0 = self._time_to_x(eff_end - fo, w)
                x1 = self._time_to_x(eff_end, w)
                self.create_line(
                    x0, wave_top + 2, x1, wave_bot - 1, fill="#f5b041", width=2
                )

        # Repère visuel de la fin de vidéo (si la musique dépasse)
        if video_cuts_music and self.view_start <= eff_end <= self.view_end:
            xv = self._time_to_x(eff_end, w)
            self.create_line(xv, RULER_H, xv, h, fill="#f39c12", width=2, dash=(5, 3))
            anchor = "e" if xv > w - 65 else "w"
            pad = -4 if anchor == "e" else 4
            self.create_text(
                xv + pad,
                wave_top + 9,
                text="Fin vidéo",
                fill="#f5b041",
                anchor=anchor,
                font=("TkDefaultFont", 8, "bold"),
            )

        # Marqueur Début (vert)
        if self.view_start - 0.001 <= self.sel_start <= self.view_end + 0.001:
            xs = self._time_to_x(self.sel_start, w)
            self.create_line(xs, 0, xs, h, fill="#2ecc71", width=2)
            self.create_rectangle(
                xs, 2, xs + 15, RULER_H - 2, fill="#2ecc71", outline=""
            )
            self.create_text(
                xs + 7.5,
                RULER_H / 2.0,
                text="D",
                fill="#0d2617",
                font=("TkDefaultFont", 8, "bold"),
            )

        # Marqueur Fin (orange)
        if self.view_start - 0.001 <= self.sel_end <= self.view_end + 0.001:
            xe = self._time_to_x(self.sel_end, w)
            self.create_line(xe, 0, xe, h, fill="#e67e22", width=2)
            self.create_rectangle(
                xe - 15, 2, xe, RULER_H - 2, fill="#e67e22", outline=""
            )
            self.create_text(
                xe - 7.5,
                RULER_H / 2.0,
                text="F",
                fill="#2d1503",
                font=("TkDefaultFont", 8, "bold"),
            )

        # Curseur de lecture animé (cyan/blanc)
        if self.view_start - 0.001 <= self.playhead <= self.view_end + 0.001:
            xp = self._time_to_x(self.playhead, w)
            self.create_line(xp, 0, xp, h, fill="#00d4ff", width=2)
            self.create_polygon(
                xp - 5, 0, xp + 5, 0, xp, 8, fill="#e6fbff", outline="#00d4ff"
            )


class ClipPreviewCanvas(tk.Canvas):
    "Mini-écran cliquable ultra-léger : vignette fixe + aperçu 3 s fluide avec indicateurs."

    IDLE_BORDER = "#2c3548"
    HOVER_BORDER = "#5a6f94"
    LOAD_BORDER = "#3b8ed0"

    def __init__(
        self,
        master,
        width: int,
        height: int,
        placeholder: str,
        accent_color: str,
        on_toggle: Callable[[], None],
    ) -> None:
        super().__init__(
            master,
            width=width,
            height=height,
            bg="#12161f",
            highlightthickness=2,
            highlightbackground=self.IDLE_BORDER,
            bd=0,
            cursor="",
        )
        self._canvas_w = width
        self._canvas_h = height
        self._placeholder = placeholder
        self._accent = accent_color
        self._on_toggle = on_toggle

        self._enabled = False
        self._hovered = False
        self._state = "empty"  # "empty" | "idle" | "loading" | "playing"
        self._fade_badge = ""
        self._last_tc = ""

        self._thumb_photo: ImageTk.PhotoImage | None = None
        self._clip_photo: ImageTk.PhotoImage | None = None

        # Éléments créés une seule fois : pas de delete("all") pendant la lecture
        self._placeholder_id = self.create_text(
            width / 2.0,
            height / 2.0,
            text=placeholder,
            fill="#7f8da6",
            font=("TkDefaultFont", 9),
        )
        self._img_id = self.create_image(
            width / 2.0, height / 2.0, anchor="center", state="hidden"
        )
        self._prog_bg_id = self.create_rectangle(
            0, height - 3, width, height, fill="#1c2331", outline="", state="hidden"
        )
        self._prog_fg_id = self.create_rectangle(
            0, height - 3, 0, height, fill=accent_color, outline="", state="hidden"
        )
        self._act_bg_id = self.create_rectangle(
            4, 4, 42, 20, fill="#0d111a", outline="#3c4860", width=1, state="hidden"
        )
        self._act_txt_id = self.create_text(
            7,
            12,
            text="▶ 3s",
            anchor="w",
            fill="#eef4ff",
            font=("TkDefaultFont", 8, "bold"),
            state="hidden",
        )
        self._fade_bg_id = self.create_rectangle(
            width - 4, 4, width - 4, 20, fill="#0d111a", outline="#6e6036", width=1, state="hidden"
        )
        self._fade_txt_id = self.create_text(
            width - 7,
            12,
            text="",
            anchor="e",
            fill="#f5d07a",
            font=("TkDefaultFont", 7, "bold"),
            state="hidden",
        )
        self._kept_bg_id = self.create_rectangle(
            4, height - 20, 46, height - 5, fill="#0d111a", outline=accent_color, width=1, state="hidden"
        )
        self._kept_txt_id = self.create_text(
            7,
            height - 12.5,
            text="GARDÉ",
            anchor="w",
            fill=accent_color,
            font=("TkDefaultFont", 7, "bold"),
            state="hidden",
        )
        self._tc_bg_id = self.create_rectangle(
            width - 4, height - 20, width - 4, height - 5, fill="#0d111a", outline="#3c4860", width=1, state="hidden"
        )
        self._tc_txt_id = self.create_text(
            width - 7,
            height - 12.5,
            text="",
            anchor="e",
            fill="#eef4ff",
            font=("TkDefaultFont", 7, "bold"),
            state="hidden",
        )

        self.bind("<Button-1>", self._handle_click)
        self.bind("<Enter>", self._handle_enter)
        self.bind("<Leave>", self._handle_leave)

    def _fit_badge(
        self,
        txt_id: int,
        bg_id: int,
        text: str,
        visible: bool,
        pad_x: int = 3,
        pad_y: int = 1,
    ) -> None:
        if not visible or not text:
            self.itemconfigure(txt_id, state="hidden")
            self.itemconfigure(bg_id, state="hidden")
            return
        self.itemconfigure(txt_id, text=text, state="normal")
        bbox = self.bbox(txt_id)
        if bbox:
            self.coords(
                bg_id,
                bbox[0] - pad_x,
                bbox[1] - pad_y,
                bbox[2] + pad_x,
                bbox[3] + pad_y,
            )
            self.itemconfigure(bg_id, state="normal")
        else:
            self.itemconfigure(bg_id, state="hidden")

    def _refresh_chrome(self) -> None:
        if self._state == "empty":
            border = self.IDLE_BORDER
            cursor = ""
            self.itemconfigure(self._placeholder_id, state="normal")
            self.itemconfigure(self._img_id, state="hidden")
            self.itemconfigure(self._prog_bg_id, state="hidden")
            self.itemconfigure(self._prog_fg_id, state="hidden")
            self._fit_badge(self._act_txt_id, self._act_bg_id, "", False)
            self._fit_badge(
                self._fade_txt_id, self._fade_bg_id, self._fade_badge, bool(self._fade_badge)
            )
            self._fit_badge(self._kept_txt_id, self._kept_bg_id, "", False)
            self._fit_badge(self._tc_txt_id, self._tc_bg_id, "", False)
        elif self._state == "idle":
            border = self.HOVER_BORDER if (self._hovered and self._enabled) else self.IDLE_BORDER
            cursor = "hand2" if self._enabled else ""
            self.itemconfigure(self._placeholder_id, state="hidden")
            if self._thumb_photo is not None:
                self.itemconfigure(self._img_id, image=self._thumb_photo, state="normal")
            self.itemconfigure(self._prog_bg_id, state="hidden")
            self.itemconfigure(self._prog_fg_id, state="hidden")
            self._fit_badge(self._act_txt_id, self._act_bg_id, "▶ 3s", self._enabled)
            self.itemconfigure(self._act_bg_id, outline="#3c4860")
            self._fit_badge(
                self._fade_txt_id, self._fade_bg_id, self._fade_badge, bool(self._fade_badge)
            )
            self._fit_badge(self._kept_txt_id, self._kept_bg_id, "", False)
            self._fit_badge(self._tc_txt_id, self._tc_bg_id, "", False)
        elif self._state == "loading":
            border = self.LOAD_BORDER
            cursor = "hand2" if self._enabled else ""
            self.itemconfigure(self._placeholder_id, state="hidden")
            if self._thumb_photo is not None:
                self.itemconfigure(self._img_id, image=self._thumb_photo, state="normal")
            self.itemconfigure(self._prog_bg_id, state="hidden")
            self.itemconfigure(self._prog_fg_id, state="hidden")
            self._fit_badge(self._act_txt_id, self._act_bg_id, "■ Chargement…", True)
            self.itemconfigure(self._act_bg_id, outline=self.LOAD_BORDER)
            self._fit_badge(
                self._fade_txt_id, self._fade_bg_id, self._fade_badge, bool(self._fade_badge)
            )
            self._fit_badge(self._kept_txt_id, self._kept_bg_id, "", False)
            self._fit_badge(self._tc_txt_id, self._tc_bg_id, "", False)
        else:  # "playing"
            border = self._accent
            cursor = "hand2" if self._enabled else ""
            self.itemconfigure(self._placeholder_id, state="hidden")
            self.itemconfigure(self._prog_bg_id, state="normal")
            self.itemconfigure(self._prog_fg_id, state="normal")
            self._fit_badge(self._act_txt_id, self._act_bg_id, "■ Stop", True)
            self.itemconfigure(self._act_bg_id, outline=self._accent)
            self._fit_badge(
                self._fade_txt_id, self._fade_bg_id, self._fade_badge, bool(self._fade_badge)
            )
            self._fit_badge(self._kept_txt_id, self._kept_bg_id, "GARDÉ", True)
            self._fit_badge(
                self._tc_txt_id, self._tc_bg_id, self._last_tc, bool(self._last_tc)
            )

        self.configure(highlightbackground=border, cursor=cursor)

    def set_enabled(self, enabled: bool) -> None:
        self._enabled = enabled
        self._refresh_chrome()

    def set_fade_badge(self, text: str) -> None:
        self._fade_badge = text
        self._refresh_chrome()

    def reset_empty(self) -> None:
        self._thumb_photo = None
        self._clip_photo = None
        self._last_tc = ""
        self._state = "empty"
        self.itemconfigure(self._img_id, image="")
        self._refresh_chrome()

    def set_thumbnail(self, pil_img: Image.Image) -> None:
        self._thumb_photo = ImageTk.PhotoImage(pil_img)
        if self._state == "empty":
            self._state = "idle"
        if self._state in ("idle", "loading"):
            self.itemconfigure(self._img_id, image=self._thumb_photo, state="normal")
        self._refresh_chrome()

    def set_loading(self) -> None:
        self._clip_photo = None
        self._last_tc = ""
        self._state = "loading"
        self._refresh_chrome()

    def start_playing(self, first_photo: ImageTk.PhotoImage, timecode: str) -> None:
        self._clip_photo = first_photo
        self._last_tc = timecode
        self._state = "playing"
        self.itemconfigure(self._img_id, image=first_photo, state="normal")
        self.coords(self._prog_fg_id, 0, self._canvas_h - 3, 0, self._canvas_h)
        self._refresh_chrome()

    def update_play_frame(
        self,
        photo: ImageTk.PhotoImage | None,
        timecode: str,
        progress_0_to_1: float,
    ) -> None:
        if self._state != "playing":
            return
        if photo is not None:
            self._clip_photo = photo
            self.itemconfigure(self._img_id, image=photo)
        if timecode != self._last_tc:
            self._last_tc = timecode
            self._fit_badge(self._tc_txt_id, self._tc_bg_id, timecode, True)
        bar_w = int(round(self._canvas_w * max(0.0, min(1.0, progress_0_to_1))))
        self.coords(self._prog_fg_id, 0, self._canvas_h - 3, bar_w, self._canvas_h)

    def stop_to_idle(self) -> None:
        self._clip_photo = None
        self._last_tc = ""
        self._state = "idle" if self._thumb_photo is not None else "empty"
        self._refresh_chrome()

    def _handle_click(self, _event) -> None:
        if self._enabled and self._state != "empty":
            self._on_toggle()

    def _handle_enter(self, _event) -> None:
        self._hovered = True
        if self._state == "idle":
            self._refresh_chrome()

    def _handle_leave(self, _event) -> None:
        self._hovered = False
        if self._state == "idle":
            self._refresh_chrome()


if _DND_IMPORTED and TkinterDnD is not None:

    class _AppBase(ctk.CTk, TkinterDnD.DnDWrapper):
        pass

else:

    class _AppBase(ctk.CTk):
        pass


class AudioMontageApp(_AppBase):
    def __init__(self) -> None:
        super().__init__()
        self._apply_window_icon()
        if sys.platform == "win32":
            self.after(250, self._apply_window_icon)

        self._dnd_enabled = False
        if _DND_IMPORTED and TkinterDnD is not None:
            try:
                self.TkdndVersion = TkinterDnD._require(self)
                self._dnd_enabled = True
            except Exception:
                log_error("Initialisation glisser-déposer", traceback.format_exc())
                self._dnd_enabled = False

        ctk.set_appearance_mode("System")
        ctk.set_default_color_theme("blue")

        self.title(APP_TITLE)
        work_w, work_h = self._get_work_area()
        self._compact_ui = work_h < 820
        self._thumb_size: tuple[int, int] = (
            (160, 90) if self._compact_ui else THUMB_SIZE
        )
        self._wave_height: int = 104 if self._compact_ui else 128

        avail_w = max(640, int(work_w - 24))
        avail_h = max(460, int(work_h - 48))
        win_w = min(1000, max(860, int(work_w * 0.85)))
        win_w = min(win_w, avail_w)
        win_h = min(790, max(480, int(work_h * 0.92 - 38)))
        win_h = min(win_h, avail_h)
        self._win_w = win_w
        self.geometry(f"{win_w}x{win_h}")
        self.minsize(min(860, win_w), min(460, win_h))

        self.settings = load_settings()
        self.msg_queue: queue.Queue = queue.Queue()
        self.cancel_event = threading.Event()
        self.is_exporting = False
        self.last_output: Path | None = None

        self.video_info: MediaInfo | None = None
        self.video_start: float = 0.0
        self.video_end: float = 0.0
        self._video_load_seq: int = 0
        self._proc_lock = threading.Lock()
        self._thumb_seq: dict[str, int] = {"start": 0, "end": 0}
        self._thumb_jobs: dict[str, str | None] = {"start": None, "end": None}
        self._thumb_procs: dict[str, subprocess.Popen | None] = {"start": None, "end": None}

        self._clip_seq: dict[str, int] = {"start": 0, "end": 0}
        self._clip_procs: dict[str, subprocess.Popen | None] = {"start": None, "end": None}
        self._clip_loading: dict[str, bool] = {"start": False, "end": False}
        self._active_clip: str | None = None
        self._clip_photos: list[ImageTk.PhotoImage] = []
        self._clip_fps: float = CLIP_PREVIEW_FPS
        self._clip_start_ts: float = 0.0
        self._clip_dur_sec: float = 0.0
        self._clip_play_origin: float = 0.0
        self._clip_last_idx: int = -1
        self._clip_tick_job: str | None = None
        self._clip_wav_path: Path | None = None

        self.prepared_audio: PreparedAudio | None = None
        self.music_start: float = 0.0
        self.music_end: float = 0.0
        self._audio_load_seq: int = 0
        self._audio_loading: bool = False
        self._orig_vol_with_music: float = 0.0
        self._orig_vol_no_music: float = 100.0
        self._last_mode_key: tuple | None = None
        self.player = AudioPreviewPlayer()
        self._tick_job: str | None = None
        self.video_prepared_audio: PreparedAudio | None = None
        self._video_audio_seq: int = 0
        self._video_audio_loading: bool = False
        self._video_audio_proc: subprocess.Popen | None = None
        self._timeline_mode: str = "empty"  # "empty" | "music" | "video"
        self._loaded_player_wav: Path | None = None
        self._video_playhead: float = 0.0
        self._music_playhead: float = 0.0

        self._build_ui()
        self._register_drop_zone()
        self._set_video_controls_enabled(False)
        self._set_audio_controls_enabled(False)
        self._update_fade_badges()
        self._update_mode_ui(force=True)
        self.after(80, self._poll_queue)
        self.protocol("WM_DELETE_WINDOW", self._on_close)

    def _get_work_area(self) -> tuple[float, float]:
        try:
            win_scaling = float(self._get_window_scaling())
        except Exception:
            win_scaling = 1.0
        if win_scaling <= 0:
            win_scaling = 1.0

        if sys.platform == "win32":
            try:
                import ctypes
                from ctypes import wintypes

                rect = wintypes.RECT()
                # SPI_GETWORKAREA (0x0030) : zone utile hors barre des tâches
                if ctypes.windll.user32.SystemParametersInfoW(
                    0x0030, 0, ctypes.byref(rect), 0
                ):
                    work_w = (rect.right - rect.left) / win_scaling
                    work_h = (rect.bottom - rect.top) / win_scaling
                    if work_w > 200 and work_h > 200:
                        return work_w, work_h
            except Exception:
                pass

        logical_w = self.winfo_screenwidth() / win_scaling
        logical_h = self.winfo_screenheight() / win_scaling
        # Réserve approximative pour barre des tâches / panneau système
        return logical_w, max(400.0, logical_h - 48.0)

    def _apply_window_icon(self) -> None:
        if sys.platform == "win32":
            ico = _find_icon_file("icon.ico")
            if ico is not None:
                try:
                    self.iconbitmap(str(ico))
                except Exception:
                    pass
        else:
            png = _find_icon_file("icon.png")
            if png is not None:
                try:
                    self._icon_photo = tk.PhotoImage(file=str(png))
                    self.iconphoto(True, self._icon_photo)
                except Exception:
                    pass

    def report_callback_exception(self, exc, val, tb) -> None:
        details = "".join(traceback.format_exception(exc, val, tb))
        log_error("Erreur interface Tkinter", details)
        messagebox.showerror(
            "Erreur inattendue", f"{val}\n\nDétail enregistré dans erreur.log."
        )

    def _build_ui(self) -> None:
        # Pied de page fixe : export, progression et statut toujours visibles
        footer = ctk.CTkFrame(self, fg_color="transparent")
        footer.pack(side="bottom", fill="x", padx=18, pady=(4, 10))

        ctk.CTkFrame(footer, height=1, fg_color=("gray75", "gray30")).pack(
            fill="x", pady=(0, 6)
        )

        self.run_btn = ctk.CTkButton(
            footer,
            text="3. Exporter la vidéo (.mp4)",
            height=38,
            font=ctk.CTkFont(size=15, weight="bold"),
            fg_color=("#1f8b4c", "#239b56"),
            hover_color=("#186f3c", "#1d8348"),
            command=self._on_primary_click,
        )
        self.run_btn.pack(fill="x", pady=(0, 5))

        self.progress = ctk.CTkProgressBar(footer, height=10)
        self.progress.set(0.0)
        self.progress.pack(fill="x", pady=(0, 4))

        bottom = ctk.CTkFrame(footer, fg_color="transparent")
        bottom.pack(fill="x")
        self.status_label = ctk.CTkLabel(
            bottom,
            text="Prêt. Choisissez une vidéo (la musique est optionnelle).",
            anchor="w",
            justify="left",
            wraplength=max(380, self._win_w - 220),
            text_color=("gray25", "gray80"),
        )
        self.status_label.pack(side="left", fill="x", expand=True, padx=(0, 10))

        self.open_btn = ctk.CTkButton(
            bottom,
            text="Ouvrir le dossier",
            width=140,
            height=28,
            state="disabled",
            fg_color="transparent",
            border_width=1,
            text_color=("gray20", "gray90"),
            command=self._open_output_folder,
        )
        self.open_btn.pack(side="right")

        # Zone supérieure défilable si la hauteur utile de l'écran est insuffisante
        container = ctk.CTkScrollableFrame(self, fg_color="transparent")
        container.pack(side="top", fill="both", expand=True, padx=12, pady=(6, 0))

        # En-tête épuré
        header = ctk.CTkFrame(container, fg_color="transparent")
        header.pack(fill="x", pady=(0, 5))
        ctk.CTkLabel(
            header,
            text=APP_TITLE,
            font=ctk.CTkFont(size=20, weight="bold"),
        ).pack(anchor="w")
        sub_txt = (
            "Coupe vidéo exacte, fondus vidéo/audio et musique optionnelle — glissez-déposez vidéo et musique"
            if self._dnd_enabled
            else "Coupe vidéo exacte, fondus vidéo/audio et musique optionnelle"
        )
        ctk.CTkLabel(
            header,
            text=sub_txt,
            font=ctk.CTkFont(size=11),
            text_color=("gray35", "gray70"),
        ).pack(anchor="w")

        # 1. Sélection fichiers (vidéo + musique côte à côte)
        self._default_drop_border = ("gray65", "gray38")
        self.files_card = ctk.CTkFrame(
            container,
            border_width=2,
            border_color=self._default_drop_border,
            corner_radius=10,
        )
        self.files_card.pack(fill="x", pady=(0, 6))
        self.files_card.grid_columnconfigure((0, 1), weight=1, uniform="files")

        v_pick_box = ctk.CTkFrame(self.files_card, fg_color="transparent")
        v_pick_box.grid(row=0, column=0, sticky="ew", padx=12, pady=6)
        self.video_btn = ctk.CTkButton(
            v_pick_box,
            text="1. Choisir la vidéo…",
            width=165,
            height=32,
            command=self._choose_video,
        )
        self.video_btn.pack(side="left")
        self.video_label = ctk.CTkLabel(
            v_pick_box,
            text="Aucune vidéo",
            anchor="w",
            text_color=("gray35", "gray70"),
        )
        self.video_label.pack(side="left", fill="x", expand=True, padx=(10, 4))

        a_pick_box = ctk.CTkFrame(self.files_card, fg_color="transparent")
        a_pick_box.grid(row=0, column=1, sticky="ew", padx=12, pady=6)
        self.audio_btn = ctk.CTkButton(
            a_pick_box,
            text="2. Choisir la musique…",
            width=165,
            height=32,
            command=self._choose_audio,
        )
        self.audio_btn.pack(side="left")
        self.clear_audio_btn = ctk.CTkButton(
            a_pick_box,
            text="✕",
            width=28,
            height=28,
            state="disabled",
            fg_color="transparent",
            border_width=1,
            text_color=("gray30", "gray80"),
            hover_color=("#d98880", "#922b21"),
            command=self._clear_audio,
        )
        self.clear_audio_btn.pack(side="right", padx=(4, 0))
        self.audio_label = ctk.CTkLabel(
            a_pick_box,
            text="Aucune musique (optionnel)",
            anchor="w",
            text_color=("gray35", "gray70"),
        )
        self.audio_label.pack(side="left", fill="x", expand=True, padx=(10, 4))

        # 2. Coupe vidéo exacte (miniatures début & fin côte à côte)
        vid_card = ctk.CTkFrame(container)
        vid_card.pack(fill="x", pady=(0, 6))
        vid_card.grid_columnconfigure((0, 1), weight=1, uniform="vtrim")

        vid_hdr = ctk.CTkFrame(vid_card, fg_color="transparent")
        vid_hdr.grid(row=0, column=0, columnspan=2, sticky="ew", padx=12, pady=(6, 3))
        ctk.CTkLabel(
            vid_hdr,
            text="Coupe vidéo (exacte)",
            font=ctk.CTkFont(size=13, weight="bold"),
        ).pack(side="left")

        self.vid_dur_label = ctk.CTkLabel(
            vid_hdr,
            text="Durée conservée : —",
            font=ctk.CTkFont(size=12),
            text_color=("gray30", "gray75"),
        )
        self.vid_dur_label.pack(side="right")

        fade_vid_box = ctk.CTkFrame(vid_hdr, fg_color="transparent")
        fade_vid_box.pack(side="right", padx=(8, 14))
        ctk.CTkLabel(
            fade_vid_box,
            text="Fondu :",
            font=ctk.CTkFont(size=11),
            text_color=("gray30", "gray75"),
        ).pack(side="left", padx=(0, 4))
        self.v_fade_type_menu = ctk.CTkOptionMenu(
            fade_vid_box,
            values=VIDEO_FADE_LABELS,
            width=78,
            height=24,
            font=ctk.CTkFont(size=11),
            command=self._on_v_fade_type_change,
        )
        self.v_fade_type_menu.set("Aucun")
        self.v_fade_type_menu.pack(side="left", padx=(0, 6))
        ctk.CTkLabel(
            fade_vid_box,
            text="E",
            font=ctk.CTkFont(size=11),
            text_color="#2ecc71",
        ).pack(side="left", padx=(0, 2))
        self.v_fade_in_menu = ctk.CTkOptionMenu(
            fade_vid_box,
            values=VIDEO_FADE_DUR_LABELS,
            width=66,
            height=24,
            font=ctk.CTkFont(size=11),
            command=self._on_v_fade_dur_change,
        )
        self.v_fade_in_menu.set("0,0 s")
        self.v_fade_in_menu.pack(side="left", padx=(0, 6))
        ctk.CTkLabel(
            fade_vid_box,
            text="S",
            font=ctk.CTkFont(size=11),
            text_color="#e67e22",
        ).pack(side="left", padx=(0, 2))
        self.v_fade_out_menu = ctk.CTkOptionMenu(
            fade_vid_box,
            values=VIDEO_FADE_DUR_LABELS,
            width=66,
            height=24,
            font=ctk.CTkFont(size=11),
            command=self._on_v_fade_dur_change,
        )
        self.v_fade_out_menu.set("0,0 s")
        self.v_fade_out_menu.pack(side="left")

        # Colonne gauche : Début vidéo
        vs_col = ctk.CTkFrame(vid_card, fg_color=("gray90", "gray19"), corner_radius=8)
        vs_col.grid(row=1, column=0, sticky="ew", padx=(12, 6), pady=(0, 7))
        self.thumb_start_canvas = ClipPreviewCanvas(
            vs_col,
            width=self._thumb_size[0],
            height=self._thumb_size[1],
            placeholder="Image de début",
            accent_color="#2ecc71",
            on_toggle=lambda: self._toggle_clip_preview("start"),
        )
        self.thumb_start_canvas.pack(side="left", padx=6, pady=6)

        vs_ctrl = ctk.CTkFrame(vs_col, fg_color="transparent")
        vs_ctrl.pack(side="left", fill="both", expand=True, padx=(0, 8), pady=6)
        ctk.CTkLabel(vs_ctrl, text="Début vidéo", anchor="w").pack(fill="x")
        self.v_start_slider = ctk.CTkSlider(
            vs_ctrl, from_=0, to=1, command=self._on_v_start_slider
        )
        self.v_start_slider.set(0)
        self.v_start_slider.pack(fill="x", pady=(4, 6))

        vs_row = ctk.CTkFrame(vs_ctrl, fg_color="transparent")
        vs_row.pack(fill="x")
        self.v_start_minus_btn = ctk.CTkButton(
            vs_row,
            text="-0,1 s",
            width=48,
            height=26,
            command=lambda: self._nudge_video_start(-0.1),
        )
        self.v_start_minus_btn.pack(side="left")
        self.v_start_entry = ctk.CTkEntry(vs_row, width=84, height=26, justify="center")
        self.v_start_entry.insert(0, "00:00.000")
        self.v_start_entry.pack(side="left", padx=5, fill="x", expand=True)
        self.v_start_entry.bind("<Return>", lambda _e: self._apply_v_start_entry())
        self.v_start_entry.bind("<FocusOut>", lambda _e: self._apply_v_start_entry())
        self.v_start_plus_btn = ctk.CTkButton(
            vs_row,
            text="+0,1 s",
            width=48,
            height=26,
            command=lambda: self._nudge_video_start(0.1),
        )
        self.v_start_plus_btn.pack(side="left")

        # Colonne droite : Fin vidéo
        ve_col = ctk.CTkFrame(vid_card, fg_color=("gray90", "gray19"), corner_radius=8)
        ve_col.grid(row=1, column=1, sticky="ew", padx=(6, 12), pady=(0, 7))
        self.thumb_end_canvas = ClipPreviewCanvas(
            ve_col,
            width=self._thumb_size[0],
            height=self._thumb_size[1],
            placeholder="Image de fin",
            accent_color="#e67e22",
            on_toggle=lambda: self._toggle_clip_preview("end"),
        )
        self.thumb_end_canvas.pack(side="left", padx=6, pady=6)

        ve_ctrl = ctk.CTkFrame(ve_col, fg_color="transparent")
        ve_ctrl.pack(side="left", fill="both", expand=True, padx=(0, 8), pady=6)
        ctk.CTkLabel(ve_ctrl, text="Fin vidéo", anchor="w").pack(fill="x")
        self.v_end_slider = ctk.CTkSlider(
            ve_ctrl, from_=0, to=1, command=self._on_v_end_slider
        )
        self.v_end_slider.set(1)
        self.v_end_slider.pack(fill="x", pady=(4, 6))

        ve_row = ctk.CTkFrame(ve_ctrl, fg_color="transparent")
        ve_row.pack(fill="x")
        self.v_end_minus_btn = ctk.CTkButton(
            ve_row,
            text="-0,1 s",
            width=48,
            height=26,
            command=lambda: self._nudge_video_end(-0.1),
        )
        self.v_end_minus_btn.pack(side="left")
        self.v_end_entry = ctk.CTkEntry(ve_row, width=84, height=26, justify="center")
        self.v_end_entry.insert(0, "00:00.000")
        self.v_end_entry.pack(side="left", padx=5, fill="x", expand=True)
        self.v_end_entry.bind("<Return>", lambda _e: self._apply_v_end_entry())
        self.v_end_entry.bind("<FocusOut>", lambda _e: self._apply_v_end_entry())
        self.v_end_plus_btn = ctk.CTkButton(
            ve_row,
            text="+0,1 s",
            width=48,
            height=26,
            command=lambda: self._nudge_video_end(0.1),
        )
        self.v_end_plus_btn.pack(side="left")

        # 3. Découpage musique + forme d'onde interactive + zoom + pré-écoute
        aud_card = ctk.CTkFrame(container)
        aud_card.pack(fill="x", pady=(0, 6))

        aud_top = ctk.CTkFrame(aud_card, fg_color="transparent")
        aud_top.pack(fill="x", padx=12, pady=(6, 4))

        self.aud_card_title_label = ctk.CTkLabel(aud_top, text='Découpage musique', font=ctk.CTkFont(size=13, weight='bold'))
        self.aud_card_title_label.pack(side='left', padx=(0, 10))

        self.play_btn = ctk.CTkButton(
            aud_top, text="▶ Lire", width=80, height=26, command=self._toggle_play
        )
        self.play_btn.pack(side="left", padx=(0, 4))
        self.stop_btn = ctk.CTkButton(
            aud_top, text="■ Stop", width=64, height=26, command=self._stop_playback
        )
        self.stop_btn.pack(side="left", padx=(0, 4))
        self.preview_end_btn = ctk.CTkButton(
            aud_top,
            text="Fin (-3 s)",
            width=74,
            height=26,
            command=self._preview_last_seconds,
        )
        self.preview_end_btn.pack(side="left", padx=(0, 10))

        self.playhead_label = ctk.CTkLabel(
            aud_top,
            text="Curseur : 00:00.000",
            font=ctk.CTkFont(size=12),
            text_color=("gray25", "gray80"),
        )
        self.playhead_label.pack(side="left")

        # Contrôles de zoom (droite)
        self.zoom_reset_btn = ctk.CTkButton(
            aud_top,
            text="Tout",
            width=46,
            height=26,
            command=lambda: self.waveform.reset_zoom(),
        )
        self.zoom_reset_btn.pack(side="right")
        self.zoom_in_btn = ctk.CTkButton(
            aud_top,
            text="Zoom +",
            width=58,
            height=26,
            command=lambda: self.waveform.zoom_by(1.6, 0.5),
        )
        self.zoom_in_btn.pack(side="right", padx=(0, 4))
        self.zoom_out_btn = ctk.CTkButton(
            aud_top,
            text="Zoom -",
            width=58,
            height=26,
            command=lambda: self.waveform.zoom_by(1.0 / 1.6, 0.5),
        )
        self.zoom_out_btn.pack(side="right", padx=(0, 4))
        self.zoom_label = ctk.CTkLabel(
            aud_top,
            text="1,0×",
            width=40,
            font=ctk.CTkFont(size=11),
            text_color=("gray35", "gray70"),
        )
        self.zoom_label.pack(side="right", padx=(0, 4))

        # Canevas forme d'onde + barre de défilement horizontale
        wave_wrap = ctk.CTkFrame(aud_card, fg_color="transparent")
        wave_wrap.pack(fill="x", padx=12)
        self.waveform = WaveformCanvas(
            wave_wrap,
            on_range_change=self._on_waveform_range_change,
            on_seek=self._on_waveform_seek,
            on_view_change=self._on_waveform_view_change,
            height=self._wave_height,
        )
        self.waveform.pack(fill="x")

        self.wave_scrollbar = ctk.CTkScrollbar(
            wave_wrap,
            orientation="horizontal",
            height=13,
            command=self.waveform.scroll_view,
        )
        self.wave_scrollbar.set(0.0, 1.0)
        self.wave_scrollbar.pack(fill="x", pady=(2, 0))

        # Ligne de calage précis Début / Fin musique + bouton "Caler sur vidéo"
        m_row = ctk.CTkFrame(aud_card, fg_color="transparent")
        m_row.pack(fill="x", padx=12, pady=(5, 6))

        ctk.CTkLabel(m_row, text="Début (D)", text_color="#2ecc71").pack(side="left")
        self.m_start_minus_btn = ctk.CTkButton(
            m_row,
            text="-0,1 s",
            width=44,
            height=26,
            command=lambda: self._nudge_music_start(-0.1),
        )
        self.m_start_minus_btn.pack(side="left", padx=(4, 2))
        self.m_start_entry = ctk.CTkEntry(m_row, width=84, height=26, justify="center")
        self.m_start_entry.insert(0, "00:00.000")
        self.m_start_entry.pack(side="left")
        self.m_start_entry.bind("<Return>", lambda _e: self._apply_m_start_entry())
        self.m_start_entry.bind("<FocusOut>", lambda _e: self._apply_m_start_entry())
        self.m_start_plus_btn = ctk.CTkButton(
            m_row,
            text="+0,1 s",
            width=44,
            height=26,
            command=lambda: self._nudge_music_start(0.1),
        )
        self.m_start_plus_btn.pack(side="left", padx=(2, 10))

        ctk.CTkLabel(m_row, text="Fin (F)", text_color="#e67e22").pack(side="left")
        self.m_end_minus_btn = ctk.CTkButton(
            m_row,
            text="-0,1 s",
            width=44,
            height=26,
            command=lambda: self._nudge_music_end(-0.1),
        )
        self.m_end_minus_btn.pack(side="left", padx=(4, 2))
        self.m_end_entry = ctk.CTkEntry(m_row, width=84, height=26, justify="center")
        self.m_end_entry.insert(0, "00:00.000")
        self.m_end_entry.pack(side="left")
        self.m_end_entry.bind("<Return>", lambda _e: self._apply_m_end_entry())
        self.m_end_entry.bind("<FocusOut>", lambda _e: self._apply_m_end_entry())
        self.m_end_plus_btn = ctk.CTkButton(
            m_row,
            text="+0,1 s",
            width=44,
            height=26,
            command=lambda: self._nudge_music_end(0.1),
        )
        self.m_end_plus_btn.pack(side="left", padx=(2, 10))

        self.fit_btn = ctk.CTkButton(
            m_row,
            text="Caler fin sur vidéo",
            width=122,
            height=26,
            command=self._fit_music_to_video,
        )
        self.fit_btn.pack(side="left")

        self.music_dur_label = ctk.CTkLabel(
            m_row,
            text="Sélection : —",
            font=ctk.CTkFont(size=12),
            text_color=("gray30", "gray75"),
        )
        self.music_dur_label.pack(side="right")

        # 4. Niveaux sonores, son d'origine & fondus
        mix_card = ctk.CTkFrame(container)
        mix_card.pack(fill="x", pady=(0, 6))
        mix_card.grid_columnconfigure((0, 1), weight=1, uniform="mix")

        # Ligne 1 : volumes
        vol_mus_box = ctk.CTkFrame(mix_card, fg_color="transparent")
        vol_mus_box.grid(row=0, column=0, sticky="ew", padx=12, pady=(6, 2))
        vm_top = ctk.CTkFrame(vol_mus_box, fg_color="transparent")
        vm_top.pack(fill="x")
        self.music_vol_title_label = ctk.CTkLabel(vm_top, text="Niveau musique")
        self.music_vol_title_label.pack(side="left")
        self.music_vol_label = ctk.CTkLabel(
            vm_top, text="100 %", text_color=("gray30", "gray75")
        )
        self.music_vol_label.pack(side="right")
        self.music_vol_slider = ctk.CTkSlider(
            vol_mus_box,
            from_=0,
            to=200,
            number_of_steps=200,
            command=self._on_music_vol,
        )
        self.music_vol_slider.set(100)
        self.music_vol_slider.pack(fill="x", pady=(1, 0))

        vol_orig_box = ctk.CTkFrame(mix_card, fg_color="transparent")
        vol_orig_box.grid(row=0, column=1, sticky="ew", padx=12, pady=(6, 2))
        vo_top = ctk.CTkFrame(vol_orig_box, fg_color="transparent")
        vo_top.pack(fill="x")
        self.orig_title_label = ctk.CTkLabel(vo_top, text="Son d'origine")
        self.orig_title_label.pack(side="left")
        self.orig_vol_label = ctk.CTkLabel(
            vo_top, text="100 %", text_color=("gray30", "gray75")
        )
        self.orig_vol_label.pack(side="right")
        self.orig_vol_slider = ctk.CTkSlider(
            vol_orig_box,
            from_=0,
            to=100,
            number_of_steps=100,
            command=self._on_orig_vol,
        )
        self.orig_vol_slider.set(100)
        self.orig_vol_slider.pack(fill="x", pady=(1, 0))

        # Ligne 2 : fondus + normalisation
        fade_in_box = ctk.CTkFrame(mix_card, fg_color="transparent")
        fade_in_box.grid(row=1, column=0, sticky="ew", padx=12, pady=(2, 5))
        fi_top = ctk.CTkFrame(fade_in_box, fg_color="transparent")
        fi_top.pack(fill="x")
        self.fade_in_title_label = ctk.CTkLabel(fi_top, text="Fondu entrée")
        self.fade_in_title_label.pack(side="left")
        self.fade_in_label = ctk.CTkLabel(
            fi_top, text="0,0 s", text_color=("gray30", "gray75")
        )
        self.fade_in_label.pack(side="right")
        self.fade_in_slider = ctk.CTkSlider(
            fade_in_box,
            from_=0,
            to=10,
            number_of_steps=100,
            command=self._on_fade_change,
        )
        self.fade_in_slider.set(0)
        self.fade_in_slider.pack(fill="x", pady=(1, 0))

        fade_out_box = ctk.CTkFrame(mix_card, fg_color="transparent")
        fade_out_box.grid(row=1, column=1, sticky="ew", padx=12, pady=(2, 5))
        fo_top = ctk.CTkFrame(fade_out_box, fg_color="transparent")
        fo_top.pack(fill="x")
        self.fade_out_title_label = ctk.CTkLabel(fo_top, text="Fondu sortie")
        self.fade_out_title_label.pack(side="left")
        self.fade_out_label = ctk.CTkLabel(
            fo_top, text="0,0 s", text_color=("gray30", "gray75")
        )
        self.fade_out_label.pack(side="right")
        self.fade_out_slider = ctk.CTkSlider(
            fade_out_box,
            from_=0,
            to=10,
            number_of_steps=100,
            command=self._on_fade_change,
        )
        self.fade_out_slider.set(0)
        self.fade_out_slider.pack(fill="x", pady=(1, 0))

        self.normalize_var = ctk.BooleanVar(value=False)
        self.normalize_chk = ctk.CTkCheckBox(
            mix_card,
            text="Normaliser le volume de la musique (loudnorm)",
            variable=self.normalize_var,
        )
        self.normalize_chk.grid(
            row=2, column=0, columnspan=2, sticky="w", padx=12, pady=(0, 6)
        )

    # ---- Glisser-déposer ----
    def _register_drop_zone(self) -> None:
        if not self._dnd_enabled or DND_FILES is None:
            return
        try:
            self.drop_target_register(DND_FILES)
            self.dnd_bind("<<DragEnter>>", self._on_drag_enter)
            self.dnd_bind("<<DragLeave>>", self._on_drag_leave)
            self.dnd_bind("<<Drop>>", self._on_drop_files)
        except Exception:
            log_error("Enregistrement glisser-déposer", traceback.format_exc())
            self._dnd_enabled = False

    def _on_drag_enter(self, event):
        if not self.is_exporting:
            self.files_card.configure(border_color=("#1f6aa5", "#3b8ed0"))
        return getattr(event, "action", None)

    def _on_drag_leave(self, _event) -> None:
        self.files_card.configure(border_color=self._default_drop_border)

    @staticmethod
    def _parse_dropped_path(raw: str) -> Path | None:
        cleaned = raw.strip()
        if cleaned.startswith("{") and cleaned.endswith("}"):
            cleaned = cleaned[1:-1]
        if cleaned.startswith("file://"):
            parsed = urlparse(cleaned)
            path_str = unquote(parsed.path)
            if (
                sys.platform == "win32"
                and path_str.startswith("/")
                and len(path_str) > 2
                and path_str[2] == ":"
            ):
                path_str = path_str[1:]
            return Path(path_str)
        return Path(cleaned) if cleaned else None

    def _on_drop_files(self, event):
        self.files_card.configure(border_color=self._default_drop_border)
        if self.is_exporting:
            return getattr(event, "action", None)

        raw_data = getattr(event, "data", "") or ""
        try:
            raw_paths = self.tk.splitlist(raw_data)
        except Exception:
            raw_paths = (raw_data,)

        dropped_video: Path | None = None
        dropped_audio: Path | None = None
        for item in raw_paths:
            cand = self._parse_dropped_path(str(item))
            if cand is None or not cand.is_file():
                continue
            ext = cand.suffix.lower()
            if ext in VIDEO_EXTENSIONS and dropped_video is None:
                dropped_video = cand
            elif ext in AUDIO_EXTENSIONS and dropped_audio is None:
                dropped_audio = cand

        if dropped_video is None and dropped_audio is None:
            self.status_label.configure(
                text="Format non pris en charge : déposez une vidéo (.mp4, .mkv…) et/ou une musique (.mp3, .wav, .m4a…)."
            )
            return getattr(event, "action", None)

        if dropped_video is not None:
            self._load_video_file(dropped_video)
        if dropped_audio is not None:
            self._load_audio_file(dropped_audio)
        return getattr(event, "action", None)

    # ---- Choix & chargement vidéo ----
    def _choose_video(self) -> None:
        path_str = filedialog.askopenfilename(
            title="Choisir la vidéo",
            initialdir=self.settings.get("last_video_dir", str(Path.home())),
            filetypes=[
                ("Vidéos", "*.mp4 *.mkv *.avi *.mov *.webm *.wmv *.m4v *.flv"),
                ("Tous les fichiers", "*.*"),
            ],
        )
        if path_str:
            self._load_video_file(Path(path_str))

    def _get_video_fade_type(self) -> str:
        return VIDEO_FADE_LABEL_TO_TYPE.get(self.v_fade_type_menu.get(), "none")

    def _get_video_fade_in(self) -> float:
        if self._get_video_fade_type() == "none":
            return 0.0
        return VIDEO_FADE_LABEL_TO_DUR.get(self.v_fade_in_menu.get(), 0.0)

    def _get_video_fade_out(self) -> float:
        if self._get_video_fade_type() == "none":
            return 0.0
        return VIDEO_FADE_LABEL_TO_DUR.get(self.v_fade_out_menu.get(), 0.0)

    def _on_v_fade_type_change(self, choice: str) -> None:
        if choice != "Aucun":
            if (
                VIDEO_FADE_LABEL_TO_DUR.get(self.v_fade_in_menu.get(), 0.0) == 0.0
                and VIDEO_FADE_LABEL_TO_DUR.get(self.v_fade_out_menu.get(), 0.0) == 0.0
            ):
                self.v_fade_in_menu.set(VIDEO_FADE_DEFAULT_DUR_LABEL)
                self.v_fade_out_menu.set(VIDEO_FADE_DEFAULT_DUR_LABEL)
        self._stop_clip_preview()
        self._update_fade_badges()
        self._update_mode_ui(force=True)

    def _on_v_fade_dur_change(self, _choice: str) -> None:
        self._stop_clip_preview()
        self._update_fade_badges()

    def _update_fade_badges(self) -> None:
        ftype = self._get_video_fade_type()
        if ftype == "none":
            self.thumb_start_canvas.set_fade_badge("")
            self.thumb_end_canvas.set_fade_badge("")
            return
        label = VIDEO_FADE_TYPE_TO_LABEL.get(ftype, "")
        fi = self._get_video_fade_in()
        fo = self._get_video_fade_out()
        if self.video_info is not None:
            v_dur = max(0.0, self.video_end - self.video_start)
            eff_fi = min(fi, v_dur)
            eff_fo = min(fo, v_dur)
            if eff_fi + eff_fo > v_dur and (eff_fi + eff_fo) > 0:
                ratio = v_dur / (eff_fi + eff_fo)
                eff_fi *= ratio
                eff_fo *= ratio
        else:
            eff_fi, eff_fo = fi, fo
        self.thumb_start_canvas.set_fade_badge(
            f"{label} {eff_fi:.1f}s".replace(".", ",") if eff_fi >= 0.05 else ""
        )
        self.thumb_end_canvas.set_fade_badge(
            f"{label} {eff_fo:.1f}s".replace(".", ",") if eff_fo >= 0.05 else ""
        )

    def _set_orig_vol_display(self, pct: float) -> None:
        clamped = int(round(max(0.0, min(100.0, pct))))
        self.orig_vol_slider.set(clamped)
        self.orig_vol_label.configure(text=f"{clamped} %")

    def _describe_ready_status(self) -> str:
        if self.video_info is None:
            if self.prepared_audio is not None:
                return "Musique prête. Choisissez une vidéo pour démarrer."
            return "Prêt. Choisissez une vidéo (la musique est optionnelle)."
        if self.prepared_audio is not None:
            return (
                "Prêt à exporter ! La musique s'arrêtera à la fin de la vidéo conservée. "
                "Cliquez sur ▶ 3s pour vérifier début/fin."
            )
        if self.video_info.has_audio and float(self.orig_vol_slider.get()) > 0.05:
            pct = int(round(float(self.orig_vol_slider.get())))
            if self._video_audio_loading:
                return (
                    f"Mode découpe seule ({pct} %) — extraction de la piste audio "
                    "d'origine pour la forme d'onde…"
                )
            return (
                f"Mode découpe seule ({pct} %) : glissez D/F sur la forme d'onde "
                "ou cliquez sur ▶ 3s."
            )
        return (
            "Mode découpe seule (export muet -an) : glissez D/F sur la frise "
            "ou cliquez sur ▶ 3s."
        )

    def _update_mode_ui(self, force: bool = False) -> None:
        has_music = self.prepared_audio is not None
        has_video = self.video_info is not None
        v_has_audio = bool(self.video_info is not None and self.video_info.has_audio)
        orig_pct = int(round(float(self.orig_vol_slider.get())))
        orig_active = v_has_audio and orig_pct > 0
        fade_type = self._get_video_fade_type()
        can_clear = has_music or self._audio_loading
        key = (
            self.is_exporting,
            has_music,
            has_video,
            v_has_audio,
            orig_active,
            fade_type,
            can_clear,
            self._timeline_mode,
        )
        if not force and key == self._last_mode_key:
            return
        self._last_mode_key = key

        normal_if_idle = "disabled" if self.is_exporting else "normal"
        self.clear_audio_btn.configure(
            state="normal" if (can_clear and not self.is_exporting) else "disabled"
        )
        self.fit_btn.configure(
            state=(
                "normal"
                if (has_music and has_video and not self.is_exporting)
                else "disabled"
            )
        )

        # Contrôles de fondus vidéo
        vf_type_state = "normal" if (has_video and not self.is_exporting) else "disabled"
        vf_dur_state = (
            "normal"
            if (has_video and fade_type != "none" and not self.is_exporting)
            else "disabled"
        )
        self.v_fade_type_menu.configure(state=vf_type_state)
        self.v_fade_in_menu.configure(state=vf_dur_state)
        self.v_fade_out_menu.configure(state=vf_dur_state)

        # Volume d'origine
        self.orig_vol_slider.configure(
            state="normal" if (v_has_audio and not self.is_exporting) else "disabled"
        )
        if has_video and not v_has_audio:
            self.orig_title_label.configure(text="Son d'origine (vidéo muette)")
        elif not has_music and has_video and v_has_audio and not orig_active:
            self.orig_title_label.configure(text="Son d'origine (export muet)")
        else:
            self.orig_title_label.configure(text="Son d'origine")

        # Musique + fondus audio + loudnorm
        if has_music:
            self.music_vol_title_label.configure(text="Niveau musique")
            self.music_vol_slider.configure(state=normal_if_idle)
            self.fade_in_title_label.configure(text="Fondu entrée")
            self.fade_out_title_label.configure(text="Fondu sortie")
            self.fade_in_slider.configure(state=normal_if_idle)
            self.fade_out_slider.configure(state=normal_if_idle)
            self.normalize_chk.configure(
                text="Normaliser le volume de la musique (loudnorm)",
                state=normal_if_idle,
            )
            export_text = "3. Exporter la vidéo (.mp4)"
        else:
            self.music_vol_title_label.configure(text="Niveau musique (optionnel)")
            self.music_vol_slider.configure(state="disabled")
            audio_fx_enabled = (not self.is_exporting) and (
                (not has_video) or orig_active
            )
            fx_state = "normal" if audio_fx_enabled else "disabled"
            if has_video and not orig_active:
                self.fade_in_title_label.configure(text="Fondu entrée (muet)")
                self.fade_out_title_label.configure(text="Fondu sortie (muet)")
                norm_text = "Normaliser le volume audio (loudnorm)"
                export_text = "3. Exporter la vidéo muette (.mp4)"
            else:
                self.fade_in_title_label.configure(text="Fondu entrée (origine)")
                self.fade_out_title_label.configure(text="Fondu sortie (origine)")
                norm_text = "Normaliser le son d'origine (loudnorm)"
                export_text = "3. Exporter la vidéo découpée (.mp4)"
            self.fade_in_slider.configure(state=fx_state)
            self.fade_out_slider.configure(state=fx_state)
            self.normalize_chk.configure(text=norm_text, state=fx_state)

        if not self.is_exporting:
            self.run_btn.configure(
                state="normal",
                text=export_text,
                fg_color=("#1f8b4c", "#239b56"),
                hover_color=("#186f3c", "#1d8348"),
            )

    @staticmethod
    def _terminate_proc(proc: subprocess.Popen | None) -> None:
        if proc is None:
            return
        try:
            if proc.poll() is None:
                proc.terminate()
        except Exception:
            pass

    def _register_proc(
        self,
        bucket: dict[str, subprocess.Popen | None],
        which: str,
        seq_dict: dict[str, int],
        seq: int,
        proc: subprocess.Popen | None,
    ) -> None:
        to_kill: subprocess.Popen | None = None
        with self._proc_lock:
            if proc is None:
                if seq == seq_dict[which]:
                    bucket[which] = None
            elif seq != seq_dict[which]:
                to_kill = proc
            else:
                bucket[which] = proc
        if to_kill is not None:
            self._terminate_proc(to_kill)

    def _cancel_proc(
        self, bucket: dict[str, subprocess.Popen | None], which: str
    ) -> None:
        with self._proc_lock:
            proc = bucket[which]
            bucket[which] = None
        self._terminate_proc(proc)

    def _cancel_thumb_jobs(self) -> None:
        for which in ("start", "end"):
            job = self._thumb_jobs[which]
            if job is not None:
                try:
                    self.after_cancel(job)  # type: ignore[arg-type]
                except Exception:
                    pass
                self._thumb_jobs[which] = None

    def _terminate_all_preview_procs(self) -> None:
        for which in ("start", "end"):
            self._cancel_proc(self._thumb_procs, which)
            self._cancel_proc(self._clip_procs, which)

    def _clip_canvas(self, which: str) -> ClipPreviewCanvas:
        return self.thumb_start_canvas if which == "start" else self.thumb_end_canvas

    def _cleanup_clip_wav(self) -> None:
        if self._clip_wav_path is not None:
            try:
                self._clip_wav_path.unlink(missing_ok=True)
            except OSError:
                pass
            self._clip_wav_path = None

    def _stop_clip_preview(self) -> None:
        if self._clip_tick_job is not None:
            try:
                self.after_cancel(self._clip_tick_job)
            except Exception:
                pass
            self._clip_tick_job = None

        for which in ("start", "end"):
            if self._clip_loading[which]:
                self._clip_seq[which] += 1
                self._clip_loading[which] = False
                self._cancel_proc(self._clip_procs, which)
                self._clip_canvas(which).stop_to_idle()

        if self._active_clip is not None:
            self._clip_canvas(self._active_clip).stop_to_idle()
            self._active_clip = None

        self.player.stop_temp()
        self._clip_photos = []
        self._clip_last_idx = -1
        self._cleanup_clip_wav()

    def _pause_main_playback_for_clip(self) -> None:
        if self._tick_job is not None:
            try:
                self.after_cancel(self._tick_job)
            except Exception:
                pass
            self._tick_job = None
        if self.player.is_playing:
            self.player.pause()
        if hasattr(self, "play_btn"):
            self.play_btn.configure(text="▶ Lire")

    def _toggle_clip_preview(self, which: str) -> None:
        if self.video_info is None or self.is_exporting:
            return
        if self._active_clip == which or self._clip_loading[which]:
            self._stop_clip_preview()
            return

        ffmpeg = find_ffmpeg()
        if not ffmpeg:
            messagebox.showerror(
                "FFmpeg manquant",
                "Le fichier ffmpeg.exe (ou ffmpeg) est introuvable à côté du logiciel.",
            )
            return

        self._stop_clip_preview()
        self._pause_main_playback_for_clip()

        self._clip_seq[which] += 1
        seq = self._clip_seq[which]
        self._clip_loading[which] = True
        self._clip_canvas(which).set_loading()

        v_info = self.video_info
        v_start = self.video_start
        v_end = self.video_end
        if which == "start":
            c_start = v_start
            c_end = min(v_end, v_start + CLIP_PREVIEW_SEC)
        else:
            c_start = max(v_start, v_end - CLIP_PREVIEW_SEC)
            c_end = v_end

        has_music = self.prepared_audio is not None
        aud_path = (
            self.prepared_audio.source_path if self.prepared_audio is not None else None
        )
        aud_start = self.music_start if has_music else 0.0
        aud_end = self.music_end if has_music else 0.0
        mus_vol = float(self.music_vol_slider.get()) if has_music else 0.0
        orig_vol = float(self.orig_vol_slider.get()) if v_info.has_audio else 0.0
        fi_aud = float(self.fade_in_slider.get())
        fo_aud = float(self.fade_out_slider.get())
        vf_type = self._get_video_fade_type()
        vf_in = self._get_video_fade_in()
        vf_out = self._get_video_fade_out()
        box = self._thumb_size

        def _on_proc(proc: subprocess.Popen | None) -> None:
            self._register_proc(self._clip_procs, which, self._clip_seq, seq, proc)

        def _worker() -> None:
            try:
                clip = extract_clip_preview(
                    video_path=v_info.path,
                    video_info=v_info,
                    clip_start=c_start,
                    clip_end=c_end,
                    video_kept_start=v_start,
                    video_kept_end=v_end,
                    box_size=box,
                    ffmpeg=ffmpeg,
                    audio_path=aud_path,
                    audio_start=aud_start,
                    audio_end=aud_end,
                    music_volume_pct=mus_vol,
                    orig_volume_pct=orig_vol,
                    fade_in_sec=fi_aud,
                    fade_out_sec=fo_aud,
                    video_fade_type=vf_type,
                    video_fade_in_sec=vf_in,
                    video_fade_out_sec=vf_out,
                    fps=CLIP_PREVIEW_FPS,
                    proc_callback=_on_proc,
                )
                self.msg_queue.put(("clip_ready", which, seq, clip))
            except Exception as exc:
                log_error("Erreur aperçu 3 s", traceback.format_exc())
                self.msg_queue.put(("clip_error", which, seq, str(exc)))

        threading.Thread(target=_worker, daemon=True).start()

    def _start_clip_playback(self, which: str, clip: ClipPreviewData) -> None:
        if not clip.frames:
            if clip.wav_path is not None:
                try:
                    clip.wav_path.unlink(missing_ok=True)
                except OSError:
                    pass
            self._clip_canvas(which).stop_to_idle()
            self.status_label.configure(
                text="Aperçu 3 s indisponible pour cet extrait."
            )
            return

        photos = [ImageTk.PhotoImage(frame) for frame in clip.frames]
        self._clip_photos = photos
        self._clip_fps = max(1.0, clip.fps)
        self._clip_start_ts = clip.start_sec
        self._clip_dur_sec = max(0.05, clip.duration_sec)
        self._clip_last_idx = 0
        self._active_clip = which
        self._clip_wav_path = clip.wav_path

        if clip.wav_path is not None and clip.wav_path.is_file():
            audio_ok = self.player.play_temp_wav(clip.wav_path)
            if not audio_ok:
                self.status_label.configure(
                    text="Aperçu vidéo lancé sans audio (pygame-ce / ffplay indisponible)."
                )

        self._clip_play_origin = time.monotonic()
        self._clip_canvas(which).start_playing(
            photos[0], format_time_ms(clip.start_sec)
        )
        self._tick_clip_preview()

    def _tick_clip_preview(self) -> None:
        self._clip_tick_job = None
        which = self._active_clip
        if which is None or not self._clip_photos:
            return
        elapsed = max(0.0, time.monotonic() - self._clip_play_origin)
        if elapsed >= self._clip_dur_sec:
            self._stop_clip_preview()
            return
        idx = min(len(self._clip_photos) - 1, int(elapsed * self._clip_fps))
        photo = self._clip_photos[idx] if idx != self._clip_last_idx else None
        self._clip_last_idx = idx
        tc = format_time_ms(self._clip_start_ts + elapsed)
        self._clip_canvas(which).update_play_frame(
            photo, tc, elapsed / self._clip_dur_sec
        )
        self._clip_tick_job = self.after(33, self._tick_clip_preview)

    def _load_video_file(self, path: Path) -> None:
        ffmpeg = find_ffmpeg()
        if not ffmpeg:
            messagebox.showerror(
                "FFmpeg manquant",
                "Le fichier ffmpeg.exe (ou ffmpeg) est introuvable à côté du logiciel.",
            )
            return

        resolved = path.resolve()
        self.settings["last_video_dir"] = str(resolved.parent)
        save_settings(self.settings)

        self._stop_clip_preview()
        self._video_load_seq += 1
        seq = self._video_load_seq

        self.video_label.configure(
            text=f"Analyse de {_short_name(resolved, 28)}…",
            text_color=("gray30", "gray75"),
        )
        self.status_label.configure(text="Analyse de la vidéo…")

        def _worker() -> None:
            try:
                info = inspect_media(resolved, ffmpeg)
                if not info.has_video or info.duration_sec <= 0.1:
                    raise RuntimeError("Aucune piste vidéo exploitable détectée.")
                self.msg_queue.put(("video_loaded", seq, info))
            except Exception as exc:
                log_error("Erreur analyse vidéo", traceback.format_exc())
                self.msg_queue.put(("load_error", "vidéo", str(exc), seq))

        threading.Thread(target=_worker, daemon=True).start()

    def _set_video_controls_enabled(self, enabled: bool) -> None:
        state = "normal" if enabled else "disabled"
        for w in (
            self.v_start_slider,
            self.v_end_slider,
            self.v_start_minus_btn,
            self.v_start_plus_btn,
            self.v_end_minus_btn,
            self.v_end_plus_btn,
            self.v_start_entry,
            self.v_end_entry,
        ):
            w.configure(state=state)
        self.thumb_start_canvas.set_enabled(enabled)
        self.thumb_end_canvas.set_enabled(enabled)
        self._sync_orig_vol_state()

    def _sync_orig_vol_state(self) -> None:
        if self.video_info is not None and not self.video_info.has_audio:
            self._set_orig_vol_display(0)
        self._update_mode_ui(force=True)

    def _update_video_ui(self, sync_waveform: bool = True) -> None:
        if self.video_info is None:
            self.vid_dur_label.configure(text="Durée conservée : —")
            self._update_fade_badges()
            self.waveform.set_overlay_params(
                None,
                float(self.fade_in_slider.get()),
                float(self.fade_out_slider.get()),
            )
            return

        kept = max(0.0, self.video_end - self.video_start)
        self.vid_dur_label.configure(
            text=f"Durée conservée : {format_time_ms(kept)} / {format_time_ms(self.video_info.duration_sec)}"
        )
        self.v_start_entry.delete(0, "end")
        self.v_start_entry.insert(0, format_time_ms(self.video_start))
        self.v_end_entry.delete(0, "end")
        self.v_end_entry.insert(0, format_time_ms(self.video_end))
        self.v_start_slider.set(self.video_start)
        self.v_end_slider.set(self.video_end)
        self._update_fade_badges()
        if self._timeline_mode == "video":
            if sync_waveform:
                self.waveform.set_selection(self.video_start, self.video_end)
            self._update_music_entries()
        else:
            self._update_overlay_and_music_summary()

    def _schedule_thumb(self, which: str, ts: float) -> None:
        if self.video_info is None:
            return
        if self._thumb_jobs[which] is not None:
            try:
                self.after_cancel(self._thumb_jobs[which])  # type: ignore[arg-type]
            except Exception:
                pass
        self._thumb_jobs[which] = self.after(140, lambda: self._fetch_thumb(which, ts))

    def _fetch_thumb(self, which: str, ts: float) -> None:
        self._thumb_jobs[which] = None
        if self.video_info is None:
            return
        ffmpeg = find_ffmpeg()
        if not ffmpeg:
            return
        self._thumb_seq[which] += 1
        seq = self._thumb_seq[which]
        self._cancel_proc(self._thumb_procs, which)
        v_path = self.video_info.path
        v_dur = self.video_info.duration_sec
        box = self._thumb_size

        def _on_proc(proc: subprocess.Popen | None) -> None:
            self._register_proc(self._thumb_procs, which, self._thumb_seq, seq, proc)

        def _worker() -> None:
            img = extract_video_thumbnail(
                v_path, ts, v_dur, ffmpeg, box, proc_callback=_on_proc
            )
            if img is not None:
                self.msg_queue.put(("thumb", which, seq, img))

        threading.Thread(target=_worker, daemon=True).start()

    def _on_v_start_slider(self, value: float) -> None:
        if self.video_info is None:
            return
        val = max(0.0, min(float(value), self.video_end - 0.2))
        self.video_start = val
        self._stop_clip_preview()
        self._update_video_ui()
        self._schedule_thumb("start", val)

    def _on_v_end_slider(self, value: float) -> None:
        if self.video_info is None:
            return
        val = max(
            self.video_start + 0.2, min(float(value), self.video_info.duration_sec)
        )
        self.video_end = val
        self._stop_clip_preview()
        self._update_video_ui()
        self._schedule_thumb("end", val)

    def _nudge_video_start(self, delta: float) -> None:
        if self.video_info is None:
            return
        self.video_start = max(0.0, min(self.video_start + delta, self.video_end - 0.2))
        self._stop_clip_preview()
        self._update_video_ui()
        self._schedule_thumb("start", self.video_start)

    def _nudge_video_end(self, delta: float) -> None:
        if self.video_info is None:
            return
        self.video_end = max(
            self.video_start + 0.2,
            min(self.video_end + delta, self.video_info.duration_sec),
        )
        self._stop_clip_preview()
        self._update_video_ui()
        self._schedule_thumb("end", self.video_end)

    def _apply_v_start_entry(self) -> None:
        if self.video_info is None:
            return
        parsed = parse_time_str(self.v_start_entry.get())
        if parsed is not None:
            self.video_start = max(0.0, min(parsed, self.video_end - 0.2))
            self._stop_clip_preview()
            self._schedule_thumb("start", self.video_start)
        self._update_video_ui()

    def _apply_v_end_entry(self) -> None:
        if self.video_info is None:
            return
        parsed = parse_time_str(self.v_end_entry.get())
        if parsed is not None:
            self.video_end = max(
                self.video_start + 0.2,
                min(parsed, self.video_info.duration_sec),
            )
            self._stop_clip_preview()
            self._schedule_thumb("end", self.video_end)
        self._update_video_ui()

    # ---- Choix & chargement musique ----
    def _choose_audio(self) -> None:
        path_str = filedialog.askopenfilename(
            title="Choisir la musique",
            initialdir=self.settings.get("last_audio_dir", str(Path.home())),
            filetypes=[
                (
                    "Fichiers audio",
                    "*.mp3 *.wav *.m4a *.aac *.flac *.ogg *.opus *.wma *.aiff *.aif",
                ),
                ("Tous les fichiers", "*.*"),
            ],
        )
        if path_str:
            self._load_audio_file(Path(path_str))

    def _cleanup_temp_audio(self) -> None:
        if (
            self.prepared_audio is not None
            and self._loaded_player_wav == self.prepared_audio.wav_path
        ):
            self.player.unload()
            self._loaded_player_wav = None
        if self.prepared_audio is not None:
            try:
                self.prepared_audio.wav_path.unlink(missing_ok=True)
            except OSError:
                pass
            self.prepared_audio = None

    # [patch:video_waveform_v1]
    def _set_video_audio_proc(
        self, seq: int, proc: subprocess.Popen | None
    ) -> None:
        to_kill: subprocess.Popen | None = None
        with self._proc_lock:
            if proc is None:
                if seq == self._video_audio_seq:
                    self._video_audio_proc = None
            elif seq != self._video_audio_seq:
                to_kill = proc
            else:
                self._video_audio_proc = proc
        if to_kill is not None:
            self._terminate_proc(to_kill)

    def _cancel_video_audio_proc(self) -> None:
        with self._proc_lock:
            proc = self._video_audio_proc
            self._video_audio_proc = None
        self._terminate_proc(proc)

    def _cleanup_video_audio(self) -> None:
        if (
            self.video_prepared_audio is not None
            and self._loaded_player_wav == self.video_prepared_audio.wav_path
        ):
            self.player.unload()
            self._loaded_player_wav = None
        if self.video_prepared_audio is not None:
            try:
                self.video_prepared_audio.wav_path.unlink(missing_ok=True)
            except OSError:
                pass
            self.video_prepared_audio = None

    def _start_video_audio_extraction(self, info: MediaInfo) -> None:
        if not info.has_audio:
            return
        ffmpeg = find_ffmpeg()
        if not ffmpeg:
            return
        self._cancel_video_audio_proc()
        self._video_audio_seq += 1
        seq = self._video_audio_seq
        self._video_audio_loading = True
        v_path = info.path

        def _on_proc(proc: subprocess.Popen | None) -> None:
            self._set_video_audio_proc(seq, proc)

        def _worker() -> None:
            try:
                prepared = prepare_audio_for_preview(
                    v_path, ffmpeg, proc_callback=_on_proc
                )
                self.msg_queue.put(("video_audio_loaded", seq, prepared))
            except CancelledError:
                return
            except Exception as exc:
                if seq != self._video_audio_seq:
                    return
                log_error("Erreur extraction audio vidéo", traceback.format_exc())
                self.msg_queue.put(("video_audio_error", seq, str(exc)))

        threading.Thread(target=_worker, daemon=True).start()

    def _desired_timeline_mode(self) -> str:
        if self.prepared_audio is not None:
            return "music"
        if self.video_info is not None:
            return "video"
        return "empty"

    def _has_playable_timeline_audio(self) -> bool:
        if self._timeline_mode == "music":
            return self.prepared_audio is not None
        if self._timeline_mode == "video":
            return self.video_prepared_audio is not None
        return False

    def _current_play_volume(self) -> float:
        if self._timeline_mode == "video":
            return min(1.0, float(self.orig_vol_slider.get()) / 100.0)
        return min(1.0, float(self.music_vol_slider.get()) / 100.0)

    def _current_range(self) -> tuple[float, float]:
        if self._timeline_mode == "video" and self.video_info is not None:
            return self.video_start, self.video_end
        return self.music_start, self._effective_music_end()

    def _stop_playback_quietly(self) -> None:
        if self._tick_job is not None:
            try:
                self.after_cancel(self._tick_job)
            except Exception:
                pass
            self._tick_job = None
        self.player.stop()
        if hasattr(self, "play_btn"):
            self.play_btn.configure(text="▶ Lire")

    def _ensure_player_source(self, mode: str) -> None:
        if mode == "music" and self.prepared_audio is not None:
            target = self.prepared_audio.wav_path
            dur = self.prepared_audio.duration_sec
        elif mode == "video" and self.video_prepared_audio is not None:
            target = self.video_prepared_audio.wav_path
            dur = self.video_prepared_audio.duration_sec
        else:
            if self._loaded_player_wav is not None:
                self.player.unload()
                self._loaded_player_wav = None
            return
        if self._loaded_player_wav != target:
            self.player.load(target, dur)
            self._loaded_player_wav = target

    def _sync_timeline_mode(
        self, preserve_view: bool = False, force: bool = False
    ) -> None:
        prev_mode = self._timeline_mode
        mode = self._desired_timeline_mode()
        if not force and mode == prev_mode:
            return

        if mode != prev_mode:
            if prev_mode == "music":
                self._music_playhead = self.waveform.playhead
            elif prev_mode == "video":
                self._video_playhead = self.waveform.playhead
            self._stop_playback_quietly()

        self._timeline_mode = mode
        if mode == "empty":
            self._ensure_player_source("empty")
            self.waveform.clear()
            self.m_start_entry.delete(0, "end")
            self.m_start_entry.insert(0, "00:00.000")
            self.m_end_entry.delete(0, "end")
            self.m_end_entry.insert(0, "00:00.000")
            self.playhead_label.configure(text="Curseur : 00:00.000")
            self.music_dur_label.configure(text="Sélection : —")
            if hasattr(self, "aud_card_title_label"):
                self.aud_card_title_label.configure(text="Découpage musique")
            self._set_audio_controls_enabled(False)
            return

        if mode == "music" and self.prepared_audio is not None:
            self._ensure_player_source("music")
            keep_view = preserve_view and prev_mode == "music"
            cur_ph = self.waveform.playhead if keep_view else self._music_playhead
            self.waveform.set_timeline(
                peaks=self.prepared_audio.peaks,
                duration=self.prepared_audio.duration_sec,
                sel_start=self.music_start,
                sel_end=self.music_end,
                min_selection=0.1,
                preserve_view=keep_view,
                wave_color="#4ea1f3",
                empty_message="",
                flat_mode=False,
                playhead=cur_ph,
            )
            if hasattr(self, "aud_card_title_label"):
                self.aud_card_title_label.configure(text="Découpage musique")
            self._set_audio_controls_enabled(not self.is_exporting)
            self._update_music_entries()
            self.playhead_label.configure(
                text=f"Curseur : {format_time_ms(self.waveform.playhead)}"
            )
            return

        if mode == "video" and self.video_info is not None:
            self._ensure_player_source("video")
            keep_view = preserve_view and prev_mode == "video"
            cur_ph = self.waveform.playhead if keep_view else self._video_playhead
            if self.video_prepared_audio is not None:
                peaks = self.video_prepared_audio.peaks
                flat_mode = False
                empty_msg = ""
            elif not self.video_info.has_audio:
                peaks = []
                flat_mode = True
                empty_msg = "Vidéo muette — glissez D / F ou zoomez pour découper"
            elif self._video_audio_loading:
                peaks = []
                flat_mode = True
                empty_msg = "Extraction de la piste audio d'origine pour la forme d'onde…"
            else:
                peaks = []
                flat_mode = True
                empty_msg = "Forme d'onde indisponible — glissez D / F pour découper"

            self.waveform.set_timeline(
                peaks=peaks,
                duration=self.video_info.duration_sec,
                sel_start=self.video_start,
                sel_end=self.video_end,
                min_selection=0.2,
                preserve_view=keep_view,
                wave_color="#3fb994",
                empty_message=empty_msg,
                flat_mode=flat_mode,
                playhead=cur_ph,
            )
            if hasattr(self, "aud_card_title_label"):
                title = (
                    "Découpage vidéo (audio)"
                    if self.video_info.has_audio
                    else "Découpage vidéo (muet)"
                )
                self.aud_card_title_label.configure(text=title)
            self._set_audio_controls_enabled(not self.is_exporting)
            self._update_music_entries()
            self.playhead_label.configure(
                text=f"Curseur : {format_time_ms(self.waveform.playhead)}"
            )

    def _clear_audio(self) -> None:
        if self.is_exporting:
            return
        self._stop_clip_preview()
        self._stop_playback_quietly()
        self._audio_load_seq += 1
        self._audio_loading = False
        self._cleanup_temp_audio()
        self.music_start = 0.0
        self.music_end = 0.0
        self._music_playhead = 0.0
        self.audio_label.configure(
            text="Aucune musique (optionnel)",
            text_color=("gray35", "gray70"),
        )
        if self.video_info is None or self.video_info.has_audio:
            self._set_orig_vol_display(self._orig_vol_no_music)
        if (
            self.video_info is not None
            and self.video_info.has_audio
            and self.video_prepared_audio is None
            and not self._video_audio_loading
        ):
            self._start_video_audio_extraction(self.video_info)
        self._sync_timeline_mode(preserve_view=False, force=True)
        self._update_mode_ui(force=True)
        self.status_label.configure(text=self._describe_ready_status())

    def _load_audio_file(self, path: Path) -> None:
        ffmpeg = find_ffmpeg()
        if not ffmpeg:
            messagebox.showerror(
                "FFmpeg manquant",
                "Le fichier ffmpeg.exe (ou ffmpeg) est introuvable à côté du logiciel.",
            )
            return

        resolved = path.resolve()
        self.settings["last_audio_dir"] = str(resolved.parent)
        save_settings(self.settings)

        self._stop_clip_preview()
        self._stop_playback()
        self._audio_load_seq += 1
        self._audio_loading = True
        seq = self._audio_load_seq
        self._update_mode_ui(force=True)

        self.audio_label.configure(
            text=f"Préparation de {_short_name(resolved, 22)}…",
            text_color=("gray30", "gray75"),
        )
        self.status_label.configure(text="Décodage audio et calcul de la forme d'onde…")

        def _worker() -> None:
            try:
                prepared = prepare_audio_for_preview(resolved, ffmpeg)
                self.msg_queue.put(("audio_loaded", seq, prepared))
            except Exception as exc:
                log_error("Erreur chargement audio", traceback.format_exc())
                self.msg_queue.put(("load_error", "musique", str(exc), seq))

        threading.Thread(target=_worker, daemon=True).start()

    def _set_audio_controls_enabled(self, enabled: bool) -> None:
        if not enabled:
            for w in (
                self.play_btn,
                self.stop_btn,
                self.preview_end_btn,
                self.zoom_in_btn,
                self.zoom_out_btn,
                self.zoom_reset_btn,
                self.m_start_minus_btn,
                self.m_start_plus_btn,
                self.m_end_minus_btn,
                self.m_end_plus_btn,
                self.m_start_entry,
                self.m_end_entry,
                self.fit_btn,
            ):
                w.configure(state="disabled")
            self.waveform.set_enabled(False)
            return

        is_video = self._timeline_mode == "video"
        is_music = self._timeline_mode == "music"
        active = is_video or is_music
        can_play = (is_music and self.prepared_audio is not None) or (
            is_video and self.video_prepared_audio is not None
        )

        play_state = "normal" if can_play else "disabled"
        for w in (self.play_btn, self.stop_btn, self.preview_end_btn):
            w.configure(state=play_state)

        edit_state = "normal" if active else "disabled"
        for w in (
            self.zoom_in_btn,
            self.zoom_out_btn,
            self.zoom_reset_btn,
            self.m_start_minus_btn,
            self.m_start_plus_btn,
            self.m_end_minus_btn,
            self.m_end_plus_btn,
            self.m_start_entry,
            self.m_end_entry,
        ):
            w.configure(state=edit_state)

        self.fit_btn.configure(
            state=(
                "normal"
                if (is_music and self.video_info is not None)
                else "disabled"
            )
        )
        self.waveform.set_enabled(active)

    def _effective_music_end(self) -> float:
        if self.video_info is None:
            return self.music_end
        v_kept = max(0.0, self.video_end - self.video_start)
        return min(self.music_end, self.music_start + v_kept)

    def _update_overlay_and_music_summary(self) -> None:
        if self._timeline_mode == "video" and self.video_info is not None:
            v_kept = max(0.0, self.video_end - self.video_start)
            orig_active = (
                self.video_info.has_audio
                and float(self.orig_vol_slider.get()) > 0.05
            )
            fi = float(self.fade_in_slider.get()) if orig_active else 0.0
            fo = float(self.fade_out_slider.get()) if orig_active else 0.0
            self.waveform.set_overlay_params(None, fi, fo)
            self.music_dur_label.configure(
                text=f"Sélection : {format_time_ms(v_kept)}"
            )
            return

        v_kept = (
            max(0.0, self.video_end - self.video_start)
            if self.video_info is not None
            else None
        )
        fi = float(self.fade_in_slider.get())
        fo = float(self.fade_out_slider.get())
        self.waveform.set_overlay_params(v_kept, fi, fo)

        if self.prepared_audio is None:
            self.music_dur_label.configure(text="Sélection : —")
            return
        sel = max(0.0, self.music_end - self.music_start)
        if v_kept is not None and sel > v_kept + 0.02:
            self.music_dur_label.configure(
                text=f"Sélection : {format_time_ms(sel)} (coupée à {format_time_ms(v_kept)})"
            )
        else:
            self.music_dur_label.configure(text=f"Sélection : {format_time_ms(sel)}")

    def _update_music_entries(self) -> None:
        if self._timeline_mode == "video" and self.video_info is not None:
            s_val, e_val = self.video_start, self.video_end
        else:
            s_val, e_val = self.music_start, self.music_end
        self.m_start_entry.delete(0, "end")
        self.m_start_entry.insert(0, format_time_ms(s_val))
        self.m_end_entry.delete(0, "end")
        self.m_end_entry.insert(0, format_time_ms(e_val))
        self._update_overlay_and_music_summary()

    def _on_waveform_range_change(self, start: float, end: float) -> None:
        self._stop_clip_preview()
        if self._timeline_mode == "video" and self.video_info is not None:
            start_changed = abs(start - self.video_start) > 1e-4
            end_changed = abs(end - self.video_end) > 1e-4
            self.video_start = start
            self.video_end = end
            self._update_video_ui(sync_waveform=False)
            if start_changed:
                self._schedule_thumb("start", self.video_start)
            if end_changed:
                self._schedule_thumb("end", self.video_end)
            return
        self.music_start = start
        self.music_end = end
        self._update_music_entries()

    def _on_waveform_seek(self, t: float) -> None:
        if self._timeline_mode == "video":
            self._video_playhead = t
        elif self._timeline_mode == "music":
            self._music_playhead = t
        self.playhead_label.configure(text=f"Curseur : {format_time_ms(t)}")
        if not self._has_playable_timeline_audio():
            return
        if self.player.is_playing or self.player.is_paused:
            self._stop_clip_preview()
            self._ensure_player_source(self._timeline_mode)
            _start_b, end_b = self._current_range()
            target_end = end_b if t < end_b - 0.05 else self.waveform.duration
            self.player.set_volume(self._current_play_volume())
            if self.player.play(t, target_end):
                self.play_btn.configure(text="⏸ Pause")
                self._start_tick_loop()

    def _on_waveform_view_change(self, first: float, last: float, zoom: float) -> None:
        self.wave_scrollbar.set(first, last)
        self.zoom_label.configure(text=f"{zoom:.1f}×".replace(".", ","))

    def _nudge_music_start(self, delta: float) -> None:
        if self._timeline_mode == "video" and self.video_info is not None:
            self._nudge_video_start(delta)
            return
        if self.prepared_audio is None:
            return
        self.music_start = max(0.0, min(self.music_start + delta, self.music_end - 0.1))
        self._stop_clip_preview()
        self.waveform.set_selection(self.music_start, self.music_end)
        self._update_music_entries()

    def _nudge_music_end(self, delta: float) -> None:
        if self._timeline_mode == "video" and self.video_info is not None:
            self._nudge_video_end(delta)
            return
        if self.prepared_audio is None:
            return
        self.music_end = max(
            self.music_start + 0.1,
            min(self.music_end + delta, self.prepared_audio.duration_sec),
        )
        self._stop_clip_preview()
        self.waveform.set_selection(self.music_start, self.music_end)
        self._update_music_entries()

    def _apply_m_start_entry(self) -> None:
        if self._timeline_mode == "video" and self.video_info is not None:
            parsed = parse_time_str(self.m_start_entry.get())
            if parsed is not None:
                self.video_start = max(0.0, min(parsed, self.video_end - 0.2))
                self._stop_clip_preview()
                self._schedule_thumb("start", self.video_start)
            self._update_video_ui()
            return
        if self.prepared_audio is None:
            return
        parsed = parse_time_str(self.m_start_entry.get())
        if parsed is not None:
            self.music_start = max(0.0, min(parsed, self.music_end - 0.1))
            self._stop_clip_preview()
            self.waveform.set_selection(self.music_start, self.music_end)
        self._update_music_entries()

    def _apply_m_end_entry(self) -> None:
        if self._timeline_mode == "video" and self.video_info is not None:
            parsed = parse_time_str(self.m_end_entry.get())
            if parsed is not None:
                self.video_end = max(
                    self.video_start + 0.2,
                    min(parsed, self.video_info.duration_sec),
                )
                self._stop_clip_preview()
                self._schedule_thumb("end", self.video_end)
            self._update_video_ui()
            return
        if self.prepared_audio is None:
            return
        parsed = parse_time_str(self.m_end_entry.get())
        if parsed is not None:
            self.music_end = max(
                self.music_start + 0.1,
                min(parsed, self.prepared_audio.duration_sec),
            )
            self._stop_clip_preview()
            self.waveform.set_selection(self.music_start, self.music_end)
        self._update_music_entries()

    def _fit_music_to_video(self) -> None:
        if (
            self._timeline_mode != "music"
            or self.prepared_audio is None
            or self.video_info is None
        ):
            return
        v_kept = max(0.2, self.video_end - self.video_start)
        if self.music_start + 0.1 > self.prepared_audio.duration_sec:
            self.music_start = max(0.0, self.prepared_audio.duration_sec - v_kept)
        self.music_end = max(
            self.music_start + 0.1,
            min(self.prepared_audio.duration_sec, self.music_start + v_kept),
        )
        self._stop_clip_preview()
        self.waveform.set_selection(self.music_start, self.music_end)
        self._update_music_entries()

    # ---- Pré-écoute audio & curseur animé ----
    def _toggle_play(self) -> None:
        if not self._has_playable_timeline_audio():
            return
        self._stop_clip_preview()
        self._ensure_player_source(self._timeline_mode)
        if self.player.is_playing:
            self.player.pause()
            self.play_btn.configure(text="▶ Lire")
            return
        if self.player.is_paused:
            if self.player.resume():
                self.play_btn.configure(text="⏸ Pause")
                self._start_tick_loop()
            return

        cur = self.waveform.playhead
        start_b, end_b = self._current_range()
        if cur < start_b or cur >= end_b - 0.05:
            start = start_b
            end = end_b
        else:
            start = cur
            end = end_b

        self.player.set_volume(self._current_play_volume())
        if self.player.play(start, end):
            self.play_btn.configure(text="⏸ Pause")
            self._start_tick_loop()
        else:
            messagebox.showwarning(
                "Pré-écoute indisponible",
                "Aucun moteur de lecture audio disponible (pygame-ce ou ffplay).",
            )

    def _preview_last_seconds(self) -> None:
        if not self._has_playable_timeline_audio():
            return
        self._stop_clip_preview()
        self._ensure_player_source(self._timeline_mode)
        start_b, end_b = self._current_range()
        start = max(start_b, end_b - 3.0)
        self.player.set_volume(self._current_play_volume())
        if self.player.play(start, end_b):
            self.play_btn.configure(text="⏸ Pause")
            self._start_tick_loop()

    def _stop_playback(self) -> None:
        self._stop_playback_quietly()
        if self._timeline_mode != "empty" and hasattr(self, "waveform"):
            start_b, _end_b = self._current_range()
            if self._timeline_mode == "video":
                self._video_playhead = start_b
            else:
                self._music_playhead = start_b
            self.waveform.set_playhead(start_b)
            self.playhead_label.configure(
                text=f"Curseur : {format_time_ms(start_b)}"
            )

    def _start_tick_loop(self) -> None:
        if self._tick_job is not None:
            try:
                self.after_cancel(self._tick_job)
            except Exception:
                pass
        self._tick_playback()

    def _tick_playback(self) -> None:
        self._tick_job = None
        pos = self.player.current_position()
        if self._timeline_mode == "video":
            self._video_playhead = pos
        elif self._timeline_mode == "music":
            self._music_playhead = pos
        self.waveform.set_playhead(pos, auto_follow=True)
        self.playhead_label.configure(text=f"Curseur : {format_time_ms(pos)}")
        if self.player.is_playing:
            self._tick_job = self.after(33, self._tick_playback)
        else:
            self.play_btn.configure(text="▶ Lire")

    # ---- Sliders de mixage ----
    def _on_music_vol(self, value: float) -> None:
        pct = int(round(float(value)))
        txt = f"{pct} %" if pct <= 100 else f"{pct} % (boost export)"
        self.music_vol_label.configure(text=txt)
        if self._timeline_mode == "music":
            self.player.set_volume(min(1.0, pct / 100.0))
        self._stop_clip_preview()

    def _on_orig_vol(self, value: float) -> None:
        pct = int(round(float(value)))
        if self.prepared_audio is not None:
            self._orig_vol_with_music = float(pct)
        else:
            self._orig_vol_no_music = float(pct)
        self.orig_vol_label.configure(text=f"{pct} %")
        if self._timeline_mode == "video":
            self.player.set_volume(min(1.0, pct / 100.0))
        self._stop_clip_preview()
        self._update_mode_ui()
        if self._timeline_mode == "video":
            self._update_overlay_and_music_summary()

    def _on_fade_change(self, _value: float) -> None:
        fi = float(self.fade_in_slider.get())
        fo = float(self.fade_out_slider.get())
        self.fade_in_label.configure(text=f"{fi:.1f} s".replace(".", ","))
        self.fade_out_label.configure(text=f"{fo:.1f} s".replace(".", ","))
        self._stop_clip_preview()
        self._update_overlay_and_music_summary()

    # ---- Export final ----
    def _set_export_state(self, running: bool) -> None:
        self.is_exporting = running
        state = "disabled" if running else "normal"
        self.video_btn.configure(state=state)
        self.audio_btn.configure(state=state)

        if running:
            self._stop_clip_preview()
            self._stop_playback()
            self._set_video_controls_enabled(False)
            self._set_audio_controls_enabled(False)
            self.run_btn.configure(
                state="normal",
                text="Annuler l'export",
                fg_color=("#b03a2e", "#c0392b"),
                hover_color=("#922b21", "#a93226"),
            )
        else:
            self._set_video_controls_enabled(self.video_info is not None)
            self._set_audio_controls_enabled(self._timeline_mode != "empty")
            self._update_mode_ui(force=True)

    def _on_primary_click(self) -> None:
        if self.is_exporting:
            self.cancel_event.set()
            self.run_btn.configure(state="disabled", text="Annulation…")
            self.status_label.configure(text="Annulation en cours, patientez…")
            return
        self._start_export()

    def _start_export(self) -> None:
        ffmpeg = find_ffmpeg()
        if not ffmpeg:
            messagebox.showerror(
                "FFmpeg manquant",
                "Le fichier ffmpeg.exe (ou ffmpeg) est introuvable à côté du logiciel.",
            )
            return
        if self.video_info is None:
            messagebox.showwarning("Vidéo manquante", "Sélectionnez d'abord une vidéo.")
            return

        self._stop_clip_preview()
        self.cancel_event.clear()
        self.last_output = None
        self.open_btn.configure(state="disabled")
        self._set_export_state(True)
        self.progress.set(0.02)

        has_music = self.prepared_audio is not None
        settings = ExportSettings(
            video_path=self.video_info.path,
            video_info=self.video_info,
            video_start=self.video_start,
            video_end=self.video_end,
            audio_path=(
                self.prepared_audio.source_path
                if self.prepared_audio is not None
                else None
            ),
            audio_start=self.music_start if has_music else 0.0,
            audio_end=self.music_end if has_music else 0.0,
            music_volume_pct=float(self.music_vol_slider.get()) if has_music else 0.0,
            orig_volume_pct=(
                float(self.orig_vol_slider.get()) if self.video_info.has_audio else 0.0
            ),
            fade_in_sec=float(self.fade_in_slider.get()),
            fade_out_sec=float(self.fade_out_slider.get()),
            normalize_music=bool(self.normalize_var.get()),
            video_fade_type=self._get_video_fade_type(),
            video_fade_in_sec=self._get_video_fade_in(),
            video_fade_out_sec=self._get_video_fade_out(),
        )

        def _worker() -> None:
            try:
                out_path = export_video_with_music(
                    settings=settings,
                    ffmpeg=ffmpeg,
                    progress_cb=lambda frac, msg: self.msg_queue.put(
                        ("progress", frac, msg)
                    ),
                    cancel_event=self.cancel_event,
                )
                self.msg_queue.put(("done", out_path))
            except CancelledError:
                self.msg_queue.put(("cancelled",))
            except Exception as exc:
                log_error("Erreur export vidéo", traceback.format_exc())
                self.msg_queue.put(("error", str(exc)))

        threading.Thread(target=_worker, daemon=True).start()

    # ---- File de messages thread -> UI ----
    def _poll_queue(self) -> None:
        try:
            while True:
                item = self.msg_queue.get_nowait()
                kind = item[0]
                if kind == "video_loaded":
                    _, seq, info = item
                    if seq != self._video_load_seq:
                        continue
                    self._stop_clip_preview()
                    self._cancel_thumb_jobs()
                    self._cancel_video_audio_proc()
                    self._video_audio_seq += 1
                    self._video_audio_loading = False
                    self._cleanup_video_audio()
                    self.video_info = info
                    self.video_start = 0.0
                    self.video_end = info.duration_sec
                    self._video_playhead = 0.0
                    self.video_label.configure(
                        text=_short_name(info.path, 28),
                        text_color=("gray10", "gray95"),
                    )
                    self.thumb_start_canvas.reset_empty()
                    self.thumb_end_canvas.reset_empty()
                    self.v_start_slider.configure(from_=0.0, to=info.duration_sec)
                    self.v_end_slider.configure(from_=0.0, to=info.duration_sec)
                    if info.has_audio:
                        target_orig = (
                            self._orig_vol_with_music
                            if self.prepared_audio is not None
                            else self._orig_vol_no_music
                        )
                        self._set_orig_vol_display(target_orig)
                    self._set_video_controls_enabled(not self.is_exporting)
                    if self.prepared_audio is None:
                        if info.has_audio:
                            self._start_video_audio_extraction(info)
                        self._sync_timeline_mode(preserve_view=False, force=True)
                    else:
                        self._update_mode_ui(force=True)
                    self._update_video_ui()
                    self._fetch_thumb("start", 0.0)
                    self._fetch_thumb("end", info.duration_sec)
                    self.status_label.configure(text=self._describe_ready_status())
                elif kind == "video_audio_loaded":
                    _, seq, prepared = item
                    if seq != self._video_audio_seq:
                        prepared.wav_path.unlink(missing_ok=True)
                        continue
                    self._video_audio_loading = False
                    self._cleanup_video_audio()
                    self.video_prepared_audio = prepared
                    if self._timeline_mode == "video":
                        self._sync_timeline_mode(preserve_view=True, force=True)
                        self.status_label.configure(text=self._describe_ready_status())
                elif kind == "video_audio_error":
                    _, seq, _err_msg = item
                    if seq != self._video_audio_seq:
                        continue
                    self._video_audio_loading = False
                    if self._timeline_mode == "video":
                        self._sync_timeline_mode(preserve_view=True, force=True)
                        self.status_label.configure(
                            text="Forme d'onde indisponible — glissez D/F sur la frise ou cliquez sur ▶ 3s."
                        )
                elif kind == "thumb":
                    _, which, seq, pil_img = item
                    if seq == self._thumb_seq[which]:
                        self._clip_canvas(which).set_thumbnail(pil_img)
                elif kind == "clip_ready":
                    _, which, seq, clip = item
                    if seq != self._clip_seq[which] or not self._clip_loading[which]:
                        if clip is not None and clip.wav_path is not None:
                            try:
                                clip.wav_path.unlink(missing_ok=True)
                            except OSError:
                                pass
                        continue
                    self._clip_loading[which] = False
                    if clip is None:
                        self._clip_canvas(which).stop_to_idle()
                        self.status_label.configure(
                            text="Aperçu 3 s indisponible pour cet extrait."
                        )
                    else:
                        self._start_clip_playback(which, clip)
                elif kind == "clip_error":
                    _, which, seq, err_msg = item
                    if seq != self._clip_seq[which]:
                        continue
                    self._clip_loading[which] = False
                    self._clip_canvas(which).stop_to_idle()
                    self.status_label.configure(
                        text=f"Aperçu 3 s impossible : {err_msg}"
                    )
                elif kind == "audio_loaded":
                    _, seq, prepared = item
                    if seq != self._audio_load_seq:
                        prepared.wav_path.unlink(missing_ok=True)
                        continue
                    self._audio_loading = False
                    self._stop_clip_preview()
                    self._cleanup_temp_audio()
                    self.prepared_audio = prepared
                    self.music_start = 0.0
                    self.music_end = prepared.duration_sec
                    self._music_playhead = 0.0
                    self.audio_label.configure(
                        text=_short_name(prepared.source_path, 24),
                        text_color=("gray10", "gray95"),
                    )
                    if self.video_info is None or self.video_info.has_audio:
                        self._set_orig_vol_display(self._orig_vol_with_music)
                    self._sync_timeline_mode(preserve_view=False, force=True)
                    self._update_mode_ui(force=True)
                    self.status_label.configure(
                        text=(
                            "Musique prête. Glissez D/F sur la forme d'onde ou utilisez la molette pour zoomer."
                        )
                    )
                elif kind == "load_error":
                    what, err_msg = item[1], item[2]
                    req_seq = item[3] if len(item) >= 4 else None
                    if what == "vidéo":
                        if req_seq is not None and req_seq != self._video_load_seq:
                            continue
                        self.video_label.configure(
                            text="Échec du chargement",
                            text_color=("#b03a2e", "#ec7063"),
                        )
                    else:
                        if req_seq is not None and req_seq != self._audio_load_seq:
                            continue
                        self._audio_loading = False
                        self._update_mode_ui(force=True)
                        self.audio_label.configure(
                            text="Échec du chargement",
                            text_color=("#b03a2e", "#ec7063"),
                        )
                    self.status_label.configure(text=f"Erreur ({what}) : {err_msg}")
                    messagebox.showerror(
                        f"Erreur ({what})",
                        f"{err_msg}\n\nDétail enregistré dans erreur.log.",
                    )
                elif kind == "progress":
                    _, frac, msg = item
                    self.progress.set(frac)
                    self.status_label.configure(text=msg)
                elif kind == "done":
                    out_path: Path = item[1]
                    self.last_output = out_path
                    self._set_export_state(False)
                    self.progress.set(1.0)
                    self.open_btn.configure(state="normal")
                    self.status_label.configure(text=f"Terminé : {out_path.name}")
                elif kind == "cancelled":
                    self._set_export_state(False)
                    self.progress.set(0.0)
                    self.status_label.configure(text="Export annulé.")
                elif kind == "error":
                    err_msg = item[1]
                    self._set_export_state(False)
                    self.progress.set(0.0)
                    self.status_label.configure(
                        text=f"Erreur : {err_msg} (détail dans erreur.log)"
                    )
                    messagebox.showerror(
                        "Erreur d'export",
                        f"{err_msg}\n\nDétail enregistré dans erreur.log.",
                    )
        except queue.Empty:
            pass
        finally:
            self.after(70, self._poll_queue)

    def _open_output_folder(self) -> None:
        if not self.last_output:
            return
        if sys.platform == "win32":
            subprocess.Popen(["explorer", f"/select,{self.last_output.resolve()}"])
        else:
            subprocess.Popen(["xdg-open", str(self.last_output.parent.resolve())])

    def _on_close(self) -> None:
        self.cancel_event.set()
        self._stop_clip_preview()
        self._stop_playback()
        self._cancel_thumb_jobs()
        self._terminate_all_preview_procs()
        self._cancel_video_audio_proc()
        self._cleanup_temp_audio()
        self._cleanup_video_audio()
        self.player.close()
        self.destroy()


if __name__ == "__main__":
    multiprocessing.freeze_support()
    _install_global_error_hooks()
    app = AudioMontageApp()
    app.mainloop()
