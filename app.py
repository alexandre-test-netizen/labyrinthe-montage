from __future__ import annotations

import datetime
import multiprocessing
import queue
import subprocess
import sys
import threading
import tkinter as tk
import traceback
from pathlib import Path
from tkinter import filedialog, messagebox
from typing import Callable
from urllib.parse import unquote, urlparse

import customtkinter as ctk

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
    ExportSettings,
    MediaInfo,
    PreparedAudio,
    app_base_dir,
    export_video_with_music,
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
    """Forme d'onde interactive : zoom, panoramique, poignées Début/Fin, fondus et curseur animé."""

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
        self._on_view_change(0.0, 1.0, 1.0)
        self.redraw()

    def set_audio(self, peaks: list[tuple[float, float]], duration: float) -> None:
        self.peaks = peaks
        self.duration = max(0.0, duration)
        self.sel_start = 0.0
        self.sel_end = self.duration
        self.playhead = 0.0
        self.view_start = 0.0
        self.view_end = self.duration
        self._emit_view()
        self.redraw()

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
        if self._drag_mode == "start":
            new_s = max(0.0, min(t, self.sel_end - 0.1))
            if abs(new_s - self.sel_start) > 1e-4:
                self.sel_start = new_s
                self._on_range_change(self.sel_start, self.sel_end)
                self.redraw()
        elif self._drag_mode == "end":
            new_e = max(self.sel_start + 0.1, min(t, self.duration))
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

        if self.duration <= 0 or not self.peaks:
            self.create_line(0, mid_y, w, mid_y, fill="#273145")
            self.create_text(
                w / 2.0,
                mid_y,
                text="Sélectionnez ou déposez une musique pour afficher sa forme d'onde",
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

        # Point de coupure effectif (si la vidéo est plus courte que la sélection)
        eff_end = self.sel_end
        video_cuts_music = False
        if self.video_kept_dur is not None and self.video_kept_dur > 0:
            video_cut_t = self.sel_start + self.video_kept_dur
            if video_cut_t < self.sel_end - 0.01:
                eff_end = video_cut_t
                video_cuts_music = True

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
                color = "#4ea1f3"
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
        self._thumb_seq: dict[str, int] = {"start": 0, "end": 0}
        self._thumb_jobs: dict[str, str | None] = {"start": None, "end": None}
        self._thumb_imgs: dict[str, ctk.CTkImage | None] = {"start": None, "end": None}

        self.prepared_audio: PreparedAudio | None = None
        self.music_start: float = 0.0
        self.music_end: float = 0.0
        self._audio_load_seq: int = 0
        self.player = AudioPreviewPlayer()
        self._tick_job: str | None = None

        self._build_ui()
        self._register_drop_zone()
        self._set_video_controls_enabled(False)
        self._set_audio_controls_enabled(False)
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
            text="Prêt. La musique s'arrêtera automatiquement à la fin de la vidéo conservée.",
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
            "Remplacement de bande son, découpage musical précis et coupe vidéo exacte — glissez-déposez vidéo et musique"
            if self._dnd_enabled
            else "Remplacement de bande son, découpage musical précis et coupe vidéo exacte"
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
        self.audio_label = ctk.CTkLabel(
            a_pick_box,
            text="Aucune musique",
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
            text="Coupe vidéo (exacte — réencodage)",
            font=ctk.CTkFont(size=13, weight="bold"),
        ).pack(side="left")
        self.vid_dur_label = ctk.CTkLabel(
            vid_hdr,
            text="Durée conservée : —",
            font=ctk.CTkFont(size=12),
            text_color=("gray30", "gray75"),
        )
        self.vid_dur_label.pack(side="right")

        # Colonne gauche : Début vidéo
        vs_col = ctk.CTkFrame(vid_card, fg_color=("gray90", "gray19"), corner_radius=8)
        vs_col.grid(row=1, column=0, sticky="ew", padx=(12, 6), pady=(0, 7))
        self.thumb_start_label = ctk.CTkLabel(
            vs_col,
            text="Image de début",
            width=self._thumb_size[0],
            height=self._thumb_size[1],
            fg_color="#12161f",
            corner_radius=6,
            text_color="#7f8da6",
            font=ctk.CTkFont(size=11),
        )
        self.thumb_start_label.pack(side="left", padx=6, pady=6)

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
        self.thumb_end_label = ctk.CTkLabel(
            ve_col,
            text="Image de fin",
            width=self._thumb_size[0],
            height=self._thumb_size[1],
            fg_color="#12161f",
            corner_radius=6,
            text_color="#7f8da6",
            font=ctk.CTkFont(size=11),
        )
        self.thumb_end_label.pack(side="left", padx=6, pady=6)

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

        ctk.CTkLabel(
            aud_top,
            text="Découpage musique",
            font=ctk.CTkFont(size=13, weight="bold"),
        ).pack(side="left", padx=(0, 10))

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
        ctk.CTkLabel(vm_top, text="Niveau musique").pack(side="left")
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
            vo_top, text="0 %", text_color=("gray30", "gray75")
        )
        self.orig_vol_label.pack(side="right")
        self.orig_vol_slider = ctk.CTkSlider(
            vol_orig_box,
            from_=0,
            to=100,
            number_of_steps=100,
            command=self._on_orig_vol,
        )
        self.orig_vol_slider.set(0)
        self.orig_vol_slider.pack(fill="x", pady=(1, 0))

        # Ligne 2 : fondus + normalisation
        fade_in_box = ctk.CTkFrame(mix_card, fg_color="transparent")
        fade_in_box.grid(row=1, column=0, sticky="ew", padx=12, pady=(2, 5))
        fi_top = ctk.CTkFrame(fade_in_box, fg_color="transparent")
        fi_top.pack(fill="x")
        ctk.CTkLabel(fi_top, text="Fondu entrée").pack(side="left")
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
        ctk.CTkLabel(fo_top, text="Fondu sortie").pack(side="left")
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

        self.video_label.configure(
            text=f"Analyse de {_short_name(resolved, 26)}…",
            text_color=("gray30", "gray75"),
        )
        self.status_label.configure(text="Analyse de la vidéo…")

        def _worker() -> None:
            try:
                info = inspect_media(resolved, ffmpeg)
                if not info.has_video or info.duration_sec <= 0.1:
                    raise RuntimeError("Aucune piste vidéo exploitable détectée.")
                self.msg_queue.put(("video_loaded", info))
            except Exception as exc:
                log_error("Erreur analyse vidéo", traceback.format_exc())
                self.msg_queue.put(("load_error", "vidéo", str(exc)))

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
        self._sync_orig_vol_state()

    def _sync_orig_vol_state(self) -> None:
        has_aud = bool(
            self.video_info is not None
            and self.video_info.has_audio
            and not self.is_exporting
        )
        self.orig_vol_slider.configure(state="normal" if has_aud else "disabled")
        if self.video_info is not None and not self.video_info.has_audio:
            self.orig_title_label.configure(text="Son d'origine (vidéo muette)")
            self.orig_vol_slider.set(0)
            self.orig_vol_label.configure(text="0 %")
        else:
            self.orig_title_label.configure(text="Son d'origine")

    def _update_video_ui(self) -> None:
        if self.video_info is None:
            self.vid_dur_label.configure(text="Durée conservée : —")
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
        v_path = self.video_info.path
        v_dur = self.video_info.duration_sec

        def _worker() -> None:
            img = extract_video_thumbnail(v_path, ts, v_dur, ffmpeg, self._thumb_size)
            if img is not None:
                self.msg_queue.put(("thumb", which, seq, img))

        threading.Thread(target=_worker, daemon=True).start()

    def _on_v_start_slider(self, value: float) -> None:
        if self.video_info is None:
            return
        val = max(0.0, min(float(value), self.video_end - 0.2))
        self.video_start = val
        self._update_video_ui()
        self._schedule_thumb("start", val)

    def _on_v_end_slider(self, value: float) -> None:
        if self.video_info is None:
            return
        val = max(
            self.video_start + 0.2, min(float(value), self.video_info.duration_sec)
        )
        self.video_end = val
        self._update_video_ui()
        self._schedule_thumb("end", val)

    def _nudge_video_start(self, delta: float) -> None:
        if self.video_info is None:
            return
        self.video_start = max(0.0, min(self.video_start + delta, self.video_end - 0.2))
        self._update_video_ui()
        self._schedule_thumb("start", self.video_start)

    def _nudge_video_end(self, delta: float) -> None:
        if self.video_info is None:
            return
        self.video_end = max(
            self.video_start + 0.2,
            min(self.video_end + delta, self.video_info.duration_sec),
        )
        self._update_video_ui()
        self._schedule_thumb("end", self.video_end)

    def _apply_v_start_entry(self) -> None:
        if self.video_info is None:
            return
        parsed = parse_time_str(self.v_start_entry.get())
        if parsed is not None:
            self.video_start = max(0.0, min(parsed, self.video_end - 0.2))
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
        self.player.unload()
        if self.prepared_audio is not None:
            try:
                self.prepared_audio.wav_path.unlink(missing_ok=True)
            except OSError:
                pass
            self.prepared_audio = None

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

        self._stop_playback()
        self._audio_load_seq += 1
        seq = self._audio_load_seq

        self.audio_label.configure(
            text=f"Préparation de {_short_name(resolved, 24)}…",
            text_color=("gray30", "gray75"),
        )
        self.status_label.configure(text="Décodage audio et calcul de la forme d'onde…")

        def _worker() -> None:
            try:
                prepared = prepare_audio_for_preview(resolved, ffmpeg)
                self.msg_queue.put(("audio_loaded", seq, prepared))
            except Exception as exc:
                log_error("Erreur chargement audio", traceback.format_exc())
                self.msg_queue.put(("load_error", "musique", str(exc)))

        threading.Thread(target=_worker, daemon=True).start()

    def _set_audio_controls_enabled(self, enabled: bool) -> None:
        state = "normal" if enabled else "disabled"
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
            w.configure(state=state)
        self.waveform.set_enabled(enabled)

    def _effective_music_end(self) -> float:
        if self.video_info is None:
            return self.music_end
        v_kept = max(0.0, self.video_end - self.video_start)
        return min(self.music_end, self.music_start + v_kept)

    def _update_overlay_and_music_summary(self) -> None:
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
        self.m_start_entry.delete(0, "end")
        self.m_start_entry.insert(0, format_time_ms(self.music_start))
        self.m_end_entry.delete(0, "end")
        self.m_end_entry.insert(0, format_time_ms(self.music_end))
        self._update_overlay_and_music_summary()

    def _on_waveform_range_change(self, start: float, end: float) -> None:
        self.music_start = start
        self.music_end = end
        self._update_music_entries()

    def _on_waveform_seek(self, t: float) -> None:
        self.playhead_label.configure(text=f"Curseur : {format_time_ms(t)}")
        if self.player.is_playing or self.player.is_paused:
            eff_end = self._effective_music_end()
            target_end = eff_end if t < eff_end - 0.05 else self.waveform.duration
            self.player.set_volume(min(1.0, float(self.music_vol_slider.get()) / 100.0))
            if self.player.play(t, target_end):
                self.play_btn.configure(text="⏸ Pause")
                self._start_tick_loop()

    def _on_waveform_view_change(self, first: float, last: float, zoom: float) -> None:
        self.wave_scrollbar.set(first, last)
        self.zoom_label.configure(text=f"{zoom:.1f}×".replace(".", ","))

    def _nudge_music_start(self, delta: float) -> None:
        if self.prepared_audio is None:
            return
        self.music_start = max(0.0, min(self.music_start + delta, self.music_end - 0.1))
        self.waveform.set_selection(self.music_start, self.music_end)
        self._update_music_entries()

    def _nudge_music_end(self, delta: float) -> None:
        if self.prepared_audio is None:
            return
        self.music_end = max(
            self.music_start + 0.1,
            min(self.music_end + delta, self.prepared_audio.duration_sec),
        )
        self.waveform.set_selection(self.music_start, self.music_end)
        self._update_music_entries()

    def _apply_m_start_entry(self) -> None:
        if self.prepared_audio is None:
            return
        parsed = parse_time_str(self.m_start_entry.get())
        if parsed is not None:
            self.music_start = max(0.0, min(parsed, self.music_end - 0.1))
            self.waveform.set_selection(self.music_start, self.music_end)
        self._update_music_entries()

    def _apply_m_end_entry(self) -> None:
        if self.prepared_audio is None:
            return
        parsed = parse_time_str(self.m_end_entry.get())
        if parsed is not None:
            self.music_end = max(
                self.music_start + 0.1,
                min(parsed, self.prepared_audio.duration_sec),
            )
            self.waveform.set_selection(self.music_start, self.music_end)
        self._update_music_entries()

    def _fit_music_to_video(self) -> None:
        if self.prepared_audio is None or self.video_info is None:
            return
        v_kept = max(0.2, self.video_end - self.video_start)
        if self.music_start + 0.1 > self.prepared_audio.duration_sec:
            self.music_start = max(0.0, self.prepared_audio.duration_sec - v_kept)
        self.music_end = max(
            self.music_start + 0.1,
            min(self.prepared_audio.duration_sec, self.music_start + v_kept),
        )
        self.waveform.set_selection(self.music_start, self.music_end)
        self._update_music_entries()

    # ---- Pré-écoute audio & curseur animé ----
    def _toggle_play(self) -> None:
        if self.prepared_audio is None:
            return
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
        eff_end = self._effective_music_end()
        if cur < self.music_start or cur >= eff_end - 0.05:
            start = self.music_start
            end = eff_end
        else:
            start = cur
            end = eff_end

        self.player.set_volume(min(1.0, float(self.music_vol_slider.get()) / 100.0))
        if self.player.play(start, end):
            self.play_btn.configure(text="⏸ Pause")
            self._start_tick_loop()
        else:
            messagebox.showwarning(
                "Pré-écoute indisponible",
                "Aucun moteur de lecture audio disponible (pygame-ce ou ffplay).",
            )

    def _preview_last_seconds(self) -> None:
        if self.prepared_audio is None:
            return
        eff_end = self._effective_music_end()
        start = max(self.music_start, eff_end - 3.0)
        self.player.set_volume(min(1.0, float(self.music_vol_slider.get()) / 100.0))
        if self.player.play(start, eff_end):
            self.play_btn.configure(text="⏸ Pause")
            self._start_tick_loop()

    def _stop_playback(self) -> None:
        if self._tick_job is not None:
            try:
                self.after_cancel(self._tick_job)
            except Exception:
                pass
            self._tick_job = None
        self.player.stop()
        if hasattr(self, "play_btn"):
            self.play_btn.configure(text="▶ Lire")
        if self.prepared_audio is not None and hasattr(self, "waveform"):
            self.waveform.set_playhead(self.music_start)
            self.playhead_label.configure(
                text=f"Curseur : {format_time_ms(self.music_start)}"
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
        self.player.set_volume(min(1.0, pct / 100.0))

    def _on_orig_vol(self, value: float) -> None:
        self.orig_vol_label.configure(text=f"{int(round(float(value)))} %")

    def _on_fade_change(self, _value: float) -> None:
        fi = float(self.fade_in_slider.get())
        fo = float(self.fade_out_slider.get())
        self.fade_in_label.configure(text=f"{fi:.1f} s".replace(".", ","))
        self.fade_out_label.configure(text=f"{fo:.1f} s".replace(".", ","))
        self._update_overlay_and_music_summary()

    # ---- Export final ----
    def _set_export_state(self, running: bool) -> None:
        self.is_exporting = running
        state = "disabled" if running else "normal"
        self.video_btn.configure(state=state)
        self.audio_btn.configure(state=state)
        self.music_vol_slider.configure(state=state)
        self.fade_in_slider.configure(state=state)
        self.fade_out_slider.configure(state=state)
        self.normalize_chk.configure(state=state)

        if running:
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
            self._set_audio_controls_enabled(self.prepared_audio is not None)
            self.run_btn.configure(
                state="normal",
                text="3. Exporter la vidéo (.mp4)",
                fg_color=("#1f8b4c", "#239b56"),
                hover_color=("#186f3c", "#1d8348"),
            )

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
        if self.prepared_audio is None:
            messagebox.showwarning(
                "Musique manquante", "Sélectionnez d'abord une musique."
            )
            return

        self.cancel_event.clear()
        self.last_output = None
        self.open_btn.configure(state="disabled")
        self._set_export_state(True)
        self.progress.set(0.02)

        settings = ExportSettings(
            video_path=self.video_info.path,
            video_info=self.video_info,
            video_start=self.video_start,
            video_end=self.video_end,
            audio_path=self.prepared_audio.source_path,
            audio_start=self.music_start,
            audio_end=self.music_end,
            music_volume_pct=float(self.music_vol_slider.get()),
            orig_volume_pct=(
                float(self.orig_vol_slider.get()) if self.video_info.has_audio else 0.0
            ),
            fade_in_sec=float(self.fade_in_slider.get()),
            fade_out_sec=float(self.fade_out_slider.get()),
            normalize_music=bool(self.normalize_var.get()),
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
                    info: MediaInfo = item[1]
                    self.video_info = info
                    self.video_start = 0.0
                    self.video_end = info.duration_sec
                    self.video_label.configure(
                        text=_short_name(info.path),
                        text_color=("gray10", "gray95"),
                    )
                    self.v_start_slider.configure(from_=0.0, to=info.duration_sec)
                    self.v_end_slider.configure(from_=0.0, to=info.duration_sec)
                    self._set_video_controls_enabled(not self.is_exporting)
                    self._update_video_ui()
                    self._fetch_thumb("start", 0.0)
                    self._fetch_thumb("end", info.duration_sec)
                    self.status_label.configure(
                        text=(
                            "Vidéo chargée. Ajustez la coupe ou sélectionnez une musique."
                            if self.prepared_audio is None
                            else "Prêt à exporter ! La musique s'arrêtera à la fin de la vidéo."
                        )
                    )
                elif kind == "thumb":
                    _, which, seq, pil_img = item
                    if seq == self._thumb_seq[which]:
                        ctk_img = ctk.CTkImage(
                            light_image=pil_img, dark_image=pil_img, size=pil_img.size
                        )
                        self._thumb_imgs[which] = ctk_img
                        lbl = (
                            self.thumb_start_label
                            if which == "start"
                            else self.thumb_end_label
                        )
                        lbl.configure(image=ctk_img, text="")
                elif kind == "audio_loaded":
                    _, seq, prepared = item
                    if seq != self._audio_load_seq:
                        prepared.wav_path.unlink(missing_ok=True)
                        continue
                    self._cleanup_temp_audio()
                    self.prepared_audio = prepared
                    self.music_start = 0.0
                    self.music_end = prepared.duration_sec
                    self.player.load(prepared.wav_path, prepared.duration_sec)
                    self.audio_label.configure(
                        text=_short_name(prepared.source_path),
                        text_color=("gray10", "gray95"),
                    )
                    self.waveform.set_audio(prepared.peaks, prepared.duration_sec)
                    self._set_audio_controls_enabled(not self.is_exporting)
                    self._update_music_entries()
                    self.playhead_label.configure(text="Curseur : 00:00.000")
                    self.status_label.configure(
                        text=(
                            "Musique prête. Glissez D/F sur la forme d'onde ou utilisez la molette pour zoomer."
                        )
                    )
                elif kind == "load_error":
                    _, what, err_msg = item
                    if what == "vidéo":
                        self.video_label.configure(
                            text="Échec du chargement",
                            text_color=("#b03a2e", "#ec7063"),
                        )
                    else:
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
        self._stop_playback()
        self._cleanup_temp_audio()
        self.player.close()
        self.destroy()


if __name__ == "__main__":
    multiprocessing.freeze_support()
    _install_global_error_hooks()
    app = AudioMontageApp()
    app.mainloop()
