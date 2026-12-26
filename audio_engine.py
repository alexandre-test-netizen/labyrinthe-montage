from __future__ import annotations

import array
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import wave
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

from PIL import Image

os.environ.setdefault("PYGAME_HIDE_SUPPORT_PROMPT", "1")

VIDEO_EXTENSIONS = {".mp4", ".mkv", ".avi", ".mov", ".webm", ".wmv", ".m4v", ".flv"}
AUDIO_EXTENSIONS = {
    ".mp3",
    ".wav",
    ".m4a",
    ".aac",
    ".flac",
    ".ogg",
    ".opus",
    ".wma",
    ".aiff",
    ".aif",
}

_DURATION_RE = re.compile(r"Duration:\s*(\d+):(\d{2}):(\d{2}(?:\.\d+)?)")
_OUT_TIME_RE = re.compile(r"^out_time=(\d+):(\d{2}):(\d{2}(?:\.\d+)?)")
_STREAM_HEADER_RE = re.compile(
    r"Stream #0:(\d+)(?:\[[^\]]*\])?(?:\([^)]*\))?:\s*(Video|Audio):"
)
_SIZE_RE = re.compile(r",\s*(\d{2,5})x(\d{2,5})(?=[\s,\[])")
_SAR_RE = re.compile(r"SAR\s+(\d+):(\d+)")
_DM_ROT_RE = re.compile(
    r"display\s*matrix:\s*rotation of\s*([+-]?\d+(?:\.\d+)?)\s*degrees",
    re.IGNORECASE,
)
_TAG_ROT_RE = re.compile(r"\brotate\s*:\s*([+-]?\d+(?:\.\d+)?)")

ProgressCallback = Callable[[float, str], None]


class CancelledError(Exception):
    """Levée lorsque l'utilisateur annule l'export."""


@dataclass
class MediaInfo:
    path: Path
    duration_sec: float
    has_video: bool
    has_audio: bool
    width: int = 0
    height: int = 0
    video_stream_index: int = 0


@dataclass
class PreparedAudio:
    source_path: Path
    wav_path: Path
    duration_sec: float
    peaks: list[tuple[float, float]]  # (min, max) dans [-1.0, 1.0]


@dataclass
class ExportSettings:
    video_path: Path
    video_info: MediaInfo
    video_start: float
    video_end: float
    audio_path: Path
    audio_start: float
    audio_end: float
    music_volume_pct: float
    orig_volume_pct: float
    fade_in_sec: float
    fade_out_sec: float
    normalize_music: bool


def app_base_dir() -> Path:
    if getattr(sys, "frozen", False):
        return Path(sys.executable).resolve().parent
    return Path(__file__).resolve().parent


def _config_path() -> Path:
    return app_base_dir() / "config.json"


def load_settings() -> dict[str, str]:
    defaults = {
        "last_video_dir": str(Path.home()),
        "last_audio_dir": str(Path.home()),
    }
    cfg = _config_path()
    if not cfg.is_file():
        return defaults
    try:
        data = json.loads(cfg.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            for key in ("last_video_dir", "last_audio_dir"):
                val = data.get(key)
                if isinstance(val, str) and Path(val).is_dir():
                    defaults[key] = val
    except Exception:
        pass
    return defaults


def save_settings(settings: dict[str, str]) -> None:
    try:
        _config_path().write_text(
            json.dumps(settings, indent=2, ensure_ascii=False),
            encoding="utf-8",
        )
    except OSError:
        pass


def _find_binary(base_name: str) -> str | None:
    exe_name = f"{base_name}.exe" if sys.platform == "win32" else base_name
    candidates: list[Path] = [app_base_dir() / exe_name]
    meipass = getattr(sys, "_MEIPASS", None)
    if meipass:
        candidates.append(Path(meipass) / exe_name)
    candidates.append(Path(__file__).resolve().parent / exe_name)
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    return shutil.which(base_name)


def find_ffmpeg() -> str | None:
    return _find_binary("ffmpeg")


def find_ffplay() -> str | None:
    return _find_binary("ffplay")


def _no_window_kwargs() -> dict:
    if sys.platform == "win32":
        return {"creationflags": subprocess.CREATE_NO_WINDOW}
    return {}


def _hms_to_seconds(h: str, m: str, s: str) -> float:
    return int(h) * 3600 + int(m) * 60 + float(s)


def _even_dim(val: float) -> int:
    return max(2, int(round(val / 2.0 + 1e-6)) * 2)


def format_time_ms(seconds: float) -> str:
    total_ms = int(round(max(0.0, seconds) * 1000))
    total_s, ms = divmod(total_ms, 1000)
    total_m, s = divmod(total_s, 60)
    h, m = divmod(total_m, 60)
    if h > 0:
        return f"{h}:{m:02d}:{s:02d}.{ms:03d}"
    return f"{m:02d}:{s:02d}.{ms:03d}"


def format_time_short(seconds: float, show_tenths: bool = False) -> str:
    if show_tenths:
        total_d = int(round(max(0.0, seconds) * 10))
        total_s, d = divmod(total_d, 10)
        total_m, s = divmod(total_s, 60)
        h, m = divmod(total_m, 60)
        if h > 0:
            return f"{h}:{m:02d}:{s:02d}.{d}"
        return f"{m:02d}:{s:02d}.{d}"
    total_s = int(round(max(0.0, seconds)))
    total_m, s = divmod(total_s, 60)
    h, m = divmod(total_m, 60)
    if h > 0:
        return f"{h}:{m:02d}:{s:02d}"
    return f"{m:02d}:{s:02d}"


def parse_time_str(raw: str) -> float | None:
    text = raw.strip().replace(",", ".")
    if not text:
        return None
    parts = text.split(":")
    try:
        if len(parts) == 1:
            val = float(parts[0])
        elif len(parts) == 2:
            mins = int(parts[0])
            secs = float(parts[1])
            if mins < 0 or secs < 0:
                return None
            val = mins * 60 + secs
        elif len(parts) == 3:
            hrs = int(parts[0])
            mins = int(parts[1])
            secs = float(parts[2])
            if hrs < 0 or mins < 0 or secs < 0:
                return None
            val = hrs * 3600 + mins * 60 + secs
        else:
            return None
    except ValueError:
        return None
    return val if val >= 0.0 else None


def inspect_media(path: Path, ffmpeg: str) -> MediaInfo:
    proc = subprocess.run(
        [ffmpeg, "-hide_banner", "-i", str(path)],
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
        **_no_window_kwargs(),
    )
    output = (proc.stderr or "") + "\n" + (proc.stdout or "")

    duration_sec = 0.0
    m_dur = _DURATION_RE.search(output)
    if m_dur:
        duration_sec = _hms_to_seconds(m_dur.group(1), m_dur.group(2), m_dur.group(3))

    has_video = False
    has_audio = False
    video_stream_index = 0
    width = 0
    height = 0

    blocks = re.findall(
        r"Stream #0:\d+[^\n]*:.*?(?=\n\s*Stream #|\n\s*At least one|\n\s*Output #|\Z)",
        output,
        re.S,
    )
    for block in blocks:
        first_line = block.splitlines()[0]
        m_hdr = _STREAM_HEADER_RE.search(first_line)
        if not m_hdr:
            continue
        s_idx = int(m_hdr.group(1))
        s_type = m_hdr.group(2)

        if s_type == "Audio":
            has_audio = True
        elif s_type == "Video" and not has_video:
            if "(attached pic)" in first_line.lower():
                continue
            has_video = True
            video_stream_index = s_idx
            m_size = _SIZE_RE.search(block)
            if m_size:
                w, h = float(m_size.group(1)), float(m_size.group(2))
                m_sar = _SAR_RE.search(block)
                if m_sar:
                    sar_n, sar_d = int(m_sar.group(1)), int(m_sar.group(2))
                    if sar_n > 0 and sar_d > 0 and sar_n != sar_d:
                        if sar_n > sar_d:
                            w = w * sar_n / sar_d
                        else:
                            h = h * sar_d / sar_n
                rot = 0.0
                m_dm = _DM_ROT_RE.search(block)
                if m_dm:
                    rot = float(m_dm.group(1))
                else:
                    m_rot = _TAG_ROT_RE.search(block)
                    if m_rot:
                        rot = float(m_rot.group(1))
                if abs(int(round(rot))) % 180 == 90:
                    w, h = h, w
                width, height = _even_dim(w), _even_dim(h)

    return MediaInfo(
        path=path.resolve(),
        duration_sec=duration_sec,
        has_video=has_video,
        has_audio=has_audio,
        width=width,
        height=height,
        video_stream_index=video_stream_index,
    )


def extract_video_thumbnail(
    video_path: Path,
    timestamp_sec: float,
    duration_sec: float,
    ffmpeg: str,
    box_size: tuple[int, int] = (204, 115),
) -> Image.Image | None:
    def _grab(ts: float) -> bytes:
        vf = f"scale={box_size[0]}:{box_size[1]}:force_original_aspect_ratio=decrease"
        proc = subprocess.run(
            [
                ffmpeg,
                "-hide_banner",
                "-loglevel",
                "error",
                "-ss",
                f"{max(0.0, ts):.3f}",
                "-i",
                str(video_path),
                "-frames:v",
                "1",
                "-vf",
                vf,
                "-f",
                "image2pipe",
                "-vcodec",
                "mjpeg",
                "-q:v",
                "4",
                "pipe:1",
            ],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            **_no_window_kwargs(),
        )
        return proc.stdout or b""

    safe_ts = max(0.0, min(timestamp_sec, max(0.0, duration_sec - 0.12)))
    data = _grab(safe_ts)
    if not data and duration_sec > 0.6:
        data = _grab(max(0.0, min(timestamp_sec, duration_sec - 0.55)))
    if not data:
        return None
    try:
        img = Image.open(io.BytesIO(data)).convert("RGB")
        img.load()
        return img
    except Exception:
        return None


def _compute_peaks_from_mono_pcm(
    raw_pcm: bytes, max_buckets: int = 8000
) -> list[tuple[float, float]]:
    even_len = len(raw_pcm) - (len(raw_pcm) % 2)
    if even_len <= 0:
        return []
    samples = array.array("h")
    samples.frombytes(raw_pcm[:even_len])
    if sys.byteorder == "big":
        samples.byteswap()

    total = len(samples)
    buckets = min(max_buckets, max(200, total))
    step = total / buckets

    raw_peaks: list[tuple[int, int]] = []
    max_abs = 1
    for i in range(buckets):
        lo = int(i * step)
        hi = int((i + 1) * step)
        if hi <= lo:
            hi = min(total, lo + 1)
        chunk = samples[lo:hi]
        if not chunk:
            raw_peaks.append((0, 0))
            continue
        mn = min(chunk)
        mx = max(chunk)
        raw_peaks.append((mn, mx))
        local_abs = max(-mn, mx)
        if local_abs > max_abs:
            max_abs = local_abs

    scale = max(float(max_abs), 32768.0 * 0.08)
    return [(mn / scale, mx / scale) for mn, mx in raw_peaks]


def prepare_audio_for_preview(audio_path: Path, ffmpeg: str) -> PreparedAudio:
    """Convertit l'audio en WAV PCM 44,1 kHz stéréo pour une pré-écoute exacte et extrait les crêtes."""
    tmp_fd, tmp_name = tempfile.mkstemp(prefix="labyrinthe_audio_", suffix=".wav")
    os.close(tmp_fd)
    tmp_wav = Path(tmp_name)

    cmd = [
        ffmpeg,
        "-y",
        "-hide_banner",
        "-loglevel",
        "error",
        "-i",
        str(audio_path),
        "-vn",
        "-ac",
        "2",
        "-ar",
        "44100",
        "-acodec",
        "pcm_s16le",
        str(tmp_wav),
        "-vn",
        "-ac",
        "1",
        "-ar",
        "8000",
        "-f",
        "s16le",
        "pipe:1",
    ]

    with tempfile.TemporaryFile(mode="w+b") as err_file:
        proc = subprocess.Popen(
            cmd,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=err_file,
            **_no_window_kwargs(),
        )
        mono_buf = bytearray()
        if proc.stdout is not None:
            while True:
                chunk = proc.stdout.read(65536)
                if not chunk:
                    break
                mono_buf.extend(chunk)
        proc.wait()

        if (
            proc.returncode != 0
            or not tmp_wav.is_file()
            or tmp_wav.stat().st_size <= 44
        ):
            err_file.seek(0)
            details = err_file.read().decode("utf-8", errors="replace").strip()[-400:]
            tmp_wav.unlink(missing_ok=True)
            raise RuntimeError(f"Impossible de préparer le fichier audio.\n{details}")

    with wave.open(str(tmp_wav), "rb") as wf:
        duration_sec = wf.getnframes() / float(max(1, wf.getframerate()))

    peaks = _compute_peaks_from_mono_pcm(bytes(mono_buf), max_buckets=8000)
    return PreparedAudio(
        source_path=audio_path.resolve(),
        wav_path=tmp_wav,
        duration_sec=duration_sec,
        peaks=peaks,
    )


class AudioPreviewPlayer:
    """Lecteur audio basse latence (pygame-ce par tranches PCM exactes, repli auto ffplay)."""

    def __init__(self) -> None:
        self._wav_path: Path | None = None
        self._duration: float = 0.0
        self._volume: float = 1.0

        self._backend: str = "none"
        self._pygame = None
        self._channel = None
        self._sound = None
        self._ffplay_proc: subprocess.Popen | None = None

        self._is_playing: bool = False
        self._is_paused: bool = False
        self._play_start_sec: float = 0.0
        self._play_end_sec: float = 0.0
        self._wall_origin: float = 0.0
        self._paused_at_sec: float = 0.0

    @property
    def backend_name(self) -> str:
        return self._backend

    @property
    def is_playing(self) -> bool:
        return self._is_playing

    @property
    def is_paused(self) -> bool:
        return self._is_paused

    def _init_backend(self) -> bool:
        if self._backend != "none":
            return True
        try:
            import pygame

            pygame.mixer.pre_init(frequency=44100, size=-16, channels=2, buffer=1024)
            pygame.mixer.init()
            if pygame.mixer.get_init() is None:
                raise RuntimeError("pygame.mixer non initialisé")
            pygame.mixer.set_num_channels(max(4, pygame.mixer.get_num_channels()))
            self._pygame = pygame
            self._channel = pygame.mixer.Channel(0)
            self._backend = "pygame"
            return True
        except Exception:
            if find_ffplay() is not None:
                self._backend = "ffplay"
                return True
            return False

    def load(self, wav_path: Path, duration_sec: float) -> None:
        self.stop()
        self._sound = None
        self._wav_path = wav_path
        self._duration = max(0.0, duration_sec)
        self._paused_at_sec = 0.0

    def unload(self) -> None:
        self.stop()
        self._sound = None
        self._wav_path = None
        self._duration = 0.0

    def set_volume(self, volume_0_to_1: float) -> None:
        self._volume = max(0.0, min(1.0, volume_0_to_1))
        if self._backend == "pygame" and self._channel is not None:
            try:
                self._channel.set_volume(self._volume)
            except Exception:
                pass

    def play(self, start_sec: float, end_sec: float) -> bool:
        if self._wav_path is None or not self._wav_path.is_file():
            return False
        if not self._init_backend():
            return False

        self.stop()
        s = max(0.0, min(start_sec, self._duration))
        e = max(s, min(end_sec, self._duration))
        if e - s < 0.04:
            return False

        if (
            self._backend == "pygame"
            and self._pygame is not None
            and self._channel is not None
        ):
            try:
                with wave.open(str(self._wav_path), "rb") as wf:
                    fr = wf.getframerate()
                    nch = wf.getnchannels()
                    sw = wf.getsampwidth()
                    frame_size = nch * sw
                    total_frames = wf.getnframes()
                    start_frame = min(total_frames, int(round(s * fr)))
                    end_frame = min(total_frames, int(round(e * fr)))
                    # Plafond mémoire prudent : 10 minutes max par tranche lue d'un coup
                    max_frames = min(end_frame - start_frame, fr * 600)
                    if max_frames <= 0:
                        return False
                    wf.setpos(start_frame)
                    raw = wf.readframes(max_frames)
                trim = len(raw) - (len(raw) % frame_size)
                raw = raw[:trim]
                if not raw:
                    return False

                sound = self._pygame.mixer.Sound(buffer=raw)
                self._sound = sound
                self._channel.set_volume(self._volume)
                self._channel.play(sound)

                actual_dur = len(raw) / float(fr * frame_size)
                self._play_start_sec = s
                self._play_end_sec = s + actual_dur
                self._wall_origin = time.monotonic()
                self._is_playing = True
                self._is_paused = False
                return True
            except Exception:
                # Bascule de secours vers ffplay si pygame échoue sur un périphérique audio particulier
                if find_ffplay() is not None:
                    self._backend = "ffplay"
                else:
                    return False

        if self._backend == "ffplay":
            ffplay = find_ffplay()
            if not ffplay:
                return False
            dur = e - s
            cmd = [
                ffplay,
                "-nodisp",
                "-autoexit",
                "-loglevel",
                "quiet",
                "-ss",
                f"{s:.3f}",
                "-t",
                f"{dur:.3f}",
                "-volume",
                str(int(round(self._volume * 100))),
                str(self._wav_path),
            ]
            try:
                self._ffplay_proc = subprocess.Popen(
                    cmd,
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    **_no_window_kwargs(),
                )
                self._play_start_sec = s
                self._play_end_sec = e
                self._wall_origin = time.monotonic()
                self._is_playing = True
                self._is_paused = False
                return True
            except Exception:
                return False
        return False

    def pause(self) -> None:
        if not self._is_playing:
            return
        pos = self.current_position()
        self._paused_at_sec = pos
        if self._backend == "pygame" and self._channel is not None:
            try:
                self._channel.pause()
                self._is_playing = False
                self._is_paused = True
                return
            except Exception:
                pass
        # Mode ffplay : arrêt propre en conservant la position pour reprise
        self._stop_ffplay()
        self._is_playing = False
        self._is_paused = True

    def resume(self) -> bool:
        if not self._is_paused:
            return False
        if self._backend == "pygame" and self._channel is not None:
            try:
                self._play_start_sec = self._paused_at_sec
                self._wall_origin = time.monotonic()
                self._channel.unpause()
                self._is_playing = True
                self._is_paused = False
                return True
            except Exception:
                pass
        return self.play(self._paused_at_sec, self._play_end_sec)

    def _stop_ffplay(self) -> None:
        if self._ffplay_proc is not None:
            proc = self._ffplay_proc
            self._ffplay_proc = None
            if proc.poll() is None:
                try:
                    proc.terminate()
                    proc.wait(timeout=1.5)
                except Exception:
                    try:
                        proc.kill()
                    except Exception:
                        pass

    def stop(self) -> None:
        if self._backend == "pygame" and self._channel is not None:
            try:
                self._channel.stop()
            except Exception:
                pass
        self._stop_ffplay()
        self._is_playing = False
        self._is_paused = False

    def current_position(self) -> float:
        if self._is_paused:
            return self._paused_at_sec
        if not self._is_playing:
            return self._paused_at_sec

        elapsed = max(0.0, time.monotonic() - self._wall_origin)
        pos = self._play_start_sec + elapsed

        ended = pos >= self._play_end_sec
        if not ended and elapsed > 0.12:
            if self._backend == "pygame" and self._channel is not None:
                try:
                    if not self._channel.get_busy():
                        ended = True
                except Exception:
                    pass
            elif self._backend == "ffplay" and self._ffplay_proc is not None:
                if self._ffplay_proc.poll() is not None:
                    ended = True

        if ended:
            final_pos = self._play_end_sec
            self.stop()
            self._paused_at_sec = final_pos
            return final_pos
        return pos

    def close(self) -> None:
        self.stop()
        self._sound = None
        if self._backend == "pygame" and self._pygame is not None:
            try:
                self._pygame.mixer.quit()
            except Exception:
                pass
        self._backend = "none"


def build_output_path(video_path: Path) -> Path:
    src_resolved = video_path.resolve()
    base_cand = video_path.with_name(f"{video_path.stem}_musique.mp4")
    if base_cand.resolve() != src_resolved and not base_cand.exists():
        return base_cand
    counter = 2
    while True:
        cand = video_path.with_name(f"{video_path.stem}_musique_{counter}.mp4")
        if cand.resolve() != src_resolved and not cand.exists():
            return cand
        counter += 1


def export_video_with_music(
    settings: ExportSettings,
    ffmpeg: str,
    progress_cb: ProgressCallback,
    cancel_event: threading.Event,
) -> Path:
    v_dur = max(0.0, settings.video_end - settings.video_start)
    m_sel_dur = max(0.0, settings.audio_end - settings.audio_start)
    if v_dur < 0.2:
        raise RuntimeError("La durée vidéo conservée doit être d'au moins 0,2 s.")
    if m_sel_dur < 0.1:
        raise RuntimeError("La sélection musicale doit durer au moins 0,1 s.")

    # La musique s'arrête exactement à la fin de la vidéo conservée
    eff_music_dur = min(m_sel_dur, v_dur)
    music_vol = max(0.0, settings.music_volume_pct / 100.0)
    orig_vol = max(0.0, settings.orig_volume_pct / 100.0)

    fi = max(0.0, min(settings.fade_in_sec, eff_music_dur))
    fo = max(0.0, min(settings.fade_out_sec, eff_music_dur))
    if fi + fo > eff_music_dur and eff_music_dur > 0:
        ratio = eff_music_dur / (fi + fo)
        fi *= ratio
        fo *= ratio

    music_filters = [
        f"atrim=0:{eff_music_dur:.3f}",
        "asetpts=PTS-STARTPTS",
        "aformat=sample_rates=48000:channel_layouts=stereo",
    ]
    if settings.normalize_music and music_vol > 0.001:
        music_filters.append("loudnorm=I=-16:TP=-1.5:LRA=11")
        music_filters.append("aformat=sample_rates=48000:channel_layouts=stereo")
    music_filters.append(f"volume={music_vol:.4f}")
    if fi >= 0.01:
        music_filters.append(f"afade=t=in:st=0:d={fi:.3f}")
    if fo >= 0.01:
        fade_out_start = max(0.0, eff_music_dur - fo)
        music_filters.append(f"afade=t=out:st={fade_out_start:.3f}:d={fo:.3f}")

    # Si la musique est plus courte que la vidéo, complète proprement avec du silence
    if eff_music_dur < v_dur - 0.005:
        music_filters.append(f"apad=whole_dur={v_dur:.3f}")
    music_filters.append(f"atrim=0:{v_dur:.3f}")
    music_filters.append("asetpts=PTS-STARTPTS")

    mix_original = settings.video_info.has_audio and orig_vol > 0.001
    if mix_original:
        filter_parts = [
            f"[1:a:0]{','.join(music_filters)}[mus]",
            (
                f"[0:a:0]atrim=0:{v_dur:.3f},asetpts=PTS-STARTPTS,"
                f"aformat=sample_rates=48000:channel_layouts=stereo,"
                f"volume={orig_vol:.4f},apad=whole_dur={v_dur:.3f},"
                f"atrim=0:{v_dur:.3f}[origa]"
            ),
            (
                "[origa][mus]amix=inputs=2:duration=longest:"
                "dropout_transition=0:normalize=0,"
                f"alimiter=limit=0.98:level=0,atrim=0:{v_dur:.3f}[aout]"
            ),
        ]
    else:
        lim = ",alimiter=limit=0.98:level=0" if music_vol > 1.001 else ""
        filter_parts = [f"[1:a:0]{','.join(music_filters)}{lim}[aout]"]

    filter_complex = ";".join(filter_parts)

    out_path = build_output_path(settings.video_path)
    out_w = _even_dim(settings.video_info.width) if settings.video_info.width > 0 else 0
    out_h = (
        _even_dim(settings.video_info.height) if settings.video_info.height > 0 else 0
    )
    vf = (
        f"scale={out_w}:{out_h},setsar=1"
        if (out_w > 0 and out_h > 0)
        else "scale=trunc(iw/2)*2:trunc(ih/2)*2,setsar=1"
    )

    audio_read_dur = eff_music_dur + 0.08
    cmd = [
        ffmpeg,
        "-y",
        "-hide_banner",
        "-nostats",
        "-progress",
        "pipe:1",
        "-ss",
        f"{settings.video_start:.3f}",
        "-t",
        f"{v_dur:.3f}",
        "-i",
        str(settings.video_path.resolve()),
        "-ss",
        f"{settings.audio_start:.3f}",
        "-t",
        f"{audio_read_dur:.3f}",
        "-i",
        str(settings.audio_path.resolve()),
        "-filter_complex",
        filter_complex,
        "-map",
        f"0:{settings.video_info.video_stream_index}",
        "-map",
        "[aout]",
        "-vf",
        vf,
        "-c:v",
        "libx264",
        "-preset",
        "fast",
        "-crf",
        "20",
        "-pix_fmt",
        "yuv420p",
        "-c:a",
        "aac",
        "-b:a",
        "192k",
        "-movflags",
        "+faststart",
        "-t",
        f"{v_dur:.3f}",
        str(out_path.resolve()),
    ]

    progress_cb(0.03, "Export vidéo en cours (coupe exacte & mixage audio)…")
    with tempfile.TemporaryFile(mode="w+b") as err_file:
        proc = subprocess.Popen(
            cmd,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=err_file,
            text=True,
            encoding="utf-8",
            errors="replace",
            **_no_window_kwargs(),
        )

        cancelled = False
        if proc.stdout is not None:
            for raw_line in proc.stdout:
                if cancel_event.is_set():
                    cancelled = True
                    proc.terminate()
                    break
                line = raw_line.strip()
                m_time = _OUT_TIME_RE.match(line)
                if m_time and v_dur > 0:
                    cur = _hms_to_seconds(
                        m_time.group(1), m_time.group(2), m_time.group(3)
                    )
                    frac = 0.03 + 0.95 * min(max(cur / v_dur, 0.0), 1.0)
                    progress_cb(frac, f"Export en cours… {int(frac * 100)} %")
                elif line == "progress=end":
                    progress_cb(0.99, "Finalisation du fichier MP4…")

        try:
            proc.wait(timeout=5.0)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()

        if cancelled or cancel_event.is_set():
            out_path.unlink(missing_ok=True)
            raise CancelledError("Export annulé par l'utilisateur.")

        if proc.returncode != 0 or not out_path.is_file():
            if out_path.is_file() and out_path.stat().st_size == 0:
                out_path.unlink(missing_ok=True)
            err_file.seek(0)
            details = err_file.read().decode("utf-8", errors="replace").strip()[-500:]
            raise RuntimeError(f"Erreur FFmpeg (code {proc.returncode}).\n{details}")

    progress_cb(1.0, f"Terminé : {out_path.name}")
    return out_path
