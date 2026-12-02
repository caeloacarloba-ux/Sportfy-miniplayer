"""
MiniPlayer - widget flutuante que mostra a música tocando (Spotify etc.)

- Arraste com o botão esquerdo para mover
- Roda do mouse sobre o widget para mudar o tamanho
- Botão direito -> Fechar
Requer: Windows 10/11, pip install winsdk pillow
"""
import asyncio
import ctypes
import io
import json
import os
import threading
import time
import tkinter as tk

from PIL import Image, ImageDraw, ImageEnhance, ImageFilter, ImageOps, ImageTk
try:  # Python novo (3.13+)
    from winrt.windows.media.control import (
        GlobalSystemMediaTransportControlsSessionManager as MediaManager,
        GlobalSystemMediaTransportControlsSessionPlaybackStatus as PlayStatus,
    )
    from winrt.windows.storage.streams import Buffer, DataReader, InputStreamOptions
except ImportError:  # Python 3.12 ou menor
    from winsdk.windows.media.control import (
        GlobalSystemMediaTransportControlsSessionManager as MediaManager,
        GlobalSystemMediaTransportControlsSessionPlaybackStatus as PlayStatus,
    )
    from winsdk.windows.storage.streams import Buffer, DataReader, InputStreamOptions

KEY = "#010203"          # cor "transparente" (cantos arredondados)
ACCENT = "#e8a54b"       # cor da barra de progresso
BASE_W, BASE_H = 340, 130
CONFIG = os.path.join(os.path.expanduser("~"), ".miniplayer.json")

lock = threading.Lock()
loop = asyncio.new_event_loop()
session_ref = {"s": None}
state = {
    "has": False, "title": "", "artist": "", "art": None, "art_id": 0,
    "playing": False, "pos": 0.0, "dur": 0.0, "stamp": time.monotonic(),
}


# ---------------------------------------------------------------- backend
async def read_thumb(ref):
    stream = await ref.open_read_async()
    buf = Buffer(stream.size)
    await stream.read_async(buf, stream.size, InputStreamOptions.READ_AHEAD)
    data = bytearray(buf.length)
    DataReader.from_buffer(buf).read_bytes(data)
    return bytes(data)


def current_pos():
    """Posição atual (interpolada enquanto está tocando). Chamar com lock."""
    p = state["pos"]
    if state["playing"]:
        p += time.monotonic() - state["stamp"]
    if state["dur"] > 0:
        p = min(p, state["dur"])
    return max(p, 0.0)


async def poll():
    manager = await MediaManager.request_async()
    last_key = None
    last_raw = None
    while True:
        try:
            session = None
            for s in manager.get_sessions():
                if "spotify" in s.source_app_user_model_id.lower():
                    session = s
                    break
            if session is None:
                session = manager.get_current_session()
            session_ref["s"] = session

            if session is None:
                with lock:
                    state["has"] = False
            else:
                props = await session.try_get_media_properties_async()
                info = session.get_playback_info()
                tl = session.get_timeline_properties()
                playing = info.playback_status == PlayStatus.PLAYING
                pos = tl.position.total_seconds()
                dur = (tl.end_time - tl.start_time).total_seconds()

                key = (props.title, props.artist)
                art, new_track = None, False
                if key != last_key:
                    last_key, last_raw, new_track = key, None, True
                    if props.thumbnail:
                        try:
                            art = Image.open(io.BytesIO(await read_thumb(props.thumbnail)))
                            art.load()
                        except Exception:
                            art = None

                with lock:
                    if playing != state["playing"]:
                        state["pos"] = current_pos()
                        state["stamp"] = time.monotonic()
                    state.update(has=True, title=props.title, artist=props.artist,
                                 playing=playing, dur=dur)
                    if new_track:
                        state["art"] = art
                        state["art_id"] += 1
                    if pos != last_raw:
                        last_raw = pos
                        state["pos"] = pos
                        state["stamp"] = time.monotonic()
        except Exception:
            pass
        await asyncio.sleep(1)


def run_backend():
    asyncio.set_event_loop(loop)
    loop.run_until_complete(poll())


async def _call(fn):
    await fn()


def control(kind):
    s = session_ref["s"]
    if not s:
        return
    method = {"play": "try_toggle_play_pause_async", "pause": "try_toggle_play_pause_async",
              "next": "try_skip_next_async", "prev": "try_skip_previous_async"}[kind]
    asyncio.run_coroutine_threadsafe(_call(getattr(s, method)), loop)


# ---------------------------------------------------------------- imagem
def make_bg(art, w, h):
    radius = int(h * 0.18)
    if art is None:
        base = Image.new("RGB", (w, h), (24, 24, 28))
    else:
        base = ImageOps.fit(art.convert("RGB"), (w, h), Image.LANCZOS)
        base = base.filter(ImageFilter.GaussianBlur(max(2, h * 0.03)))
        base = ImageEnhance.Brightness(base).enhance(0.5)
    mask = Image.new("L", (w, h), 0)
    ImageDraw.Draw(mask).rounded_rectangle((0, 0, w - 1, h - 1), radius, fill=255)
    mask = mask.point(lambda v: 255 if v > 127 else 0)  # sem borda serrilhada
    out = Image.new("RGB", (w, h), KEY)
    out.paste(base, (0, 0), mask)
    return out


def fmt(t):
    t = int(max(t, 0))
    return f"{t // 60}:{t % 60:02d}"


def ellipsize(text, n):
    return text if len(text) <= n else text[: max(n - 1, 1)] + "…"


def load_cfg():
    try:
        with open(CONFIG, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


# ---------------------------------------------------------------- interface
class Widget:
    def __init__(self):
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass

        cfg = load_cfg()
        self.scale = min(max(cfg.get("scale", 1.0), 0.5), 3.0)
        self.root = tk.Tk()
        self.root.overrideredirect(True)
        self.root.attributes("-topmost", True)
        self.root.config(bg=KEY)
        self.root.attributes("-transparentcolor", KEY)
        self.root.geometry(f"+{cfg.get('x', 200)}+{cfg.get('y', 20)}")

        self.canvas = tk.Canvas(self.root, bg=KEY, highlightthickness=0, bd=0)
        self.canvas.pack()
        self.photo = None
        self.hits = []
        self.drag = None
        self.last_sig = None
        self.dirty = True

        self.menu = tk.Menu(self.root, tearoff=0)
        self.menu.add_command(label="Fechar", command=self.close)

        c = self.canvas
        c.bind("<ButtonPress-1>", self.on_press)
        c.bind("<B1-Motion>", self.on_motion)
        c.bind("<ButtonRelease-1>", self.on_release)
        c.bind("<MouseWheel>", self.on_wheel)
        c.bind("<Button-3>", lambda e: self.menu.tk_popup(e.x_root, e.y_root))

        self.tick()

    # -- eventos
    def on_press(self, e):
        for x0, y0, x1, y1, kind in self.hits:
            if x0 <= e.x <= x1 and y0 <= e.y <= y1:
                control(kind)
                self.drag = None
                return
        self.drag = (e.x_root - self.root.winfo_x(), e.y_root - self.root.winfo_y())

    def on_motion(self, e):
        if self.drag:
            self.root.geometry(f"+{e.x_root - self.drag[0]}+{e.y_root - self.drag[1]}")

    def on_release(self, e):
        self.drag = None
        self.save()

    def on_wheel(self, e):
        self.scale *= 1.08 if e.delta > 0 else 1 / 1.08
        self.scale = min(max(self.scale, 0.5), 3.0)
        self.dirty = True
        self.save()

    def save(self):
        try:
            with open(CONFIG, "w", encoding="utf-8") as f:
                json.dump({"x": self.root.winfo_x(), "y": self.root.winfo_y(),
                           "scale": self.scale}, f)
        except Exception:
            pass

    def close(self):
        self.save()
        self.root.destroy()

    # -- desenho
    def text(self, x, y, s, size, fill="white", weight="bold", anchor="nw"):
        font = ("Segoe UI", -int(size), weight)
        self.canvas.create_text(x + 1, y + 1, text=s, font=font, fill="#000000", anchor=anchor)
        self.canvas.create_text(x, y, text=s, font=font, fill=fill, anchor=anchor)

    def icon(self, kind, cx, cy, r):
        c, col = self.canvas, "white"
        if kind == "play":
            c.create_polygon(cx - r * .7, cy - r, cx - r * .7, cy + r, cx + r, cy, fill=col)
        elif kind == "pause":
            c.create_rectangle(cx - r * .8, cy - r, cx - r * .2, cy + r, fill=col, outline=col)
            c.create_rectangle(cx + r * .2, cy - r, cx + r * .8, cy + r, fill=col, outline=col)
        elif kind == "next":
            c.create_polygon(cx - r, cy - r, cx - r, cy + r, cx + r * .5, cy, fill=col)
            c.create_rectangle(cx + r * .6, cy - r, cx + r, cy + r, fill=col, outline=col)
        elif kind == "prev":
            c.create_polygon(cx + r, cy - r, cx + r, cy + r, cx - r * .5, cy, fill=col)
            c.create_rectangle(cx - r, cy - r, cx - r * .6, cy + r, fill=col, outline=col)
        self.hits.append((cx - r * 1.7, cy - r * 1.7, cx + r * 1.7, cy + r * 1.7, kind))

    def render(self):
        w, h = int(BASE_W * self.scale), int(BASE_H * self.scale)
        with lock:
            s = dict(state)
        self.root.geometry(f"{w}x{h}+{self.root.winfo_x()}+{self.root.winfo_y()}")
        self.photo = ImageTk.PhotoImage(make_bg(s["art"] if s["has"] else None, w, h))

        c = self.canvas
        c.config(width=w, height=h)
        c.delete("all")
        self.hits = []
        c.create_image(0, 0, image=self.photo, anchor="nw")

        pad = h * 0.12
        ts, as_ = h * 0.17, h * 0.12
        max_t = int((w - 2 * pad) / (ts * 0.55))
        max_a = int((w - 2 * pad) / (as_ * 0.55))
        title = s["title"] if s["has"] else "Nada tocando"
        artist = s["artist"] if s["has"] else "Abra o Spotify e dê play"
        self.text(pad, pad * 0.7, ellipsize(title, max_t), ts)
        self.text(pad, pad * 0.7 + ts * 1.35, ellipsize(artist, max_a), as_, fill="#dddddd", weight="normal")

        by, r = h * 0.88, h * 0.055
        self.icon("prev", w / 2 - w * 0.13, by, r)
        self.icon("pause" if s["playing"] else "play", w / 2, by, r * 1.15)
        self.icon("next", w / 2 + w * 0.13, by, r)

        self.draw_progress()

    def draw_progress(self):
        c = self.canvas
        c.delete("prog")
        w, h = int(BASE_W * self.scale), int(BASE_H * self.scale)
        pad = h * 0.12
        with lock:
            has, dur, pos = state["has"], state["dur"], current_pos()
        if not has or dur <= 0:
            return
        y, th = h * 0.68, max(2, h * 0.03)
        x1 = pad + (w - 2 * pad) * (pos / dur)
        c.create_rectangle(pad, y, w - pad, y + th, fill="#6b6b6b", outline="", tags="prog")
        c.create_rectangle(pad, y, x1, y + th, fill=ACCENT, outline="", tags="prog")
        f = ("Segoe UI", -int(h * 0.09), "bold")
        c.create_text(pad, y + th + 3, text=fmt(pos), font=f, fill=ACCENT, anchor="nw", tags="prog")
        c.create_text(w - pad, y + th + 3, text=fmt(dur), font=f, fill=ACCENT, anchor="ne", tags="prog")

    def tick(self):
        with lock:
            sig = (state["has"], state["title"], state["artist"], state["art_id"], state["playing"])
        if sig != self.last_sig or self.dirty:
            self.last_sig, self.dirty = sig, False
            self.render()
        else:
            self.draw_progress()
        self.root.after(250, self.tick)


if __name__ == "__main__":
    threading.Thread(target=run_backend, daemon=True).start()
    Widget().root.mainloop()
