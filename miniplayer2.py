"""
MiniPlayer 2 - widget flutuante de música (Windows)

- Fica pequeno quando o mouse não está em cima; passa o mouse pra expandir
- Arraste pra mover | roda do mouse = volume | clique na barra = pular pro trecho
- Engrenagem = configurações | microfone = liga/desliga comandos de voz
- Comandos de voz (grátis): "pula", "volta", "pausa", "toca", "aumenta o volume"...

pip install pillow winrt-runtime winrt-Windows.Foundation winrt-Windows.Foundation.Collections
            winrt-Windows.Media.Control winrt-Windows.Storage.Streams
            sounddevice SpeechRecognition
"""
import asyncio
import bisect
import colorsys
import ctypes
import difflib
import io
import json
import math
import os
import re
import sys
import threading
import time
import tkinter as tk
import unicodedata
import urllib.parse
import urllib.request
from array import array
from tkinter import colorchooser

from PIL import Image, ImageChops, ImageDraw, ImageEnhance, ImageFilter, ImageFont, ImageOps, ImageTk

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

SS = 3                       # supersampling (suaviza as bordas)
KEY_RGB = (1, 2, 3)
KEY = "#010203"              # cor transparente
BG = "#1b1b20"
FULL_W, FULL_H = 380, 150    # tamanho expandido (unidades)
MINI_W, MINI_H = 260, 36     # tamanho mini
CONFIG = os.path.join(os.path.expanduser("~"), ".miniplayer2.json")
THEMES = ["capa", "vidro", "neon", "minimal", "degrade"]

DEFAULTS = {
    "cx": None, "y": 18, "scale": 0.8, "alpha": 0.97, "dock": None, "ver": 3,
    "auto_mini": True, "mini_delay": 1.5, "pop_on_change": True,
    "auto_color": True, "color": "#e8a54b",
    "theme": "capa", "effect": "barras", "lyrics": True,
    "lyric_overlay": True, "lyric_size": 48.0, "lyric_y": 50.0, "lyric_font": "georgia.ttf",
    "voice": True, "wake": "", "voice_lang": "pt-BR", "voice_thr": 300.0,
}


def load_cfg():
    cfg = dict(DEFAULTS)
    try:
        with open(CONFIG, encoding="utf-8") as f:
            loaded = json.load(f)
        if loaded.get("ver") != DEFAULTS["ver"]:
            loaded.pop("scale", None)          # versão nova: usa o tamanho menor padrão
        cfg.update(loaded)
        cfg["ver"] = DEFAULTS["ver"]
    except Exception:
        pass
    return cfg


CFG = load_cfg()

lock = threading.Lock()
loop = asyncio.new_event_loop()
session_ref = {"s": None}
state = {
    "has": False, "title": "", "artist": "", "art": None, "art_id": 0,
    "playing": False, "shuffle": False, "pos": 0.0, "dur": 0.0, "lyrics": None,
    "stamp": time.monotonic(),
}
VOICE = {"state": "off", "msg": None, "until": 0.0, "error": "", "last": ""}


def say(msg, secs=3.0):
    VOICE["msg"] = msg
    VOICE["until"] = time.monotonic() + secs


# ============================================================ música (Windows)
async def read_thumb(ref):
    stream = await ref.open_read_async()
    buf = Buffer(stream.size)
    await stream.read_async(buf, stream.size, InputStreamOptions.READ_AHEAD)
    data = bytearray(buf.length)
    DataReader.from_buffer(buf).read_bytes(data)
    return bytes(data)


def current_pos():
    """Posição atual interpolada. Chamar com lock."""
    p = state["pos"]
    if state["playing"]:
        p += time.monotonic() - state["stamp"]
    if state["dur"] > 0:
        p = min(p, state["dur"])
    return max(p, 0.0)


LYRIC_CACHE = {}


def parse_lrc(text):
    out = []
    for line in text.splitlines():
        stamps = re.findall(r"\[(\d+):(\d+(?:\.\d+)?)\]", line)
        if not stamps:
            continue
        lyric = re.sub(r"\[[^\]]*\]", "", line).strip()
        for mm, ss in stamps:
            out.append((int(mm) * 60 + float(ss), lyric))
    out.sort(key=lambda x: x[0])
    return ([x[0] for x in out], [x[1] for x in out]) if out else None


def http_json(url):
    req = urllib.request.Request(url, headers={"User-Agent": "MiniPlayer/1.0"})
    with urllib.request.urlopen(req, timeout=8) as r:
        return json.loads(r.read().decode("utf-8"))


def fetch_lyrics(title, artist, dur, key):
    """Busca a letra sincronizada no LRCLIB (grátis, sem chave)."""
    result, ok = LYRIC_CACHE.get(key), key in LYRIC_CACHE
    if not ok:
        try:
            synced = None
            params = {"track_name": title, "artist_name": artist}
            if dur > 0:
                params["duration"] = int(dur)
            try:
                synced = http_json("https://lrclib.net/api/get?" + urllib.parse.urlencode(params)).get("syncedLyrics")
            except Exception:
                pass
            if not synced:
                res = http_json("https://lrclib.net/api/search?" +
                                urllib.parse.urlencode({"q": f"{artist} {title}"}))
                for item in res:
                    if item.get("syncedLyrics"):
                        synced = item["syncedLyrics"]
                        break
            result = parse_lrc(synced) if synced else None
            LYRIC_CACHE[key] = result
        except Exception:
            result = None   # sem internet: não guarda, tenta de novo na próxima música
    with lock:
        if (state["title"], state["artist"]) == key:
            state["lyrics"] = result


def lyric_at(lyrics, pos):
    times, texts = lyrics
    i = bisect.bisect_right(times, pos + 0.2) - 1
    if i < 0:
        return ""
    return texts[i] or "\u266a"


def lyric_near(lyrics, pos):
    """(linha atual, próxima linha)"""
    times, texts = lyrics
    i = bisect.bisect_right(times, pos + 0.2) - 1
    cur = (texts[i] or "\u266a") if i >= 0 else ""
    nxt = next((t for t in texts[i + 1:] if t), "")
    return cur, nxt


async def poll():
    manager = await MediaManager.request_async()
    last_key, last_raw = None, None
    while True:
        try:
            sessions = list(manager.get_sessions())
            session = next((x for x in sessions if "spotify" in x.source_app_user_model_id.lower()), None)
            if session is None:   # outro app tocando de verdade
                session = next((x for x in sessions
                                if x.get_playback_info().playback_status == PlayStatus.PLAYING), None)
            if session is None:
                session = manager.get_current_session()
            session_ref["s"] = session

            if session is None:
                with lock:
                    state["has"] = False
            else:
                props = await session.try_get_media_properties_async()
                app = re.sub(r"\.exe$", "", session.source_app_user_model_id.split("!")[-1].split("\\")[-1],
                             flags=re.I)
                title = props.title or app or "Sem título"
                artist = props.artist or ""
                info = session.get_playback_info()
                tl = session.get_timeline_properties()
                playing = info.playback_status == PlayStatus.PLAYING
                pos = tl.position.total_seconds()
                dur = (tl.end_time - tl.start_time).total_seconds()
                try:
                    shuffle = bool(info.is_shuffle_active)
                except Exception:
                    shuffle = False

                key = (title, artist)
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
                    state.update(has=True, title=title, artist=artist,
                                 playing=playing, dur=dur, shuffle=shuffle)
                    if new_track:
                        state["art"] = art
                        state["art_id"] += 1
                        state["lyrics"] = None
                    if pos != last_raw:
                        last_raw = pos
                        state["pos"] = pos
                        state["stamp"] = time.monotonic()
                if new_track and props.title:
                    threading.Thread(target=fetch_lyrics, args=(title, artist, dur, key),
                                     daemon=True).start()
        except Exception:
            pass
        await asyncio.sleep(0.5)


def run_backend():
    asyncio.set_event_loop(loop)
    loop.run_until_complete(poll())


METHODS = {
    "toggle": "try_toggle_play_pause_async", "play": "try_play_async",
    "pause": "try_pause_async", "next": "try_skip_next_async",
    "prev": "try_skip_previous_async",
}


async def _call(fn):
    await fn()


async def _shuffle(s):
    cur = s.get_playback_info().is_shuffle_active
    await s.try_change_shuffle_active_async(not bool(cur))


async def _seek(s, sec):
    await s.try_change_playback_position_async(int(sec * 10_000_000))


def control(kind):
    s = session_ref["s"]
    if not s:
        return
    if kind == "shuffle":
        coro = _shuffle(s)
    else:
        coro = _call(getattr(s, METHODS[kind]))
    asyncio.run_coroutine_threadsafe(coro, loop)


def seek(sec):
    s = session_ref["s"]
    if not s:
        return
    asyncio.run_coroutine_threadsafe(_seek(s, sec), loop)
    with lock:
        state["pos"] = sec
        state["stamp"] = time.monotonic()


def press_key(vk, times=1):
    try:
        for _ in range(times):
            ctypes.windll.user32.keybd_event(vk, 0, 0, 0)
            ctypes.windll.user32.keybd_event(vk, 0, 2, 0)
    except Exception:
        pass


VK_MUTE, VK_VOL_DOWN, VK_VOL_UP = 0xAD, 0xAE, 0xAF


# ============================================================ voz (grátis)
def norm(s):
    s = unicodedata.normalize("NFD", s.lower())
    return "".join(c for c in s if unicodedata.category(c) != "Mn")


COMMANDS = [
    ("next", ["proxima", "proximo", "pula", "pular", "passa", "avanca", "avancar", "next", "skip",
              "troca", "trocar", "outra", "essa nao"]),
    ("restart", ["repete", "repetir", "recomeca", "recomecar", "do inicio", "de novo"]),
    ("prev", ["anterior", "volta", "voltar", "previous"]),
    ("vol_up", ["aumenta", "aumentar", "mais alto", "mais volume", "sobe o volume", "aumenta o som",
                "som mais alto"]),
    ("vol_down", ["abaixa", "abaixar", "diminui", "diminuir", "mais baixo", "menos volume",
                  "desce o volume", "abaixa o som", "som mais baixo"]),
    ("mute", ["mudo", "silencio", "muta", "mutar"]),
    ("shuffle", ["aleatorio", "embaralha", "embaralhar", "shuffle"]),
    ("pause", ["pausa", "pausar", "para", "parar", "pare", "pause", "stop", "espera", "segura"]),
    ("play", ["toca", "tocar", "continua", "continuar", "play", "retoma", "retomar"]),
]
# palavras comuns: só valem em frases curtas (até 3 palavras), pra não disparar sem querer
STRICT = {"para", "pare", "volta", "toca", "passa", "troca", "outra", "espera", "segura"}
LABELS = {
    "next": "próxima música", "prev": "música anterior", "restart": "do início",
    "vol_up": "volume +", "vol_down": "volume -", "mute": "mudo", "shuffle": "aleatório",
    "pause": "pausar", "play": "tocar",
}
VOCAB = {w: a for a, ws in COMMANDS for w in ws if " " not in w and len(w) >= 5 and w not in STRICT}
VOCAB_WORDS = list(VOCAB)


def run_action(action):
    if action == "vol_up":
        press_key(VK_VOL_UP, 5)
    elif action == "vol_down":
        press_key(VK_VOL_DOWN, 5)
    elif action == "mute":
        press_key(VK_MUTE)
    elif action == "restart":
        seek(0.0)
    else:
        control(action)


def match_command(t):
    """t já normalizado (sem acento, minúsculo). Retorna a ação ou None."""
    words = t.split()
    n = len(words)
    padded = " " + t + " "
    for action, kws in COMMANDS:
        for w in kws:
            if w in STRICT and n > 3:
                continue
            if f" {w} " in padded:
                return action
    # tolerância a erros de reconhecimento: palavra parecida com um comando
    for tok in words:
        if len(tok) >= 5 and tok not in STRICT:
            close = difflib.get_close_matches(tok, VOCAB_WORDS, n=1, cutoff=0.82)
            if close:
                return VOCAB[close[0]]
    return None


def after_wake(t, wake):
    """Devolve o que foi dito depois da palavra de ativação (aceita pronúncias parecidas)."""
    toks = t.split()
    for i, tok in enumerate(toks):
        if tok == wake or difflib.SequenceMatcher(None, tok, wake).ratio() >= 0.72:
            return " ".join(toks[i + 1:])
    return None


def run_command(texts):
    """texts = lista de transcrições possíveis (a mais provável primeiro)."""
    wake = norm(CFG.get("wake", "")).strip().split()
    wake = wake[-1] if wake else ""
    VOICE["last"] = texts[0] if texts else ""
    heard_wake = False
    for text in texts:
        t = norm(text)
        if wake:
            t = after_wake(t, wake)
            if t is None:
                continue
            heard_wake = True
        elif len(t.split()) > 6:   # sem palavra de ativação: só frases curtas
            continue
        action = match_command(t)
        if action:
            run_action(action)
            say(f"\u201c{text}\u201d \u2192 {LABELS[action]}", 3)
            return
    if texts and (heard_wake or not wake):
        say(f"\u201c{texts[0]}\u201d", 2.0)


def level(data):
    a = array("h")
    a.frombytes(data)
    return sum(abs(v) for v in a) / max(len(a), 1)


def boost(pcm):
    """Aumenta o volume de áudio baixo (ajuda o reconhecimento)."""
    a = array("h")
    a.frombytes(pcm)
    peak = max((abs(v) for v in a), default=0)
    if peak < 200:
        return pcm
    g = min(8.0, 20000.0 / peak)
    if g < 1.2:
        return pcm
    return array("h", (int(v * g) for v in a)).tobytes()


def recognize(rec, sr, pcm, rate):
    try:
        audio = sr.AudioData(boost(pcm), rate, 2)
        res = rec.recognize_google(audio, language=CFG.get("voice_lang", "pt-BR"), show_all=True)
    except sr.RequestError:
        say("Sem internet pro reconhecimento de voz", 3)
        return
    except Exception as e:
        VOICE["error"] = str(e)[:60]
        return
    alts = []
    if isinstance(res, dict):
        alts = [a["transcript"] for a in res.get("alternative", []) if a.get("transcript")]
    if alts:
        run_command(alts)


def voice_worker():
    try:
        import sounddevice as sd
        import speech_recognition as sr
    except Exception:
        VOICE["state"] = "erro"
        VOICE["error"] = "instale: pip install sounddevice SpeechRecognition"
        return
    rec = sr.Recognizer()
    RATE, BLOCK = 16000, 1600  # blocos de 0,1 s
    while True:
        if not CFG.get("voice"):
            VOICE["state"] = "off"
            time.sleep(0.4)
            continue
        try:
            with sd.RawInputStream(samplerate=RATE, channels=1, dtype="int16",
                                   blocksize=BLOCK) as stream:
                VOICE["state"], VOICE["error"] = "listening", ""
                noise, loud, silent = 100.0, 0, 0
                pre, frames, speaking = [], [], False
                while CFG.get("voice"):
                    data, _ = stream.read(BLOCK)
                    data = bytes(data)
                    lvl = level(data)
                    thr = max(noise * 3.0, float(CFG.get("voice_thr", 300)))
                    pre = (pre + [data])[-6:]
                    if not speaking:
                        if lvl > thr:
                            loud += 1
                        else:
                            loud = 0
                            noise = noise * 0.95 + lvl * 0.05
                        if loud >= 2:
                            speaking, frames, silent = True, list(pre), 0
                            VOICE["state"] = "hearing"
                    else:
                        frames.append(data)
                        silent = silent + 1 if lvl < thr else 0
                        if silent >= 7 or len(frames) > 90:
                            speaking, loud = False, 0
                            if len(frames) >= 10:
                                VOICE["state"] = "thinking"
                                recognize(rec, sr, b"".join(frames), RATE)
                            frames, pre = [], []
                            VOICE["state"] = "listening"
        except Exception as e:
            VOICE["state"] = "erro"
            VOICE["error"] = str(e)[:60]
            time.sleep(3)


# ============================================================ desenho
FONT_DIR = os.path.join(os.environ.get("WINDIR", r"C:\Windows"), "Fonts")
APP_DIR = os.path.dirname(os.path.abspath(sys.argv[0]))
_fc = {}


def font(kind, size):
    size = max(6, int(size))
    name = (CFG.get("lyric_font") or "georgia.ttf") if kind == "lyr" else ""
    key = (kind, size, name)
    if key not in _fc:
        files = {"r": ["segoeui.ttf"], "b": ["segoeuib.ttf"],
                 "s": ["seguisb.ttf", "segoeuib.ttf"], "sym": ["seguisym.ttf"],
                 "lyr": [name, "georgia.ttf", "segoeui.ttf"]}[kind]
        f = None
        for fn in files + ["arial.ttf", "DejaVuSans.ttf"]:
            for path in (os.path.join(FONT_DIR, fn), os.path.join(APP_DIR, fn), fn):
                try:
                    f = ImageFont.truetype(path, size)
                    break
                except Exception:
                    pass
            if f:
                break
        if f is None:
            f = ImageFont.load_default(size)
        _fc[key] = f
    return _fc[key]


def fit_text(s, f, maxw):
    if f.getlength(s) <= maxw:
        return s
    while s and f.getlength(s + "…") > maxw:
        s = s[:-1]
    return s + "…"


def fmt(t):
    t = int(max(t, 0))
    return f"{t // 60}:{t % 60:02d}"


def hex_rgb(h):
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def pick_accent(img):
    raw = img.convert("RGB").resize((24, 24)).tobytes()
    best, bs = None, -1.0
    for i in range(0, len(raw), 3):
        h, s, v = colorsys.rgb_to_hsv(raw[i] / 255, raw[i + 1] / 255, raw[i + 2] / 255)
        if s * v > bs:
            bs, best = s * v, (h, s, v)
    if best is None or bs < 0.12:
        return (235, 235, 235)
    h, s, v = best
    r, g, b = colorsys.hsv_to_rgb(h, min(max(s, 0.55), 1), min(max(v, 0.9), 1))
    return (int(r * 255), int(g * 255), int(b * 255))


def icon_skip(od, cx, cy, k, direction, col):
    if direction > 0:
        od.polygon([(cx - 8 * k, cy - 8 * k), (cx - 8 * k, cy + 8 * k), (cx + 4 * k, cy)], fill=col)
        od.rectangle((cx + 5 * k, cy - 8 * k, cx + 8 * k, cy + 8 * k), fill=col)
    else:
        od.polygon([(cx + 8 * k, cy - 8 * k), (cx + 8 * k, cy + 8 * k), (cx - 4 * k, cy)], fill=col)
        od.rectangle((cx - 8 * k, cy - 8 * k, cx - 5 * k, cy + 8 * k), fill=col)


def icon_shuffle(od, cx, cy, k, col):
    w = max(1, int(2 * k))
    od.line((cx - 9 * k, cy - 5 * k, cx - 3 * k, cy - 5 * k, cx + 3 * k, cy + 5 * k,
             cx + 6 * k, cy + 5 * k), fill=col, width=w, joint="curve")
    od.line((cx - 9 * k, cy + 5 * k, cx - 3 * k, cy + 5 * k, cx + 3 * k, cy - 5 * k,
             cx + 6 * k, cy - 5 * k), fill=col, width=w, joint="curve")
    od.polygon([(cx + 5 * k, cy - 9 * k), (cx + 10 * k, cy - 5 * k), (cx + 5 * k, cy - 1 * k)], fill=col)
    od.polygon([(cx + 5 * k, cy + 1 * k), (cx + 10 * k, cy + 5 * k), (cx + 5 * k, cy + 9 * k)], fill=col)


def icon_gear(od, cx, cy, k, col):
    r = 8 * k
    for i in range(8):
        a = i * math.pi / 4
        od.line((cx + math.cos(a) * r * 0.75, cy + math.sin(a) * r * 0.75,
                 cx + math.cos(a) * r * 1.2, cy + math.sin(a) * r * 1.2),
                fill=col, width=max(1, int(3.2 * k)))
    od.ellipse((cx - r * 0.9, cy - r * 0.9, cx + r * 0.9, cy + r * 0.9),
               outline=col, width=max(1, int(2.6 * k)))


def icon_mic(od, cx, cy, k, col, slash):
    w = max(1, int(1.8 * k))
    od.rounded_rectangle((cx - 3 * k, cy - 8 * k, cx + 3 * k, cy + 3 * k), radius=3 * k, fill=col)
    od.arc((cx - 6 * k, cy - 5 * k, cx + 6 * k, cy + 7 * k), 0, 180, fill=col, width=w)
    od.line((cx, cy + 7 * k, cx, cy + 10 * k), fill=col, width=w)
    od.line((cx - 3.5 * k, cy + 10 * k, cx + 3.5 * k, cy + 10 * k), fill=col, width=w)
    if slash:
        od.line((cx - 8 * k, cy - 9 * k, cx + 8 * k, cy + 11 * k), fill=(255, 90, 90, 255),
                width=max(1, int(2 * k)))


def ease_out_back(t):
    c1 = 1.70158
    return 1 + (c1 + 1) * (t - 1) ** 3 + c1 * (t - 1) ** 2


def render_text(text, size, colors, align, maxw):
    """Texto com degradê, contorno colorido fino e sombra, sobre a cor transparente."""
    top, bot, outc = colors
    k = 2
    f = font("lyr", size * k)
    sw = max(2, int(size * 0.06)) * k
    off = (int(size * 0.04) * k + k, int(size * 0.07) * k + k)
    lines, cur = [], ""
    for word in text.split():
        t = (cur + " " + word).strip()
        if f.getlength(t) <= maxw * k or not cur:
            cur = t
        else:
            lines.append(cur)
            cur = word
    if cur:
        lines.append(cur)
    lh = int(size * k * 1.22)
    pad = sw + max(off) + 3 * k
    W = int(max(f.getlength(l) for l in lines) + 2 * pad)
    H = lh * len(lines) + 2 * pad
    m_fill, m_out = Image.new("L", (W, H), 0), Image.new("L", (W, H), 0)
    df, do = ImageDraw.Draw(m_fill), ImageDraw.Draw(m_out)
    for i, l in enumerate(lines):
        x = (W - pad - f.getlength(l)) if align == "right" else pad
        y = pad + i * lh
        df.text((x, y), l, font=f, fill=255)
        do.text((x, y), l, font=f, fill=255, stroke_width=sw)
    img = Image.new("RGB", (W, H), KEY_RGB)
    img.paste(Image.new("RGB", (W, H), (0, 0, 0)), (0, 0), ImageChops.offset(m_out, off[0], off[1]))
    img.paste(Image.new("RGB", (W, H), outc), (0, 0), m_out)
    grad = Image.linear_gradient("L").resize((W, H))
    fill = Image.composite(Image.new("RGB", (W, H), bot), Image.new("RGB", (W, H), top), grad)
    img.paste(fill, (0, 0), m_fill)
    return img.resize((max(1, W // k), max(1, H // k)), Image.Resampling.LANCZOS)


def click_through(win):
    try:
        u = ctypes.windll.user32
        hwnd = u.GetParent(win.winfo_id()) or win.winfo_id()
        st = u.GetWindowLongW(hwnd, -20)
        u.SetWindowLongW(hwnd, -20, st | 0x80000 | 0x20 | 0x80)   # layered | transparente ao clique | toolwindow
    except Exception:
        pass


CORNERS = {"top": (False, False, True, True), "bottom": (True, True, False, False),
           "left": (False, True, True, False), "right": (True, False, False, True)}


class RECT(ctypes.Structure):
    _fields_ = [("l", ctypes.c_long), ("t", ctypes.c_long), ("r", ctypes.c_long), ("b", ctypes.c_long)]


class Renderer:
    def __init__(self):
        self.dock = None
        self.art_id = -1
        self.art_src = None
        self.art_blur = None
        self.accent_auto = None
        self.cc = {}

    def sync_art(self):
        with lock:
            art, aid = state["art"], state["art_id"]
        if aid == self.art_id:
            return
        self.set_art(art, aid)

    def set_art(self, art, aid):
        self.art_id, self.cc = aid, {}
        if art is None:
            self.art_src = self.art_blur = self.accent_auto = None
            return
        rgb = art.convert("RGB")
        self.art_src = rgb
        sq = ImageOps.fit(rgb, (96, 96), Image.Resampling.LANCZOS).filter(ImageFilter.GaussianBlur(7))
        sq = ImageEnhance.Brightness(sq).enhance(0.5)
        self.art_blur = ImageEnhance.Color(sq).enhance(1.25)
        self.accent_auto = pick_accent(rgb)

    def accent(self):
        if CFG["auto_color"] and self.accent_auto:
            return self.accent_auto
        return hex_rgb(CFG["color"])

    def cover(self, size, radius):
        key = (size, radius)
        if key not in self.cc:
            if len(self.cc) > 12:
                self.cc = {}
            if self.art_src is not None:
                img = ImageOps.fit(self.art_src, (size, size), Image.Resampling.LANCZOS)
            else:
                img = Image.new("RGB", (size, size), (58, 58, 68))
                ImageDraw.Draw(img).text((size / 2, size / 2), "\u266a", font=font("sym", size * 0.5),
                                         fill=(190, 190, 200), anchor="mm")
            m = Image.new("L", (size, size), 0)
            ImageDraw.Draw(m).rounded_rectangle((0, 0, size - 1, size - 1), radius=radius, fill=255)
            self.cc[key] = (img, m)
        return self.cc[key]

    def base(self, W, H, theme, accent):
        grad = Image.linear_gradient("L").resize((W, H))   # preto em cima -> branco embaixo
        if theme == "minimal":
            return Image.new("RGB", (W, H), (19, 19, 22))
        if theme == "degrade":
            c1 = tuple(int(c * 0.62) for c in accent)
            c2 = tuple(int(c * 0.10) + 8 for c in accent)
            return Image.composite(Image.new("RGB", (W, H), c2), Image.new("RGB", (W, H), c1), grad)
        if theme == "neon":
            top = tuple(int(c * 0.16) + 6 for c in accent)
            return Image.composite(Image.new("RGB", (W, H), (6, 6, 10)), Image.new("RGB", (W, H), top), grad)
        if self.art_blur is not None:
            b = ImageOps.fit(self.art_blur, (W, H), Image.Resampling.BICUBIC)
        else:
            b = Image.new("RGB", (W, H), (28, 28, 34))
        if theme == "vidro":
            b = Image.blend(Image.new("RGB", (W, H), (22, 22, 28)), b, 0.4)
            hl = grad.transpose(Image.Transpose.FLIP_TOP_BOTTOM).point(lambda v: int(v * 0.16))
            b.paste(Image.new("RGB", (W, H), (255, 255, 255)), (0, 0), hl)
            return b
        b.paste(Image.new("RGB", (W, H), (0, 0, 0)), (0, 0), grad.point(lambda v: int(v * 0.5)))
        return b

    def frame(self, od, W, H, k, r, accent, corners):
        if CFG["theme"] == "neon":
            for i in range(5):
                g = i * 1.7 * k
                od.rounded_rectangle((g, g, W - 1 - g, H - 1 - g), radius=max(1, r - g),
                                     outline=accent + (int(235 - 42 * i),), width=max(1, int(1.6 * k)),
                                     corners=corners)
        else:
            od.rounded_rectangle((0, 0, W - 1, H - 1), radius=r, outline=(255, 255, 255, 34),
                                 width=max(1, int(1.3 * k)), corners=corners)
        if self.dock:   # faixa na cor da capa no lado "conectado" à borda da tela
            th = max(1, int(2 * k))
            od.rectangle({"top": (0, 0, W - 1, th), "bottom": (0, H - 1 - th, W - 1, H - 1),
                          "left": (0, 0, th, H - 1), "right": (W - 1 - th, 0, W - 1, H - 1)}[self.dock],
                         fill=accent + (160,))

    def fx_full(self, od, X, Y, k, s, accent, now):
        mode, playing = CFG["effect"], s["playing"]
        if mode == "pulso" and playing:
            for off in (0.0, 0.5):
                ph = (now * 0.7 + off) % 1.0
                g = (2 + 9 * ph) * k
                od.rounded_rectangle((X(16) - g, Y(25) - g, X(116) + g, Y(125) + g), radius=14 * k + g,
                                     outline=accent + (int(150 * (1 - ph)),), width=max(1, int(2 * k)))
        elif mode == "barras":
            n = 42
            step = 356 * k / n
            for i in range(n):
                v = 0.25 + 0.75 * abs(math.sin(now * 3.1 + i * 0.65) * math.cos(now * 1.7 + i * 0.31)) \
                    if playing else 0.12
                bh = 22 * k * v
                x = X(12) + i * step
                od.rounded_rectangle((x, Y(147) - bh, x + step * 0.62, Y(147)), radius=step * 0.3,
                                     fill=accent + (55,))
        elif mode == "onda":
            pts, n = [], 60
            for i in range(n + 1):
                amp = 7 * k if playing else 0.6 * k
                pts += [X(12) + 356 * k * i / n,
                        Y(140) + amp * math.sin(now * 4 + i * 0.35) * math.sin(now * 1.3 + i * 0.12)]
            od.line(pts, fill=accent + (120,), width=max(1, int(2 * k)), joint="curve")

    # ---------------------------------------------------------------
    def draw(self, w, h, t, s, pos, status, now):
        k = CFG["scale"] * SS
        W, H = int(w * SS), int(h * SS)
        accent = self.accent()
        base = self.base(W, H, CFG["theme"], accent)
        r = min(H / 2 - 2, (H / 2) * (1 - t) + 30 * k * t)   # -2: evita erro do Pillow com cantos retos
        ov = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        od = ImageDraw.Draw(ov)
        hits = []
        if t >= 0.8:
            self.full(base, od, W, H, k, s, pos, status, accent, hits)
        elif t <= 0.3:
            self.mini(base, ov, od, W, H, k, s, accent, now)
        corners = CORNERS.get(self.dock, (True, True, True, True))
        self.frame(od, W, H, k, r, accent, corners)
        img = Image.alpha_composite(base.convert("RGBA"), ov).convert("RGB")
        mask = Image.new("L", (W, H), 0)
        ImageDraw.Draw(mask).rounded_rectangle((0, 0, W - 1, H - 1), radius=r, fill=255, corners=corners)
        # máscara "dura" no tamanho final: sem pixels misturados com a cor transparente
        small_mask = mask.resize((w, h), Image.Resampling.LANCZOS).point(lambda v: 255 if v >= 128 else 0)
        out = Image.new("RGB", (w, h), KEY_RGB)
        out.paste(img.resize((w, h), Image.Resampling.LANCZOS), (0, 0), small_mask)
        return out, hits

    def mini(self, base, ov, od, W, H, k, s, accent, now):
        effect, playing = CFG["effect"], s["playing"]
        pad = 4 * k
        d = int(H - 2 * pad)
        if effect == "pulso" and playing:
            for off in (0.0, 0.5):
                ph = (now * 0.7 + off) % 1.0
                g = (0.5 + 3 * ph) * k
                od.ellipse((pad - g, pad - g, pad + d + g, pad + d + g),
                           outline=accent + (int(170 * (1 - ph)),), width=max(1, int(1.6 * k)))
        cov, cm = self.cover(d, d // 2)
        base.paste(cov, (int(pad), int(pad)), cm)

        fxw = 20 * k if effect in ("barras", "onda") else 0
        fx0 = W - 12 * k - fxw
        tx = pad + d + 9 * k
        aw = max(int(fx0 - (8 * k if fxw else 0) - tx), 10)

        # "Título - Artista" (rola sozinho se for grande)
        f = font("s", 11.5 * k)
        if s["has"]:
            t1, t2 = s["title"], (f" - {s['artist']}" if s["artist"] else "")
        else:
            t1, t2 = "Nada tocando", ""
        w1 = f.getlength(t1)
        tw = w1 + f.getlength(t2)
        layer = Image.new("RGBA", (aw, H), (0, 0, 0, 0))
        ld = ImageDraw.Draw(layer)

        def pair(x):
            ld.text((x, H / 2), t1, font=f, fill=(255, 255, 255, 240), anchor="lm")
            if t2:
                ld.text((x + w1, H / 2), t2, font=f, fill=(255, 255, 255, 150), anchor="lm")

        if tw <= aw:
            pair((aw - tw) / 2)
        else:
            gap = 28 * k
            off = (now * 26 * k) % (tw + gap) if playing else 0
            pair(-off)
            pair(-off + tw + gap)
        ov.alpha_composite(layer, dest=(int(tx), 0))

        if effect == "barras":
            for i in range(4):
                amp = abs(math.sin(now * 5.0 + i * 1.4)) if playing else 0.0
                bh = (4 + 9 * amp) * k
                x0 = fx0 + i * 5.5 * k
                od.rounded_rectangle((x0, H / 2 - bh / 2, x0 + 3 * k, H / 2 + bh / 2),
                                     radius=1.5 * k, fill=accent + (255,))
        elif effect == "onda":
            pts, n = [], 16
            for i in range(n + 1):
                amp = 8 * k * math.sin(math.pi * i / n) if playing else 0.5 * k
                pts += [fx0 + fxw * i / n, H / 2 + amp * math.sin(now * 7 + i * 0.8)]
            od.line(pts, fill=accent + (255,), width=max(1, int(2 * k)), joint="curve")

    def full(self, base, od, W, H, k, s, pos, status, accent, hits):
        ox, oy = (W - FULL_W * k) / 2, (H - FULL_H * k) / 2

        def X(v):
            return ox + v * k

        def Y(v):
            return oy + v * k

        def hit(cx, cy, rx, ry, kind, x0=None, x1=None):
            hits.append(((x0 if x0 is not None else cx - rx) / SS, (cy - ry) / SS,
                         (x1 if x1 is not None else cx + rx) / SS, (cy + ry) / SS, kind))

        white, soft = (255, 255, 255, 255), (255, 255, 255, 150)
        cs = int(100 * k)
        cov, cm = self.cover(cs, int(14 * k))
        base.paste(cov, (int(X(16)), int(Y(25))), cm)
        self.fx_full(od, X, Y, k, s, accent, time.monotonic())

        title = s["title"] if s["has"] else "Nada tocando"
        artist = s["artist"] if s["has"] else "Abra o Spotify e dê play"
        ft, fa, ft2 = font("b", 20 * k), font("r", 14 * k), font("r", 11 * k)
        od.text((X(134), Y(16)), fit_text(title, ft, 176 * k), font=ft, fill=white)
        if status:
            od.ellipse((X(134), Y(48), X(134) + 7 * k, Y(48) + 7 * k), fill=accent + (255,))
            od.text((X(146), Y(44)), fit_text(status, fa, 218 * k), font=fa, fill=accent + (255,))
        else:
            od.text((X(134), Y(44)), fit_text(artist, fa, 230 * k), font=fa, fill=(255, 255, 255, 170))

        lyric = s.get("lyric", "")
        if lyric and not status:
            fl = font("s", 13 * k)
            od.text((X(134), Y(63)), fit_text(lyric, fl, 230 * k), font=fl, fill=(255, 255, 255, 235))

        # topo: microfone + engrenagem
        listening = CFG["voice"] and VOICE["state"] in ("listening", "hearing", "thinking")
        mic_col = white if listening else (255, 255, 255, 110)
        icon_mic(od, X(322), Y(26), k, mic_col, not CFG["voice"])
        if VOICE["state"] == "hearing" and CFG["voice"]:
            od.ellipse((X(329), Y(15), X(335), Y(21)), fill=(255, 70, 70, 255))
        icon_gear(od, X(350), Y(26), k, soft)
        hit(X(322), Y(26), 14 * k, 14 * k, "mic")
        hit(X(350), Y(26), 14 * k, 14 * k, "gear")

        # barra de progresso
        bx0, bx1, by = X(134), X(364), Y(84)
        th = 4.5 * k
        dur = s["dur"]
        frac = min(max(pos / dur, 0), 1) if dur > 0 else 0
        od.rounded_rectangle((bx0, by - th / 2, bx1, by + th / 2), radius=th / 2, fill=(255, 255, 255, 70))
        fx = bx0 + (bx1 - bx0) * frac
        if fx - bx0 > th:
            od.rounded_rectangle((bx0, by - th / 2, fx, by + th / 2), radius=th / 2, fill=accent + (255,))
        if s["has"]:
            od.ellipse((fx - 5 * k, by - 5 * k, fx + 5 * k, by + 5 * k), fill=white)
        od.text((bx0, Y(94)), fmt(pos) if s["has"] else "0:00", font=ft2, fill=accent + (255,))
        od.text((bx1, Y(94)), fmt(dur) if s["has"] else "0:00", font=ft2, fill=(255, 255, 255, 150), anchor="ra")
        hits.append((bx0 / SS, (by - 9 * k) / SS, bx1 / SS, (by + 9 * k) / SS, "seek"))

        # controles
        cy = Y(122)
        icon_shuffle(od, X(152), cy, k, accent + (255,) if s["shuffle"] else (255, 255, 255, 110))
        icon_skip(od, X(199), cy, k, -1, white)
        icon_skip(od, X(299), cy, k, 1, white)
        px, R = X(249), 17 * k
        od.ellipse((px - R, cy - R, px + R, cy + R), fill=white)
        dark = (20, 20, 24, 255)
        if s["playing"]:
            od.rectangle((px - 5.5 * k, cy - 6.5 * k, px - 1.8 * k, cy + 6.5 * k), fill=dark)
            od.rectangle((px + 1.8 * k, cy - 6.5 * k, px + 5.5 * k, cy + 6.5 * k), fill=dark)
        else:
            od.polygon([(px - 4.5 * k, cy - 7.5 * k), (px - 4.5 * k, cy + 7.5 * k), (px + 7.5 * k, cy)], fill=dark)
        hit(X(152), cy, 14 * k, 14 * k, "shuffle")
        hit(X(199), cy, 15 * k, 15 * k, "prev")
        hit(X(299), cy, 15 * k, 15 * k, "next")
        hit(px, cy, R, R, "play")


# ============================================================ janela
UI_BG, UI_CARD, UI_LINE = "#141418", "#1d1d23", "#2c2c35"
UI_TEXT, UI_DIM = "#e9e9ee", "#8d8d99"


class Toggle(tk.Canvas):
    """Interruptor liga/desliga."""

    def __init__(self, parent, value, command, accent, bg):
        super().__init__(parent, width=42, height=24, bg=bg, highlightthickness=0, bd=0, cursor="hand2")
        self.value, self.command, self.accent = bool(value), command, accent
        self.bind("<Button-1>", self.flip)
        self.draw()

    def draw(self):
        self.delete("all")
        col = self.accent if self.value else "#3a3a45"
        self.create_oval(1, 1, 23, 23, fill=col, outline=col)
        self.create_oval(19, 1, 41, 23, fill=col, outline=col)
        self.create_rectangle(12, 1, 30, 23, fill=col, outline=col)
        x = 30 if self.value else 12
        self.create_oval(x - 9, 3, x + 9, 21, fill="#ffffff", outline="#ffffff")

    def flip(self, e=None):
        self.value = not self.value
        self.draw()
        self.command(self.value)


class Slider(tk.Canvas):
    """Controle deslizante."""
    W, H = 220, 22

    def __init__(self, parent, lo, hi, res, value, command, accent, bg):
        super().__init__(parent, width=self.W, height=self.H, bg=bg, highlightthickness=0, bd=0,
                         cursor="hand2")
        self.lo, self.hi, self.res, self.command, self.accent = lo, hi, res, command, accent
        self.value = min(max(float(value), lo), hi)
        self.bind("<Button-1>", self.on)
        self.bind("<B1-Motion>", self.on)
        self.draw()

    def on(self, e):
        f = min(max((e.x - 10) / (self.W - 20), 0), 1)
        v = round(round((self.lo + f * (self.hi - self.lo)) / self.res) * self.res, 4)
        v = min(max(v, self.lo), self.hi)
        if v != self.value:
            self.value = v
            self.draw()
            self.command(v)

    def draw(self):
        self.delete("all")
        x = 10 + (self.value - self.lo) / (self.hi - self.lo) * (self.W - 20)
        self.create_line(10, 11, self.W - 10, 11, fill="#34343e", width=4, capstyle="round")
        self.create_line(10, 11, x, 11, fill=self.accent, width=4, capstyle="round")
        self.create_oval(x - 8, 3, x + 8, 19, fill="#ffffff", outline=self.accent, width=2)


class Chips(tk.Frame):
    """Botões de escolha (tipo abas)."""

    def __init__(self, parent, options, current, command, accent, bg, per_row=3):
        super().__init__(parent, bg=bg)
        self.accent, self.command, self.current, self.labels = accent, command, current, {}
        for i, (name, val) in enumerate(options.items()):
            lb = tk.Label(self, text=name, font=("Segoe UI", 9), padx=10, pady=4, cursor="hand2")
            lb.grid(row=i // per_row, column=i % per_row, padx=(0, 6), pady=(0, 6), sticky="w")
            lb.bind("<Button-1>", lambda e, v=val: self.pick(v))
            self.labels[val] = lb
        self.paint()

    def pick(self, v):
        self.current = v
        self.paint()
        self.command(v)

    def paint(self):
        for v, lb in self.labels.items():
            on = v == self.current
            lb.config(bg=self.accent if on else "#2a2a33", fg="#111114" if on else "#d6d6de")


def flat_button(parent, text, command, bg="#2a2a33", hover="#363641", fg=UI_TEXT):
    lb = tk.Label(parent, text=text, bg=bg, fg=fg, font=("Segoe UI", 9), padx=12, pady=5, cursor="hand2")
    lb.bind("<Button-1>", lambda e: command())
    lb.bind("<Enter>", lambda e: lb.config(bg=hover))
    lb.bind("<Leave>", lambda e: lb.config(bg=bg))
    return lb


class Widget:
    def __init__(self):
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass
        self.root = tk.Tk()
        self.root.overrideredirect(True)
        self.root.attributes("-topmost", True)
        self.root.config(bg=KEY)
        self.root.attributes("-transparentcolor", KEY)
        self.root.attributes("-alpha", CFG["alpha"])
        self.sw, self.sh = self.root.winfo_screenwidth(), self.root.winfo_screenheight()
        self.cx = CFG["cx"] if CFG["cx"] is not None else self.sw // 2
        self.y = CFG["y"]
        self.dock = CFG["dock"] if CFG.get("dock") in CORNERS else None
        self.wa = (None, 0.0)
        self.rd = Renderer()
        self.t, self.w, self.h = 1.0, 1, 1
        self.wx = self.wy = 0
        self.hits, self.press, self.dragging = [], None, False
        self.last_sig, self.last_track, self.dirty = None, None, True
        self.last_active = time.monotonic() + 3.0   # começa expandido uns segundos
        self.settings, self.photo = None, None
        self.ov = {}
        self.menu_win = None

        w, h = self.size_for(1.0)
        self.canvas = tk.Canvas(self.root, width=w, height=h, bg=KEY, highlightthickness=0, bd=0)
        self.canvas.pack()
        self.item = self.canvas.create_image(0, 0, anchor="nw")
        c = self.canvas
        c.bind("<ButtonPress-1>", self.on_press)
        c.bind("<B1-Motion>", self.on_motion)
        c.bind("<ButtonRelease-1>", self.on_release)
        c.bind("<MouseWheel>", self.on_wheel)
        c.bind("<Button-3>", self.on_menu)
        self.place(w, h)
        self.tick()

    # -- geometria
    def size_for(self, t):
        S = CFG["scale"]
        return (int((MINI_W + (FULL_W - MINI_W) * t) * S), int((MINI_H + (FULL_H - MINI_H) * t) * S))

    def area(self, fresh=False):
        """Área útil da tela (sem a barra de tarefas)."""
        now = time.monotonic()
        if fresh or self.wa[0] is None or now - self.wa[1] > 2.0:
            box = (0, 0, self.sw, self.sh)
            try:
                r = RECT()
                ctypes.windll.user32.SystemParametersInfoW(48, 0, ctypes.byref(r), 0)
                if r.r > r.l and r.b > r.t:
                    box = (r.l, r.t, r.r, r.b)
            except Exception:
                pass
            self.wa = (box, now)
        return self.wa[0]

    def pick_dock(self, nx, ny):
        l, t, r, b = self.area()
        d = {"left": nx - l, "right": r - (nx + self.w), "top": ny - t, "bottom": b - (ny + self.h)}
        name = min(d, key=d.get)
        return name if d[name] <= 22 else None

    def place(self, w, h):
        self.w, self.h = w, h
        l, t, r, b = self.area()
        d = self.dock
        x = l if d == "left" else (r - w if d == "right" else self.cx - w / 2)
        y = t if d == "top" else (b - h if d == "bottom" else self.y)
        self.wx = int(min(max(l, x), max(l, r - w)))
        self.wy = int(min(max(t, y), max(t, b - h)))
        self.root.geometry(f"{w}x{h}+{self.wx}+{self.wy}")

    # -- mouse
    def hit_at(self, x, y):
        for x0, y0, x1, y1, kind in self.hits:
            if x0 <= x <= x1 and y0 <= y <= y1:
                return (kind, x0, x1)
        return None

    def on_press(self, e):
        self.close_menu()
        self.dragging = False
        self.press = {"rx": e.x_root, "ry": e.y_root, "ox": e.x_root - self.wx,
                      "oy": e.y_root - self.wy, "hit": self.hit_at(e.x, e.y), "x": e.x}

    def on_motion(self, e):
        p = self.press
        if not p:
            return
        if not self.dragging and abs(e.x_root - p["rx"]) + abs(e.y_root - p["ry"]) > 5:
            self.dragging = True
        if self.dragging:
            nx, ny = e.x_root - p["ox"], e.y_root - p["oy"]
            self.cx, self.y = nx + self.w / 2, ny
            self.dock = self.pick_dock(nx, ny)
            self.dirty = True
            self.place(self.w, self.h)

    def on_release(self, e):
        p, self.press = self.press, None
        if self.dragging:
            self.dragging = False
            self.save()
        elif p and p["hit"]:
            self.act(p["hit"], p["x"])

    def act(self, hit, x):
        kind, x0, x1 = hit
        if kind == "seek":
            with lock:
                dur = state["dur"]
            if dur > 0:
                seek(min(max((x - x0) / (x1 - x0), 0), 1) * dur)
        elif kind == "gear":
            self.open_settings()
        elif kind == "mic":
            self.set_cfg("voice", not CFG["voice"])
        elif kind == "play":
            control("toggle")
        else:
            control(kind)

    def on_wheel(self, e):
        up = e.delta > 0
        press_key(VK_VOL_UP if up else VK_VOL_DOWN, 3)
        say("Volume +" if up else "Volume -", 1.0)

    def close_menu(self):
        if self.menu_win is not None:
            try:
                self.menu_win.destroy()
            except Exception:
                pass
            self.menu_win = None

    def on_menu(self, e):
        self.close_menu()
        items = [
            ("Configurações…", self.open_settings),
            ("Próximo tema", self.next_theme),
            (("Desligar" if CFG["lyric_overlay"] else "Ligar") + " letra nas laterais",
             lambda: self.set_cfg("lyric_overlay", not CFG["lyric_overlay"])),
            (("Desligar" if CFG["voice"] else "Ligar") + " comandos de voz",
             lambda: self.set_cfg("voice", not CFG["voice"])),
            None,
            ("Fechar", self.close),
        ]
        win = tk.Toplevel(self.root)
        win.overrideredirect(True)
        win.attributes("-topmost", True)
        win.configure(bg=UI_LINE)
        box = tk.Frame(win, bg=UI_CARD)
        box.pack(padx=1, pady=1)

        def run(fn):
            self.close_menu()
            fn()

        for it in items:
            if it is None:
                tk.Frame(box, bg=UI_LINE, height=1).pack(fill="x", padx=10, pady=3)
                continue
            text, fn = it
            lb = tk.Label(box, text=text, bg=UI_CARD, fg=UI_TEXT, font=("Segoe UI", 10), anchor="w",
                          padx=18, pady=7, cursor="hand2")
            lb.pack(fill="x")
            lb.bind("<Enter>", lambda ev, l=lb: l.config(bg="#2e2e38"))
            lb.bind("<Leave>", lambda ev, l=lb: l.config(bg=UI_CARD))
            lb.bind("<Button-1>", lambda ev, f=fn: run(f))
        win.update_idletasks()
        w, h = win.winfo_reqwidth(), win.winfo_reqheight()
        x = int(min(e.x_root, self.sw - w - 8))
        y = int(e.y_root if e.y_root + h < self.sh else e.y_root - h)
        win.geometry(f"+{x}+{y}")
        self.menu_win = win

        def watch():                       # fecha quando o mouse se afasta
            if self.menu_win is not win:
                return
            px, py = self.root.winfo_pointerxy()
            if not (x - 25 <= px <= x + w + 25 and y - 25 <= py <= y + h + 25):
                self.close_menu()
                return
            win.after(250, watch)

        win.after(800, watch)

    # -- config
    def set_cfg(self, key, val):
        CFG[key] = val
        if key == "alpha":
            self.root.attributes("-alpha", val)
        self.dirty = True
        self.save()

    def next_theme(self):
        i = THEMES.index(CFG["theme"]) if CFG["theme"] in THEMES else 0
        self.set_cfg("theme", THEMES[(i + 1) % len(THEMES)])

    def save(self):
        CFG["cx"], CFG["y"], CFG["dock"] = int(self.cx), int(self.y), self.dock
        try:
            with open(CONFIG, "w", encoding="utf-8") as f:
                json.dump(CFG, f)
        except Exception:
            pass

    def close(self):
        self.save()
        self.root.destroy()

    def preset(self, name):
        S = CFG["scale"]
        wf, hf = int(FULL_W * S), int(FULL_H * S)
        l, t, r, b = self.area(True)
        m = 20
        if name in ("tc", "tl", "tr"):
            self.dock, self.y = "top", t
            self.cx = {"tc": (l + r) / 2, "tl": l + wf / 2 + m, "tr": r - wf / 2 - m}[name]
        elif name in ("bl", "br"):
            self.dock, self.y = "bottom", b - hf
            self.cx = l + wf / 2 + m if name == "bl" else r - wf / 2 - m
        else:
            self.dock = "left" if name == "ml" else "right"
            self.y = (t + b) / 2 - hf / 2
            self.cx = l + wf / 2 if name == "ml" else r - wf / 2
        self.dirty = True
        self.save()

    # -- configurações
    def open_settings(self):
        if self.settings is not None:
            try:
                self.settings.lift()
                return
            except Exception:
                self.settings = None
        acc = "#%02x%02x%02x" % tuple(self.rd.accent())
        win = tk.Toplevel(self.root)
        win.title("MiniPlayer - Configurações")
        win.configure(bg=UI_BG)
        win.attributes("-topmost", True)
        win.resizable(False, False)
        win.protocol("WM_DELETE_WINDOW", self.close_settings)
        self.settings = win

        head = tk.Frame(win, bg=UI_BG)
        head.pack(fill="x", padx=24, pady=(18, 6))
        tk.Label(head, text="MiniPlayer", bg=UI_BG, fg=UI_TEXT, font=("Segoe UI Semibold", 17)).pack(side="left")
        tk.Label(head, text="   configurações", bg=UI_BG, fg=UI_DIM, font=("Segoe UI", 11)).pack(
            side="left", pady=(6, 0))
        tk.Frame(win, bg=acc, height=2, width=46).pack(anchor="w", padx=24, pady=(0, 6))
        body = tk.Frame(win, bg=UI_BG)
        body.pack(padx=14, pady=4)
        cols = [tk.Frame(body, bg=UI_BG) for _ in range(3)]
        for c in cols:
            c.pack(side="left", anchor="n", padx=8)

        def card(col, title):
            outer = tk.Frame(col, bg=UI_CARD, highlightbackground=UI_LINE, highlightthickness=1)
            outer.pack(fill="x", pady=(0, 12))
            tk.Label(outer, text=title, bg=UI_CARD, fg=acc, font=("Segoe UI Semibold", 9)).pack(
                anchor="w", padx=14, pady=(12, 4))
            inner = tk.Frame(outer, bg=UI_CARD)
            inner.pack(fill="x", padx=14, pady=(0, 12))
            return inner

        def label(p, text, pady=(8, 2)):
            tk.Label(p, text=text, bg=UI_CARD, fg=UI_TEXT, font=("Segoe UI", 9), justify="left").pack(
                anchor="w", pady=pady)

        def toggle(p, text, key):
            r = tk.Frame(p, bg=UI_CARD)
            r.pack(fill="x", pady=5)
            tk.Label(r, text=text, bg=UI_CARD, fg=UI_TEXT, font=("Segoe UI", 9), wraplength=150,
                     justify="left").pack(side="left")
            Toggle(r, CFG[key], lambda v: self.set_cfg(key, v), acc, UI_CARD).pack(side="right")

        def slider(p, text, key, lo, hi, res, fmt):
            r = tk.Frame(p, bg=UI_CARD)
            r.pack(fill="x", pady=(8, 0))
            tk.Label(r, text=text, bg=UI_CARD, fg=UI_TEXT, font=("Segoe UI", 9)).pack(side="left")
            val = tk.Label(r, text=fmt.format(CFG[key]), bg=UI_CARD, fg=UI_DIM, font=("Segoe UI", 9))
            val.pack(side="right")

            def on(v):
                val.config(text=fmt.format(v))
                self.set_cfg(key, v)

            Slider(p, lo, hi, res, CFG[key], on, acc, UI_CARD).pack(anchor="w", pady=(2, 2))

        def entry(p, text, key):
            label(p, text)
            e = tk.Entry(p, bg="#26262e", fg=UI_TEXT, insertbackground=UI_TEXT, relief="flat",
                         font=("Segoe UI", 10), highlightthickness=1, highlightbackground=UI_LINE,
                         highlightcolor=acc)
            e.insert(0, str(CFG[key]))
            e.pack(fill="x", ipady=4)
            e.bind("<KeyRelease>", lambda ev: self.set_cfg(key, e.get().strip()))

        def chips(p, text, key, options):
            label(p, text, (4, 4))
            Chips(p, options, CFG[key], lambda v: self.set_cfg(key, v), acc, UI_CARD).pack(anchor="w")

        # coluna 1
        c = card(cols[0], "APARÊNCIA")
        chips(c, "Tema", "theme", {"Capa do álbum": "capa", "Vidro": "vidro", "Neon": "neon",
                                   "Minimalista": "minimal", "Degradê": "degrade"})
        chips(c, "Efeito animado", "effect", {"Barrinhas": "barras", "Onda": "onda",
                                              "Pulso": "pulso", "Nenhum": "nenhum"})
        slider(c, "Tamanho", "scale", 0.5, 2.0, 0.05, "{:.2f}x")
        slider(c, "Transparência", "alpha", 0.4, 1.0, 0.02, "{:.0%}")
        toggle(c, "Cor automática (da capa)", "auto_color")
        flat_button(c, "Escolher cor fixa…", self.pick_color).pack(anchor="w", pady=(2, 0))

        # coluna 2
        c = card(cols[1], "PRÉ-VISUALIZAÇÃO")
        pc = tk.Canvas(c, width=220, height=118, bg=UI_CARD, highlightthickness=0, bd=0)
        pc.pack()
        pitem = pc.create_image(0, 0, anchor="nw")
        pref = {}

        def preview():
            if self.settings is not win:
                return
            try:
                pref["p"] = ImageTk.PhotoImage(self.render_preview())
                pc.itemconfig(pitem, image=pref["p"])
            except Exception:
                pass
            win.after(150, preview)

        preview()
        c = card(cols[1], "MODO MINI")
        toggle(c, "Encolher quando o mouse sair", "auto_mini")
        slider(c, "Tempo até encolher", "mini_delay", 0.5, 10, 0.5, "{:.1f}s")
        toggle(c, "Expandir quando a música mudar", "pop_on_change")
        toggle(c, "Mostrar a letra (precisa de internet)", "lyrics")
        c = card(cols[1], "POSIÇÃO")
        grid = tk.Frame(c, bg=UI_CARD)
        grid.pack(anchor="w")
        for i, (text, name) in enumerate([("Topo centro", "tc"), ("Topo esq.", "tl"), ("Topo dir.", "tr"),
                                          ("Baixo esq.", "bl"), ("Baixo dir.", "br"),
                                          ("Lado esq.", "ml"), ("Lado dir.", "mr")]):
            flat_button(grid, text, lambda n=name: self.preset(n)).grid(
                row=i // 3, column=i % 3, padx=(0, 6), pady=(0, 6))

        # coluna 3
        c = card(cols[2], "LETRA NAS LATERAIS")
        toggle(c, "Letra grande na tela (atual à direita, próxima à esquerda)", "lyric_overlay")
        slider(c, "Tamanho", "lyric_size", 24, 120, 2, "{:.0f}px")
        slider(c, "Altura na tela", "lyric_y", 10, 90, 1, "{:.0f}%")
        entry(c, "Fonte (arquivo .ttf)", "lyric_font")
        c = card(cols[2], "COMANDOS DE VOZ")
        toggle(c, "Ouvir comandos de voz", "voice")
        entry(c, "Palavra de ativação (opcional)", "wake")
        entry(c, "Idioma da voz", "voice_lang")
        slider(c, "Sensibilidade (menor = mais sensível)", "voice_thr", 100, 1500, 50, "{:.0f}")
        status = tk.Label(c, text="", bg=UI_CARD, fg=UI_DIM, font=("Segoe UI", 9), wraplength=220,
                          justify="left")
        status.pack(anchor="w", pady=(6, 0))

        foot = tk.Frame(win, bg=UI_BG)
        foot.pack(fill="x", padx=24, pady=(2, 16))
        tk.Label(foot, text="Fale: pula · volta · repete · pausa · toca · aumenta/abaixa o volume · mudo · aleatório",
                 bg=UI_BG, fg=UI_DIM, font=("Segoe UI", 9)).pack(side="left")
        flat_button(foot, "Fechar programa", self.close, bg="#5a2a2a", hover="#7a3636").pack(side="right")

        def refresh():
            if self.settings is not win:
                return
            if not CFG["voice"]:
                txt = "Microfone: desligado"
            elif VOICE["error"]:
                txt = "Microfone: " + VOICE["error"]
            else:
                txt = {"listening": "Microfone: ouvindo", "hearing": "Microfone: ouvindo você…",
                       "thinking": "Microfone: entendendo…"}.get(VOICE["state"], "Microfone: iniciando…")
            if CFG["voice"] and VOICE["last"]:
                txt += "\nÚltima frase: \u201c" + VOICE["last"] + "\u201d"
            status.config(text=txt)
            win.after(500, refresh)

        refresh()

    def render_preview(self):
        """Miniatura ao vivo do widget (expandido e mini) com as configurações atuais."""
        PS = 0.58
        saved, sdock = CFG["scale"], self.rd.dock
        CFG["scale"], self.rd.dock = PS, None
        try:
            st = {"has": True, "title": "Quase um segundo", "artist": "Gal Costa", "playing": True,
                  "shuffle": False, "dur": 244.0, "lyric": ""}
            now = time.monotonic()
            big, _ = self.rd.draw(int(FULL_W * PS), int(FULL_H * PS), 1.0, st, 82.0, None, now)
            small, _ = self.rd.draw(int(MINI_W * PS), int(MINI_H * PS), 0.0, st, 82.0, None, now)
        finally:
            CFG["scale"], self.rd.dock = saved, sdock
        bg = Image.new("RGB", (220, 118), hex_rgb(UI_CARD))
        for im, x, y in ((big, (220 - big.width) // 2, 0), (small, (220 - small.width) // 2, 94)):
            mask = ImageChops.difference(im, Image.new("RGB", im.size, KEY_RGB)).convert("L").point(
                lambda v: 255 if v else 0)
            bg.paste(im, (x, y), mask)
        return bg

    def close_settings(self):
        win, self.settings = self.settings, None
        if win is not None:
            win.destroy()
        self.save()

    def pick_color(self):
        c = colorchooser.askcolor(color=CFG["color"], parent=self.settings)
        if c and c[1]:
            CFG["auto_color"] = False
            self.set_cfg("color", c[1])

    # -- letra grande nas laterais da tela (cresce e diminui a cada linha)
    def overlay(self, key):
        o = self.ov.get(key)
        if o is None:
            win = tk.Toplevel(self.root)
            win.overrideredirect(True)
            win.attributes("-topmost", True)
            win.config(bg=KEY)
            win.attributes("-transparentcolor", KEY)
            cv = tk.Canvas(win, bg=KEY, highlightthickness=0, bd=0)
            cv.pack()
            item = cv.create_image(0, 0, anchor="nw")
            win.update_idletasks()
            click_through(win)
            win.withdraw()
            o = self.ov[key] = {"win": win, "cv": cv, "item": item, "photo": None, "img": None,
                                "text": "", "phase": "idle", "t0": 0.0, "last": None,
                                "cfg": None, "shown": False}
        return o

    def hide_overlay(self, o):
        if o["shown"]:
            o["win"].withdraw()
            o["shown"] = False

    def put(self, o, key, scale):
        img = o["img"]
        w, h = max(1, int(img.width * scale)), max(1, int(img.height * scale))
        if (w, h) != img.size:
            img = img.resize((w, h), Image.Resampling.BILINEAR)
        o["photo"] = ImageTk.PhotoImage(img)
        o["cv"].config(width=w, height=h)
        o["cv"].itemconfig(o["item"], image=o["photo"])
        x = 30 if key == "left" else self.sw - w - 30
        y = int(self.sh * CFG["lyric_y"] / 100 - h / 2)
        o["win"].geometry(f"{w}x{h}+{x}+{y}")

    def update_overlay(self, cur, nxt):
        """Retorna True enquanto alguma letra está animando."""
        on = CFG["lyric_overlay"] and CFG["lyrics"]
        size = int(CFG["lyric_size"])
        acc = self.rd.accent()
        outc = tuple(max(10, int(c * 0.22)) for c in acc)
        specs = {"right": (cur if on else "", size, ((255, 255, 255), acc, outc), "right", self.sw * 0.36),
                 "left": (nxt if on else "", max(14, size // 2),
                          ((218, 218, 228), (150, 150, 172), (14, 14, 20)), "left", self.sw * 0.26)}
        now, busy = time.monotonic(), False
        for key, (want, sz, fill, align, maxw) in specs.items():
            o = self.ov.get(key)
            if o is None:
                if not want:
                    continue
                o = self.overlay(key)
            cfgsig = (sz, int(CFG["lyric_y"]), acc, CFG.get("lyric_font"))
            if o["cfg"] != cfgsig:
                o["cfg"] = cfgsig
                if o["text"]:
                    o["img"] = render_text(o["text"], sz, fill, align, maxw)
                    o["last"] = None
            if o["phase"] != "out" and want != o["text"]:
                if o["text"]:
                    o["phase"], o["t0"] = "out", now          # a linha antiga diminui
                else:
                    o["text"], o["img"] = want, render_text(want, sz, fill, align, maxw)
                    o["phase"], o["t0"], o["last"] = "in", now, None
            scale = 1.0
            if o["phase"] == "out":
                p = (now - o["t0"]) / 0.12
                if p >= 1:
                    if want:
                        o["text"], o["img"] = want, render_text(want, sz, fill, align, maxw)
                        o["phase"], o["t0"], o["last"] = "in", now, None
                    else:
                        o["text"], o["img"], o["phase"] = "", None, "idle"
                        self.hide_overlay(o)
                        continue
                else:
                    scale = 1 - 0.35 * p
            if o["phase"] == "in":                             # a nova linha cresce
                p = min((now - o["t0"]) / 0.30, 1.0)
                scale = 0.55 + 0.45 * ease_out_back(p)
                if p >= 1:
                    o["phase"], scale = "idle", 1.0
            if o["img"] is not None:
                if not o["shown"]:
                    o["win"].deiconify()
                    o["shown"] = True
                sig = (round(scale, 3), cfgsig)
                if sig != o["last"]:
                    self.put(o, key, scale)
                    o["last"] = sig
            busy = busy or o["phase"] != "idle"
        return busy

    # -- loop principal
    def tick(self):
        now = time.monotonic()
        self.rd.sync_art()
        with lock:
            snap = dict(state)
            snap.pop("art", None)
            lyrics = snap.pop("lyrics", None)
            pos = current_pos()
        cur, nxt = lyric_near(lyrics, pos) if (CFG["lyrics"] and lyrics and snap["has"]) else ("", "")
        snap["lyric"] = cur
        ov_busy = self.update_overlay(cur, nxt)

        track = (snap["title"], snap["artist"], snap["art_id"])
        if track != self.last_track:
            if self.last_track is not None and CFG["pop_on_change"] and snap["has"]:
                self.last_active = max(self.last_active, now + 2.5)
            self.last_track, self.dirty = track, True

        px, py = self.root.winfo_pointerxy()
        if self.wx - 3 <= px <= self.wx + self.w + 3 and self.wy - 3 <= py <= self.wy + self.h + 3:
            self.last_active = max(self.last_active, now)
        vstate = VOICE["state"] if CFG["voice"] else "off"
        vmsg = VOICE["msg"] if now < VOICE["until"] else None
        if vstate in ("hearing", "thinking") or vmsg:
            self.last_active = max(self.last_active, now)

        expanded = (not CFG["auto_mini"]) or self.settings is not None or \
                   (now - self.last_active < CFG["mini_delay"])
        target = 1.0 if expanded else 0.0
        animating = abs(self.t - target) > 0.004
        self.t = self.t + (target - self.t) * 0.28 if animating else target

        status = vmsg or {"hearing": "Ouvindo…", "thinking": "Entendendo…"}.get(vstate)
        w, h = self.size_for(self.t)
        accent = self.rd.accent()
        sig = (w, h, snap["title"], snap["artist"], snap["art_id"], snap["playing"], snap["shuffle"],
               int(pos), status, CFG["voice"], vstate, accent, snap["lyric"], self.dock)
        mini_anim = self.t < 0.3 and snap["playing"]
        fx_anim = snap["playing"] and CFG["effect"] != "nenhum"
        if animating or self.dirty or sig != self.last_sig or mini_anim or fx_anim:
            self.rd.dock = self.dock
            img, hits = self.rd.draw(w, h, self.t, snap, pos, status, now)
            self.photo = ImageTk.PhotoImage(img)
            self.canvas.config(width=w, height=h)
            self.canvas.itemconfig(self.item, image=self.photo)
            self.place(w, h)
            self.hits, self.last_sig, self.dirty = hits, sig, False
        self.root.after(20 if (animating or ov_busy) else (70 if mini_anim else (90 if fx_anim else 100)), self.tick)


if __name__ == "__main__":
    threading.Thread(target=run_backend, daemon=True).start()
    threading.Thread(target=voice_worker, daemon=True).start()
    Widget().root.mainloop()
