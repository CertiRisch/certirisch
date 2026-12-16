#!/usr/bin/env python3
"""ADR 0070 U2r: generate the REPL banner's text assets from assets/certirisch-avatar.png.

Run by hand when the avatar changes (needs Pillow); the tool itself only prints the stored text, with no image
library at run time. Writes, under Tool/assets/:

- banner-halfblock.txt: 12 lines (24 columns) of 24-bit-colour half blocks (U+2580/U+2584 with foreground and background
  colours; transparent pixels keep the terminal's background), for terminals with COLORTERM=truecolor/24bit;
- banner-png.b64: a 160-px square PNG, base64, for kitty's graphics protocol and iTerm2's inline images;
- banner.sixel: a sixel stream (at most 255 colours) for sixel terminals;
- banner-logo-png.b64 and banner-logo.sixel: the same two from the full logo (assets/certirisch-logo-1024.png), for
  image-protocol terminals with CERTIRISCH_BANNER=full (an experiment; the avatar stays the default).

Each file starts with one header line naming the avatar's sha256, which Test/Adr70Banner.lean compares with the
committed avatar; the header line is not printed.

    python3 scripts/make_banner.py           # write the assets
    python3 scripts/make_banner.py --check   # regenerate in memory and compare with the stored assets
"""
import base64
import hashlib
import io
import sys
from pathlib import Path

from PIL import Image

ROOT = Path(__file__).resolve().parent.parent
AVATAR = ROOT / "assets" / "certirisch-avatar.png"
OUT = ROOT / "Tool" / "assets"
COLS = 24  # half-block width in columns (= pixels); 12 rows
PNG_PX = 160
SIXEL_PX = 160
ESC = "\x1b"


def header(sha: str) -> str:
    return f"certirisch-banner avatar-sha256={sha}\n"


def halfblock(im: Image.Image) -> str:
    small = im.resize((COLS, COLS), Image.LANCZOS)
    px = small.load()
    lines = []
    for y in range(0, COLS, 2):
        cells = []
        for x in range(COLS):
            top, bot = px[x, y], px[x, y + 1]
            t_on, b_on = top[3] >= 128, bot[3] >= 128
            if t_on and b_on:
                cells.append(f"{ESC}[38;2;{top[0]};{top[1]};{top[2]}m{ESC}[48;2;{bot[0]};{bot[1]};{bot[2]}m▀")
            elif t_on:
                cells.append(f"{ESC}[49m{ESC}[38;2;{top[0]};{top[1]};{top[2]}m▀")
            elif b_on:
                cells.append(f"{ESC}[49m{ESC}[38;2;{bot[0]};{bot[1]};{bot[2]}m▄")
            else:
                cells.append(f"{ESC}[0m ")
        lines.append("".join(cells) + f"{ESC}[0m")
    return "\n".join(lines) + "\n"


def png_b64(im: Image.Image) -> str:
    small = im.resize((PNG_PX, PNG_PX), Image.LANCZOS)
    buf = io.BytesIO()
    small.save(buf, format="PNG", optimize=True)
    return base64.b64encode(buf.getvalue()).decode("ascii") + "\n"


PIMG_PX = 960


def pimg(im: Image.Image, px: int = PIMG_PX) -> str:
    """A palette image: "W H N", then the palette (r,g,b in percent, ';'-separated), then the pixel indices as base64
    (one byte per pixel, row by row; 255 is transparent)."""
    big = im.resize((px, px), Image.LANCZOS)
    alpha = big.getchannel("A")
    pal_img = big.convert("RGB").quantize(colors=255, method=Image.MEDIANCUT, dither=Image.NONE)
    pal = pal_img.getpalette()[: 3 * 255]
    idx = bytearray(pal_img.tobytes())
    a = alpha.tobytes()
    for i in range(len(idx)):
        if a[i] < 128:
            idx[i] = 255
    n = len(pal) // 3
    pal_txt = ";".join(f"{pal[3*i]*100//255},{pal[3*i+1]*100//255},{pal[3*i+2]*100//255}" for i in range(n))
    return f"{px} {px} {n}\n{pal_txt}\n{base64.b64encode(bytes(idx)).decode('ascii')}\n"


def sixel(im: Image.Image, px: int = SIXEL_PX) -> str:
    small = im.resize((px, px), Image.LANCZOS)
    alpha = small.getchannel("A")
    pal_img = small.convert("RGB").quantize(colors=255, method=Image.MEDIANCUT, dither=Image.NONE)
    pal = pal_img.getpalette()[: 3 * 255]
    idx = pal_img.load()
    a = alpha.load()
    w, h = pal_img.size
    out = [f"{ESC}P0;1;0q\"1;1;{w};{h}"]  # P2=1: transparent where no colour is drawn
    for i in range(len(pal) // 3):
        r, g, b = pal[3 * i: 3 * i + 3]
        out.append(f"#{i};2;{r * 100 // 255};{g * 100 // 255};{b * 100 // 255}")
    for band in range(0, h, 6):
        colours = sorted({idx[x, y] for y in range(band, min(band + 6, h)) for x in range(w) if a[x, y] >= 128})
        first = True
        for c in colours:
            row = []
            for x in range(w):
                bits = 0
                for k in range(6):
                    y = band + k
                    if y < h and a[x, y] >= 128 and idx[x, y] == c:
                        bits |= 1 << k
                row.append(chr(63 + bits))
            # run-length encode
            s, i = [], 0
            while i < len(row):
                j = i
                while j < len(row) and row[j] == row[i]:
                    j += 1
                n = j - i
                s.append(f"!{n}{row[i]}" if n > 3 else row[i] * n)
                i = j
            out.append(("" if first else "$") + f"#{c}" + "".join(s))
            first = False
        out.append("-")
    out.append(f"{ESC}\\")
    return "".join(out) + "\n"


LOGO = ROOT / "assets" / "certirisch-logo-1024.png"


def generate() -> dict:
    data = AVATAR.read_bytes()
    sha = hashlib.sha256(data).hexdigest()
    im = Image.open(io.BytesIO(data)).convert("RGBA")
    h = header(sha)
    # the full logo, for image-protocol terminals, as an experiment (CERTIRISCH_BANNER=full; the lead, 2026-12-16)
    ldata = LOGO.read_bytes()
    lim = Image.open(io.BytesIO(ldata)).convert("RGBA")
    lh = f"certirisch-banner logo-sha256={hashlib.sha256(ldata).hexdigest()}\n"
    return {
        "banner-halfblock.txt": h + halfblock(im),
        "banner-png.b64": h + png_b64(im),
        "banner.sixel": h + sixel(im),
        "banner-logo-png.b64": lh + png_b64(lim),
        "banner-logo.sixel": lh + sixel(lim),
        # palette images for sixel at draw time: the tool scales them to exactly 12 rows of the terminal's cell
        # height and encodes the sixel itself (the lead, 2026-12-16)
        "banner-avatar.pimg": h + pimg(im),
        "banner-logo.pimg": lh + pimg(lim),
    }


def main() -> int:
    files = generate()
    if "--check" in sys.argv[1:]:
        bad = [n for n, t in files.items() if (OUT / n).read_text(encoding="utf-8") != t]
        for n in bad:
            print(f"differs: Tool/assets/{n}")
        print("banner assets match" if not bad else "banner assets are stale: run scripts/make_banner.py")
        return 1 if bad else 0
    OUT.mkdir(parents=True, exist_ok=True)
    for n, t in files.items():
        (OUT / n).write_text(t, encoding="utf-8")
        print(f"wrote Tool/assets/{n} ({len(t.encode('utf-8'))} bytes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
