#!/usr/bin/env python3
"""Render the 10-second 1080p30 Mallow 7-target deterministic ray-tracer showcase MP4
and a 10-frame contact sheet directly from real verified target outputs.

Usage:
  python3 render_video.py <verified_out_dir> <out.mp4> <contact_sheet.jpg>

Expects <verified_out_dir> (produced by run_demo.sh) to contain:
  frames_0ulp.rgba, frames_1ulp.rgba,
  x86.txt, arm64.txt, wasm.txt, ptx.txt, spv.txt, metal.txt, wgsl.txt, x86_1ulp.txt
"""
import math
import subprocess
import sys
from pathlib import Path

import cairo
import gi
import numpy as np

gi.require_version("Pango", "1.0")
gi.require_version("PangoCairo", "1.0")
from gi.repository import Pango, PangoCairo  # noqa: E402

W, H = 1920, 1080
FPS = 30
SRC_W, SRC_H = 640, 360
SPLIT_START = 195  # 6.50 s
CLOSING_START = 270  # 9.00 s

TARGETS = [
    ("x86",   "x86-64 ELF64",  "AMD Ryzen 9 9950X3D"),
    ("arm64", "ARM64 Mach-O",  "Apple M4 Pro"),
    ("wasm",  "Wasm32",        "Node / V8"),
    ("ptx",   "NVIDIA PTX",    "GeForce RTX 5070 Ti"),
    ("spv",   "Vulkan SPIR-V", "GeForce RTX 5070 Ti"),
    ("metal", "Apple Metal",   "Apple M4 Pro GPU"),
    ("wgsl",  "WebGPU WGSL",   "Naga -> Vulkan RTX 5070 Ti"),
]

# Palette (modern dark engineering HUD)
BG = (0.035, 0.047, 0.071)
CARD = (0.063, 0.082, 0.122)
CARD_DARK = (0.047, 0.063, 0.094)
BORDER = (0.145, 0.188, 0.255)
TEXT = (0.945, 0.961, 0.984)
MUTED = (0.580, 0.647, 0.745)
EMERALD = (0.063, 0.725, 0.506)
EMERALD_BG = (0.047, 0.200, 0.155)
CYAN = (0.220, 0.741, 0.973)
AMBER = (0.961, 0.620, 0.043)
RED = (0.937, 0.267, 0.267)
RED_BG = (0.250, 0.065, 0.075)


def load_hashes(path: Path):
    frames = []
    all_hash = ""
    for line in path.read_text().splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0] == "ALL":
            all_hash = parts[1]
        else:
            frames.append((parts[1], parts[2]))
    return frames, all_hash


def rrect(ctx: cairo.Context, x: float, y: float, w: float, h: float, r: float):
    ctx.new_sub_path()
    ctx.arc(x + w - r, y + r, r, -math.pi / 2, 0)
    ctx.arc(x + w - r, y + h - r, r, 0, math.pi / 2)
    ctx.arc(x + r, y + h - r, r, math.pi / 2, math.pi)
    ctx.arc(x + r, y + r, r, math.pi, 3 * math.pi / 2)
    ctx.close_path()


def draw_text(
    ctx: cairo.Context,
    text: str,
    x: float,
    y: float,
    font_desc: str,
    color: tuple,
    align: str = "left",
    max_w: float = 0,
):
    layout = PangoCairo.create_layout(ctx)
    layout.set_font_description(Pango.FontDescription(font_desc))
    layout.set_text(text, -1)
    if max_w > 0:
        layout.set_width(int(max_w * Pango.SCALE))
        layout.set_ellipsize(Pango.EllipsizeMode.END)
    tw, th = layout.get_pixel_size()
    dx = x
    if align == "right":
        dx = x - tw
    elif align == "center":
        dx = x - tw * 0.5
    ctx.save()
    ctx.set_source_rgba(*color)
    ctx.move_to(dx, y)
    PangoCairo.show_layout(ctx, layout)
    ctx.restore()
    return tw, th


def draw_pill(ctx: cairo.Context, x: float, y: float, w: float, h: float, fill, border, label: str, text_col, font="JetBrainsMono NF Bold 13"):
    layout = PangoCairo.create_layout(ctx)
    layout.set_font_description(Pango.FontDescription(font))
    layout.set_text(label, -1)
    tw, th = layout.get_pixel_size()
    rrect(ctx, x, y, w, h, h * 0.5)
    ctx.set_source_rgba(*fill)
    ctx.fill_preserve()
    ctx.set_source_rgba(*border)
    ctx.set_line_width(1.2)
    ctx.stroke()
    ctx.save()
    ctx.set_source_rgba(*text_col)
    ctx.move_to(x + (w - tw) * 0.5, y + (h - th) * 0.5)
    PangoCairo.show_layout(ctx, layout)
    ctx.restore()
    return th


def blit_rgba_frame(ctx: cairo.Context, rgba_hwc: np.ndarray, x: float, y: float, w: float, h: float, radius: float = 12.0):
    # Cairo ARGB32 on little-endian expects BGRA byte order.
    bgra = np.ascontiguousarray(rgba_hwc[:, :, [2, 1, 0, 3]])
    src = cairo.ImageSurface.create_for_data(bgra, cairo.FORMAT_ARGB32, SRC_W, SRC_H, SRC_W * 4)
    ctx.save()
    rrect(ctx, x, y, w, h, radius)
    ctx.clip()
    ctx.translate(x, y)
    ctx.scale(w / SRC_W, h / SRC_H)
    ctx.set_source_surface(src, 0, 0)
    ctx.get_source().set_filter(cairo.FILTER_BEST)
    ctx.paint()
    ctx.restore()


def render_lockstep_frame(
    ctx: cairo.Context,
    fr: int,
    n_frames: int,
    img_0: np.ndarray,
    hashes: dict,
):
    # Background
    ctx.set_source_rgb(*BG)
    ctx.paint()

    # Header bar
    ctx.set_source_rgb(*CARD)
    ctx.rectangle(0, 0, W, 78)
    ctx.fill()
    ctx.set_source_rgb(*BORDER)
    ctx.set_line_width(1.0)
    ctx.move_to(0, 78.5)
    ctx.line_to(W, 78.5)
    ctx.stroke()

    # Emerald indicator + Title
    ctx.set_source_rgb(*EMERALD)
    ctx.arc(46, 39, 7, 0, 2 * math.pi)
    ctx.fill()
    tw_brand, _ = draw_text(ctx, "MALLOW", 64, 24, "JetBrainsMono NF Bold 22", (*TEXT, 1.0))
    draw_text(ctx, "·  IEEE-754 f32  ·  BIT-EXACT PHYSICS + REFLECTIVE RAY TRACER", 64 + tw_brand + 18, 26, "Liberation Sans Bold 20", (*TEXT, 0.94))
    draw_text(ctx, "640x360 RGBA8  ·  --deny-unsafe  ·  LEAN-CERTIFIED", W - 36, 29, "JetBrainsMono NF Medium 15", (*CYAN, 0.95), align="right")

    # Main Left Viewport (16:9 exact: 1184 x 666)
    vx, vy, vw, vh = 36, 102, 1184, 666
    blit_rgba_frame(ctx, img_0, vx, vy, vw, vh, radius=12)
    rrect(ctx, vx, vy, vw, vh, 12)
    ctx.set_source_rgba(*CYAN, 0.35)
    ctx.set_line_width(1.6)
    ctx.stroke()

    # Subtle viewport badge top-left (dynamically sized to text width)
    badge_txt = "5 ELASTIC SPHERES  ·  1-BOUNCE MIRROR REFLECTION  ·  HARD SHADOWS"
    blayout = PangoCairo.create_layout(ctx)
    blayout.set_font_description(Pango.FontDescription("JetBrainsMono NF Bold 12"))
    blayout.set_text(badge_txt, -1)
    btw, bth = blayout.get_pixel_size()
    rrect(ctx, vx + 16, vy + 14, btw + 28, bth + 14, 8)
    ctx.set_source_rgba(0.035, 0.047, 0.071, 0.80)
    ctx.fill()
    draw_text(ctx, badge_txt, vx + 30, vy + 21, "JetBrainsMono NF Bold 12", (*TEXT, 0.94))

    # Bottom Telemetry Cards under Viewport (y = 788..1046)
    ty = 788
    th = 166
    cw = (vw - 32) / 3.0
    cum_px = (fr + 1) * SRC_W * SRC_H
    cum_bits = cum_px * 32

    cards = [
        ("SIMULATION FRAME", f"{fr + 1:03d} / {n_frames}", f"t = {fr / FPS:.2f} s   (4 physics substeps/frame)", TEXT),
        ("CUMULATIVE PIXELS VERIFIED", f"{cum_px:,}", f"{cum_bits:,} bits checked across 7 targets", CYAN),
        ("CROSS-TARGET DIVERGENCE", "0 BITS", "0 differing pixels  ·  0 ULP drift", EMERALD),
    ]
    for idx, (k, big, sub, col) in enumerate(cards):
        cx = vx + idx * (cw + 16)
        rrect(ctx, cx, ty, cw, th, 10)
        ctx.set_source_rgb(*CARD)
        ctx.fill_preserve()
        ctx.set_source_rgba(*(EMERALD if idx == 2 else BORDER), 0.7 if idx == 2 else 1.0)
        ctx.set_line_width(1.4 if idx == 2 else 1.0)
        ctx.stroke()
        draw_text(ctx, k, cx + 20, ty + 18, "JetBrainsMono NF Bold 13", (*MUTED, 1.0))
        draw_text(ctx, big, cx + 20, ty + 52, "JetBrainsMono NF Bold 36", (*col, 1.0))
        draw_text(ctx, sub, cx + 20, ty + 118, "Liberation Sans 14", (*MUTED, 0.95))

    # Bottom status strip + progress bar (y = 972..1046)
    sy, sh = 972, 74
    rrect(ctx, vx, sy, vw, sh, 10)
    ctx.set_source_rgb(*CARD)
    ctx.fill_preserve()
    ctx.set_source_rgb(*BORDER)
    ctx.set_line_width(1.0)
    ctx.stroke()
    status_txt = f"FRAME {fr + 1:03d}/{n_frames}  ·  0 DIFFERING PIXELS  ·  0 DIFFERING BITS  ·  0 ULP DRIFT"
    draw_text(ctx, status_txt, vx + 22, sy + 15, "JetBrainsMono NF Bold 13", (*EMERALD, 1.0))
    draw_text(ctx, "7 / 7 SILICON LOCKSTEP", vx + vw - 22, sy + 15, "JetBrainsMono NF Bold 13", (*TEXT, 0.92), align="right")

    # Progress track
    px0, py0, pw0, ph0 = vx + 22, sy + 48, vw - 44, 10
    rrect(ctx, px0, py0, pw0, ph0, 5)
    ctx.set_source_rgb(*CARD_DARK)
    ctx.fill()
    prog = (fr + 1) / float(n_frames)
    rrect(ctx, px0, py0, max(10, pw0 * prog), ph0, 5)
    ctx.set_source_rgb(*EMERALD)
    ctx.fill()

    # Right Live 7-Target Silicon HUD Panel (x = 1244, y = 102, w = 640, h = 944)
    hx, hy, hw, hh = 1244, 102, 640, 944
    rrect(ctx, hx, hy, hw, hh, 12)
    ctx.set_source_rgb(*CARD)
    ctx.fill_preserve()
    ctx.set_source_rgb(*BORDER)
    ctx.set_line_width(1.2)
    ctx.stroke()

    draw_text(ctx, "LIVE 7-TARGET SILICON PARITY", hx + 24, hy + 20, "JetBrainsMono NF Bold 18", (*TEXT, 1.0))
    draw_text(ctx, "Per-frame RGBA8 SHA-256 computed live on each target", hx + 24, hy + 48, "Liberation Sans 14", (*MUTED, 1.0))

    ctx.set_source_rgb(*BORDER)
    ctx.move_to(hx + 20, hy + 78)
    ctx.line_to(hx + hw - 20, hy + 78)
    ctx.stroke()

    row_y0 = hy + 94
    row_h = 100
    row_gap = 12
    for i, (key, title, hw_name) in enumerate(TARGETS):
        ry = row_y0 + i * (row_h + row_gap)
        rrect(ctx, hx + 20, ry, hw - 40, row_h, 10)
        ctx.set_source_rgb(*CARD_DARK)
        ctx.fill_preserve()
        ctx.set_source_rgba(*EMERALD, 0.30)
        ctx.set_line_width(1.0)
        ctx.stroke()

        fsha = hashes[key][fr][0]
        draw_text(ctx, title, hx + 36, ry + 14, "Liberation Sans Bold 18", (*TEXT, 1.0))
        draw_text(ctx, hw_name, hx + 36, ry + 40, "Liberation Sans 14", (*MUTED, 1.0))
        draw_text(ctx, f"SHA-256  {fsha[:20]}…", hx + 36, ry + 66, "JetBrainsMono NF Medium 15", (*CYAN, 0.96))
        draw_pill(ctx, hx + hw - 122, ry + 16, 86, 30, (*EMERALD_BG, 1.0), (*EMERALD, 0.9), "MATCH", (*EMERALD, 1.0))

    # Footer: physics state hash
    fy = hy + hh - 64
    ctx.set_source_rgb(*BORDER)
    ctx.move_to(hx + 20, fy - 10)
    ctx.line_to(hx + hw - 20, fy - 10)
    ctx.stroke()
    psha = hashes["x86"][fr][1]
    draw_text(ctx, "PHYSICS STATE SHA-256 (5 SPHERES · ALL 7 IDENTICAL)", hx + 24, fy, "JetBrainsMono NF Bold 11", (*MUTED, 1.0))
    draw_text(ctx, psha[:44] + "…", hx + 24, fy + 20, "JetBrainsMono NF Medium 14", (*EMERALD, 0.95))


def render_split_frame(
    ctx: cairo.Context,
    fr: int,
    n_frames: int,
    img_0: np.ndarray,
    img_1: np.ndarray,
    hashes: dict,
    hashes_1ulp: list,
):
    ctx.set_source_rgb(*BG)
    ctx.paint()

    # Header bar
    ctx.set_source_rgb(*CARD)
    ctx.rectangle(0, 0, W, 78)
    ctx.fill()
    ctx.set_source_rgb(*BORDER)
    ctx.set_line_width(1.0)
    ctx.move_to(0, 78.5)
    ctx.line_to(W, 78.5)
    ctx.stroke()

    ctx.set_source_rgb(*AMBER)
    ctx.arc(46, 39, 7, 0, 2 * math.pi)
    ctx.fill()
    tw_hdr, _ = draw_text(ctx, "WHY 1 ULP MATTERS", 64, 24, "JetBrainsMono NF Bold 21", (*AMBER, 1.0))
    draw_text(ctx, "·  SAME MALLOW KERNEL  ·  SPHERE 0 x0: 0xBFC2C0CC vs 0xBFC2C0CD (+1 BIT)", 64 + tw_hdr + 20, 27, "Liberation Sans Bold 17", (*TEXT, 0.94))
    draw_text(ctx, f"FRAME {fr + 1:03d} / {n_frames}  ·  t = {fr / FPS:.2f} s", W - 36, 28, "JetBrainsMono NF Bold 15", (*CYAN, 1.0), align="right")

    # Side-by-side 16:9 viewports (908 x 511 each)
    pw, ph = 908, 511
    lx, rx = 36, 976
    top_y = 104
    vp_y = 158

    # Left label bar
    rrect(ctx, lx, top_y, pw, 44, 8)
    ctx.set_source_rgb(*CARD)
    ctx.fill_preserve()
    ctx.set_source_rgba(*EMERALD, 0.65)
    ctx.set_line_width(1.4)
    ctx.stroke()
    draw_text(ctx, "MALLOW LOCKSTEP (0 ULP)", lx + 18, top_y + 11, "JetBrainsMono NF Bold 18", (*EMERALD, 1.0))
    draw_pill(ctx, lx + pw - 236, top_y + 7, 220, 30, (*EMERALD_BG, 1.0), (*EMERALD, 0.9), "ALL 7 TARGETS MATCH", (*EMERALD, 1.0), font="JetBrainsMono NF Bold 12")

    # Right label bar
    rrect(ctx, rx, top_y, pw, 44, 8)
    ctx.set_source_rgb(*CARD)
    ctx.fill_preserve()
    ctx.set_source_rgba(*RED, 0.75)
    ctx.set_line_width(1.4)
    ctx.stroke()
    draw_text(ctx, "+1 ULP ON FRAME 0  (+1.19×10⁻⁷ m)", rx + 18, top_y + 11, "JetBrainsMono NF Bold 18", (*AMBER, 1.0))
    draw_pill(ctx, rx + pw - 184, top_y + 7, 168, 30, (*RED_BG, 1.0), (*RED, 0.95), "CHAOS DIVERGED", (*RED, 1.0), font="JetBrainsMono NF Bold 12")

    # Blit both frames
    blit_rgba_frame(ctx, img_0, lx, vp_y, pw, ph, radius=10)
    rrect(ctx, lx, vp_y, pw, ph, 10)
    ctx.set_source_rgba(*EMERALD, 0.7)
    ctx.set_line_width(2.0)
    ctx.stroke()

    blit_rgba_frame(ctx, img_1, rx, vp_y, pw, ph, radius=10)
    rrect(ctx, rx, vp_y, pw, ph, 10)
    ctx.set_source_rgba(*RED, 0.75)
    ctx.set_line_width(2.0)
    ctx.stroke()

    # Compute exact live pixel divergence between img_0 and img_1
    diff_mask = np.any(img_0 != img_1, axis=2)
    diff_count = int(diff_mask.sum())
    diff_pct = 100.0 * diff_count / float(SRC_W * SRC_H)
    sha0 = hashes["x86"][fr][0]
    sha1 = hashes_1ulp[fr][0]

    # Telemetry cards under each pane (y = 686..854)
    cy, ch = 686, 168
    rrect(ctx, lx, cy, pw, ch, 10)
    ctx.set_source_rgb(*CARD)
    ctx.fill_preserve()
    ctx.set_source_rgba(*EMERALD, 0.5)
    ctx.set_line_width(1.2)
    ctx.stroke()
    draw_text(ctx, "FRAME SHA-256  (IDENTICAL ON ALL 7 SILICON TARGETS)", lx + 22, cy + 16, "JetBrainsMono NF Bold 13", (*MUTED, 1.0))
    draw_text(ctx, sha0[:44] + "…", lx + 22, cy + 44, "JetBrainsMono NF Bold 19", (*EMERALD, 1.0))
    draw_text(ctx, "x86-64 · ARM64 · Wasm32 · PTX · SPIR-V · Metal · WGSL", lx + 22, cy + 86, "Liberation Sans Bold 16", (*TEXT, 0.9))
    draw_text(ctx, "0 differing pixels  ·  0 differing bits  ·  0 ULP drift", lx + 22, cy + 122, "JetBrainsMono NF Bold 15", (*CYAN, 1.0))

    rrect(ctx, rx, cy, pw, ch, 10)
    ctx.set_source_rgb(*CARD)
    ctx.fill_preserve()
    ctx.set_source_rgba(*RED, 0.55)
    ctx.set_line_width(1.2)
    ctx.stroke()
    draw_text(ctx, "FRAME SHA-256  (+1 ULP PERTURBED RUN — DIVERGED)", rx + 22, cy + 16, "JetBrainsMono NF Bold 13", (*MUTED, 1.0))
    draw_text(ctx, sha1[:44] + "…", rx + 22, cy + 44, "JetBrainsMono NF Bold 19", (*RED, 1.0))
    draw_text(ctx, f"{diff_pct:5.2f}% PIXELS DIFFERENT", rx + 22, cy + 84, "JetBrainsMono NF Bold 22", (*AMBER, 1.0))
    draw_text(ctx, f"{diff_count:,} / {SRC_W * SRC_H:,} px", rx + pw - 22, cy + 90, "JetBrainsMono NF Medium 16", (*MUTED, 1.0), align="right")

    # Red divergence bar
    bx0, by0, bw0, bh0 = rx + 22, cy + 132, pw - 44, 14
    rrect(ctx, bx0, by0, bw0, bh0, 7)
    ctx.set_source_rgb(*CARD_DARK)
    ctx.fill()
    bar_frac = min(1.0, diff_pct / 25.0)
    rrect(ctx, bx0, by0, max(14, bw0 * bar_frac), bh0, 7)
    ctx.set_source_rgb(*RED)
    ctx.fill()

    # Bottom Banner (y = 874..1046)
    by, bh = 874, 172
    rrect(ctx, 36, by, W - 72, bh, 12)
    if fr >= CLOSING_START:
        alpha = min(1.0, (fr - CLOSING_START + 1) / 6.0)
        ctx.set_source_rgba(0.055, 0.115, 0.110, 0.96)
        ctx.fill_preserve()
        ctx.set_source_rgba(*EMERALD, 0.85 * alpha + 0.15)
        ctx.set_line_width(2.2)
        ctx.stroke()
        draw_text(ctx, "PIXEL-FOR-PIXEL  ·  BIT-EXACT  ·  ALL 7 TARGETS", W * 0.5, by + 30, "JetBrainsMono NF Bold 40", (*TEXT, alpha), align="center")
        draw_text(
            ctx,
            "x86-64 ELF64  ·  ARM64 Mach-O  ·  Wasm32  ·  NVIDIA PTX  ·  Vulkan SPIR-V  ·  Apple Metal  ·  WebGPU WGSL",
            W * 0.5,
            by + 96,
            "Liberation Sans Bold 19",
            (*EMERALD, alpha),
            align="center",
        )
        draw_text(
            ctx,
            f"300 frames  ·  {n_frames * SRC_W * SRC_H:,} pixels  ·  {n_frames * SRC_W * SRC_H * 4:,} bytes  ·  0 differing bits",
            W * 0.5,
            by + 130,
            "JetBrainsMono NF Medium 16",
            (*CYAN, alpha),
            align="center",
        )
    else:
        ctx.set_source_rgb(*CARD)
        ctx.fill_preserve()
        ctx.set_source_rgb(*BORDER)
        ctx.set_line_width(1.2)
        ctx.stroke()
        draw_text(
            ctx,
            "1 BIT OF IEEE-754 DRIFT ON FRAME 0   →   UNRECOGNIZABLE TRAJECTORIES BY FRAME 195",
            W * 0.5,
            by + 36,
            "JetBrainsMono NF Bold 25",
            (*TEXT, 1.0),
            align="center",
        )
        draw_text(
            ctx,
            "Without strict IEEE-754 determinism (no FMA contraction, no approximate OpFDiv), GPU shader compilers silently diverge.",
            W * 0.5,
            by + 86,
            "Liberation Sans 19",
            (*MUTED, 1.0),
            align="center",
        )
        draw_text(
            ctx,
            "Mallow keeps physics & ray tracing bit-identical across every CPU and GPU target.",
            W * 0.5,
            by + 122,
            "Liberation Sans Bold 19",
            (*EMERALD, 1.0),
            align="center",
        )


def main():
    if len(sys.argv) < 4:
        print(f"Usage: {sys.argv[0]} <verified_out_dir> <out.mp4> <contact_sheet.jpg>", file=sys.stderr)
        sys.exit(1)

    out_dir = Path(sys.argv[1])
    mp4_path = Path(sys.argv[2])
    sheet_path = Path(sys.argv[3])
    mp4_path.parent.mkdir(parents=True, exist_ok=True)
    sheet_path.parent.mkdir(parents=True, exist_ok=True)

    hashes = {}
    all_hashes = set()
    for key, _, _ in TARGETS:
        fhashes, ahash = load_hashes(out_dir / f"{key}.txt")
        hashes[key] = fhashes
        all_hashes.add(ahash)
    assert len(all_hashes) == 1, f"Targets did not match! {all_hashes}"
    hashes_1ulp, _ = load_hashes(out_dir / "x86_1ulp.txt")

    n_frames = len(hashes["x86"])
    frames_0 = np.fromfile(out_dir / "frames_0ulp.rgba", dtype=np.uint8).reshape(n_frames, SRC_H, SRC_W, 4)
    frames_1 = np.fromfile(out_dir / "frames_1ulp.rgba", dtype=np.uint8).reshape(n_frames, SRC_H, SRC_W, 4)

    ffmpeg_cmd = [
        "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
        "-f", "rawvideo", "-pix_fmt", "bgra", "-s", f"{W}x{H}", "-r", str(FPS),
        "-i", "-",
        "-c:v", "libx264", "-preset", "medium", "-crf", "16",
        "-pix_fmt", "yuv420p", "-movflags", "+faststart", "-an",
        str(mp4_path),
    ]
    proc = subprocess.Popen(ffmpeg_cmd, stdin=subprocess.PIPE)

    # 10 representative timestamps for the contact sheet (5 lockstep + 5 split/closing)
    sheet_frames = [0, 45, 95, 145, 190, 198, 222, 248, 276, 299]
    sheet_map = {fr: idx for idx, fr in enumerate(sheet_frames)}
    tw, th = 640, 360
    sheet_surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, tw * 5, th * 2)
    sheet_ctx = cairo.Context(sheet_surf)

    surf = cairo.ImageSurface(cairo.FORMAT_ARGB32, W, H)
    ctx = cairo.Context(surf)

    for fr in range(n_frames):
        if fr < SPLIT_START:
            render_lockstep_frame(ctx, fr, n_frames, frames_0[fr], hashes)
        else:
            render_split_frame(ctx, fr, n_frames, frames_0[fr], frames_1[fr], hashes, hashes_1ulp)
        surf.flush()
        proc.stdin.write(surf.get_data())

        if fr in sheet_map:
            slot = sheet_map[fr]
            col, row = slot % 5, slot // 5
            sheet_ctx.save()
            sheet_ctx.translate(col * tw, row * th)
            sheet_ctx.scale(tw / W, th / H)
            sheet_ctx.set_source_surface(surf, 0, 0)
            sheet_ctx.get_source().set_filter(cairo.FILTER_BEST)
            sheet_ctx.paint()
            sheet_ctx.restore()

    proc.stdin.close()
    rc = proc.wait()
    if rc != 0:
        raise RuntimeError(f"ffmpeg exited with {rc}")

    # Write contact sheet JPG via ffmpeg from PNG buffer (clean, crisp JPEG quality)
    tmp_png = sheet_path.with_suffix(".tmp.png")
    sheet_surf.write_to_png(str(tmp_png))
    subprocess.run(
        ["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-i", str(tmp_png), "-q:v", "2", str(sheet_path)],
        check=True,
    )
    tmp_png.unlink(missing_ok=True)
    print(f"Rendered {n_frames} frames ({n_frames/FPS:.2f}s) -> {mp4_path}")
    print(f"Rendered 10-frame contact sheet -> {sheet_path}")


if __name__ == "__main__":
    main()
