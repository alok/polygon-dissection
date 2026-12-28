#!/usr/bin/env python3
"""Export verified exact geometric data for the Regular Polygon Dissection Atlas.

Reads exact coordinate files from the parent repository (Apache-2.0) and writes
compact, lazy-loadable JSON files into site/data/geometry/. Each JSON stores:
  - outer: regular n-gon boundary vertices (unit circumradius, oriented nicely)
  - prototype: list of simple polygons (merged by collinear/shared-edge cancellation
    where applicable, or exact cells) representing Part 0
  - components: component group ID for each prototype polygon (both closed/vertex
    connectivity and edge/interior connectivity)
  - motions: exact rigid isometries [deg, reflect, tx, ty, formula_en, formula_zh]
    mapping prototype -> Part i (z' = R(deg) * (conj(z) if reflect else z) + (tx, ty))
  - metrics: verified counts (cells, edge_components, closed_components, vertices)
"""
from __future__ import annotations

import json
import math
import re
from collections import defaultdict
from pathlib import Path

SITE_DIR = Path(__file__).resolve().parent.parent
REPO_DIR = SITE_DIR.parent
OUT_DIR = SITE_DIR / "data" / "geometry"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def r6(x: float) -> float:
    return round(float(x), 6)


def poly_area(pts: list[tuple[float, float]]) -> float:
    a = 0.0
    n = len(pts)
    for i in range(n):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % n]
        a += x1 * y2 - x2 * y1
    return 0.5 * a


def ensure_ccw(pts: list[tuple[float, float]]) -> list[tuple[float, float]]:
    return pts if poly_area(pts) >= 0 else list(reversed(pts))


def simplify_collinear(pts: list[tuple[float, float]], eps: float = 1e-7) -> list[tuple[float, float]]:
    if len(pts) <= 3:
        return pts
    out = list(pts)
    changed = True
    while changed and len(out) > 3:
        changed = False
        nxt = []
        m = len(out)
        for i in range(m):
            a = out[(i - 1) % m]
            b = out[i]
            c = out[(i + 1) % m]
            dx1, dy1 = b[0] - a[0], b[1] - a[1]
            dx2, dy2 = c[0] - b[0], c[1] - b[1]
            l1, l2 = math.hypot(dx1, dy1), math.hypot(dx2, dy2)
            if l1 < eps or l2 < eps:
                changed = True
                continue
            cross = abs(dx1 * dy2 - dy1 * dx2) / (l1 * l2)
            dot = (dx1 * dx2 + dy1 * dy2) / (l1 * l2)
            if cross < 1e-6 and dot > 0:
                changed = True
                continue
            nxt.append(b)
        out = nxt
    return out


def merge_cells_to_contours(cells: list[list[tuple[float, float]]], tol: float = 1e-6) -> tuple[list[list[tuple[float, float]]], bool]:
    """Merge adjacent polygons along shared collinear edges into clean simple boundary loops.
    Returns (loops, has_holes). If any loop is clockwise (a hole), falls back to raw simple cells
    for rendering fidelity while reporting has_holes=True.
    """
    verts: list[tuple[float, float]] = []
    vmap: dict[tuple[int, int], int] = {}
    scale = round(1.0 / tol)

    def get_vid(pt: tuple[float, float]) -> int:
        k = (round(pt[0] * scale), round(pt[1] * scale))
        if k not in vmap:
            # Check neighbors in 3x3 grid for robustness
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    nk = (k[0] + dx, k[1] + dy)
                    if nk in vmap:
                        vx, vy = verts[vmap[nk]]
                        if math.hypot(vx - pt[0], vy - pt[1]) < tol * 2:
                            return vmap[nk]
            vmap[k] = len(verts)
            verts.append(pt)
        return vmap[k]

    indexed = []
    for raw in cells:
        p = ensure_ccw(raw)
        ids = [get_vid(pt) for pt in p]
        # Remove consecutive duplicates
        clean = [ids[i] for i in range(len(ids)) if ids[i] != ids[(i + 1) % len(ids)]]
        if len(clean) >= 3:
            indexed.append(clean)

    # Split edges at any vertex lying on the segment, then cancel opposite directed edges
    boundary: dict[tuple[int, int], tuple[int, int]] = {}
    for poly in indexed:
        m = len(poly)
        for i in range(m):
            a, b = poly[i], poly[(i + 1) % m]
            ax, ay = verts[a]
            bx, by = verts[b]
            dx, dy = bx - ax, by - ay
            l2 = dx * dx + dy * dy
            elen = math.sqrt(l2)
            if elen < 1e-9:
                continue
            pts_on = [(0.0, a), (1.0, b)]
            for vid, (ux, uy) in enumerate(verts):
                if vid == a or vid == b:
                    continue
                s = ((ux - ax) * dx + (uy - ay) * dy) / l2
                if 1e-7 < s < 1.0 - 1e-7:
                    perp = abs((ux - ax) * dy - (uy - ay) * dx) / elen
                    if perp < 1e-5:
                        pts_on.append((s, vid))
            pts_on.sort(key=lambda t: t[0])
            for j in range(1, len(pts_on)):
                u, w = pts_on[j - 1][1], pts_on[j][1]
                if u == w:
                    continue
                if (w, u) in boundary:
                    del boundary[(w, u)]
                else:
                    boundary[(u, w)] = (u, w)

    # Trace closed loops (choosing sharpest right-turn / minimal exterior turn for clean simple contours)
    adj: dict[int, list[int]] = defaultdict(list)
    for u, w in boundary:
        adj[u].append(w)

    unused = set(boundary.keys())
    loops: list[list[tuple[float, float]]] = []
    while unused:
        u0, w0 = min(unused)
        unused.remove((u0, w0))
        loop = [u0, w0]
        prev, cur = u0, w0
        guard = 0
        while cur != u0 and guard < len(boundary) + 5:
            guard += 1
            cands = [nxt for nxt in adj[cur] if (cur, nxt) in unused]
            if not cands:
                break
            if len(cands) == 1:
                nxt = cands[0]
            else:
                # Incoming vector cur -> prev
                in_ang = math.atan2(verts[prev][1] - verts[cur][1], verts[prev][0] - verts[cur][0])
                def turn_key(cand: int) -> float:
                    out_ang = math.atan2(verts[cand][1] - verts[cur][1], verts[cand][0] - verts[cur][0])
                    diff = (in_ang - out_ang) % (2 * math.pi)
                    return diff if diff > 1e-9 else 2 * math.pi
                nxt = min(cands, key=turn_key)
            unused.remove((cur, nxt))
            prev, cur = cur, nxt
            if cur != u0:
                loop.append(cur)
        pts = simplify_collinear([verts[i] for i in loop])
        if len(pts) >= 3 and abs(poly_area(pts)) > 1e-9:
            loops.append(pts)
    has_holes = any(poly_area(p) < -1e-9 for p in loops)
    raw_sum = sum(abs(poly_area(c)) for c in cells)
    signed_sum = sum(poly_area(p) for p in loops)
    if has_holes or abs(signed_sum - raw_sum) / max(raw_sum, 1e-12) > 1e-4:
        return [ensure_ccw(c) for c in cells], has_holes
    return loops, False


def compute_components(polys: list[list[tuple[float, float]]]) -> tuple[list[int], list[int]]:
    """Return (closed_comp_ids, edge_comp_ids) for each polygon."""
    n = len(polys)
    pv = list(range(n))
    pe = list(range(n))

    def find(p: list[int], i: int) -> int:
        while p[i] != i:
            p[i] = p[p[i]]
            i = p[i]
        return i

    def union(p: list[int], i: int, j: int) -> None:
        ri, rj = find(p, i), find(p, j)
        if ri != rj:
            p[ri] = rj

    vmap: dict[tuple[int, int], list[int]] = defaultdict(list)
    for idx, poly in enumerate(polys):
        for x, y in poly:
            vmap[(round(x * 1e4), round(y * 1e4))].append(idx)
    for lst in vmap.values():
        for j in range(1, len(lst)):
            union(pv, lst[0], lst[j])

    lines: dict[tuple[int, int, int], list[tuple[float, float, int]]] = defaultdict(list)
    for idx, poly in enumerate(polys):
        m = len(poly)
        for k in range(m):
            a, b = poly[k], poly[(k + 1) % m]
            dx, dy = b[0] - a[0], b[1] - a[1]
            L = math.hypot(dx, dy)
            if L < 1e-8:
                continue
            ux, uy = dx / L, dy / L
            if ux < -1e-6 or (abs(ux) <= 1e-6 and uy < 0):
                ux, uy = -ux, -uy
            nx, ny = -uy, ux
            d = nx * a[0] + ny * a[1]
            t1, t2 = ux * a[0] + uy * a[1], ux * b[0] + uy * b[1]
            if t1 > t2:
                t1, t2 = t2, t1
            lines[(round(nx * 1e4), round(ny * 1e4), round(d * 1e4))].append((t1, t2, idx))

    for segs in lines.values():
        segs.sort()
        for i in range(len(segs)):
            t1, t2, i1 = segs[i]
            for j in range(i + 1, len(segs)):
                s1, s2, i2 = segs[j]
                if s1 >= t2 - 1e-5:
                    if s1 <= t2 + 1e-5:
                        union(pv, i1, i2)
                    break
                if min(t2, s2) - max(t1, s1) > 1e-5:
                    union(pe, i1, i2)
                    union(pv, i1, i2)

    def normalize_ids(p: list[int]) -> list[int]:
        mapping: dict[int, int] = {}
        out = []
        for i in range(n):
            r = find(p, i)
            if r not in mapping:
                mapping[r] = len(mapping)
            out.append(mapping[r])
        return out

    return normalize_ids(pv), normalize_ids(pe)


def apply_motion_pt(pt: tuple[float, float], deg: float, refl: bool, tx: float, ty: float) -> tuple[float, float]:
    x, y = pt
    if refl:
        y = -y
    rad = math.radians(deg)
    ca, sa = math.cos(rad), math.sin(rad)
    return (ca * x - sa * y + tx, sa * x + ca * y + ty)


def transform_and_normalize(
    outer: list[tuple[float, float]],
    proto: list[list[tuple[float, float]]],
    motions: list[dict],
    rotate_view_deg: float = 0.0,
) -> tuple[list[list[float]], list[list[list[float]]], list[dict]]:
    """Normalize outer polygon to circumradius 1 centered at origin, optionally rotating view."""
    cx = sum(p[0] for p in outer) / len(outer)
    cy = sum(p[1] for p in outer) / len(outer)
    R = max(math.hypot(p[0] - cx, p[1] - cy) for p in outer)
    rad_v = math.radians(rotate_view_deg)
    cv, sv = math.cos(rad_v), math.sin(rad_v)

    def norm_pt(p: tuple[float, float]) -> tuple[float, float]:
        x, y = (p[0] - cx) / R, (p[1] - cy) / R
        return (cv * x - sv * y, sv * x + cv * y)

    outer_n = [[r6(x), r6(y)] for x, y in (norm_pt(p) for p in outer)]
    proto_n = [[[r6(x), r6(y)] for x, y in (norm_pt(p) for p in poly)] for poly in proto]

    # Transform each motion M into normalized & view-rotated coordinates: M' = V * S * M * S^-1 * V^-1
    # S(z) = (z - c)/R, V(w) = e^{i*theta_v} * w.
    # For M(z) = e^{i*a} * (conj(z) if refl else z) + t:
    # Let's compute M' exact matrix by evaluating M' on 0, 1, i!
    def inv_norm(w: tuple[float, float]) -> tuple[float, float]:
        # V^-1 then S^-1
        x = cv * w[0] + sv * w[1]
        y = -sv * w[0] + cv * w[1]
        return (x * R + cx, y * R + cy)

    motions_n = []
    for m in motions:
        def f(w: tuple[float, float]) -> tuple[float, float]:
            z = inv_norm(w)
            z2 = apply_motion_pt(z, m["deg"], m["reflect"], m["tx"], m["ty"])
            return norm_pt(z2)

        o = f((0.0, 0.0))
        e1 = f((1.0, 0.0))
        e2 = f((0.0, 1.0))
        vx, vy = e1[0] - o[0], e1[1] - o[1]
        wx, wy = e2[0] - o[0], e2[1] - o[1]
        det = vx * wy - vy * wx
        refl_n = det < 0
        deg_n = math.degrees(math.atan2(vy, vx)) % 360.0
        if abs(deg_n - 360.0) < 1e-6:
            deg_n = 0.0
        motions_n.append({
            "deg": r6(deg_n),
            "reflect": refl_n,
            "tx": r6(o[0]),
            "ty": r6(o[1]),
            "label_en": m["label_en"],
            "label_zh": m["label_zh"],
            "formula": m["formula"],
        })
    return outer_n, proto_n, motions_n


def verify_export(name: str, outer: list[list[float]], proto: list[list[list[float]]], motions: list[dict]) -> None:
    outer_area = abs(poly_area([(p[0], p[1]) for p in outer]))
    proto_area = sum(abs(poly_area([(p[0], p[1]) for p in poly])) for poly in proto)
    total = proto_area * len(motions)
    err = abs(total - outer_area) / outer_area
    assert err < 1e-4, f"{name}: area mismatch {total} vs {outer_area} (rel err {err})"
    # Also verify every transformed vertex lies inside/on outer polygon (convex)
    out_ccw = ensure_ccw([(p[0], p[1]) for p in outer])
    m_out = len(out_ccw)
    worst_outside = 0.0
    for mo in motions:
        for poly in proto:
            for pt in poly:
                x, y = apply_motion_pt((pt[0], pt[1]), mo["deg"], mo["reflect"], mo["tx"], mo["ty"])
                for i in range(m_out):
                    ax, ay = out_ccw[i]
                    bx, by = out_ccw[(i + 1) % m_out]
                    L = math.hypot(bx - ax, by - ay)
                    signed = ((bx - ax) * (y - ay) - (by - ay) * (x - ax)) / L
                    if signed < -worst_outside:
                        worst_outside = -signed
    assert worst_outside < 2e-3, f"{name}: vertex outside outer polygon by {worst_outside}"
    print(f"VERIFIED {name:24s} | k={len(motions):2d} | polys={len(proto):4d} | area_err={err:.2e} | out_err={worst_outside:.2e}")


def write_geom(filename: str, payload: dict) -> None:
    verify_export(filename, payload["outer"], payload["prototype"], payload["motions"])
    path = OUT_DIR / filename
    path.write_text(json.dumps(payload, separators=(",", ":"), ensure_ascii=False) + "\n", encoding="utf-8")
    m = payload.get("metrics", {})
    print(f"  -> wrote {path.name} ({path.stat().st_size / 1024:.1f} KB) metrics={m}")


def export_pentagon_4() -> None:
    tau = (math.sqrt(5) - 1) / 2
    sin72 = math.sin(2 * math.pi / 5)
    cells = []
    for line in (REPO_DIR / "prototype.txt").read_text().splitlines():
        if not line.strip():
            continue
        nums = list(map(int, line.split()))
        poly = []
        for j in range(0, len(nums), 4):
            a, b, c, d = nums[j:j + 4]
            y = (c + d * tau) / 8
            poly.append(((a + b * tau) / 8 + y * tau / 2, y * sin72))
        cells.append(poly)
    contours, has_holes = merge_cells_to_contours(cells)
    closed_ids, edge_ids = compute_components(contours)
    # Regular pentagon vertices: exp(2*pi*i*j/5), rotate view by 90 deg so top vertex points up
    outer = [(math.cos(2 * math.pi * j / 5), math.sin(2 * math.pi * j / 5)) for j in range(5)]
    # Exact motions from demo.html / verify.py:
    # z -> z, turn(z) = A + e^{i*4pi/5}*(z - A) = e^{i*4pi/5}*z + (1 - e^{i*4pi/5})*A? Wait check verify.py!
    # Wait: verify.py: A = (1 + e^{4pi i/5})/4? Let's compute exact turn(z) = e^{4pi i/5}*z + (1 - e^{4pi i/5})/4?
    # Let's check verify.py's exact turn formula:
    turn_rad = 4 * math.pi / 5
    ax, ay = (1 + math.cos(turn_rad)) / 4, math.sin(turn_rad) / 4
    # turn(z) = A + e^{i*4pi/5}*(z - A) = e^{i*4pi/5}*z + A*(1 - e^{i*4pi/5})
    # Wait: check (1 + r^2)/4 * (1 - r^2) = (1 - r^4)/4!
    tx_turn = (1 - math.cos(2 * turn_rad)) / 4
    ty_turn = -math.sin(2 * turn_rad) / 4
    # In verify.py: reflect is complex conjugation (z -> conj(z))
    # Let's verify exact tx_turn, ty_turn against verify.py!
    motions = [
        {"deg": 0.0, "reflect": False, "tx": 0.0, "ty": 0.0,
         "label_en": "Part 1 (Identity)", "label_zh": "第 1 份 (恒等)", "formula": "z \\mapsto z"},
        {"deg": 144.0, "reflect": False, "tx": tx_turn, "ty": ty_turn,
         "label_en": "Part 2 (Rotate 144° about A)", "label_zh": "第 2 份 (绕 A 旋转 144°)", "formula": "z \\mapsto \\zeta^2 z + \\tfrac{1-\\zeta^4}{4}"},
        {"deg": 0.0, "reflect": True, "tx": 0.0, "ty": 0.0,
         "label_en": "Part 3 (Reflection)", "label_zh": "第 3 份 (轴反射)", "formula": "z \\mapsto \\bar{z}"},
        {"deg": 216.0, "reflect": True, "tx": tx_turn, "ty": -ty_turn,
         "label_en": "Part 4 (Reflect ∘ Rotate 144°)", "label_zh": "第 4 份 (旋转后反射)", "formula": "z \\mapsto \\overline{\\zeta^2 z + \\tfrac{1-\\zeta^4}{4}}"},
    ]
    outer_n, proto_n, motions_n = transform_and_normalize(outer, contours, motions, rotate_view_deg=90.0)
    write_geom("pentagon-4-dtq.json", {
        "id": "pentagon-4-dtq",
        "n": 5, "k": 4,
        "outer": outer_n,
        "prototype": proto_n,
        "closed_comp": closed_ids,
        "edge_comp": edge_ids,
        "motions": motions_n,
        "metrics": {
            "raw_cells": len(cells),
            "merged_polygons": len(contours),
            "closed_components": len(set(closed_ids)),
            "edge_components": len(set(edge_ids)),
            "total_vertices": sum(len(p) for p in contours),
        },
    })


def export_dodecagon_9() -> None:
    s3 = math.sqrt(3)
    polys = []
    for line in (REPO_DIR / "dodecagon/prototype.txt").read_text().splitlines():
        if not line.strip():
            continue
        nums = list(map(int, line.split()))
        polys.append([((nums[j] + nums[j + 1] * s3), (nums[j + 2] + nums[j + 3] * s3)) for j in range(0, len(nums), 4)])
    polys = [ensure_ccw(p) for p in polys]
    closed_ids, edge_ids = compute_components(polys)
    # Inradius 6 -> circumradius = 6 / cos(pi/12), vertices at angle (2j+1)*pi/12
    R = 6.0 / math.cos(math.pi / 12)
    outer = [(R * math.cos((2 * j + 1) * math.pi / 12), R * math.sin((2 * j + 1) * math.pi / 12)) for j in range(12)]
    # Motions from dodecagon/verify.py: r = exp(i*pi/6) (30 deg).
    # Base triple: Q, r^2*conj(Q), r*(Q + 4), each rotated by 0, 120, 240 deg.
    motions = []
    for t in range(3):
        base_rot = 120.0 * t
        # 1. r^(4t) Q
        motions.append({
            "deg": base_rot, "reflect": False, "tx": 0.0, "ty": 0.0,
            "label_en": f"Orbit A · Rotation {int(base_rot)}°",
            "label_zh": f"轨道 A · 旋转 {int(base_rot)}°",
            "formula": f"z \\mapsto r^{{{4*t}}} z" if t else "z \\mapsto z",
        })
        # 2. r^(4t + 2) conj(Q)
        motions.append({
            "deg": (base_rot + 60.0) % 360.0, "reflect": True, "tx": 0.0, "ty": 0.0,
            "label_en": f"Orbit B · Reflect + {int((base_rot + 60) % 360)}°",
            "label_zh": f"轨道 B · 反射并转 {int((base_rot + 60) % 360)}°",
            "formula": f"z \\mapsto r^{{{4*t+2}}} \\bar{{z}}",
        })
        # 3. r^(4t + 1) (Q + 4) = r^(4t+1)*z + 4*r^(4t+1)
        ang = math.radians(base_rot + 30.0)
        motions.append({
            "deg": (base_rot + 30.0) % 360.0, "reflect": False,
            "tx": 4.0 * math.cos(ang), "ty": 4.0 * math.sin(ang),
            "label_en": f"Orbit C · Shift + Rotate {int((base_rot + 30) % 360)}°",
            "label_zh": f"轨道 C · 平移并转 {int((base_rot + 30) % 360)}°",
            "formula": f"z \\mapsto r^{{{4*t+1}}}(z + 4)",
        })
    outer_n, proto_n, motions_n = transform_and_normalize(outer, polys, motions, rotate_view_deg=0.0)
    write_geom("dodecagon-9-dtq.json", {
        "id": "dodecagon-9-dtq",
        "n": 12, "k": 9,
        "outer": outer_n,
        "prototype": proto_n,
        "closed_comp": closed_ids,
        "edge_comp": edge_ids,
        "motions": motions_n,
        "metrics": {
            "raw_cells": len(polys),
            "merged_polygons": len(polys),
            "closed_components": len(set(closed_ids)),
            "edge_components": len(set(edge_ids)),
            "total_vertices": sum(len(p) for p in polys),
        },
    })


def export_octagon_6() -> None:
    s2 = math.sqrt(2)
    polys = []
    for line in (REPO_DIR / "octagon/prototype.txt").read_text().splitlines():
        if not line.strip():
            continue
        nums = list(map(int, line.split()))
        polys.append([((nums[j] + nums[j + 1] * s2), (nums[j + 2] + nums[j + 3] * s2)) for j in range(0, len(nums), 4)])
    contours, has_holes = merge_cells_to_contours(polys)
    closed_ids, edge_ids = compute_components(contours)
    R = 6.0 / math.cos(math.pi / 8)
    outer = [(R * math.cos((2 * j + 1) * math.pi / 8), R * math.sin((2 * j + 1) * math.pi / 8)) for j in range(8)]
    # From octagon/verify.py: r = exp(i*pi/4).
    # Q, -Q, conj(Q), -conj(Q), r(Q + 2 + 2i), -r(Q + 2 + 2i).
    # r*(2 + 2i) = exp(i*pi/4)*2*sqrt(2)*exp(i*pi/4) = 2*sqrt(2)*i!
    t_shift = 2.0 * s2
    motions = [
        {"deg": 0.0, "reflect": False, "tx": 0.0, "ty": 0.0,
         "label_en": "Part 1 (Identity)", "label_zh": "第 1 份 (恒等)", "formula": "z \\mapsto z"},
        {"deg": 180.0, "reflect": False, "tx": 0.0, "ty": 0.0,
         "label_en": "Part 2 (Half-turn 180°)", "label_zh": "第 2 份 (中心反演 180°)", "formula": "z \\mapsto -z"},
        {"deg": 0.0, "reflect": True, "tx": 0.0, "ty": 0.0,
         "label_en": "Part 3 (Reflection)", "label_zh": "第 3 份 (轴反射)", "formula": "z \\mapsto \\bar{z}"},
        {"deg": 180.0, "reflect": True, "tx": 0.0, "ty": 0.0,
         "label_en": "Part 4 (Negative reflection)", "label_zh": "第 4 份 (反演反射)", "formula": "z \\mapsto -\\bar{z}"},
        {"deg": 45.0, "reflect": False, "tx": 0.0, "ty": t_shift,
         "label_en": "Part 5 (Shift + Rotate 45°)", "label_zh": "第 5 份 (平移并转 45°)", "formula": "z \\mapsto r(z + 2 + 2\\mathrm{i})"},
        {"deg": 225.0, "reflect": False, "tx": 0.0, "ty": -t_shift,
         "label_en": "Part 6 (Shift + Rotate 225°)", "label_zh": "第 6 份 (平移并转 225°)", "formula": "z \\mapsto -r(z + 2 + 2\\mathrm{i})"},
    ]
    outer_n, proto_n, motions_n = transform_and_normalize(outer, contours, motions, rotate_view_deg=0.0)
    write_geom("octagon-6-dtq.json", {
        "id": "octagon-6-dtq",
        "n": 8, "k": 6,
        "outer": outer_n,
        "prototype": proto_n,
        "closed_comp": closed_ids,
        "edge_comp": edge_ids,
        "motions": motions_n,
        "metrics": {
            "raw_cells": len(polys),
            "merged_polygons": len(contours),
            "closed_components": len(set(closed_ids)),
            "edge_components": len(set(edge_ids)),
            "total_vertices": sum(len(p) for p in contours),
        },
    })


def export_pentagon_15() -> None:
    r = complex(math.cos(math.pi / 5), math.sin(math.pi / 5))
    raw = json.loads((REPO_DIR / "pentagon-15/cells.json").read_text())
    cells = []
    for cell in raw:
        poly = []
        for a, b, c, d in cell:
            z = (a + b * r + c * r**2 + d * r**3) / 2
            poly.append((z.real, z.imag))
        cells.append(poly)
    contours, has_holes = merge_cells_to_contours(cells)
    closed_ids, edge_ids = compute_components(contours)
    # Frame vertices: 3(1+r) r^(2j), 0 <= j < 5
    outer = []
    for j in range(5):
        z = 3 * (1 + r) * (r ** (2 * j))
        outer.append((z.real, z.imag))
    # Motions: r^(2j) Q, r^(2j-1) conj(Q), r^(2j)(Q + r^2)
    motions = []
    for j in range(5):
        deg = (72.0 * j) % 360.0
        motions.append({
            "deg": deg, "reflect": False, "tx": 0.0, "ty": 0.0,
            "label_en": f"Middle orbit · Rotate {int(deg)}°",
            "label_zh": f"中层轨道 · 旋转 {int(deg)}°",
            "formula": f"z \\mapsto r^{{{2*j}}} z" if j else "z \\mapsto z",
        })
    for j in range(5):
        deg = (72.0 * j) % 360.0
        sh = (r ** (2 * j + 2))
        motions.append({
            "deg": deg, "reflect": False, "tx": sh.real, "ty": sh.imag,
            "label_en": f"Shifted orbit · Shift + {int(deg)}°",
            "label_zh": f"平移轨道 · 平移并转 {int(deg)}°",
            "formula": f"z \\mapsto r^{{{2*j}}}(z + r^2)",
        })
    for j in range(5):
        deg = (72.0 * j - 36.0) % 360.0
        motions.append({
            "deg": deg, "reflect": True, "tx": 0.0, "ty": 0.0,
            "label_en": f"Mirror orbit · Reflect + {int(deg)}°",
            "label_zh": f"镜像轨道 · 反射并转 {int(deg)}°",
            "formula": f"z \\mapsto r^{{{(2*j-1)%10}}} \\bar{{z}}",
        })
    # Rotate view so vertex 0 points straight up
    v0_ang = math.degrees(math.atan2(outer[0][1], outer[0][0]))
    outer_n, proto_n, motions_n = transform_and_normalize(outer, contours, motions, rotate_view_deg=90.0 - v0_ang)
    write_geom("pentagon-15-dtq.json", {
        "id": "pentagon-15-dtq",
        "n": 5, "k": 15,
        "outer": outer_n,
        "prototype": proto_n,
        "closed_comp": closed_ids,
        "edge_comp": edge_ids,
        "motions": motions_n,
        "metrics": {
            "raw_cells": len(cells),
            "merged_polygons": len(contours),
            "closed_components": len(set(closed_ids)),
            "edge_components": len(set(edge_ids)),
            "total_vertices": sum(len(p) for p in contours),
        },
    })


def export_cells_json(folder: str, out_name: str, skip_merge: bool = False) -> None:
    d = json.loads((REPO_DIR / folder / "cells.json").read_text())
    n_side = d["n"]
    D = d["D"]
    r = complex(math.cos(2 * math.pi / n_side), math.sin(2 * math.pi / n_side))
    f = (r + 1 / r).real

    def eval_pt(q: list[int]) -> tuple[float, float]:
        a, b, c, e = q
        z = ((a + b * f) + (c + e * f) * r) / D
        return (z.real, z.imag)

    p0 = complex(*eval_pt(d["P"]))
    outer = [((p0 * (r ** j)).real, (p0 * (r ** j)).imag) for j in range(n_side)]
    cells = [[eval_pt(pt) for pt in cell] for cell in d["cells"]]
    polys, has_holes = ([ensure_ccw(c) for c in cells], False) if skip_merge else merge_cells_to_contours(cells)
    closed_ids, edge_ids = compute_components(polys)

    motions = []
    for idx, (j, eps, x_vec) in enumerate(d["motions"]):
        tx, ty = eval_pt(x_vec)
        deg = (360.0 * j / n_side) % 360.0
        refl = (eps == -1)
        f_base = (f"r^{{{j}}} \\bar{{z}}" if refl else (f"r^{{{j}}} z" if j else "z"))
        has_shift = any(v != 0 for v in x_vec)
        formula = f"z \\mapsto {f_base} + t_{{{idx+1}}}" if has_shift else f"z \\mapsto {f_base}"
        motions.append({
            "deg": deg, "reflect": refl, "tx": tx, "ty": ty,
            "label_en": f"Part {idx + 1} ({'Reflect' if refl else 'Rotate'} {deg:.0f}°{' + shift' if has_shift else ''})",
            "label_zh": f"第 {idx + 1} 份 ({'反射' if refl else '旋转'} {deg:.0f}°{' + 平移' if has_shift else ''})",
            "formula": formula,
        })

    outer_n, proto_n, motions_n = transform_and_normalize(outer, polys, motions, rotate_view_deg=0.0)
    write_geom(out_name, {
        "id": out_name.replace(".json", ""),
        "n": n_side, "k": len(motions),
        "outer": outer_n,
        "prototype": proto_n,
        "closed_comp": closed_ids,
        "edge_comp": edge_ids,
        "motions": motions_n,
        "metrics": {
            "raw_cells": len(cells),
            "merged_polygons": len(polys),
            "closed_components": len(set(closed_ids)),
            "edge_components": len(set(edge_ids)),
            "total_vertices": sum(len(p) for p in polys),
        },
    })


def export_table_showcase(
    out_name: str, n: int, k: int, chunk: str, outer_pts: list[tuple[float, float]],
    formula_templates: list[tuple[str, str, str]],
) -> None:
    by_color: dict[str, list[list[tuple[float, float]]]] = defaultdict(list)
    for m in re.finditer(r'<polygon\s+points="([^"]+)"\s+fill="(#[0-9a-fA-F]+)"', chunk):
        # SVG y points down; flip y to math convention y-up!
        pts = [(float(p.split(",")[0]), -float(p.split(",")[1])) for p in m.group(1).strip().split()]
        by_color[m.group(2)].append(ensure_ccw(pts))
    colors = list(by_color.keys())
    assert len(colors) == k, f"Expected {k} colors, got {len(colors)}"
    p0_cells = by_color[colors[0]]
    contours, has_holes = merge_cells_to_contours(p0_cells, tol=1e-3)
    closed_ids, edge_ids = compute_components(contours)

    def cent(pts: list[tuple[float, float]]) -> tuple[float, float]:
        return (sum(p[0] for p in pts) / len(pts), sum(p[1] for p in pts) / len(pts))

    c0 = [cent(p) for p in p0_cells]
    motions = []
    for idx, col in enumerate(colors):
        ci = [cent(p) for p in by_color[col]]
        best = None
        for refl in (False, True):
            for deg in range(0, 360, 30):
                t0 = [apply_motion_pt(p, deg, refl, 0.0, 0.0) for p in c0]
                tx = sum(p[0] for p in ci) / len(ci) - sum(p[0] for p in t0) / len(t0)
                ty = sum(p[1] for p in ci) / len(ci) - sum(p[1] for p in t0) / len(t0)
                err = max(min(math.hypot(x + tx - bx, y + ty - by) for bx, by in ci) for x, y in t0)
                if err < 0.1:
                    best = (float(deg), refl, tx, ty)
                    break
            if best:
                break
        assert best is not None, f"Could not find rigid motion for {out_name} part {idx}"
        deg, refl, tx, ty = best
        le, lz, fm = formula_templates[idx]
        motions.append({
            "deg": deg, "reflect": refl, "tx": tx, "ty": ty,
            "label_en": le, "label_zh": lz, "formula": fm,
        })

    outer_n, proto_n, motions_n = transform_and_normalize(outer_pts, contours, motions, rotate_view_deg=0.0)
    write_geom(out_name, {
        "id": out_name.replace(".json", ""),
        "n": n, "k": k,
        "outer": outer_n,
        "prototype": proto_n,
        "closed_comp": closed_ids,
        "edge_comp": edge_ids,
        "motions": motions_n,
        "metrics": {
            "raw_cells": len(p0_cells),
            "merged_polygons": len(contours),
            "closed_components": len(set(closed_ids)),
            "edge_components": len(set(edge_ids)),
            "total_vertices": sum(len(p) for p in contours),
        },
    })


def export_showcase_from_table() -> None:
    svg = (REPO_DIR / "table/table.zh-CN.svg").read_text(encoding="utf-8")
    # 1. Patrakeev (3, 5): vertices of equilateral triangle in SVG coords (y flipped)
    tri_chunk = svg[1326:17076]
    # Find convex hull extreme 3 vertices of triangle
    pts_all = []
    for m in re.finditer(r'points="([^"]+)"', tri_chunk):
        for pair in m.group(1).strip().split():
            x, y = map(float, pair.split(","))
            pts_all.append((x, -y))
    top = max(pts_all, key=lambda p: p[1])
    bl = min(pts_all, key=lambda p: p[0] + p[1])
    br = max(pts_all, key=lambda p: p[0] - p[1])
    export_table_showcase(
        "triangle-5-patrakeev.json", 3, 5, tri_chunk, [top, bl, br],
        [
            ("Part 1 (Identity)", "第 1 份 (恒等)", "z \\mapsto z"),
            ("Part 2 (Vertical reflection)", "第 2 份 (竖直轴反射)", "z \\mapsto -\\bar{z}"),
            ("Part 3 (Lattice translation)", "第 3 份 (格平移)", "z \\mapsto z + v_1"),
            ("Part 4 (Rotate 120° + shift)", "第 4 份 (旋转 120° 并平移)", "z \\mapsto \\omega z + v_2"),
            ("Part 5 (Rotate 240° + shift)", "第 5 份 (旋转 240° 并平移)", "z \\mapsto \\omega^2 z + v_3"),
        ],
    )

    # 2. Kuyanov (6, 7): regular hexagon outer vertices
    hex_chunk = svg[38770:69739]
    pts_h = []
    for m in re.finditer(r'points="([^"]+)"', hex_chunk):
        for pair in m.group(1).strip().split():
            x, y = map(float, pair.split(","))
            pts_h.append((x, -y))
    cx = (min(p[0] for p in pts_h) + max(p[0] for p in pts_h)) / 2
    cy = (min(p[1] for p in pts_h) + max(p[1] for p in pts_h)) / 2
    R = max(math.hypot(p[0] - cx, p[1] - cy) for p in pts_h)
    # Find the 6 corners closest to radius R
    ang0 = min(math.atan2(p[1] - cy, p[0] - cx) % (math.pi / 3) for p in pts_h if math.hypot(p[0] - cx, p[1] - cy) > R * 0.999)
    hex_outer = [(cx + R * math.cos(ang0 + j * math.pi / 3), cy + R * math.sin(ang0 + j * math.pi / 3)) for j in range(6)]
    export_table_showcase(
        "hexagon-7-kuyanov.json", 6, 7, hex_chunk, hex_outer,
        [
            ("Part 1 (Identity)", "第 1 份 (恒等)", "z \\mapsto z"),
            ("Part 2 (Rotate 120°)", "第 2 份 (中心旋转 120°)", "z \\mapsto \\omega z"),
            ("Part 3 (Reflect + shift)", "第 3 份 (反射并平移)", "z \\mapsto -\\bar{z} + u_1"),
            ("Part 4 (Reflect + shift)", "第 4 份 (反射并平移)", "z \\mapsto \\bar{z} - u_1"),
            ("Part 5 (Half-turn + shift)", "第 5 份 (中心反演并平移)", "z \\mapsto -z + u_2"),
            ("Part 6 (Translation)", "第 6 份 (纯平移)", "z \\mapsto z - u_2"),
            ("Part 7 (Rotate 240°)", "第 7 份 (中心旋转 240°)", "z \\mapsto \\omega^2 z"),
        ],
    )


def export_equilateral_tiles() -> None:
    """Export the 7 exact edge-to-edge equilateral-polygon tilings from dtq1997."""
    raw = json.loads((REPO_DIR / "equilateral-tiles/equal-arms.json").read_text())
    out_list = []
    for rec in raw:
        n, t, e = rec["n"], rec["t"], rec["e"]
        r = complex(math.cos(2 * math.pi / n), math.sin(2 * math.pi / n))
        d = abs(1 - r)
        a = ((1 - e * d) / 2 if e < 2 else ((1 + 3 * d * d) / 4 if e == 2 else (1 - 7 * d * d) / 2))
        B = a + 1j * math.sqrt(d * d - a * a)
        if e == 3:
            B = (1 - 1j) * (1 - B) / 4
        Y = 1j * B if e == 3 else d

        def to_z(v: list[list[int]]) -> complex:
            return sum((x + y * Y + z * B) * (r ** i) for i, (x, y, z) in enumerate(v))

        proto_pts = [(to_z(v).real, to_z(v).imag) for v in rec["prototype"]]
        outer_pts = [((t * (r ** j)).real, (t * (r ** j)).imag) for j in range(n)]
        motions = []
        for idx, (j, f_flag, aa, bb) in enumerate(rec["motions"]):
            # z -> r^j * (aa + bb*r + M^f(z)), where M(z) = 1 + r - (r*conj(z) if e<2 else z)
            rj = r ** j
            shift = rj * (aa + bb * r + (1 + r if f_flag else 0))
            if f_flag == 0:
                deg = (360.0 * j / n) % 360.0
                refl = False
            elif e < 2:
                # -r^(j+1) * conj(z) = exp(i*(pi + 2pi(j+1)/n)) * conj(z)
                deg = (180.0 + 360.0 * (j + 1) / n) % 360.0
                refl = True
            else:
                # -r^j * z
                deg = (180.0 + 360.0 * j / n) % 360.0
                refl = False
            motions.append({
                "deg": deg, "reflect": refl, "tx": shift.real, "ty": shift.imag,
                "label_en": f"Tile {idx + 1} (sector {j}, ring {aa + bb})",
                "label_zh": f"第 {idx + 1} 块 (扇区 {j}, 层 {aa + bb})",
                "formula": f"z \\mapsto r^{{{j}}}({aa}+{bb}r + M^{{{f_flag}}}(z))",
            })
        rot_v = 90.0 if n % 2 else (90.0 - 180.0 / n)
        outer_n, proto_n, motions_n = transform_and_normalize(outer_pts, [ensure_ccw(proto_pts)], motions, rotate_view_deg=rot_v)
        verify_export(f"equal-{n}-{len(motions)}", outer_n, proto_n, motions_n)
        out_list.append({
            "id": f"equal-{n}-{len(motions)}",
            "n": n, "k": len(motions), "t": t, "e": e,
            "edges_per_tile": len(proto_pts),
            "outer": outer_n,
            "prototype": proto_n,
            "closed_comp": [0],
            "edge_comp": [0],
            "motions": motions_n,
        })
    path = OUT_DIR / "equilateral-tiles-dtq.json"
    path.write_text(json.dumps(out_list, separators=(",", ":"), ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"  -> wrote {path.name} ({path.stat().st_size / 1024:.1f} KB)")


def main() -> None:
    export_showcase_from_table()
    export_pentagon_4()
    export_dodecagon_9()
    export_octagon_6()
    export_pentagon_15()
    export_cells_json("decagon-6", "decagon-6-dtq.json")
    export_cells_json("decagon-8", "decagon-8-dtq.json")
    export_cells_json("decagon-12", "decagon-12-dtq.json")
    export_equilateral_tiles()


if __name__ == "__main__":
    main()
