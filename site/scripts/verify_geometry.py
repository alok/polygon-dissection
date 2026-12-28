#!/usr/bin/env python3
"""Independent pure-Python geometric verifier for dissection JSON files.

Usage:
  python3 site/scripts/verify_geometry.py site/data/geometry/pentagon-4-dtq.json
  python3 site/scripts/verify_geometry.py --all
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

SITE_DIR = Path(__file__).resolve().parent.parent
GEOM_DIR = SITE_DIR / "data" / "geometry"


def poly_area(pts: list[list[float]]) -> float:
    a = 0.0
    m = len(pts)
    for i in range(m):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % m]
        a += x1 * y2 - x2 * y1
    return 0.5 * a


def apply_motion(pt: list[float], mot: dict) -> tuple[float, float]:
    x, y = pt[0], pt[1]
    if mot.get("reflect"):
        y = -y
    rad = math.radians(mot["deg"])
    ca, sa = math.cos(rad), math.sin(rad)
    return (ca * x - sa * y + mot["tx"], sa * x + ca * y + mot["ty"])


def point_in_poly(px: float, py: float, poly: list[tuple[float, float]]) -> bool:
    inside = False
    n = len(poly)
    j = n - 1
    for i in range(n):
        xi, yi = poly[i]
        xj, yj = poly[j]
        if (yi > py) != (yj > py):
            x_int = (xj - xi) * (py - yi) / (yj - yi) + xi
            if px < x_int:
                inside = not inside
        j = i
    return inside


def point_to_poly_boundary_dist(px: float, py: float, poly: list[tuple[float, float]]) -> float:
    best = float("inf")
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        dx, dy = x2 - x1, y2 - y1
        l2 = dx * dx + dy * dy
        if l2 < 1e-18:
            d = math.hypot(px - x1, py - y1)
        else:
            t = max(0.0, min(1.0, ((px - x1) * dx + (py - y1) * dy) / l2))
            d = math.hypot(px - (x1 + t * dx), py - (y1 + t * dy))
        if d < best:
            best = d
    return best


def verify_item(g: dict, samples: int = 400) -> tuple[bool, str]:
    gid = g.get("id", "<unnamed>")
    n = g.get("n")
    k = g.get("k")
    outer = [tuple(p) for p in g.get("outer", [])]
    proto = g.get("prototype", [])
    motions = g.get("motions", [])

    if not isinstance(n, int) or n < 3:
        return False, f"{gid}: invalid n={n}"
    if not isinstance(k, int) or k < 1:
        return False, f"{gid}: invalid k={k}"
    if len(outer) != n:
        return False, f"{gid}: outer has {len(outer)} vertices, expected {n}"
    if len(motions) != k:
        return False, f"{gid}: motions has {len(motions)} entries, expected {k}"
    if not proto:
        return False, f"{gid}: empty prototype"

    # 1. Check regular n-gon outer boundary
    cx = sum(p[0] for p in outer) / n
    cy = sum(p[1] for p in outer) / n
    radii = [math.hypot(p[0] - cx, p[1] - cy) for p in outer]
    edges = [
        math.hypot(outer[(i + 1) % n][0] - outer[i][0], outer[(i + 1) % n][1] - outer[i][1])
        for i in range(n)
    ]
    r_mean = sum(radii) / n
    e_mean = sum(edges) / n
    if r_mean < 1e-6 or max(abs(r - r_mean) for r in radii) / r_mean > 1e-3:
        return False, f"{gid}: outer vertices not concyclic (regular {n}-gon check failed)"
    if max(abs(e - e_mean) for e in edges) / e_mean > 1e-3:
        return False, f"{gid}: outer edges not equal (regular {n}-gon check failed)"

    # 2. Check areas
    outer_area = abs(poly_area([list(p) for p in outer]))
    proto_area = sum(abs(poly_area(p)) for p in proto)
    rel_area_err = abs(k * proto_area - outer_area) / outer_area
    if rel_area_err > 1e-4:
        return False, f"{gid}: area mismatch rel_err={rel_area_err:.3e}"

    # 3. Transform parts & verify containment of vertices inside outer (with small tolerance)
    parts: list[list[tuple[list[tuple[float, float]], tuple[float, float, float, float]]]] = []
    max_outside = 0.0
    for mot in motions:
        part_polys = []
        for poly in proto:
            tp = [apply_motion(pt, mot) for pt in poly]
            xs = [p[0] for p in tp]
            ys = [p[1] for p in tp]
            part_polys.append((tp, (min(xs), max(xs), min(ys), max(ys))))
            for px, py in tp:
                if not point_in_poly(px, py, outer):
                    d = point_to_poly_boundary_dist(px, py, outer)
                    if d > max_outside:
                        max_outside = d
        parts.append(part_polys)

    if max_outside > 3e-3 * r_mean:
        return False, f"{gid}: vertex outside outer polygon by {max_outside:.3e}"

    # 4. Deterministic Halton-like interior sampling for single-cover (no gaps, no overlaps)
    # Skip boundary-adjacent samples (distance < 1e-4 * r_mean) to avoid edge ambiguity.
    oxs = [p[0] for p in outer]
    oys = [p[1] for p in outer]
    min_x, max_x = min(oxs), max(oxs)
    min_y, max_y = min(oys), max(oys)
    tested = 0
    overlaps = 0
    uncovered = 0
    # Deterministic low-discrepancy R2 quasi-random sequence
    g_const = 1.324717957244746
    a1, a2 = 1.0 / g_const, 1.0 / (g_const * g_const)
    idx = 0
    while tested < samples and idx < samples * 8:
        idx += 1
        u = (0.5 + idx * a1) % 1.0
        v = (0.5 + idx * a2) % 1.0
        px = min_x + u * (max_x - min_x)
        py = min_y + v * (max_y - min_y)
        if not point_in_poly(px, py, outer):
            continue
        if point_to_poly_boundary_dist(px, py, outer) < 2e-3 * r_mean:
            continue
        hits = 0
        near_edge = False
        for part_polys in parts:
            part_hit = False
            for tp, (bx0, bx1, by0, by1) in part_polys:
                if px < bx0 - 1e-4 or px > bx1 + 1e-4 or py < by0 - 1e-4 or py > by1 + 1e-4:
                    continue
                if point_in_poly(px, py, tp):
                    if point_to_poly_boundary_dist(px, py, tp) < 1.5e-4 * r_mean:
                        near_edge = True
                    part_hit = True
                    break
            if part_hit:
                hits += 1
        if near_edge:
            continue
        tested += 1
        if hits == 0:
            uncovered += 1
        elif hits > 1:
            overlaps += 1

    if overlaps > 0 or uncovered > 0:
        return (
            False,
            f"{gid}: cover check failed ({tested} samples: {overlaps} overlaps, {uncovered} uncovered, area_err={rel_area_err:.2e})",
        )

    return (
        True,
        f"PASS {gid} ({n}, {k}): {len(proto)} polys/part, area_err={rel_area_err:.2e}, max_out={max_outside:.2e}, {tested}/{tested} single-cover",
    )


def verify_file(path: Path, samples: int = 300) -> list[tuple[bool, str]]:
    data = json.loads(path.read_text(encoding="utf-8"))
    items = data if isinstance(data, list) else [data]
    return [verify_item(g, samples=samples) for g in items]


def main(argv: list[str]) -> int:
    if len(argv) < 2 or argv[1] in ("-h", "--help"):
        print(__doc__)
        return 0
    if argv[1] == "--all":
        files = sorted(GEOM_DIR.glob("*.json"))
        samples = 120
    else:
        files = [Path(a) for a in argv[1:]]
        samples = 400

    total = 0
    failed = 0
    for fp in files:
        for ok, msg in verify_file(fp, samples=samples):
            total += 1
            if not ok:
                failed += 1
                print(f"FAIL [{fp.name}] {msg}", file=sys.stderr)
            elif argv[1] != "--all":
                print(msg)
    print(f"Verified {total} geometry records across {len(files)} file(s): {total - failed} passed, {failed} failed.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
