#!/usr/bin/env python3
"""Draw the README pictures from the coordinates in this repository.

Run `python3 images/render.py` with Python 3.10 or later (standard library only).

Every picture is one part placed k times. Points are complex numbers with the
centre of the regular n-gon at 0 and its circumradius equal to 1. A placement
sends z to turn * z + shift, conjugating z first if `reflect` is set.
"""
import json
import re
from cmath import exp, pi, rect
from math import cos, radians
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent.parent
RADIUS = 20000  # circumradius in SVG units, fine enough to round to integers
SIZE = 2 * RADIUS + 1000
OUTLINE = 110
PALETTE = (
    "#1B9488", "#E0A22E", "#D34754", "#6E5CC0", "#3E8FD0", "#7DB343", "#D67BB0", "#8F6B4A",
    "#56677D", "#7FCFC4", "#F2CF85", "#EE9AA0", "#B3A8E3", "#2C4F86", "#3F7A3A",
)

Polygon = list[complex]


class Placement(NamedTuple):
    turn: complex
    shift: complex = 0j
    reflect: bool = False


class Dissection(NamedTuple):
    sides: int
    part: list[Polygon]
    placements: list[Placement]
    outlined: bool = True


def root(n: int, j: float = 1) -> complex:
    return exp(2j * pi * j / n)


def regular(n: int) -> Polygon:
    """The n-gon with a vertex at the top."""
    return [1j * root(n, j) for j in range(n)]


def from_geometry(name: str) -> Dissection:
    """Read coordinates and placements prepared for the website."""
    data = json.loads((ROOT / f"site/data/geometry/{name}.json").read_text(encoding="utf-8"))
    return Dissection(
        data["n"],
        [[complex(*p) for p in polygon] for polygon in data["prototype"]],
        [Placement(rect(1, radians(m["deg"])), complex(m["tx"], m["ty"]), m["reflect"]) for m in data["motions"]],
    )


def four_parts(n: int, drawing: str) -> Dissection:
    """Read the merged outline of one part from the full-size drawing.

    The motions are those of heptagon/verify.py and nonagon/verify.cpp, turned
    by 90 degrees to put a vertex at the top.
    """
    text = (ROOT / drawing).read_text(encoding="utf-8")
    path = re.search(r'<path id="P" d="([^"]+)"', text)[1]
    part = [
        [complex(float(x), -float(y)) / 500 for x, y in re.findall(r"(-?[\d.]+) (-?[\d.]+)", loop)]
        for loop in path.split("Z") if loop.strip()
    ]
    turn, shift = root(n, (n - 1) // 2), 1j * (1 - root(n, n - 1)) / 4
    placements = [
        Placement(1), Placement(turn, shift),
        Placement(-1, 0j, True), Placement(-turn.conjugate(), -shift.conjugate(), True),
    ]
    return Dissection(n, part, placements, outlined=False)


def sectors(n: int, k: int) -> Dissection:
    """Cut from the centre into k equal sectors, where k divides n."""
    corners = regular(n)
    return Dissection(n, [[0j, *(corners * 2)[:n // k + 1]]], [Placement(root(k, j)) for j in range(k)])


def right_triangles(n: int) -> Dissection:
    """Join the centre to every vertex and every edge midpoint."""
    a, b = regular(n)[:2]
    turns = [Placement(root(n, j)) for j in range(n)]
    flips = [Placement(-root(n, j), 0j, True) for j in range(n)]
    return Dissection(n, [[0j, a, (a + b) / 2]], [p for pair in zip(turns, flips) for p in pair])


DISSECTIONS = {
    "pentagon-4": lambda: from_geometry("pentagon-4-dtq"),
    "heptagon-4": lambda: four_parts(7, "heptagon/heptagon.svg"),
    "nonagon-4": lambda: four_parts(9, "nonagon/nonagon.svg"),
    "dodecagon-9": lambda: from_geometry("dodecagon-9-dtq"),
    "octagon-6": lambda: from_geometry("octagon-6-dtq"),
    "pentagon-15": lambda: from_geometry("pentagon-15-dtq"),
    "hexagon-7": lambda: from_geometry("hexagon-7-kuyanov"),
    "nonagon-3": lambda: sectors(9, 3),
    "heptagon-14": lambda: right_triangles(7),
}


def cross(u: complex, v: complex) -> float:
    return (u.conjugate() * v).imag


def area(polygon: Polygon) -> float:
    return sum(cross(a, b) for a, b in edges(polygon)) / 2


def edges(polygon: Polygon) -> list[tuple[complex, complex]]:
    return list(zip(polygon, polygon[1:] + polygon[:1]))


def place(p: Placement, z: complex) -> complex:
    return p.turn * (z.conjugate() if p.reflect else z) + p.shift


def boundary(part: list[Polygon]) -> list[Polygon]:
    """Edges of the part without the seams between its own polygons."""
    points = {z for polygon in part for z in polygon}

    def split(a: complex, b: complex) -> list[complex]:
        def inside(z: complex) -> bool:
            t = (z - a) / (b - a)
            return 1e-5 < t.real < 1 - 1e-5 and abs(t.imag) * abs(b - a) < 1e-5
        return [a, *sorted(filter(inside, points), key=lambda z: abs(z - a)), b]

    pieces = {
        piece for polygon in part for a, b in edges(polygon)
        for chain in [split(a, b)] for piece in zip(chain, chain[1:])
    }
    return [[a, b] for a, b in pieces if (b, a) not in pieces]


def grid(z: complex) -> tuple[int, int]:
    return round(RADIUS * z.real), round(-RADIUS * z.imag)


def path(polygons: list[Polygon], end: str) -> str:
    """SVG path data in integer steps from vertex to vertex."""
    def draw(points: list[tuple[int, int]]) -> str:
        steps = (f"{x - u} {y - v}" for (u, v), (x, y) in zip(points, points[1:]))
        return f"M{points[0][0]} {points[0][1]}l{' '.join(steps)}{end}"
    return "".join(sorted(draw([grid(z) for z in polygon]) for polygon in polygons)).replace(" -", "-")


def matrix(p: Placement) -> str:
    """The placement as an SVG transform, where the y axis points down."""
    c, s = p.turn.real, p.turn.imag
    flip = -1 if p.reflect else 1
    x, y = grid(p.shift)
    return f"matrix({c:.9f} {-s:.9f} {flip * s:.9f} {flip * c:.9f} {x} {y})"


def check(d: Dissection) -> None:
    """The areas add up and no copy leaves the polygon."""
    covered = len(d.placements) * abs(sum(map(area, d.part)))
    assert abs(covered / area(regular(d.sides)) - 1) < 1e-5, "area mismatch"
    copies = (place(p, z) for p in d.placements for polygon in d.part for z in polygon)
    assert max(map(abs, copies)) < 1 + 1e-5, "part outside the circumcircle"


def svg(d: Dissection) -> str:
    vertices = [place(p, z) for p in d.placements for polygon in d.part for z in polygon]
    xs, ys = zip(*map(grid, vertices))
    left, top = ((min(v) + max(v) - SIZE) // 2 for v in (xs, ys))
    copies = list(zip(d.placements, PALETTE, strict=False))
    # Without outlines, a thin stroke in the same color closes the hairline gaps.
    fills = "\n".join(
        f'<use href="#part" transform="{matrix(p)}" fill="{color}"'
        + ("/>" if d.outlined else f' stroke="{color}" stroke-width="8"/>')
        for p, color in copies
    )
    seams = "\n".join(f'<use href="#edge" transform="{matrix(p)}"/>' for p, _ in copies)
    outline = f'\n<g stroke="#fff" stroke-width="{OUTLINE}" stroke-linecap="round">\n{seams}\n</g>' if d.outlined else ""
    edge = f'<path id="edge" d="{path(boundary(d.part), "")}"/>' if d.outlined else ""
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="600" height="600" viewBox="{left} {top} {SIZE} {SIZE}">\n'
        f'<defs><path id="part" d="{path(d.part, "z")}"/>{edge}</defs>\n{fills}{outline}\n</svg>\n'
    )


def main() -> None:
    for name, build in DISSECTIONS.items():
        dissection = build()
        assert name.endswith(f"-{len(dissection.placements)}") and len(dissection.placements) <= len(PALETTE)
        check(dissection)
        target = ROOT / "images" / f"{name}.svg"
        target.write_text(svg(dissection), encoding="utf-8")
        print(f"{target.relative_to(ROOT)}: {target.stat().st_size / 1000:.0f} kB")


if __name__ == "__main__":
    main()
