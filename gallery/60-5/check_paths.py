"""Check paths.json beside this file, using Python 3 and integer arithmetic."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json


@lru_cache(None)
def cyclotomic(n):
    # Divide X^n - 1 by the polynomials for the proper divisors of n.
    a = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d:
            continue
        b = cyclotomic(d)
        q = [0] * (len(a) - len(b) + 1)
        for i in reversed(range(len(q))):
            q[i] = a[i + len(b) - 1]
            for j, c in enumerate(b):
                a[i + j] -= c * q[i]
        assert not any(a)
        a = q
    return a


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y))


def edges(p):
    return list(zip(p, p[1:] + p[:1]))


def boundary(tiles, target):
    c = Counter(edges(target[::-1]))
    for tile in tiles:
        c.update(edges(tile))
    return all(count == c[b, a] == 1 for (a, b), count in c.items())


def verify(data):
    n, k, q = (data[i] for i in ('n', 'k', 'q'))
    assert (n, k) in ((36, 3), (56, 7), (60, 5)) and n == 2 * k * q
    f = cyclotomic(n)
    d = len(f) - 1
    zero = (0,) * d

    def shift(p):
        return tuple(a - b * p[-1] for a, b in zip((0,) + p[:-1], f))

    units = [(1,) + (0,) * (d - 1)]
    for _ in range(1, n):
        units.append(shift(units[-1]))
    assert shift(units[-1]) == units[0] and len(set(units)) == n
    index = {v: i for i, v in enumerate(units)}

    @lru_cache(None)
    def rotate(p, j):
        v = p
        for _ in range(j):
            v = shift(v)
        return v

    def poly(p):
        assert len(set(map(tuple, p))) == len(p) >= 3
        assert all(len(x) == d and all(type(c) is int for c in x) for x in p)
        return list(map(tuple, p))

    def directions(p):
        return [index[subtract(y, x)] for x, y in edges(p)]

    frame = poly(data['frame'])
    assert len(frame) == n and all(shift(x) == y for x, y in edges(frame))
    assert directions(frame) == [(n // 2 + j) % n for j in range(n)]
    grid = list(map(poly, data['grid']))
    base = Counter(frozenset(p) for p in grid)
    assert max(base.values()) == 1 and len(grid) == n * (n - 2) // 8
    for p in grid:
        i, j, h, l = directions(p)
        assert 0 < (j - i) % n < n // 2
        assert (h - i) % n == (l - j) % n == n // 2
    # Positive rhombi with this oriented boundary cover the regular polygon
    # once off their edges by winding number. Take closures along the edges.
    assert boundary(grid, frame) and not boundary(grid[:-1], frame)
    powers = list(range(0, n, 2 * q))
    assert powers == data['exponents']
    arm = [zero]
    for i in range(n // 2 - 1, -1, -1):
        if (i // q) % 2:
            arm.append(add(arm[-1], units[i]))
    assert arm[-1] == frame[0] and data['width'] == len(arm) - 1

    for rec in data['examples']:
        path = [(1, 0)]
        for ch in rec['word']:
            step = dict(U=(0, 1), D=(0, -1), L=(-1, 0), R=(1, 0))[ch]
            i, j = add(path[-1], step)
            assert 1 <= i < len(arm) and 0 <= j < q and (i, j) not in path
            path.append((i, j))
        assert path == list(map(tuple, rec['path'])) and path[-1] == (len(arm) - 1, 0)
        seam = [zero] + [add(arm[i], rotate(arm[j], 2*q)) for i, j in path]
        p = poly(rec['prototype'])
        assert p == seam[:-1] + frame[:2*q+1] + [rotate(x, 2*q) for x in seam[-2:0:-1]]
        dirs = directions(p)
        turns = [(dirs[i] - dirs[i-1] + n//2) % n - n//2 for i in range(len(p))]
        assert dirs == rec['directions'] and turns == rec['turns']
        assert sum(turns) == n and all(0 < abs(t) < n//2 for t in turns)
        faces = [[rotate(x, h) for x in p] for h in powers]
        assert boundary(faces, frame)
        assert not boundary(faces[1:] + [[add(x, units[0]) for x in p]], frame)
        tiles = list(map(poly, rec['rhombi']))
        for tile in tiles:
            i, j, h, l = directions(tile)
            assert 0 < (j - i) % n < n // 2
            assert (h - i) % n == (l - j) % n == n // 2
        assert boundary(tiles, p)
        assert Counter(frozenset(rotate(x, h) for x in t)
                       for t in tiles for h in powers) == base
        component = {0}
        owners = {e: j for j, t in enumerate(tiles) for e in edges(t)}
        todo = [0]
        while todo:
            for x, y in edges(tiles[todo.pop()]):
                j = owners.get((y, x))
                if j is not None and j not in component:
                    component.add(j)
                    todo.append(j)
        assert len(component) == len(tiles)
        print(n, k, len(tiles), len(turns), sum(t < 0 for t in turns), rec['word'])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify(json.loads(Path(__file__).with_name('paths.json').read_text()))

