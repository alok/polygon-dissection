"""Check wheel.json beside this file, using Python 3 and integer arithmetic."""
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
    m = data['m']
    assert m == 21
    n = 2 * m
    f = cyclotomic(n)
    d = len(f) - 1
    zero = (0,) * d

    def turn(v):
        return tuple(a - c * v[-1] for a, c in zip((0,) + v[:-1], f))

    units = [(1,) + (0,) * (d - 1)]
    for i in range(n - 1):
        units.append(turn(units[-1]))
    assert turn(units[-1]) == units[0] and len(set(units)) == n
    unit = {a: i for i, a in enumerate(units)}

    @lru_cache(None)
    def vertex(c):
        assert len(c) == m and all(type(x) is int and x in (0, 1) for x in c)
        return tuple(sum(c[i] * units[2*i][j] for i in range(m)) for j in range(d))

    @lru_cache(None)
    def rotate(v, steps):
        for i in range(steps % n):
            v = turn(v)
        return v

    def polygon(raw):
        p = [vertex(tuple(c)) for c in raw]
        assert len(set(p)) == len(p) >= 4
        return p

    def angles(p):
        a = [unit[subtract(v, u)] for u, v in edges(p)]
        t = [(a[i] - a[i-1] + m) % n - m for i in range(len(p))]
        assert sum(t) == n and all(0 < abs(x) < m for x in t)
        return a, sum(x < 0 for x in t)

    frame = polygon(data['frame'])
    assert len(frame) == n and all(turn(x) == y for x, y in edges(frame))
    assert angles(frame)[1] == 0
    grid = [polygon(raw) for raw in data['rhombi']]
    assert len(grid) == m * (m-1) // 2
    directions = set()
    for i, tile in enumerate(grid):
        a, b, c, e = angles(tile)[0]
        assert (c-a) % n == (e-b) % n == m
        assert (b-a) % n == 2 * (1 + i//m) < m
        directions.add(tuple(sorted((a % m, b % m))))
    assert len(directions) == len(grid)
    assert boundary(grid, frame) and not boundary(grid[:-1], frame)
    assert [r['choices'] for r in data['rows']] == ['000000000','000111000','010101010']
    for row in data['rows']:
        assert [rec['pieces'] for rec in row['cases']] == [3, 7, 21]
        fine = row['cases'][-1]['groups']
        for rec in row['cases']:
            k = rec['pieces']
            q = m // k
            p = polygon(rec['prototype'])
            assert p[0] == zero and len(p) == m-1+2*q
            _, reflex = angles(p)
            groups = rec['groups']
            assert len(groups) == k
            assert sorted(i for g in groups for i in g) == list(range(len(grid)))
            assert rec['turns'] == list(range(0, m, q))
            copies = []
            for j, ids in enumerate(groups):
                expected = {a for part in fine[j*q:(j+1)*q] for a in part}
                assert set(ids) == expected
                for l in range(10):
                    start = j*q - row['choices'][:l].count('1')
                    assert set(ids[l*q:(l+1)*q]) == {m*l + (start+u) % m for u in range(q)}
                cells = [grid[i] for i in ids]
                outline = [rotate(v, 2*j*q) for v in p]
                assert boundary(cells, outline)
                copies.append(outline)
                # A path through common sides connects all the interiors.
                owner = {e:i for i,t in enumerate(cells) for e in edges(t)}
                seen = {0}
                todo = [0]
                while todo:
                    for x, y in edges(cells[todo.pop()]):
                        t = owner.get((y, x))
                        if t is not None and t not in seen:
                            seen.add(t)
                            todo.append(t)
                assert len(seen) == len(cells)
            assert boundary(copies, frame)
            assert not boundary(copies[1:] + [[add(x, units[0]) for x in p]], frame)
            print(row['choices'], k, len(groups[0]), len(p), reflex)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify(json.loads(Path(__file__).with_name('wheel.json').read_text()))

