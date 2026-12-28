"""Run python3 -B certificate.py with cells.json in the same directory.

Let u = exp(pi i/5). A point [a,b,c,d] means a+b*u+c*u**2+d*u**3.
For the entire prototype Q take the 30 copies
    u**(2*j) (Q + 2*k),  u**(2*j-1) conjugate(Q + 2*k)
for j = 0,...,4 and k = -1,0,1. The first frame vertex is
18*(1+u+u**(-1)+u**(-2)). The other four follow by 72-degree rotations.

Subtract the frame from the sum of oriented polygon boundaries. For each
unoriented direction at each endpoint, the starts minus ends record the
jump of the signed segment multiplicity along that line. Zero jumps give
zero signed multiplicity, since all segments are bounded. Winding numbers
now give coverage exactly once inside the pentagon and zero outside off
the edges. The closed polygons give the full cover by taking closures.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def turn(x, power):
    a, b, c, d = x
    for _ in range(power % 10):
        a, b, c, d = -d, a+d, b-d, c+d
    return a, b, c, d


def conjugate(x):
    a, b, c, d = x
    return a+b, -b, b-d, -b-c


def det(x, y):
    # Determinant divided by sin(pi/5), in the basis 1, golden ratio.
    a, b, c, d = x
    w, u, v, t = y
    return a*u-b*w+b*v-c*u+c*t-d*v, a*v-c*w+a*t-d*w+b*t-d*u


def sign(value):
    a, b = value
    A = 2*a+b
    if A*b >= 0:
        return (A+b > 0) - (A+b < 0)
    return 1 if (A > 0) == (A*A > 5*b*b) else -1


def edges(P):
    return zip(P, P[1:]+P[:1])


def direction(delta):
    for i in range(5):
        for j, v in enumerate(((1,0,0,0), (1,1,0,0))):
            if det(turn(v, i), delta) == (0, 0):
                return 2*i+j
    raise ValueError('unexpected edge direction')


def positive(P):
    need(len(P) >= 3 and len(set(P)) == len(P), 'invalid cell')
    for u, v in edges(P):
        for w in P:
            if w != u and w != v:
                need(sign(det(minus(v,u), minus(w,u))) > 0, 'nonconvex or clockwise cell')


def copies(cells, step=2):
    for j in range(5):
        for k in (-1,0,1):
            shifted = [[plus(z, (step*k, 0, 0, 0)) for z in p] for p in cells]
            yield [[turn(z, 2*j) for z in p] for p in shifted]
            yield [[turn(conjugate(z), 2*j-1) for z in p[::-1]] for p in shifted]


def boundary(cells):
    events = Counter()
    for p in cells:
        for a,b in edges(p):
            d = direction(minus(b,a))
            events[d,a] += 1
            events[d,b] -= 1
    return {key:v for key,v in events.items() if v}


def verify(cells, step=2):
    frame = [turn((36,0,18,-36), 2*j) for j in range(5)]
    positive(frame)
    for p in cells:
        positive(p)
    all_copies = list(copies(cells, step))
    need(len(all_copies) == 30, 'wrong number of copies')
    parts = [p for piece in all_copies for p in piece]
    need(boundary(parts) == boundary([frame]), 'nonzero boundary difference')


def shared_edge(p, q):
    # Interiors are already disjoint. A positive shared length joins
    # interiors. An isolated point does not. Use a transverse projection.
    for a,b in edges(p):
        d = minus(b,a)
        def position(z):
            return det(minus(z,a), turn(d,1))
        for c,e in edges(q):
            if det(d,minus(c,a)) != (0,0) or det(d,minus(e,a)) != (0,0):
                continue
            if sign(position(c)) > 0 and sign(det(minus(e,b), turn(d,1))) < 0:
                return True
    return False


def components(cells):
    # A path in the interior can avoid the finitely many vertices.
    # It then crosses only positive-length common segments.
    parent = list(range(len(cells)))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    for i,j in combinations(range(len(cells)), 2):
        if shared_edge(cells[i], cells[j]):
            parent[root(i)] = root(j)
    return len(set(map(root, range(len(cells)))))


def reject_errors(cells):
    moved = [[plus(z, (1,0,0,0)) for z in cells[0]]] + cells[1:]
    for bad,step in ((cells[1:],2), (cells+cells[:1],2), (moved,2), (cells,3)):
        try:
            verify(bad, step)
        except ValueError:
            continue
        raise ValueError('missed a deliberately broken example')


if __name__ == '__main__':
    raw = json.loads(Path(__file__).with_name('cells.json').read_text())
    need(all(len(z) == 4 and all(type(a) is int for a in z)
             for p in raw for z in p), 'noninteger coordinates')
    cells = [[tuple(z) for z in p] for p in raw]
    verify(cells)
    print('30 congruent copies. All boundary differences vanish.')
    count = components(cells)
    print('Convex cells and interior components per copy:', len(cells), count)
    need(count == 44, 'unexpected component count')
    reject_errors(cells)
    print('All four damaged examples were rejected.')
