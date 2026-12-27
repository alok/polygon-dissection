"""Rebuild the seven equilateral tilings and audit their coordinates and edge pairings.

In the mirror examples a point is a sum of (x + y*d + z*B)*r**i.
bar(B)=1-e*d-B with e=0 or 1 respectively.  The integer checks use no
numeric comparison.  Rendering has a separate floating-point check.
"""
from cmath import exp, pi
from collections import Counter
from math import sqrt
from pathlib import Path
import json
import xml.etree.ElementTree as ET

root = Path(__file__).resolve().parent
examples = [(7, 2), (9, 2), (10, 3), (15, 2), (13, 2), (15, 3), (20, 2)]


def atom(n, k=0, x=0, y=0, z=0):
    return tuple((x,y,z) if i==k % n else (0,0,0) for i in range(n))


def add(*p):
    return tuple(tuple(map(sum,zip(*coeff))) for coeff in zip(*p))


def move(v, k=0, flip=False, sign=1, e=0):
    n = len(v)
    def term(i):
        x,y,z = v[i]
        if flip:
            x,y,z = x+z,y-e*z,-z
        return sign*x,sign*y,sign*z
    return tuple(term(((k-i) if flip else (i-k)) % n) for i in range(n))


def cycle(poly):
    return list(zip(poly, poly[1:]+poly[:1]))


def records(n,t):
    # 0,1 are two and three links paired by reflection.  2,3 use a half-turn.
    e = {(15,2):1,(13,2):2,(15,3):2,(20,2):3}.get((n,t),0)
    B = atom(n,z=1)
    arm = [atom(n), B]
    if e == 1:
        arm.append(add(B,atom(n,y=1)))
    if e == 2:
        arm.append(atom(n,x=1,z=-1))
    if e == 3:
        arm.extend([atom(n,y=1,z=1),atom(n,x=1,y=-1,z=-1),atom(n,x=1,z=-1)])
    arm.append(atom(n,x=1))
    proto = arm + [move(v,1) for v in arm[:0:-1]]
    motions = []
    for j in range(n):
        for f in range(2):
            for a in range(t-f):
                for b in range(t-f-a):
                    # j, f, a, b mean r^j (a+b*r + M^f(z)).
                    motions.append([j,f,a,b])
    if e < 2:
        definition="(1-e*d)/2+i*sqrt(d^2-((1-e*d)/2)^2)"
    elif e == 2:
        definition="x+i*sqrt(d^2-x^2), x=(1+3*d^2)/4"
    else:
        definition="(1-i)*(1-x-i*sqrt(d^2-x^2))/4, x=(1-7*d^2)/2"
    return dict(n=n,t=t,e=e, point="sum_i (x_i+y_i*Y+z_i*B)*r^i",Y="i*B" if e==3 else "d",
                r="exp(2*pi*i/n)",d="abs(1-r)",B=definition,
                action="[j,f,a,b] -> r^j*(a+b*r+M^f(z)), M(z)=1+r-"+("r*conj(z)" if e<2 else "z"),
                prototype=proto,motions=motions)


def image(p, op, e):
    j,f,a,b = op
    n = len(p[0])
    v = add(atom(n,j,a+f),atom(n,j+1,b+f))
    flip=f if e<2 else 0
    return [add(v,move(z,j+flip,flip,(-1)**f,e)) for z in (p[::-1] if flip else p)]


def residual(polys,frame):
    cnt = Counter(edge for poly in polys+[frame[::-1]] for edge in cycle(poly))
    return sum(max(0,cnt[a,b]-cnt[b,a]) for a,b in cnt)


def make_complex(n,e):
    r = exp(2j*pi/n)
    d = abs(1-r)
    a = ((1-e*d)/2 if e<2 else ((1+3*d*d)/4 if e==2 else (1-7*d*d)/2))
    B = a+1j*sqrt(d*d-a*a)
    if e==3:
        B = (1-1j)*(1-B)/4
    Y = 1j*B if e==3 else d
    return lambda v: sum((x+y*Y+z*B)*r**i for i,(x,y,z) in enumerate(v))


def audit(record):
    n,t,e = (record[key] for key in ('n','t','e'))
    p = [tuple(map(tuple, v)) for v in record['prototype']]
    ops = record['motions']
    assert len(set(map(tuple,ops))) == len(ops) == n*t*t
    basis = [add(atom(n,x=1),atom(n,1,-1)),atom(n,z=1)]
    if e in (1,3):
        basis.append(atom(n,y=1))
    if e>=2:
        basis.append(atom(n,x=1,y=-2 if e==3 else 0,z=-2))
    allowed = {move(v,j,f,s,e) for j in range(n) for v in basis for f in range(2 if e<2 else 1) for s in [1,-1]}
    panels = [image(p,op,e) for op in ops]
    assert all(add(a,move(b, sign=-1)) in allowed for P in panels for a,b in cycle(P))
    frame = [add(atom(n,j,t-h),atom(n,j+1,h)) for j in range(n) for h in range(t)]
    counts = Counter(frozenset(edge) for P in panels for edge in cycle(P))
    assert set(counts.values()) == {1,2}
    assert sum(val==1 for val in counts.values()) == n*t
    first_flip = next(i for i,op in enumerate(ops) if op[1])
    bad = ops[first_flip].copy()
    bad[1] = 0
    faulty = panels.copy()
    faulty[first_flip] = image(p,bad,e)
    faults = [residual(polys,frame) for polys in
              [panels,panels[1:],[panels[0]]+panels,faulty]]
    assert faults[0]==0 and min(faults[1:])>0
    print(n,len(ops),'edges per tile',len(p),'single, paired',n*t,len(counts)-n*t,
          'residual correct, omitted, duplicate, missing M',faults)
    return p, panels


def mix(a,b,t):
    def channel(i):
        return round(int(a[i:i+2],16)*(1-t)+int(b[i:i+2],16)*t)
    return '#' + ''.join('%02x'%channel(i) for i in (0,2,4))


def ink(op,n,t):
    j,f,a,b = op
    # Each row receives its own family of hues.
    layers = [('123350','127d84'),('dc633a','ffbd62'),('266899','63c6b9'),
              ('a73748','ef9360'),('4aa7af','cce7cb')]
    base,tip = layers[2*(a+b)+f]
    tone = (j*(a+b+1)+a+.5)/(n*(a+b+1))
    return mix(base,tip,tone)


def draw(rec,p,panels,focus=False):
    n,t,e = (rec[k] for k in ('n','t','e'))
    to_z = make_complex(n,e)
    scale = 455/t
    turn = 1j if n%2 else exp(1j*(pi/2-pi/n))
    points = lambda pp: [(500+(turn*to_z(z)).real*scale,500-(turn*to_z(z)).imag*scale) for z in pp]
    def encode(xy):
        return ' '.join(f'{x:.7f},{y:.7f}' for x,y in xy)
    title = f'正 {n} 边形分成 {len(panels)} 份, 每份为等边 {len(p)} 边形'
    items = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1000 1000" width="1000" height="1000">',
             f'<title>{title}</title>','<rect width="1000" height="1000" fill="#fcfaf4"/>',
             '<g stroke="#fffdf6" stroke-width="2.2" stroke-linejoin="round">']
    tones=set()
    for i,(op,panel) in enumerate(zip(rec['motions'],panels)):
        fill = ink(op,n,t)
        if focus:
            fill = '#ec5a2a' if i==0 else ('#d2e0e3','#b3c8ce','#e3ebea')[(op[0]+op[1]+op[2]+op[3])%3]
        tones.add(fill)
        items.append(f'<polygon id="p{i}" fill="{fill}" points="{encode(points(panel))}"/>')
    if not focus:
        assert len(tones)==len(panels)
    frame = [atom(n,j,t) for j in range(n)]
    items += ['</g>',f'<polygon fill="none" stroke="#213b4d" stroke-width="3.2" stroke-linejoin="round" points="{encode(points(frame))}"/>','</svg>']
    fn=root/('equal-%d-%d%s.svg'%(n,len(panels),'-focus' if focus else ''))
    fn.write_text('\n'.join(items)+'\n')
    # Read actual SVG vertices and compare directly with complex motions.
    xml = ET.parse(fn).getroot()
    r = exp(2j*pi/n)
    worst=0
    polys=xml.findall('.//{http://www.w3.org/2000/svg}g/{http://www.w3.org/2000/svg}polygon')
    assert len(polys)==len(panels)
    for g,(j,f,a,b) in zip(polys,rec['motions']):
        pairs=g.attrib['points'].split()
        assert len(pairs)==len(p)
        for pair,z0 in zip(pairs,(p[::-1] if f and e<2 else p)):
            x,y = map(float,pair.split(','))
            z=to_z(z0)
            alt = 1+r-(r*z.conjugate() if e<2 else z)
            wanted = turn*scale*r**j*(a+b*r+(alt if f else z))
            worst=max(worst,abs(complex(x-500,500-y)-wanted))
    assert worst < 1e-6
    print(fn.name,'max display error (numerical)',f'{worst:.3g}')


if __name__=='__main__':
    fn = root/'equal-arms.json'
    fn.write_text(json.dumps([records(n,t) for n,t in examples],separators=(',',':'))+'\n')
    for rec in json.loads(fn.read_text()):
        p,panels = audit(rec)
        for focus in (False,True):
            draw(rec,p,panels,focus)
