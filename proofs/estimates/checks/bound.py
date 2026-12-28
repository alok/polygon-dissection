from fractions import Fraction as q
from math import factorial
from sympy import symbols, cancel
def sn(x,n=5):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(n+1))
def cs(x,n=5):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def expmin(x):
    return sum(x**i/factorial(i) for i in range(12))
p,P=q('3.14159'),q('3.14160')
a=14000
h=2*P/a
D=q('.11238')
l=q('1.113')
delta=q('.00445')
assert l*2*P/(7000*q('.2247'))<delta
assert q('.502')/(2*p)+(1+q('.502')/a)*8*q('1.225')/p/350<q('.091')
assert q('.833')/(2*P)-q('2.11')/a>q('.132')
assert 2*p*(q('.833')-q('.502')/a)/(q('.865')+2*P*q('2.11')/a)>q('6.01')
assert 2*P*(q('.865')+q('.502')/a)/q('.833')<q('6.53')
assert expmin(q('.447'))>q(25,16) and expmin(q('1.387'))>q('4.00001')
assert l*q('.16')+q('.5')/(2*p)*((1+q('0.000002'))*(q('.447')/q('.65')+q('1.387')/q('.82'))-q('.99999'))<q('.29')
assert q('1.047')+q('.29')+q('.16')+q(80,a)+q('.01')<q('1.52')
assert q('6.53')*(q('1.52')+(q('2.01')*q('.1065')*q('.93')+q('.091')*q('.16'))/q('.132'))<q('20.55')
b=q('.681')
w=q('.767')/sn(b)
v=q('.767')/sn(b,4)
assert (w+delta)<q('1.224')
assert q('.763')<(v-delta)*sn(b-h/2)
assert (w+delta)*sn(b+h/2,4)<q('.771')
assert q('.942')<(v-delta)*cs(b+h/2)
assert (w+delta)*cs(b-h/2,4)<q('.951')
assert q('.764')*q('.2247')/P-q(2,7000)>q('.05435')
assert q('.764')*q('1.225')<q('.936')
assert q('1.224')*D/(2*(1+D-q('1e-12')))<sn(q('.063'))
assert q('1.251')*q('.771')+q('.01')<q('.975')
assert q('1.251')*q('.951')+q('.01')<q('1.20')
assert 2*q('.763')*q('.942')>q('1.437')
assert cs(b-h/2,4)+q('1.224')*D/2<q('.85')
assert sn(q('1.412'))>q('.985')
assert q('.91')/(2*q('4.999')*q('.985'))<sn(q('.093'))
assert cs(q('.706'),4)+q('.094')<q('.86')
assert 5*(1-(5*h/2)**2/6)>q('4.999')
assert q('.86')*5/q('4.999')<q('.91')
assert q('.093')+14*h<q('.100')
assert q('.951')+q('1.41')*5*delta<1
for low,high,k,H in [('.615','.747','1.43','.53'),('.605','.807','1','.568')]:
    for x in (0,D):
        t=1+x
        assert 2*t*sn(q(low)/2)-q(k)*x-q('1e-12')>q('.49')
        assert 2*t*sn(q(high)/2,4)+q(k)*x+q('1e-12')<q('.99')
        assert t*t*sn(q(low))-q(k)*t*x-q('1e-12')>q(H)
reserve=q('.5')+q('6.01')*q('.568')*(q('.815')-q(1,a))
assert reserve>q('3.26')
assert 3200/(q('1.437')*q('.2247'))<10000
L=q('.05435')
def costs(t):
    return (58*q('20.55')/(L*t),34*10000*25*l*(2*P)**3/(L*t**3),256*10000*25*5*l*(2*P)**4/(L*t**4*(1-10*h)))
print([float(x) for x in costs(7000)], float(reserve))
assert sum(costs(7000))<reserve
assert sum(costs(6900))>reserve
x,y,r,s,u,v=symbols('x y r s u v')
assert cancel((s**2+r**2-1)/(2*r*s)-(s**2+r**2-(1+x))/(2*r*s)-x/(2*r*s))==0
assert cancel((x*u+y*v)**2+(x*v-y*u)**2-(u*u+v*v)*(x*x+y*y))==0
assert cancel((x-y)-r*(x-y)-(1-r)*(x-y))==0
assert cancel((x-y)+r*(x-y)-(1-r)*(x-y))!=0

# Additional checks from the proof reread.
def at(n,k):
    return sum(q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(k+1))
assert p<16*at(5,5)-4*at(239,2)<16*at(5,4)-4*at(239,1)<P
eps=q(20,a*a)
assert q('.5')+q(20,a)<q('.502')
assert q('.5')+q(20,a)>q('.501')
assert 8*q('1.37')*h+q('1.37')*a*h*h/24<q('.01')
assert (1+eps)**2/(2*p)+2*l*(1+eps)/a<q('.16')
assert (1+eps)**3/(3*p)+2*l*(1+eps)**2/a<q('.1065')
assert 4*l/(350*a)<q('.000002')
assert l*(1+eps)-q('.5')*q('.99999')/(2*P)<q('1.047')
for t0,t1,sine in [('.16','.25','.65'),('.25',1+eps,'.82')]:
    for t in map(q,[t0,t1]):
        for T in (q(1),1+D):
            for s0 in (1-eps,2*T-1+eps):
                ell=T+q('1e-12') if s0<1 else T-q('1e-12')
                cosine=(ell**2+t**2-s0**2)/(2*ell*t)
                assert cosine**2+q(sine)**2<1
assert cs(b-h/2,4)+(q('1.224')*D+h)/2<q('.85')
assert 1+(q('1.224')*D+h)/2<q('1.07')
assert q('1.43')*D<sn(q('.17'))
assert q('.615')<b-h/2-q('.063') and b+h/2+q('.063')<q('.747')
assert q('.936')+q('.951')>2*q('.942') # the coarse printed bound is too weak!
assert 1+q('.936')/q('.942')<2
assert q('1.04')**2+q('.936')**2<q('1.43')**2
assert q('1.811')<3*q('.763')
assert q('.951')+q('1.41')*5*delta<q('.983')
assert q('.771')*q('1.251')<q('.965') and q('.951')*q('.251')<q('.239')
assert q('.951')*q('1.251')<q('1.190') and q('.771')*q('.251')<q('.194')
assert (1+q('.25')/2+q('1e-12'))*(1+eps)-q('.99999')/(4*P)<q('1.047')
assert q('.5')/(2*P)*(q('.447')/q('.65')+q('1.387')/q('.82'))>0
assert 25*delta*h*h/(q('.763')*q('.97'))<q('.001')
assert 32*5*h<1
assert reserve>q('3.281')
assert sum(costs(7000))+q('.005')<q('3.269')
assert 2*q('.2247')*7000>256 and D+q(5,a)<q('.13')
print('Corrected endpoint, same C0, new angles, split reserves, and negative controls checked.')
