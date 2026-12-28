from fractions import Fraction as F
from math import factorial

def q(x):
    return F(str(x))

def series(x, n, s):
    x=q(x)
    return sum((-1)**j*x**(2*j+s)/factorial(2*j+s) for j in range(n+1))

def sl(x): return series(x,11,1)
def su(x): return series(x,12,1)
def cl(x): return series(x,11,0)
def cu(x): return series(x,12,0)

p,P=q(3.14159),q(3.14160)
A=131072
B=393216
N=2**34
u=q(.000008)
al=F(B,N)
d=q(.1735)
h=2*P/A
rho=F(403,A)

# Arc kernel, lower bound on arbitrary periodic translate
for x,y in [(.0,1.4),(.4,1.19),(.65,.73),(.79,0)]:
    assert (q(y)+q(.192))**2<4*(q(.64)-q(x)**2)
area=q(.40)*q(2.59)+q(.25)*q(1.92)+q(.14)*q(.73)
assert area==q(1.6182) and area-q(.73)*q(.413)**2/(4*q(.14))>q(1.39)
norm=3*(q(.82)**2+q(.04)**2/20)
assert q(.47)<3/(P*norm)<3/(p*norm)<q(.475)
assert q(.47)*q(1.39)>q(.65) and q(.475)*q(2.836132)<q(1.35)
assert q(1.5)*q(.475)/q(.04)<18 and 6*q(.475)/q(.04)**2<1800

assert A**3==2**35*65536 and 2**35>22*2**28
assert al<F(1,206**2) and q(.1737)*al+F(20100,N**2)<u
assert h<q(.000048) and A*d>22740 and F(20100,2**35)<q('6e-7')
assert F(160,A)+F(100*B*20100,N*N)+B*u*u/(2*p)<q(.0015)
assert 6*al*q(1.3)+q(.003)<q(.004) and 16*u<q(.00013)
assert 2*(q(1.001)+3*q(.98)*q(.788))/151+4*al+q(.0015)<q(.046)
assert q(.42)*(2*q(.87)+q(.98))+q(.585)*q(.271)+q(.046)<q(1.35)
assert q(.585)*(q(.12)+2*q(.98)+q(1.15))+q(.0015)<q(1.90)
def J(x): return q(x)/2-sl(2*q(x))/4
def foot(r,t):
    return (r-u)**2+(1-u)**2-2*(r+u)*(1+u)*cu(t)
for r,t in [(1,1.351),(q(1.25),1.16)]:
    assert foot(r,t)>q(1.25001)**2
assert foot(1,.272)>q(.27001)**2
assert (1+u)**4*(q(.42)*J(1.351)+q(.585)*J(.272))/p+F(7,A)<q(.0774)
assert (q(1.25)+u)**2*(1+u)**2*q(.585)*J(1.16)/p+F(7,A)<q(.1156)
for a in [A,B]:
    x=q(.1737)*a*a/(p*N)
    for M,C,w,e in [(q(.0774),q(.1096),2,max(q(1.35),q(.42)*(q(.98)+q(4.5)*x)+q(.585)*q(.271)+q(.046))),
                    (q(.1156),q(.137),q(2.34),max(q(1.90),q(.585)*(q(1.27)+q(4.5)*x)+q(.0015)))]:
        total=(e+(2*M+q(.00026)+q(.004)*q(.14))/(C-w/F(A)))*A/(C*a)
        print("column",a,float(total))
        assert total<q(26.5)
var=(13*(14+5*al)+q(70.2)*(3+5*al))*(2*q(.783)+F(11000,A))+300*P*q(.783)+F(225000,A)
assert var<1400 and q(26.5)*q(.783)<q(20.75)
assert q(.2)-h>1/q(5.01)
assert q(.2)*q(.819)/(q(.2)-h)+q(5.01)*h<q(.820)
assert (q(.820)+15*h)*(q(.89)+15*h)<q(.74)
gt=12*q(20.75)*(1+30*h)**25+q(.74)**12*1450/q(.52)
assert gt<335 and (1+30*h)*335+q(26.5)*q(.435)<350
assert P*q(5.79)*q(1.70)*q(5.01)*q(.475)*350/A<q(.20)
assert q(5.79)*q(.318)*(2+30*h)*350<1420
assert 8/(A*d)+2/(N**9*A*d)<q(.00036)
bias=18*q(1.23)*P**2/(2*N*A*d)+900*q(1.23)**2*P**2/(A*d)**2+18*q(.625e-9)
assert bias+36/(N**9*A*d)<q(.000030)
r,t=q(.841),q(.096)
assert P*r*r+2*r*q(.605)+q(.413)*q(.192)<q(3.32)
assert q(.413)*(r+t)**2+2*r*t*t+4*r**3/3+P*t*r*r<q(1.39)
assert q(1.39)+q(.16)*q(3.32)+q(2.096)*q(.16)**2+q(.318)*q(2.836132)<q(2.90)
assert 2*q(.192)*q(2.415)<q(.935)
assert 2*(q(.205)*q(.23))>q(.09)
print("transfer",float(var),float(gt))

be,bt=q(.227976),q(.228024)
assert q(.228)-h/2>be and q(.228)+h/2<bt
def i1(x,y):
    return cl(.234)*(cl(x)-cu(x)**3/3-cu(y)+cl(y)**3/3)-su(.234)*(su(y)**3-sl(x)**3)/3
for c,coef,sectors in [(q(.241),q(3.60),[(.667,.786),(.857,1.06)]),
                       (q(.269),q(5.15),[(.517,.636),(.703,.900)])]:
    c0,c1=c-q(.00015),c+q(.00015)
    assert (1-u)*(c-P/(A*d))*(1-u*u/6)>c0 and (1+u)*(c+P/(A*d))<c1
    lo=sectors[0][0]
    hi=sectors[1][1]
    assert 2*c0*sl(lo)*cl(bt)>q(.205) and 2*c1*su(hi)<q(.4221)
    assert q(hi)-q(lo)<2*be-q(.060)
    assert 4*c0**2*sl(lo)**2*sl(2*be)>q(.019)
    assert coef*sl(q(lo)-q(.234))-q(.2)>q(1.20)
    factor=4*c0**2*sl(2*be)/(2*P)
    cut=q(.741) if coef<4 else q(.636)
    penalty=(cut-q(lo))/2-(sl(2*cut)-su(2*q(lo)))/4
    grid=factor*(coef*sum(i1(x,y) for x,y in sectors)-penalty*q(.20))-6*q(.4221)**2*q(5.15)/A
    print("grid",float(grid))
    assert grid>q(.00650)
for r,lo,x1,x2,hi in [(1,.408,1.045,1.054,1.319),(q(1.25),.258,.895,.900,1.159)]:
    assert 1+r*r-2*r*cu(lo)>(q(.27)+4*u)**2
    assert 1+r*r-2*r*cl(hi)<(q(1.25)-4*u)**2
    assert 1+r*r-2*r*cl(x1)<(1-4*u)**2
    assert 1+r*r-2*r*cu(x2)>(1+4*u)**2
assert q(.405)*q(.999)*(1-u)**2>q(3.60)*q(.111)
assert q(.58)*q(.999)*(1-u)*(q(1.25)-u)>q(5.15)*q(.139)
assert q(.4221)*cu(be)<q(.413) and q(.4221)*su(bt)<q(.096)
assert sl(be)>q(.23)*cu(be)
assert P*(1+u)/(q(.24085)*d)<q(75.2)
assert q(75.2)*cu(be)+q(1.0024)*P<77 and 3*q(75.2)*su(bt)+q(1.0024)*P<55
assert 64*(2*p-P*al)*(1-rho**2/24)>401 and 64*(2*P+P*al)<403
assert ((55+77*F(202,A))/(2*cl(bt))+(77+55*F(202,A))/(2*sl(be)))/401<q(.5)
assert 64*(2*P+P*al)/2<202
assert 19*32*h+4*u+3*q(.301)*u+7*h<q(.030)<q(.259)-bt
assert 77**2+55**2<(401*q(.237))**2
assert 2*q(.5012)*rho/(1-rho)<q(.00310) and q(.5)+q(150.4)/A<q(.5012)
assert q(.4221)*(q(1.5012)+q(.00310))<q(.636)
assert q(.4221)*(su(bt)+q(.5012)*su(.259)+q(.00310))<q(.152)
assert q(.24085)*sl(.258)>q(.06)
assert q(.5012)+(q(.00310)+q(.5012)*h/2)/q(.44)<q(.510)
assert q(.5012)*(1+q(.031)/q(.44))<q(.537)
assert (q(.152)+2*h)/(1-q(1.001)*u)<q(.153)*(1-u*u/6)
assert 4*P*36*1420/A<5
assert 8/(A*d)+q(.273)*P/(400*d)<q(.026)
assert (1-u)*(q(.008)-P/(A*d))*(1-u*u/6)>q(.00785)
assert (1+u)*(q(.008)+P/(A*d))<q(.00815)
assert 2*q(.00785)*sl(.549)>q(.008)
assert 2*q(.00815)*su(.551)<q(.009)
assert 2*q(.038)/(q(.008)*q(.44))+1<33
assert q(1.5)*h+q(1.011)*(q(1.001)+q(1.5)*h)*u+q(1.011)**3*u**2/6<q(.0001)
assert 2**5*F(22,21)**10*rho<q(.70)**5
k=21
v=16*2**k*2**24*k*k*A**4
assert v*3*10**7*rho**(k-1)<q(.0001)
assert (v*F(2,A**100))**5*rho**(k-1)<q(.0001)**5
U=q(26.5)*q(2.001)*q(.318)
D=q(2.836132)*q(.000030)*1420
C1=q(.475)*q(2.001)*q(26.5)*q(2.90)+7*D
C2=q(.35)*U+D
main=(20*q(.935)*q(26.5)+2*C1+18*C2)/(q(.00650)*A)
extra=q(.237)*5600*q(.4221)/q(.00650)*(34*rho**3+sum((2*(2**l-1)+4)*rho**j for j,l in [(4,6),(6,10),(10,18),(18,20)])/q(.88))+q(1e-8)
print("fees",float(main),float(extra))
assert main<q(.886) and extra<q(.089)
assert q(.886)+q(.089)+q(.001)<=q(.976)
assert 3*32*h+4*u+3*q(.301)*u+7*h<q(.005) and bt+q(.005)<q(.234)
assert q(.225)+q(.8)*cu(1.08)<cl(.90)
assert q(.225)+q(.8)*cl(.48)>cu(.40)
assert q(3.60)*q(.431)*cl(1.257)>q(.2) and q(5.15)*q(.025)<q(.12)*q(1.20)
assert sl(be)>q(.2319)*cu(be) and su(bt)<q(.2322)*cl(bt)
assert q(2.082)**2+q(.4)**2<q(2.13)**2
assert q(2.13)/cl(.001)<q(2.2) and 4*q(2.2)+4*P*q(.01)<10
assert 800*8*(F(64,A*A)+512)<2**23
assert (F(100,91)+F(225,362))**2<3
assert q(1.25)*q(.1737)*(1+q(1e-8))/p < q(.070)
assert q(1.251)**2/131072+4*q(1.251)*q(.070)<q(.351)
assert 20*10*13+2*10*13+13*(40+50*al)+q(70.2)*(30+50*al)+1+5<5600
assert (13*(14+5*al)+q(70.2)*(3+5*al))*(2*q(.783)+F(11000,131072))+300*P*q(.783)+F(225000,131072)<1400
assert 4*P*36*1420/131072<5
print("weighted scalar checks complete")
