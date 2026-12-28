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
A=196608
B=393216
N=2**34
u=q(.000008)
al=F(B,N)
d=q(.1735)
h=2*P/A
rho=F(416,A)

# Arc kernel, lower bound on arbitrary periodic translate
for x,y in [(.0,1.4),(.4,1.19),(.65,.73),(.79,0)]:
    assert (q(y)+q(.192))**2<4*(q(.64)-q(x)**2)
area=q(.40)*q(2.59)+q(.25)*q(1.92)+q(.14)*q(.73)
assert area==q(1.6182) and area-q(.73)*q(.413)**2/(4*q(.14))>q(1.39)
norm=3*(q(.82)**2+q(.04)**2/20)
assert q(.47)<3/(P*norm)<3/(p*norm)<q(.475)
assert q(.47)*q(1.39)>q(.65) and q(.475)*q(2.836132)<q(1.35)
assert q(1.5)*q(.475)/q(.04)<18 and 6*q(.475)/q(.04)**2<1800

assert A**3==27*2**32*65536 and 27*2**32>22*2**28
assert al<F(1,206**2) and q(.1737)*al+F(20100,N**2)<u
assert h<q(.000032) and A*d>34110 and F(20100,27*2**32)<q('2e-7')
assert F(160,A)+F(100*B*20100,N*N)+B*u*u/(2*p)<q(.001)
assert 6*al*q(1.3)+q(.003)<q(.004) and 16*u<q(.00013)
assert 2*(q(1.001)+3*q(.98)*q(.788))/151+4*al+q(.001)<q(.046)
assert q(.42)*(2*q(.87)+q(.98))+q(.585)*q(.271)+q(.046)<q(1.35)
assert q(.585)*(q(.12)+2*q(.98)+q(1.15))+q(.001)<q(1.90)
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
                    (q(.1156),q(.137),q(2.34),max(q(1.90),q(.585)*(q(1.27)+q(4.5)*x)+q(.001)))]:
        total=(e+(2*M+q(.00026)+q(.004)*q(.14))/(C-w/F(A)))*A/(C*a)
        print("column",a,float(total))
        assert total<q(26.5)
var=(13*(14+5*al)+280*(3+5*al))*(2*q(.783)+F(11000,A))+300*P*q(.783)+F(225000,A)
assert var<2400 and q(26.5)*q(.783)<q(20.75)
assert q(.2)-h>1/q(5.01)
assert q(.2)*q(.819)/(q(.2)-h)+q(5.01)*h<q(.820)
assert (q(.820)+15*h)*(q(.89)+15*h)<q(.74)
gt=14*q(20.75)*(1+30*h)**29+q(.74)**14*2450/q(.52)
assert gt<369 and (1+30*h)*369+q(26.5)*q(.435)<385
assert P*q(5.79)*q(1.70)*q(5.01)*q(.475)*385/A<q(.145)
assert q(5.79)*q(.318)*(2+30*h)*385<1420
assert 8/(A*d)+2/(N**9*A*d)<q(.000235)
bias=18*q(1.23)*P**2/(2*N*A*d)+900*q(1.23)**2*P**2/(A*d)**2+18*q(.625e-9)
assert bias+36/(N**9*A*d)<q(.000013)
r,t=q(.841),q(.096)
assert P*r*r+2*r*q(.605)+q(.413)*q(.192)<q(3.32)
assert q(.413)*(r+t)**2+2*r*t*t+4*r**3/3+P*t*r*r<q(1.39)
assert q(1.39)+q(.16)*q(3.32)+q(2.096)*q(.16)**2+q(.318)*q(2.836132)<q(2.90)
assert 2*q(.192)*q(2.415)<q(.969)
assert 2*(q(.205)*q(.23))>q(.09)
print("transfer",float(var),float(gt))

be,bt=q(.227983),q(.228017)
assert q(.228)-h/2>be and q(.228)+h/2<bt
def i1(x,y):
    return cl(.259)*(cl(x)-cu(x)**3/3-cu(y)+cl(y)**3/3)-su(.259)*(su(y)**3-sl(x)**3)/3
for c,coef,sectors in [(q(.241),q(3.60),[(.667,.786),(.857,1.06)]),
                       (q(.269),q(5.15),[(.517,.636),(.703,.900)])]:
    c0,c1=c-q(.0001),c+q(.0001)
    assert (1-u)*(c-P/(A*d))*(1-u*u/6)>c0 and (1+u)*(c+P/(A*d))<c1
    lo=sectors[0][0]
    hi=sectors[1][1]
    assert 2*c0*sl(lo)*cl(bt)>q(.205) and 2*c1*su(hi)<q(.4221)
    assert q(hi)-q(lo)<2*be-q(.060)
    assert 4*c0**2*sl(lo)**2*sl(2*be)>q(.019)
    assert coef*sl(q(lo)-q(.259))>q(1.30)
    factor=4*c0**2*sl(2*be)/(2*P)
    grid=factor*coef*sum(i1(x,y) for x,y in sectors)-4*q(.4221)**2*q(5.15)/A
    print("grid",float(grid))
    assert grid>q(.006)
for r,lo,x1,x2,hi in [(1,.408,1.045,1.054,1.319),(q(1.25),.258,.895,.900,1.159)]:
    assert 1+r*r-2*r*cu(lo)>(q(.27)+4*u)**2
    assert 1+r*r-2*r*cl(hi)<(q(1.25)-4*u)**2
    assert 1+r*r-2*r*cl(x1)<(1-4*u)**2
    assert 1+r*r-2*r*cu(x2)>(1+4*u)**2
assert q(.405)*q(.999)*(1-u)**2>q(3.60)*q(.111)
assert q(.58)*q(.999)*(1-u)*(q(1.25)-u)>q(5.15)*q(.139)
assert q(.4221)*cu(be)<q(.413) and q(.4221)*su(bt)<q(.096)
assert sl(be)>q(.23)*cu(be)
assert P*(1+u)/(q(.2409)*d)<q(75.2)
assert q(75.2)*cu(be)+q(1.002)*P<77 and 3*q(75.2)*su(bt)+q(1.002)*P<55
assert 66*(2*p-P*al)*(1-rho**2/24)>414 and 66*(2*P+P*al)<416
assert ((55+77*F(209,A))/(2*cl(bt))+(77+55*F(209,A))/(2*sl(be)))/414<q(.5)
assert 66*(2*P+P*al)/2<209
assert 28*33*h+4*u+3*q(.301)*u+7*h<q(.030)<q(.259)-bt
assert 77**2+55**2<(414*q(.23))**2
assert 14*q(.501)*rho<q(.015)
assert q(.4221)*(q(1.501)+q(.015))<q(.641)
assert q(.4221)*(su(bt)+q(.501)*su(.259)+q(.015))<q(.1561)
assert q(.2409)*sl(.258)>q(.06)
assert q(.501)+(q(.015)+q(.501)*h/2)/q(.44)<q(.536)
assert q(.501)*(1+q(.031)/q(.44))<q(.537)
assert (q(.1561)+2*h)/(1-q(1.001)*u)<q(.157)*(1-u*u/6)
assert 4*P*36*1420/A<4
assert 8/(A*d)+q(.273)*P/(400*d)<q(.026)
assert (1-u)*(q(.008)-P/(A*d))*(1-u*u/6)>q(.00790)
assert (1+u)*(q(.008)+P/(A*d))<q(.00810)
assert 2*q(.00790)*sl(.549)>q(.008)
assert 2*q(.00810)*su(.551)<q(.009)
assert 2*q(.038)/(q(.008)*q(.44))+1<33
assert q(1.5)*h+q(1.011)*u+q(1.011)**3*u**2/6<q(.0001)
assert 2**5*F(31,30)**10*rho<q(.64)**5
k=30
v=16*2**k*2**24*k*k*A**8
assert v*3*10**7*rho**(k-1)<q(.01)
assert (v*F(2,A**100))**5*rho**(k-1)<q(.01)**5
U=q(26.5)*q(2.001)*q(.318)
D=q(2.836132)*q(.000013)*1420
C1=q(.475)*q(2.001)*q(26.5)*q(2.90)+7*D
C2=q(.35)*U+D
main=(20*q(.969)*q(26.5)+2*C1+18*C2)/(q(.006)*A)
extra=q(.23)*26000*q(.4221)/q(.006)*(34*rho**3+4*sum(2*(2**l-1)*rho**j for j,l in [(4,6),(6,10),(10,18),(18,29)]))+q(1e-8)
print("fees",float(main),float(extra))
assert main<q(.655) and extra<q(.147)
assert q(.802)+(q(.145)+F(1,A*A))/q(1.30)+q(1e-8)<q(.915)
assert (F(40,33)+F(225,443))**2<3
print("outer scalar checks complete")
