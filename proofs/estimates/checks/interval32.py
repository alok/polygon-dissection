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
# Reverse two-annulus step at 98304 <= a <= b/2048
A=98304
B=65536
al=F(1,2048)
u=q(.000085)
h=2*P/A
d=q(.1735)
assert q(.1737)*al+F(100,2**64)<u
assert h<q(.000064) and A*d>17000
assert 6*al*q(1.4)+q(.003)<q(.008)
def J(x): return q(x)/2-sl(2*q(x))/4
def foot(r,t):
    return (r-u)**2+(1-u)**2-2*(r+u)*(1+u)*cu(t)
for rr,theta in [(1,1.353),(q(1.25),1.162)]:
    assert foot(rr,theta)>(q(1.25)+2*u)**2
assert foot(1,.274)>(q(.27)+2*u)**2
assert (1+u)**4*(q(.42)*J(1.353)+q(.585)*J(.274))/p+F(7,A)<q(.079)
assert (q(1.25)+u)**2*(1+u)**2*q(.585)*J(1.162)/p+F(7,A)<q(.119)
assert 16*u<q(.0014)
for M,C,w,e in [(q(.079),q(.1096),2,q(2.28)),(q(.119),q(.137),q(2.34),q(3.24))]:
    total=(e+(2*M+q(.0028)+q(.008)*q(.14))/(C-w/F(A)))/C
    print("column before rescaling",float(total))
    assert total<39 and total*B/A<q(26.5)
assert q(1.25)*q(.1737)*(1+q(1e-8))/p<q(.070)
var=(13*(14+5*al)+q(70.2)*(3+5*al))*(2*q(.783)+F(11000,A))+300*P*q(.783)+F(225000,A)
assert var<1450
assert (q(2.13)*u/q(.26)/q(.999)+P/A)<q(.001)
assert 20*10*13+2*10*13+13*(40+50*al)+q(70.2)*(30+50*al)+1+11<5600
assert q(1.5)*h+q(1.011)*(q(1.001)+q(1.5)*h)*u+q(1.011)**3*u**2/6<q(.00020)
assert q(.121)+q(.51)*q(.681)*(h+q(.30)*u)+q(.00040)<q(.122)
assert 5*26*h+4*u+3*q(.52)*u+7*h<q(.015)
assert (23*26+8)*h+4*u+3*q(.52)*u<q(.059)
assert 4*h+4*u<q(.001)
for rr,lo,x1,x2,hi in [(1,.406,1.040,1.054,1.315),(q(1.25),.248,.890,.904,1.144)]:
    assert 1+rr*rr-2*rr*cu(lo)>(q(.27)+4*u)**2
    assert 1+rr*rr-2*rr*cl(hi)<(q(1.25)-4*u)**2
    assert 1+rr*rr-2*rr*cl(x1)<(1-4*u)**2
    assert 1+rr*rr-2*rr*cu(x2)>(1+4*u)**2
assert q(.405)*q(.999)*(1-u)**2>q(3.60)*q(.111)
assert q(.58)*q(.999)*(1-u)*(q(1.25)-u)>q(5.15)*q(.139)
assert 90*(2*p-P*al)*(1-F(566,A)**2/24)>564 and 90*(2*P+P*al)<566
assert 2*h+q(1.36)**2*u/(2*(1-2*u))<q(.001)
assert q(.159)*(1+u)+q(1.002)*h<q(.160)
assert (1-u)*(q(.008)-P/(A*d))*(1-u*u/6)>q(.00770)
assert (1+u)*(q(.008)+P/(A*d))<q(.00830)
assert P*(1+u)/(q(.2997)*d)<q(60.5)
for c in [q(.300),q(.340)]:
    assert (1-u)*(c-P/(A*d))*(1-u*u/6)>c-q(.00030)
    assert (1+u)*(c+P/(A*d))<c+q(.00030)
print("double ring complements complete")

# Reverse one-annulus intermediate step
A=2**21
b=2**32
h=2*P/A
al=F(1,16)
u=q(.016)
v=q(.241)
J0=q(.984)**2/(2*P)
assert F(b,2048)==A and A*v/(2048*2*P)>39
assert u>al/4 and q(.984)**2/4>v
assert J0*(1-q(.334)*al)-q(2.08)/A>q(.150)
assert 1/(2*p)+q(2.08)/A<q(.160)
assert 2+2*al*q(.160)+q(.003)+2*q(1.017)<q(4.07)
assert 2*q(1.017)+q(3.01)*al*(q(.160)+F(3,A))+q(.003)<q(2.08)
assert (q(4.07)+q(2.08))/q(.150)<42
assert q(.983)**2*q(.99999)**2-((q(1.017)**2+q(1.00001)**2-q(.983)**2)/2)**2>q(.78)**2
assert q(.78)/q(1.017)>q(.7)
assert q(.983)*sl(.270)>q(.262)
assert q(.971)**2<q(.984)**2
assert q(.017)**2+4*q(1.017)*su(.485)**2<q(.971)**2
assert q(.972)/2+q(.0162)/q(.261)<q(.56)
assert 2*q(.01601)/(q(.261)*q(.8)*p)+F(2,b)<q(.06)
assert q(.94)*q(.262)*q(.937)/q(.160)>q(1.4)
assert q(.25)+F(1,39)<q(.276)
assert q(.4498)<(q(.45)-P/(A*v))*(1-q(.008)**2/6)*(1-q(1e-8))
assert (q(.45)+P/(A*v))*(1+q(1e-8))<q(.4501)
assert 2*q(.4498)*sl(.48)>q(.415) and 2*q(.4501)*su(.765)<q(.625)
assert q(.625)*cu(.17999)<q(.616) and q(.625)*su(.18001)<q(.112)
assert q(.415)*cl(.18001)>q(.408)
assert q(.415)**2*sl(.35998)>q(.060)
Z=q(.00420)
assert q(.2849)*4*q(.4498)**2*sl(.6224)**2*sl(.35998)/(2*P)>Z
assert q(.625)**2*su(.36002)/Z<34
assert h<q(.000003)
assert q(1.017)*q(.276)/2+2*h<q(.141)
assert q(1.017)*q(.276)**2*u/8+2*h+q(1e-6)<q(.001)
assert q(.4498)*sl(.299) > q(.13)
assert q(.625)*(1+q(.50002))<q(.938)
assert q(.112)+q(.625)*q(.50002)*su(.188)<q(.171)
assert (q(.171)+q(.451))**2*u/(2*q(.98))+3*h<q(.004)
assert q(.622)*u/q(.98)<q(.0102)
assert 39*64*h+q(.18001)<q(.188)
assert q(.765)+q(.188)+q(.004)+q(.0102)<q(.97)
assert q(.48)-q(.188)-q(.004)-q(.0102)>q(.27)
assert P*(1+q(1e-8))/(q(.4498)*v)<30
assert 64*2*p*(1-F(403,A)**2/24)>401 and 64*2*P<403
assert q(.5)+F(30,A)<q(.50002)
assert F(68,401)/sl(.35998)<q(.5)
assert F(1,39)/q(.25)+q(.342)/(q(.98)*q(.25))<q(1.56)
assert (q(2.002)+q(.616))*(q(.282)+q(.224))<q(1.34)
assert (1+q(2.08)*u)**2/(2*p)+F(3,A)+q(1.071)*u<q(.35)
assert (q(4.16)/p+q(1.071))/4+F(3,A)<q(.73)
assert 2*(q(.73)*(500+800*al)+q(11)/4)<820
assert 14*18*100+15*11*u+q(.35)*(15*(600+800*al)+205*820)<100000
main=42*58*q(1.34)*q(1.56)/(Z*A)
rho=F(403,A)
extra=4*q(1.56)*100000*q(.625)/Z*sum(2*(2**k-1)*rho**j for j,k in [(3,4),(4,6),(6,10),(10,17),(17,40)])+q(1e-8)
print("single ring fees",float(main),float(extra))
assert main<q(.59) and extra<q(.03)
rf=F(1900,A)
assert 1870<2*p*(300-F(1,32))*(1-rf**2/24) and 2*P*(300+F(1,32))<1900
assert 1/(8*sl(.35998))<q(.5)
assert 2*rf<q(.01)
assert 2**5*rf<q(.6)**5
assert 1152*2**41*2048*A*q(1e7)*rf**40<q(.001)
assert (1152*2**41*2048*A*F(2,A**100))**5*rf**40<q(.001)**5
assert F(2**32,2048)==A and 2**32>11*2**28
assert F(1,2)*2**10-1>500
assert F(17,16)<F(98304,65536)
assert q(.938)+q(.451)*q(.50002)<q(1.164)
assert q(1.164)**2*u/(2*q(.98))+3*h<q(.012)
assert q(1.39)**2*u/(2*q(.98))+3*h<q(.017)
assert q(1.39)*u/q(.98)+h<q(.023)
assert q(.017)**2+4*q(1.017)*su(.49)**2<q(.984)**2
assert q(.50002)/sl(.35998)<2
print("interval32 scalar checks complete")
