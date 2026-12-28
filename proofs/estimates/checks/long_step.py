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
A=65536
B=98304
N=2**32
u=q(.000008)
al=F(B,N)
d=q(.1735)
h=2*P/A
rho=F(328,A)
r,t,X=q(.841),q(.121),q(.521)
assert A**3==N*65536 and N>11*2**28
assert al<F(1,200**2) and q(.1737)*al+F(132,N**2)<u
assert h<q(.000096) and A*d>11370 and F(132,N)<q('4e-8')
assert F(160,A)+F(100*B*132,N*N)+B*u*u/(2*p)<q(.003)
assert 6*al*q(1.3)+q(.003)<q(.004) and 16*u<q(.00013)
assert 2*(q(1.001)+3*q(.98)*q(.788))/200+4*al+q(.003)<q(.047)
assert q(.42)*(2*q(.87)+q(.98))+q(.585)*q(.271)+q(.047)<q(1.35)
assert q(.585)*(q(.12)+2*q(.98)+q(1.15))+q(.003)<q(1.91)
def J(x): return q(x)/2-sl(2*q(x))/4
def foot(r,t):
    return (r-u)**2+(1-u)**2-2*(r+u)*(1+u)*cu(t)
for rr,theta in [(1,1.351),(q(1.25),1.16)]:
    assert foot(rr,theta)>q(1.25001)**2
assert foot(1,.272)>q(.27001)**2
assert (1+u)**4*(q(.42)*J(1.351)+q(.585)*J(.272))/p+F(7,A)<q(.0776)
assert (q(1.25)+u)**2*(1+u)**2*q(.585)*J(1.16)/p+F(7,A)<q(.1159)
x=q(.1737)*B*B/(p*N)
assert q(.42)*(q(.98)+q(4.5)*x)+q(.585)*q(.271)+q(.047)<q(1.35)
assert q(.585)*(q(1.27)+q(4.5)*x)+q(.003)<q(1.91)
for M,C,w,e in [(q(.0776),q(.1096),2,q(1.35)),(q(.1159),q(.137),q(2.34),q(1.91))]:
    total=(e+(2*M+q(.00026)+q(.004)*q(.14))/(C-w/F(A)))/C
    print("column",float(total))
    assert total<q(26.5)
assert q(1.25)*q(.1737)*(1+q(1e-8))/p < q(.070)
assert q(1.251)**2/A+4*q(1.251)*q(.070)<q(.351)
var=(13*(14+5*al)+q(70.2)*(3+5*al))*(2*q(.783)+F(11000,A))+300*P*q(.783)+F(225000,A)
assert var<1450 and q(26.5)*q(.783)<q(20.75)
assert q(.2)-h>1/q(5.01)
assert q(.2)*q(.819)/(q(.2)-h)+q(5.01)*h<q(.820)
assert (q(.820)+15*h)*(q(.89)+15*h)<q(.74)
gt=12*q(20.75)*(1+30*h)**25+q(.74)**12*1500/q(.52)
assert gt<350 and (1+30*h)*350+q(26.5)*q(.435)<365
assert P*q(5.79)*q(1.70)*q(5.01)*q(.475)*365/A<q(.42)
assert q(5.79)*q(.318)*(2+30*h)*365<1450
assert 8/(A*d)+2/(N**9*A*d)<q(.00071)
bias=18*q(1.23)*P**2/(2*N*A*d)+900*q(1.23)**2*P**2/(A*d)**2+18*q(.625e-9)
assert bias+36/(N**9*A*d)<q(.00011)
assert q(2.082)**2+q(.4)**2<q(2.13)**2
assert q(2.13)/cl(.001)<q(2.2) and 4*q(2.2)+4*P*q(.01)<10
assert 4*P*36*1450/A<11
assert 20*10*13+2*10*13+13*(40+50*al)+q(70.2)*(30+50*al)+1+11<5600
print("transfer",float(var),float(gt))

for x0,y0 in [(0,1.35),(.4,1.14),(.65,.68),(.79,0)]:
    assert (q(y0)+2*t)**2<4*(q(.64)-q(x0)**2)
area=q(.40)*q(2.49)+q(.25)*q(1.82)+q(.14)*q(.68)
assert area==q(1.5462) and q(.47)*(area-q(.68)*X**2/(4*q(.14)))>q(.52)
assert r*X/2<q(.469)**2
assert P*r*r+4*X*q(.469)/3+2*t*(2*r+X)<q(3.10)
assert q(.475)*q(3.10)<q(1.48)
assert P*r*r+2*r*(X+2*t)+2*t*X<q(3.65)
assert X*(r+t)**2+2*r*t*t+4*r**3/3+P*t*r*r<q(1.58)
assert q(1.58)+q(.16)*q(3.65)+q(2.21)*q(.16)**2+q(.318)*q(3.1)<q(3.25)
assert 2*t*(q(2.002)+2*X)<q(1.06)
for rows,x0 in [(3,X),(4,q(.460)),(5,q(.345))]:
    assert rows==3 or (rows-1)*q(.2319)*x0>q(.320)
    assert q(.2322)*x0*(rows*(x0+q(2.002))+(rows%2)*x0)<q(1.06)
assert q(.310)*q(.2319)*5>q(.320)
assert 2*t<q(.320)
assert q(1.5)*h+q(1.011)*(q(1.001)+q(1.5)*h)*u+q(1.011)**3*u**2/6<q(.00020)
print("periodic kernel and counts complete")

be,bt=q(.22795),q(.22805)
assert q(.228)-h/2>be and q(.228)+h/2<bt
assert sl(be)>q(.2319)*cu(be) and su(bt)<q(.2322)*cl(bt)
def i1(x,y):
    return cl(.244)*(cl(x)-cu(x)**3/3-cu(y)+cl(y)**3/3)-su(.244)*(su(y)**3-sl(x)**3)/3
Z=q(.01035)
for c,coef,sectors in [(q(.300),q(3.60),[(.650,.796),(.842,1.071)]),
                       (q(.340),q(5.15),[(.492,.646),(.692,.900)])]:
    c0,c1=c-q(.00030),c+q(.00030)
    assert (1-u)*(c-P/(A*d))*(1-u*u/6)>c0 and (1+u)*(c+P/(A*d))<c1
    lo=sectors[0][0]
    hi=sectors[1][1]
    assert 2*c0*sl(lo)>q(.320) and 2*c1*su(hi)<q(.534)
    assert q(hi)-q(lo)<2*be-q(.030)
    assert 4*c0**2*sl(2*be)>q(.044)
    assert coef*sl(q(lo)-q(.244))-q(.42)>q(.82)
    factor=4*c0**2*sl(2*be)/(2*P)
    cut=q(.727) if coef<4 else q(.646)
    penalty=(cut-q(lo))/2-(sl(2*cut)-su(2*q(lo)))/4
    grid=factor*(coef*sum(i1(x,y) for x,y in sectors)-penalty*q(.42))-6*q(.534)**2*q(5.15)/A
    print("grid",float(grid))
    assert grid>Z
for rr,lo,x1,x2,hi in [(1,.406,1.040,1.054,1.315),(q(1.25),.248,.890,.904,1.144)]:
    assert 1+rr*rr-2*rr*cu(lo)>(q(.27)+4*u)**2
    assert 1+rr*rr-2*rr*cl(hi)<(q(1.25)-4*u)**2
    assert 1+rr*rr-2*rr*cl(x1)<(1-4*u)**2
    assert 1+rr*rr-2*rr*cu(x2)>(1+4*u)**2
assert q(.405)*q(.999)*(1-u)**2>q(3.60)*q(.111)
assert q(.58)*q(.999)*(1-u)*(q(1.25)-u)>q(5.15)*q(.139)
assert q(.534)*cu(be)<X and q(.534)*su(bt)<t and q(.320)*cl(bt)>q(.310)
assert q(.225)+q(.8)*cu(1.08)<cl(.90)
assert q(.225)+q(.8)*cl(.48)>cu(.40)
assert q(3.60)*q(.456)*cl(1.283)>q(.42)
assert 5*26*h+4*u+3*q(.52)*u+7*h<q(.015)<q(.244)-bt

assert P*(1+u)/(q(.2997)*d)<q(60.5)
assert q(60.5)*cu(be)+q(1.004)*P<63 and 3*q(60.5)*su(bt)+q(1.004)*P<45
assert 52*(2*p-P*al)*(1-rho**2/24)>326 and 52*(2*P+P*al)<328
assert (45/(2*cl(bt))+63/(2*sl(be)))/326<q(.5)
assert 63**2+45**2<(326*q(.24))**2
assert 2*q(.502)*rho/(1-rho)<q(.0051) and q(.5)+q(121)/A<q(.502)
assert (q(.797)/q(.534)-q(.502)-q(.0051))**2>1-3*sl(be)**2/4
assert q(.3403)*q(.502)<q(.171) and q(.797)+q(.171)<q(.97)
assert q(.502)+(q(.0051)+q(.502)*h/2)/sl(be)<q(.53)
assert q(.502)+(q(.0051)+q(.502)*h/2)/cl(bt)<q(.52)
assert t+q(.51)*q(.681)*h+q(.00040)<q(.122)
assert q(1.06)*t+q(.0004)<q(.130)
assert q(.122)/q(.315)+F(1,1024)<q(.39)
assert q(.130)/q(.315)+F(1,1024)<q(.42)
assert q(.30)*u<2*p/B

assert q(.320)/(2*su(.551))>q(.2997)
assert q(.534)/(2*sl(.549))<q(.513)
assert (23*26+8)*h+4*u+3*q(.52)*u<q(.059)
assert q(.55)-bt-q(.059)>q(.262)
assert q(3.6)*sl(.262)-q(.42)>q(.50)
assert q(.121)/2+q(.534)*(q(.502)*su(.288)+q(.0051))<q(.145)
assert q(.534)*(q(.502)*su(.288)+q(.0051))+q(.121)/2+q(.0002)<q(.15)
assert q(.310)*q(.2319)>q(.07)
assert q(.513)*q(.502)<q(.258)
assert q(.797)+q(.258)>1 # middle steps need the horizontal monotonicity proof
assert q(.2997)*sl(.248)>q(.070)
print("near and middle words complete")

rf=F(566,A)
assert 90*(2*p-P*al)*(1-rf**2/24)>564 and 90*(2*P+P*al)<566
assert ((45+63*F(284,A))/(2*cl(bt))+(63+45*F(284,A))/(2*sl(be)))/564<q(.295)
assert F(1,8)/sl(2*be)<q(.29) and q(.295)+q(121)/A<q(.30)
assert (q(.687)/q(.534)-q(.30))**2>1-3*sl(be)**2/4
assert q(.061)+q(.687)<q(.75) and q(.038)+q(.687)+q(.513)*q(.30)<1
assert 8/(A*d)+q(.273)*P/(400*d)<q(.026)
assert (1-u)*(q(.008)-P/(A*d))*(1-u*u/6)>q(.00770)
assert (1+u)*(q(.008)+P/(A*d))<q(.00830)
assert 2*q(.00770)*sl(.549)>q(.008) and 2*q(.00830)*su(.551)<q(.009)
assert 2*q(.038)/(q(.008)*q(.44))+1<33
assert 2*F(26,25)**2*rf<q(.020)
assert 2**5*F(26,25)**10*rf<q(.85)**5
k=25
v=16*2**k*2**24*k*k*A**4
assert v*3*10**7*rf**(k-1)<q(.001)
assert (v*F(2,A**100))**5*rf**(k-1)<q(.001)**5

U=q(26.5)*q(2.001)*q(.318)
D=q(3.10)*q(.00011)*1450
C1=q(.475)*q(2.001)*q(26.5)*q(3.25)+7*D
C2=q(.48)*U+D
def count(k): return 2*(2**k-1)*q(.39)+4*q(.42)
main=(2*(q(1.06)*q(26.5)+C1)+count(3)*(q(1.06)*q(26.5)+C2))/(Z*A)
extra=q(.24)*5600*q(.534)/Z*sum(count(l)*rho**j for j,l in [(3,4),(4,6)])+q(1e-8)
mid=2*A*q(.24)*5600*q(.534)/q(.044)*sum((4*(2**l-1)+8)*rho**j for j,l in [(6,8),(8,12),(12,19),(19,24)])+q(1e-8)
print("fees",float(main),float(extra),float(mid))
assert main<q(.73) and extra<q(.124) and mid<q(.04)
assert q(.001)/q(.98)+q(.001)/q(.15)<q(.008)
assert q(.73)+q(.124)+q(.04)+q(.008)/q(.50)<q(.92)
assert 800*8*(F(64,A*A)+512)<2**23
print("long-step scalar checks complete")
