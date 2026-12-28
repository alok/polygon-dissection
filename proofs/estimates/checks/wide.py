from math import factorial
from fractions import Fraction as F
def Q(x):
    return F(str(x))
def S(x, n=9):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(n+1))
def C(x, n=9):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def up(x):
    return x.numerator*10**7//x.denominator+1
p,P=Q(3.14159),Q(3.14160)
a=983040
h=2*P/a
M=F(4,3)
e=F(1,a*a)
nu=F(1,64)
al=F(1,4*a)
x=Q(19.91)
I=Q(.9271)
assert a==3*327680 and 27*327680**2//32+6==90596966406
assert a>(Q(8.5)+Q(2.5))**2*90**2
assert 2**19<a and a**100<2**1991 and h<Q(.00000640)
assert M**2*(F(1,4)+2*P*P/(3*a)+125*nu/a+F(5,8*a*a))<Q(.45)
J=M**2*(1-(10-2*p*p/3)*nu)
assert (J-Q(.45)/a)/9>Q(.186)
assert 5*J/(9*(J-Q(.27)**2))<Q(.581)
assert Q(1.4)/(8*a*Q(.034))<Q(.0024)**2
assert 2*Q(1.41422)/p+Q(.031623)+Q(.0024)<Q(.94)
for R,tau,K,b,E in [(1,Q(.45),Q(.14),Q(1.46),Q(.0118)),(Q(1.25),Q(.62),Q(.05),Q(.88),Q(.0219))]:
    assert (2*P*R*tau*Q(.94)/(6*I)*(Q(3.8)*b+Q(1.96)))**2<(E-F(2000,a))**2*a*K
assert 8*Q(1.2)*Q(1.073)*P/(6*I)+F(500,a)<Q(5.83)
assert Q(.079)-h>1/Q(12.67) and Q(.231)-h>1/Q(4.33)
assert h*(20000*P/(4*a)+F(47,4))<Q(.001)
assert (Q(2.65)+Q(.79)*Q(3.65))/(1-Q(.66)*Q(.79))<Q(11.6)
assert (Q(3.65)+Q(.66)*Q(2.65))/(1-Q(.66)*Q(.79))<Q(11.4)
for k,b,V,n,L,B in [(Q(1.4),Q(.36),Q(10.3),10,Q(.424),Q(.00493)),(Q(.10),Q(.034),Q(3.85),20,Q(.428),Q(.000731))]:
    square=(2*P*Q(.94)*V)**2/(a*k)
    assert square*2*sum(b*b*l+4*b+F(4,l) for l in range(1,n+1))<L**2
    u=B-1002*k*Q(1.001)/(a*p)
    assert u>0 and square*(2*b+F(4,3*n))**2/(p*p*n)<u*u
T=Q(.0118)+Q(.000731)*Q(11.4)
U=Q(.0219)+Q(.00493)*Q(11.6)
gt=(T+Q(.428)*U)/(1-Q(.428)*Q(.424))
gs=U+Q(.424)*gt
print('gt gs upper, unit 1e-7',up(gt),up(gs))
assert gt<Q(.067) and gs<Q(.109)
assert Q(.067)*6*nu*Q(12.67)/Q(.27)<Q(.295)
assert Q(.109)*6*Q(4.33)/Q(.98)<Q(2.90)
assert 36*Q(.086)+(1+F(36,a))*(Q(1.34)/Q(.26)+2*P*Q(15.5)*nu/I+Q(.001))<10
assert Q(5.066)/I<Q(5.5) and Q(5.5)*nu+F(10,a)<Q(.086)
assert 49*al/2<(Q(.00251)-e)**2
assert 2*al<Q(.001)**2 and 25*e<Q(.001)**2
assert (9*Q(.0495)+F(31,a))/2+Q(.18)*P+F(6,8)*P*Q(1.34)/a<Q(.80)
assert 2*Q(.20)/4+F(20,a)<Q(.101) and 2*Q(.398)/4+F(20,a)<Q(.200)
assert Q(.62)*(Q(.101)*2+Q(.20)*Q(2.25)+2*P*Q(4.23))+Q(.01)<17
assert 2*P*Q(1.34)*10**4*Q(.109)*6*Q(1.31)*Q(.20)/a<Q(.02)
assert Q(1.34)*P+Q(.495)/4+Q(.001)<Q(4.4)
for R,tau,E1,E2 in [(1,Q(.45),Q(43.7),Q(117.5)),(Q(1.25),Q(.62),Q(45.4),99)]:
    AR=2*R*Q(.186)
    u=(Q(.80)+Q(11.7)*Q(.826)*tau+17+Q(.16)+6+Q(.125)+Q(.40)+Q(10.4)+Q(4.4))/(1-Q(4.4)/(a*AR))
    print('E radial upper, unit 1e-7',R,up(u))
    assert u<E1 and E1/AR<E2

def Bsquare(t):
    y=C(t)
    return 1-F(81,2048)/(1-y)+F(1071,2048)/(1+y)
assert C(Q(.518))>Q(.86)
assert 81*(2+Q(.86))*(1+Q(.86))**2>1071*(2-Q(.86))*(1-Q(.86))**2
assert Bsquare(Q(.518))<1
assert Q(.419)*Q(.9974)-Q(.295)>Q(.122)
assert Q(.579)*Q(.9974)-Q(.295)>Q(.282)
assert Q(.419)*(Q(.9974)-Q(.086))>Q(.381)
assert Q(.579)*(Q(.9974)-Q(.086))>Q(.527)
assert 2*S(Q(.18))>Q(.35805)
assert 2*S(Q(.259),10)+Q(1e-6)<Q(.514)
tot=0
avg=0
weight=0
for i,row in enumerate([
    (.28,.04,.050,1.251,.275,.137,.30002,.63),
    (.32,.04,.059,1.476,.312,.215,.34002,.77),
    (.36,.05,.255,5.101,.351,.283,.385,.86),
    (.40999,.05,.286,5.721,.397,.350,.435,.93),
    (.45998,.058,.350,6.036,.442,.410,.489,.975)]):
    lo,d,m,w,t,s,mid,B=map(Q,row)
    assert m/(d-h)<w and m/d>weight
    weight=w
    assert S(lo)>t+Q(.001)
    assert Q(1.25)**2*(1-(Q(.225)+Q(.8)*C(lo,10))**2)>(s+Q(.001))**2
    assert Bsquare(mid)<B*B
    Lt,Ls=(Q(.122),Q(.282)) if i<=1 else (Q(.381),Q(.527))
    assert Q(.999)*min(Lt*t/Q(.127),Ls*s/Q(.1575))>Q(1.03)*Q(.180)*w
    tot+=m
    avg+=m*B
assert tot==1 and avg+20*h<Q(.904)
assert (Q(.904)+Q(7.5)*h)*(Q(.89)+Q(7.5)*h)<Q(.806)
assert Q(.33)/(1+Q(.33)*Q(.0495)/(2*p))>Q(.329)
assert (Q(.33)+F(1,a))*2*P*nu/(Q(.329)*Q(.186))<Q(.54)
assert 4**2*Q(.806)**13<1 and (1+15*h)**263<Q(1.027)
assert (13*19+3)*Q(1.027)+Q(.54)*Q(2.01)*(1+15*h)/Q(.194)<14*19
assert 14*x*46/a<Q(.0131)
cost=P*Q(1.69)*Q(.48)*Q(.0131)/Q(.186)
assert cost<Q(.180) and Q(.180)*Q(5.01)<Q(.902)
assert Q(.625)+4/Q(.372)<Q(11.38)
assert Q(.33)/Q(.186)<Q(1.775)
assert Q(1.001)*Q(1.775)*28*x*46/a<Q(.047)

assert Q(.225)+Q(.8)*C(Q(.518))>C(Q(.404),10)
assert Q(.225)+Q(.8)*C(Q(1.32))>C(Q(1.135),10)
assert Q(.225)+Q(.8)*C(Q(1.08),10)<C(Q(.921))
for R,q0,coeff,tau,H in [(1,Q(.126),Q(2.80),Q(.419),Q(.999)),(Q(1.25),Q(.1575),Q(4),Q(.579),Q(1.249))]:
    for v in [0,nu]:
        assert (2*R*(M**2*(1-Q(3.41)*v)/9+Q(.05)/a)+Q(4.4)/a)/p<q0*(1-Q(3.41)*v)
        L=tau*(Q(.9974)-Q(5.5)*v)-Q(2.90)*v
        assert L*Q(.999)*H>coeff*q0*(1-Q(3.41)*v)
assert 2*Q(2.8)*S(Q(.225))*C(Q(1.097))>Q(.56)
assert 2*Q(4)*S(Q(.225))*C(Q(.912))>Q(1.06)
assert 39*8*h+2*h+5*Q(.0495)/a+2*Q(.027)/a<Q(.003)
assert P/(Q(.372)*a)+Q(1e-10)<Q(.00001)
assert 2*P/(Q(.372)*Q(.49498))<Q(34.2)
assert Q(.540)*Q(.0495)<Q(.027)
assert (Q(.25)+Q(.224)**2)*Q(34.2)**2<(19-2*Q(.027)**2/a-Q(1.003)*Q(.027)/2)**2
assert 2*a*S(8*2*p/a)>100 and 32*P<101
assert 39*8*h+Q(.027)/(2*a)<Q(.0021)
assert Q(.501)*(1+2*Q(.0021)/Q(.434))<Q(.506)
assert S(Q(.45)-h)>Q(.434)
for d,high in [(Q(.495),Q(1.185)),(Q(.539),Q(1.015))]:
    width=2*(d+Q(.00001))*S(high,10)
    assert width<Q(.920) and width*C(Q(.225)-h/2,10)<Q(.896) and width*S(Q(.225)+h/2,10)<Q(.210)

# F upper/lower at endpoints. First summand is negative.
def f(y,upper):
    y=Q(y)
    k=9 if upper else 10
    return C(Q(.228),k)*(-C(y,k)+C(y,19-k)**3/3)-S(Q(.228),k)*S(y,k)**3/3
for d,coeff,points in [
    (.49499,2.80,[(.750,.817),(.827,1.120),(1.130,1.185)]),
    (.53899,4,[(.635,.665),(.676,.817),(.827,.929),(.940,1.015)])]:
    loss=Q(.36)*S(Q(1.10),10)**2*(Q(.25)+h) if coeff!=4 else 0
    val=sum(f(hi,False)-f(lo,True) for lo,hi in points)-4*h
    Z=4*Q(d)**2*Q(.434)/(2*P)*(Q(coeff)*val-loss)
    print('Z lower, unit 1e-7',int(Z*10**7))
    assert Z>Q(.031)

mass=max(Q(117.5)*Q(1.76),99*Q(2.01))+Q(4.06)*Q(1.775)*46*(Q(.48)+Q(1.001)*28*x*137/a)
first=64*392/(Q(.031)*a)
rest=Q(.19)*8*15000*Q(.920)/Q(.031)*sum(2*(2**k-1)*F(101,a)**j for j,k in [(2,3),(3,5),(5,9),(9,16),(16,40)])+Q('1e-8')
print('mass, first, rest, cost upper, unit 1e-7',list(map(up,(mass,first,rest,cost))))
assert mass<392 and first<Q(.824) and rest<Q(.102)
assert 2*Q(1.34)/a+Q(1.05)*Q(.0495)/a<Q(.000003)
assert 2*12*P*Q(1.05)**2*Q(.047)<4
assert 2700+F(40*490,a)+220*Q(.0495)/a+Q(.285)*(20*(1201+50*al)+400*38)+4<15000
assert (F(8,a)+Q(.273)*P/400)/Q(.372)<Q(.013)
assert 2**24*41**2<a*F(3,2)**41
assert 3**5*F(1900,a)<Q(.87)**5
assert 1024*3**41*a**12*(10**8*F(1900,a)**40+4*F(1,a**100)*F(1900,a)**8)<Q(.13)
assert F(45,256)<Q(.186) and F(7,7680)<Q(.001)
assert 3*al/256+F(10,a)<Q(.000011)
print('wide comparisons complete')
