from math import factorial
from fractions import Fraction as F
def Q(x):return F(str(x))
def S(x,n=9):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(n+1))
def C(x,n=9):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def up(x):return int(x*10**7)+1
p,P=Q(3.14159),Q(3.14160)
a=589824
h=2*P/a
M=F(4,3)
e=F(1,a*a)
nu=F(1,512)
al=Q(.4)/a
x=Q(19.18)
I=Q(.9271)
assert a==3*196608 and 27*196608**2//256+6==4076863494
assert a>(Q(6)+Q(2.5))**2*90**2
assert 2**19<a and a**50<2**959 and h<Q(.00001066)
assert M**2*(Q(.4)+2*P*P/(3*a)+125*nu/a+e)<Q(.72)
J=M**2*(1-(10-2*p*p/3)*nu)
assert (J-Q(.72)/a)/9>Q(.196)
assert 5*J/(9*(J-Q(.27)**2))<Q(.580)
assert Q(1.4)/(8*a*Q(.034))<Q(.0031)**2
assert 2*Q(1.41422)/p+Q(.031623)+Q(.0031)<Q(.94)
for R,tau,K,b,E in [(1,Q(.45),Q(.14),Q(1.46),Q(.0162)),(Q(1.25),Q(.62),Q(.05),Q(.88),Q(.0292))]:
    assert (2*P*R*tau*Q(.94)/(6*I)*(Q(3.8)*b+Q(1.96)))**2<(E-F(2000,a))**2*a*K
assert 8*Q(1.2)*Q(1.073)*P/(6*I)+F(500,a)<Q(5.83)
assert Q(.079)-h>1/Q(12.67) and Q(.231)-h>1/Q(4.33)
assert h*(20000*P/(4*a)+F(47,4))<Q(.001)
for k,b,V,n,L,B in [(Q(1.4),Q(.36),Q(10.3),10,Q(.548),Q(.00657)),(Q(.10),Q(.034),Q(3.85),20,Q(.554),Q(.00097))]:
    square=(2*P*Q(.94)*V)**2/(a*k)
    assert a>421000*k
    assert square*2*sum(b*b*l+4*b+F(4,l) for l in range(1,n+1))<L**2
    u=B-1003*k*Q(1.001)/(a*p)
    assert u>0 and square*(2*b+F(4,3*n))**2/(p*p*n)<u*u
T=Q(.0162)+Q(.00097)*Q(11.4)
U=Q(.0292)+Q(.00657)*Q(11.6)
gt=(T+Q(.554)*U)/(1-Q(.554)*Q(.548))
gs=U+Q(.548)*gt
print('gt gs upper, unit 1e-7',up(gt),up(gs))
assert gt<Q(.126) and gs<Q(.176)
assert Q(.126)*6*nu*Q(12.67)/Q(.27)<Q(.070)
assert Q(.176)*6*nu*Q(4.33)/Q(.98)<Q(.0092)
assert 36*Q(.011)+(1+F(36,a))*(Q(1.34)/Q(.26)+2*P*Q(15.5)*nu/I+Q(.001))<Q(5.8)
assert Q(5.066)*nu/I+Q(5.8)/a<Q(.011)
assert 49*al/2<(Q(.0041)-e)**2
assert Q(2.62)*al/2<Q(.000999)**2 and 25*e<Q(.001)**2
assert (9*Q(.0792)+F(31,a))/2+Q(.18)*P+F(6,5)*P*Q(1.34)/a<Q(.94)
assert 2*Q(.20)*Q(.4)+F(20,a)<Q(.161) and 2*Q(.398)*Q(.4)+F(20,a)<Q(.320)
assert Q(.62)*(Q(.161)*2+Q(.320)*Q(2.25)+2*P*Q(4.23))+Q(.01)<Q(17.2)
assert 2*P*Q(1.34)*10**4*Q(.176)*6*Q(1.31)*Q(.20)/a<Q(.04)
assert Q(1.34)*P+Q(.495)*Q(.4)+Q(.001)<Q(4.5)
for R,tau,E1,E2 in [(1,Q(.45),Q(42.6),109),(Q(1.25),Q(.62),Q(43.6),89)]:
    AR=2*R*Q(.196)
    u=(Q(.94)+Q(7.5)*Q(.826)*tau+Q(17.2)+Q(.252)+6+Q(.20)+Q(.2)+Q(10.4)+Q(4.5))/(1-Q(4.5)/(a*AR))
    print('E radial upper, unit 1e-7',R,up(u))
    assert u<E1 and E1/AR<E2

def Bsquare(t):
    y=C(t)
    return 1-F(81,2048)/(1-y)+F(1071,2048)/(1+y)
assert Bsquare(Q(.32))<Q(.72)**2
assert Q(.420)*Q(.9959)-Q(.070)>Q(.348)
assert Q(.579)*Q(.9959)-Q(.070)>Q(.506)
assert Q(.420)*Q(.9849)>Q(.413)
assert Q(.579)*Q(.9849)>Q(.570)
tot,avg,weight=0,0,0
for i,row in enumerate([
    (.28,.04,.102,2.552,.275,.137,.30003,.63),
    (.32,.04,.124,3.102,.312,.215,.34002,.77),
    (.36,.05,.208,4.162,.351,.283,.385,.86),
    (.40998,.05,.247,4.942,.397,.350,.435,.93),
    (.45997,.058,.319,5.503,.442,.410,.489,.975)]):
    lo,d,m,w,t,s,mid,B=map(Q,row)
    assert m/(d-h)<w and m/d>weight
    weight=w
    assert S(lo)>t+Q(.001)
    assert Q(1.25)**2*(1-(Q(.225)+Q(.8)*C(lo,10))**2)>(s+Q(.001))**2
    assert Bsquare(mid)<B*B
    Lt,Ls=(Q(.348),Q(.506)) if i<=1 else (Q(.413),Q(.570))
    assert Q(.999)*Lt*t/Q(.127)>Q(.235)*w
    assert Q(.999)*Ls*s/Q(.158)>Q(.81)*Q(.235)*w*(Q(.72) if i==0 else 1)
    tot+=m
    avg+=m*B
assert tot==1 and avg+21*h<Q(.880)
for t,l,u in [(Q(1.052),Q(.896),Q(.902)),(Q(1.344),Q(1.153),Q(1.155))]:
    assert Q(.225)+Q(.8)*C(t)>C(u,10)
    assert Q(.225)+Q(.8)*C(t,10)<C(l)
u=Q(1.052)
assert (Q(.8)*S(u,10))**2<Q(.89)**2*(1-(Q(.225)+Q(.8)*C(u,10))**2)
assert 2*S(Q(.526))>Q(1.00301) and 2*S(Q(.672),10)<Q(1.24599)
assert (Q(.880)+Q(7.5)*h)*(Q(.89)+Q(7.5)*h)<Q(.785)
assert Q(.33)/(1+Q(.33)*Q(.0792)/(2*p))>Q(.328)
assert (Q(.33)+F(1,a))*2*P*nu/(Q(.328)*Q(.196))<Q(.064)
assert 4**5*Q(.785)**29<1 and (1+15*h)**227<Q(1.038)
assert (Q(11.6)*19+3)*Q(1.038)+Q(.064)*Q(2.01)*(1+15*h)/Q(.215)<Q(12.5)*19
assert Q(12.5)*x*44/a<Q(.018)
cost=P*Q(1.69)*Q(.48)*Q(.018)/Q(.196)
assert cost<Q(.235) and Q(1.36)/Q(1.69)<Q(.81)
assert Q(.625)+4/Q(.392)<Q(10.84)
assert Q(.33)/Q(.196)<Q(1.685)
assert Q(1.001)*Q(1.685)*25*x*44/a<Q(.061)

assert Q(.420)*Q(.9849)-Q(.0092)>Q(.404)
assert Q(.579)*Q(.9849)-Q(.0092)>Q(.560)
assert Q(.404)*Q(.999)**2/Q(.127)>Q(3.16)
assert Q(.560)*Q(.999)*Q(1.249)/Q(.158)>Q(4.40)
assert 2*Q(3.16)*S(Q(.225))*C(Q(1.122))>Q(.60)
assert 2*Q(4.40)*S(Q(.225))*C(Q(.932))>Q(1.1)
assert 39*7*h+2*h+5*Q(.0792)/a+2*Q(.043)/a<Q(.003)
assert P/(Q(.392)*a)+Q(1e-10)<Q(.00002)
assert 2*P/(Q(.392)*Q(.49498))<Q(32.4)
assert Q(.540)*Q(.0792)<Q(.043)
assert (Q(.25)+Q(.224)**2)*Q(32.4)**2<(18-2*Q(.043)**2/a-Q(1.003)*Q(.043)/2)**2
assert 2*a*S(7*2*p/a)>87 and 28*P<88
assert 18/(87*Q(.434))<Q(.5) and F(18,87)<Q(.207)
assert Q(.501)*(1+2*Q(.003)/Q(.434))<Q(.509)
assert S(Q(.45)-h)>Q(.434)
for d,high in [(Q(.495),Q(1.185)),(Q(.539),Q(1.015))]:
    width=2*(d+Q(.00002))*S(high,10)
    assert width<Q(.920) and width*C(Q(.225)-h/2,10)<Q(.896) and width*S(Q(.225)+h/2,10)<Q(.210)
def f(y,upper):
    y=Q(y)
    k=9 if upper else 10
    return C(Q(.228),k)*(-C(y,k)+C(y,19-k)**3/3)-S(Q(.228),k)*S(y,k)**3/3
for d,coeff,points in [
    (.49498,3.16,[(.750,.817),(.827,1.120),(1.130,1.185)]),
    (.53898,4.40,[(.635,.665),(.676,.817),(.827,.929),(.940,1.015)])]:
    loss=Q(.27)*S(Q(1.125),10)**2*(Q(.305)+h) if coeff==3.16 else 0
    Z=4*Q(d)**2*Q(.434)/(2*P)*(Q(coeff)*(sum(f(hi,False)-f(lo,True) for lo,hi in points)-4*h)-loss)
    print('Z lower, unit 1e-7',int(Z*10**7))
    assert Z>Q(.035)

assert 4*Q(.501)*88/(Q(.434)*a)<Q(.001)
assert Q(1.010)*Q(.896)<Q(.906) and 2*Q(.32551)<2*Q(.999)*Q(.328)
assert 2*Q(1.0481)<7*Q(.999)*Q(.328)
assert max(109*Q(1.76),89*Q(2.01))<192
D0=Q(4.06)*Q(1.685)*44*Q(1.001)*25*x*131/a
assert D0<33 and Q(4.06)*Q(.48)*Q(1.685)*44+D0<178 and Q(1.685)*44+D0<108
first=(4*192+14*178+40*(192+108))/(Q(.035)*a)
rest=Q(.207)*8*15000*Q(.920)/Q(.035)*sum(2*(2**k-1)*F(88,a)**j for j,k in [(2,3),(3,5),(5,9),(9,16),(16,40)])+Q('1e-8')
print('first, rest, cost upper, unit 1e-7',list(map(up,(first,rest,cost))))
assert first<Q(.740) and rest<Q(.206)
assert 2*Q(1.34)/a+Q(1.05)*Q(.0792)/a<Q(.000005)
assert 2*12*P*Q(1.05)**2*Q(.061)<6
assert (F(8,a)+Q(.273)*P/400)/Q(.392)<Q(.013)
assert 2**24*41**2<a*Q(1.35)**41
assert Q(2.7)**5*F(1900,a)<Q(.87)**5
assert 1024*Q(2.7)**41*a**12*(10**8*F(1900,a)**40+4*F(1,a**100)*F(1900,a)**8)<Q(.13)
assert F(45,256)<Q(.196) and F(7,4608)<Q(.002)
assert 3*al/256+F(10,a)<Q(.000018)
print('rectangle comparisons complete')
