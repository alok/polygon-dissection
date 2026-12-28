from fractions import Fraction as F
from math import factorial,isqrt
def Q(t): return F(str(t))
def poly(t,k,r):
    x=Q(t)
    assert 0<=x<=3
    return sum((-1)**j*x**(2*j+r)/factorial(2*j+r) for j in range(k+1))
def S(t):return poly(t,11,1)
def s(t):return poly(t,12,1)
def C(t):return poly(t,11,0)
def c(t):return poly(t,12,0)
def hi(x):
    n=x*10**7
    return (n.numerator//n.denominator+1)/10**7
def up_sqrt(x):
    return F(isqrt((10**14*x.numerator)//x.denominator)+1,10**7)
p,P=Q(3.14159),Q(3.14160)
a=393216
b=a**3//65536
h=2*P/a
d=Q(.1735)
alpha=F(1,2**21)
u=Q('1e-7')
assert a**3>2**34*50*65536 and b>=2**39 and a**2>65536*2**21
assert Q(.1737)*alpha+F(20100,b*b)<u
assert 4*P*P*Q(1.251)*Q(4.261)<220
assert F(11000,a)<Q(.03)
assert 1/d<Q(5.79) and d*a>68000 and h<Q(.000016)
assert F(20100,b)<Q('4e-8') and F(20100,b)/(a*d)<Q('1e-12')
assert 160/F(a)+F(20100*100,b)<Q(.001)
assert 2*Q(.42)*(Q(.87)+Q(.49))+Q(.585)*Q(.271)+2*(Q(1.001)+3*Q(.98)*(Q(.148)+Q(.64)))/1448+4*alpha+Q(.001)<Q(1.32)
assert Q(.585)*(Q(.12)+2*Q(.98)+Q(1.15))+Q(.001)<Q(1.9)
assert 2**21>1448**2
# |H(r)^2-H_i^2|, Q supremum and angular cutoffs
assert 8*(2*u)<Q(.000002)
assert 6*alpha*Q(1.3)+Q(.003)<Q(.004)
def J(t): return Q(t)/2-S(2*Q(t))/4
def radial(r,t):
    return (r-u)**2+(1-u)**2-2*(r+u)*(1+u)*c(t)
for r,t in [(1,1.351),(Q(1.25),1.16)]:
    assert radial(r,t)>Q(1.250001)**2
assert radial(1,.272)>Q(.270001)**2
mt=(1+u)**4*(Q(.42)*J(1.351)+Q(.585)*J(.272))/p+F(7,a)
ms=(1+u)**2*(Q(1.25)+u)**2*Q(.585)*J(1.16)/p+F(7,a)
assert mt<Q(.0774) and ms<Q(.1156)
for name,m,e,C0,Q0 in [('inner',mt,Q(1.32),Q(.1096),2),('outer',ms,Q(1.90),Q(.137),Q(2.34))]:
    z=(e+(2*m+Q(.000004)+Q(.004)*Q(.14))/(C0-Q(Q0)/a))/C0
    print(name,hi(m),hi(z))
    assert z<Q(26.4)
# Mean derivative of inverse map in the transport.
def U(x):return up_sqrt(1-(Q(.225)+Q(.8)*C(x))**2)/(Q(.8)*S(x))
def cos6(x):
    return 1-x*x/2+x**4/24-x**6/720
assert cos6(Q(.48))>Q(.88)
assert 81*(2+Q(.88))*(1+Q(.88))**2>1071*(2-Q(.88))*(1-Q(.88))**2
for x,B in zip([F(47,150),F(19,50),F(67,150)],[676,847,934]):
    y=cos6(x)
    assert 1-F(81,2048)/(1-y)+F(1071,2048)/(1+y)<F(B**2,10**6)
avg=F(676+847+934,3000)
assert avg==Q(.819) and U(.48)<Q(.964)
assert (Q(.8)*s(1.08))**2<Q(.89)**2*(1-(Q(.225)+Q(.8)*c(1.08))**2)
assert Q(.225)+Q(.8)*C(1.08)>c(.925) and Q(.225)+Q(.8)*c(1.32)<C(1.133)
assert Q(.2)-h>1/Q(5.01)
assert Q(.2)*avg/(Q(.2)-h)+Q(5.01)*h<Q(.820)
assert (Q(.820)+15*h)*(Q(.89)+15*h)<Q(.74)
assert 2*S(.14)-2*u>Q(.277) and 2*s(.24)+2*u<Q(.476)
assert Q(1.25)**2*(1-(Q(.225)+Q(.8)*c(.28))**2)>Q(.1384)**2
assert 2*S(.54)-2*u>Q(1.026) and 2*s(.66)+2*u<Q(1.227)
v=(13*(14+5*alpha)+280*(3+5*alpha))*(2*Q(.783)+F(11000,a))+300*P*Q(.783)+F(225000,a)
assert v<2400 and Q(26.4)*Q(.783)<Q(20.7)
g=14*Q(20.7)*(1+30*h)**29+Q(.74)**14*2450/Q(.52)
assert g<365 and (1+30*h)*g+Q(26.4)*Q(.435)<380
pay=P*Q(5.79)*Q(1.70)*Q(5.01)*Q(.475)*380/a
assert pay<Q(.072) and Q(5.79)*Q(.318)*(2+30*h)*380<1410
print("derivative, variation, transfer",hi(avg),hi(v),hi(g),hi(pay))
# Geometry, two cosets, signed digits
be,B=Q(.22799),Q(.22801)
assert Q(.228)-h/2>be and Q(.228)+h/2<B
c0,c1=Q(.29995),Q(.30005)
assert (1-u)*(Q(.30)-P/(a*d))*(1-u*u/6)>c0 and (1+u)*(Q(.30)+P/(a*d))<c1
assert 2*c0*S(.36)*C(B)>Q(.205) and 2*c1*s(.78)<Q(.4221)
assert Q(.4221)*c(be)<Q(.413) and Q(.4221)*s(B)<Q(.096)
assert S(be)>Q(.23)*c(be) and 4*c0**2*S(.36)**2*S(2*be)>Q(.019)
def i1(x,y):
    return C(.244)*(C(x)-c(x)**3/3-c(y)+C(y)**3/3)-s(.244)*(s(y)**3-S(x)**3)/3
factor=4*c0**2*S(2*be)/(2*P)
it=factor*(Q(.95)*(Q(.15)/2-(s(1.02)-S(.72))/4)+Q(3.60)*i1(.51,.78))
is_=factor*Q(5.15)*(i1(.36,.649)+i1(.689,.78))
loss=4*Q(.4221)**2*Q(5.15)/a
assert it-loss>Q(.00422) and is_-loss>Q(.00499)
assert P*(1+u)/(c0*d)<Q(60.4)
assert Q(60.4)*c(be)+Q(1.002)*P<63 and 3*Q(60.4)*s(B)+Q(1.002)*P<45
assert 52*(2*p-P*alpha)*(1-F(328,a)**2/24)>326 and 52*(2*P+P*alpha)<328
assert ((45+63*F(165,a))/(2*C(B))+(63+45*F(165,a))/(2*S(be)))/326<Q(.5)
assert 52*(2*P+P*alpha)/2<165
rho=F(328,a)
assert 38*26*h+4*u+3*Q(.301)*u+7*h<Q(.01591)<Q(.244)-Q(.22801)
assert 63**2+45**2<(326*Q(.24))**2
drift=6*Q(.501)*rho
assert drift<Q(.00251)
assert Q(.4221)*(Q(1.501)+drift)<Q(.635)
assert Q(.4221)*(s(B)+Q(.501)*s(.244)+drift)<Q(.148)
assert Q(.501)+(drift+Q(.501)*h/2)/Q(.44)<Q(.507)
assert Q(.501)*(1+Q(.016)/Q(.44))<Q(.520)
assert (Q(.148)+2*h)/(1-Q(1.001)*u)<Q(.149)*(1-u*u/6)
assert 4/(a*d)+Q(.625e-6)<Q(.000060)
assert 4*(2*(Q(2.002)+Q(.320)+Q(.16)))+4*P*Q(.01)<20
assert 20*20*13+13*(80+100*alpha)+320*(60+100*alpha)<25900
assert 4*P*24*1410/a<2
disc=Q(2.836132)*(Q(.475)*Q(26.4)*Q(2.001)*Q(.318)+12*Q(.000060)*1410)
main=(22*Q(.969)*Q(26.4)+32*disc)/(Q(.00422)*a)
extra=Q(.24)*4*26000*Q(.4221)/Q(.00422)*sum(2*(2**l-1)*rho**j for j,l in [(3,4),(4,6),(6,10),(10,18),(18,39)])+Q(1e-8)
assert 2**24*40**2<a*2**40 and 4**5*rho<Q(.98)**5
assert 16*4**40*a**15*3*10**7*rho**39<1
assert 16*4**40*a**15*2/F(a**100)*rho**7<1
assert 2/(1-Q(.98))<a**6
assert main<Q(.832) and extra<Q(.044)
for z,w in [(Q(.00422),Q(.95)),(Q(.00499),Q(.59))]:
    fee=Q(.876)*Q(.00422)/z+(Q(.072)+F(1,a*a))/w+Q(1e-8)
    print("main, tail, total",hi(main),hi(extra),hi(fee))
    assert fee<Q(.953)
print("rational checks completed")
