from math import factorial
from fractions import Fraction as F
def Q(x):return F(str(x))
def S(x,n=9):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(n+1))
def C(x,n=9):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def up(x):return int(x*10**7)+1
p,P=Q(3.14159),Q(3.14160)
a=196608
h=2*P/a
M=F(4,3)
e=F(1,a*a)
nu=F(1,8192)
al=Q(.5)/a
amax=294912
I=Q(.9271)
assert a==3*65536
assert h<Q(.00003196)
assert M**2*(Q(.5)+2*P*P/(3*a)+125*nu/a+e)<Q(.90)
J=M**2*(1-(10-2*p*p/3)*nu)
assert (J-Q(.90)/a)/9>Q(.196)
assert 5*J/(9*(J-Q(.27)**2))<Q(.580)
assert Q(1.4)/(8*a*Q(.034))<Q(.0052)**2
assert 2*Q(1.41422)/p+Q(.031623)+Q(.0052)<Q(.94)
for R,tau,K,b,E in [(1,Q(.45),Q(.14),Q(1.46),Q(.032)),(Q(1.25),Q(.62),Q(.05),Q(.88),Q(.055))]:
    assert (2*P*R*tau*Q(.94)/(6*I)*(Q(3.8)*b+Q(1.96)))**2<(E-F(2000,a))**2*a*K
assert 8*Q(1.2)*Q(1.073)*P/(6*I)+F(500,a)<Q(5.83)
assert Q(.079)-h>1/Q(12.67) and Q(.231)-h>1/Q(4.33)
assert h*(20000*P/(4*a)+F(47,4))<Q(.001)
assert (1+21*h)**19*9*Q(.087)+(1+21*h)*(Q(.66)*Q(.79))**9*13*P/4+Q(.055)<Q(.90)
assert Q(.90)*6*nu*Q(12.67)/Q(.27)<Q(.031)
assert Q(.90)*6*nu*Q(4.33)/Q(.98)<Q(.003)
assert 36*Q(.00072)+(1+F(36,a))*(Q(1.34)/Q(.26)+2*P*Q(15.5)*nu/I+Q(.001))<Q(5.3)
assert Q(5.066)*nu/I+Q(5.3)/a<Q(.00072)
assert 49*al/2<(Q(.008)-e)**2
assert Q(2.62)*al/2<Q(.001839)**2 and 25*e<Q(.001)**2
assert 2*(Q(.051)+3*Q(.00184)*(4*Q(1.34)+Q(2.68))+Q(.00552)*Q(1.34))<Q(.21)
assert (9*Q(.099)+F(31,a))/2+Q(.21)*P+F(3,2)*P*Q(1.34)/a<Q(1.12)
assert 2*Q(.20)*Q(.5)+F(20,a)<Q(.201) and 2*Q(.398)*Q(.5)+F(20,a)<Q(.399)
assert Q(.00072)*(Q(.201)*Q(1.71)+2*P*Q(1.71)+Q(.01))<Q(.009)
assert 2*Q(1.001)*Q(19.5)*Q(1.31)*Q(.20)<Q(10.24)
assert 2*P*Q(1.34)*10**4*Q(.90)*6*Q(1.31)*Q(.20)/a<Q(.61)
assert Q(1.34)*P+Q(.495)*Q(.5)+Q(.001)<Q(4.5)
assert Q(.392)/P-Q(4.5)/(p*a)>Q(.12)
for R,limits in [(F(1),(.867,.977,1.001,.271)),(Q(1.25),(.977,1.147,1.191,.12))]:
    for r,limit in zip([1,Q(1.25),M,Q(.27)],limits):
        H2=R*R-(R*R+1-r*r)**2/4
        assert H2+Q(.00003)<Q(limit)**2
        if r in (1,Q(1.25)): assert H2-Q(.00003)>(Q(.70)*r)**2
assert 2*P*Q(.421)*(Q(.867)+Q(.977))<Q(4.89)
assert 2*P*Q(.580)*(Q(.977)+Q(1.147))<Q(7.75)
assert P*(Q(.421)*Q(1.001)+Q(.58)*Q(.271))+20*a*h*h<Q(1.84)
assert P*Q(.58)*(Q(1.191)+Q(.12))+20*a*h*h<Q(2.41)
assert 6*M**2/a<Q(.001)
assert nu*(10-2*p*p/3)/I<Q(.0005)
assert Q(.0005)*(2*P*Q(1.251)+20*a*h*h)<Q(.005)
assert 24*nu<Q(.003)
for R,tau,hole,end,E1,E2 in [(1,Q(.45),Q(4.89),Q(1.84),27,69),(Q(1.25),Q(.62),Q(7.75),Q(2.41),31,64)]:
    AR=2*R*Q(.196)
    u=(Q(1.12)+7*Q(.826)*tau+Q(.315)+Q(10.9)+hole+end+Q(.03)+Q(.25)+Q(4.5))/(1-Q(4.5)/(a*AR))
    print('E radial upper, unit 1e-7',R,up(u))
    assert u*Q(1.00001)<E1 and E1/AR<E2
assert Q(.43)/(1+Q(.43)*Q(.099)/(2*p))>Q(.427)
assert Q(.427)/(Q(.43)+Q(1.25)/a)>Q(.98)
assert 2*P*(Q(.43)+Q(1.25)/a)/(Q(.427)*Q(.196)*8192)<Q(.004)
assert 40*al+Q(4.5)*(1+40/(a*Q(.392)))/(1-Q(4.5)/(a*Q(.392)))<Q(4.52)
assert Q(4.52)+Q(1.12)+Q(5.3)*Q(.826)*Q(.62)+120*100/(Q(.98)*Q(.392)*4*a)+Q(.001)<Q(8.5)
assert 4*P*10000*Q(5.4)/a+2*Q(19.5)*(1/Q(.27)+1/Q(.98))<188
assert P*(26+285*amax*nu)<33000
assert Q(.45)+2*M*nu/I+5*M**2/a+Q(4.5)*Q(.099)+Q(.001)<1
def Bsquare(t):
    y=C(t)
    return 1-F(81,2048)/(1-y)+F(1071,2048)/(1+y)
assert Bsquare(Q(.32))<Q(.72)**2
assert Q(.420)*Q(.992)-Q(.031)>Q(.385)
assert Q(.579)*Q(.992)-Q(.031)>Q(.543)
assert Q(.420)*Q(.9912)>Q(.416)
assert Q(.579)*Q(.9912)>Q(.573)
tot,avg,weight=0,0,0
for i,row in enumerate([
    (.28,.04,.102,2.553,.275,.137,.30005,.63),
    (.32,.04,.124,3.104,.312,.215,.34002,.77),
    (.36,.05,.208,4.164,.351,.283,.385,.86),
    (.40996,.05,.247,4.945,.397,.350,.435,.93),
    (.45993,.058,.319,5.505,.442,.410,.489,.975)]):
    lo,d,m,w,t,s,mid,B=map(Q,row)
    assert m/(d-h)<w and m/d>weight
    weight=w
    assert S(lo)>t+Q(.001)
    assert Q(1.25)**2*(1-(Q(.225)+Q(.8)*C(lo,10))**2)>(s+Q(.001))**2
    assert Bsquare(mid)<B*B
    Lt,Ls=(Q(.385),Q(.543)) if i<=1 else (Q(.416),Q(.573))
    assert Q(.999)*Lt*t/Q(.127)>Q(.241)*w
    assert Q(.999)*Ls*s/Q(.158)>Q(.81)*Q(.241)*w*(Q(.72) if i==0 else 1)
    tot+=m
    avg+=m*B
assert tot==1 and avg+21*h<Q(.8801)
for t,l,u in [(Q(1.052),Q(.896),Q(.902)),(Q(1.344),Q(1.153),Q(1.155))]:
    assert Q(.225)+Q(.8)*C(t)>C(u,10)
    assert Q(.225)+Q(.8)*C(t,10)<C(l)
u=Q(1.052)
assert (Q(.8)*S(u,10))**2<Q(.89)**2*(1-(Q(.225)+Q(.8)*C(u,10))**2)
assert 2*S(Q(.526))>Q(1.00301) and 2*S(Q(.672),10)<Q(1.24599)
assert (Q(.8801)+Q(7.5)*h)*(Q(.89)+Q(7.5)*h)<Q(.785)
L=1+15*h
assert L**213<Q(1.108) and amax**2*Q(.785)**106<1
assert 27+31*L<Q(58.02) and Q(8.5)*(1+L)+1<Q(18.1)
assert 33000*Q(1.89)+15*h*40<66000
gstar=(31+Q(1.108)*(30*Q(58.02)+76*Q(18.1))+L*(33000*Q(.785)**30+Q(.004)*Q(2.01)*31)/Q(.215))/a
assert gstar<Q(.0185)
cost=P*Q(1.69)*Q(.48)*Q(.0185)/Q(.196)
assert cost<Q(.241)
assert Q(.241)*Q(3.56)<Q(.858) and Q(.241)*Q(.81)*4<Q(.781)
assert Q(.625)+2/Q(.392)<Q(5.73) and Q(5.73)*12<69
assert Q(.43)/Q(.196)<Q(2.194)
assert Q(1.001)*Q(2.194)*2*Q(.0185)<Q(.082)
assert Q(.420)*Q(.9912)-Q(.003)>Q(.413)
assert Q(.579)*Q(.9912)-Q(.003)>Q(.570)
assert Q(.413)*Q(.999)**2/Q(.127)>Q(3.22)
assert Q(.570)*Q(.999)*Q(1.249)/Q(.158)>Q(4.45)
assert 2*Q(3.22)*S(Q(.225))*C(Q(1.122))>Q(.61)
assert 2*Q(4.45)*S(Q(.225))*C(Q(.932))>Q(1.1)
assert 32*7*h+2*h+5*Q(.099)/a+2*Q(.054)/a<Q(.0073)
assert P/(Q(.392)*a)+Q(1e-10)<Q(.00005)
assert 2*P/(Q(.392)*Q(.49495))<Q(32.4)
assert Q(.540)*Q(.099)<Q(.054)
assert (Q(.25)+Q(.224)**2)*Q(32.4)**2<(18-2*Q(.054)**2/a-Q(1.003)*Q(.054)/2)**2
assert 2*a*S(7*2*p/a)>87 and 28*P<88
assert 18/(87*Q(.434))<Q(.5) and F(18,87)<Q(.207)
assert Q(.501)*(1+2*Q(.0073)/Q(.434))<Q(.518)
assert S(Q(.45)-h)>Q(.434)
assert 2*S(Q(1.417)/2,10)<Q(1.31)
assert Q(2.5625)-Q(2.5)*C(Q(1.245))<Q(1.331)**2
assert Q(.225)+Q(.8)*C(Q(.518))>C(Q(.404),10)
for d,high in [(Q(.495),Q(1.184)),(Q(.539),Q(1.012))]:
    width=2*(d+Q(.00005))*S(high,10)
    assert width<Q(.920) and width*C(Q(.225)-h/2,10)<Q(.896) and width*S(Q(.225)+h/2,10)<Q(.210)
def f(y,upper):
    y=Q(y)
    k=9 if upper else 10
    return C(Q(.233),k)*(-C(y,k)+C(y,19-k)**3/3)-S(Q(.233),k)*S(y,k)**3/3
for d,coeff,points in [
    (.49495,3.22,[(.753,.812),(.832,1.115),(1.136,1.184)]),
    (.53895,4.45,[(.640,.660),(.681,.812),(.832,.923),(.945,1.012)])]:
    loss=Q(.27)*S(Q(1.130),10)**2*(Q(.313)+h) if coeff==3.22 else 0
    Z=4*Q(d)**2*Q(.434)/(2*P)*(Q(coeff)*(sum(f(hi,False)-f(lo,True) for lo,hi in points)-4*h)-loss)
    print('Z lower, unit 1e-7',int(Z*10**7))
    assert Z>Q(.031)

assert Q(.501)*S(Q(.225)+h/2+Q(.0073),10)/S(Q(.225)-h/2)<Q(.518)
assert 2*Q(.501)*88/((a-88)*S(Q(.225)-h/2))<Q(.0021)
assert Q(1.08)*(h+Q(.099)/a)*Q(.51)+2*Q(.920)*Q(.51)*(h/2+Q(.054)/(2*a))<Q(.0001)
assert Q(1.521)*Q(.210)+Q(.0001)<Q(.999)*Q(.427)
assert 69*Q(2.05)<142
D0=Q(4.06)*Q(2.194)*Q(2.002)*Q(.0185)*69
assert D0<23 and Q(4.06)*Q(.48)*Q(2.194)*31+D0<157 and Q(2.194)*31+D0<92
first=(4*142+12*157+10*(142+92))/(Q(.031)*a)
rest=Q(.207)*5000*Q(.920)/Q(.031)*sum((2*(2**k-1)+4)*F(88,a)**j for j,k in [(2,3),(3,5),(5,9),(9,16),(16,33)])+Q('1e-8')
print('first, rest, cost, gstar upper, unit 1e-7',list(map(up,(first,rest,cost,gstar))))
assert first<Q(.787) and rest<Q(.113)
assert 2*Q(1.34)/a+Q(1.05)*Q(.099)/a<Q(.000015)
assert 2*12*P*Q(1.06)**2*Q(.082)<7
assert 1120+F(40*490,a)+11*Q(.099)/(a*Q(.12))+Q(.285)*((1201+50*al)/Q(.12)+38/Q(.12)**2)+7<5000
assert (F(8,a)+Q(.273)*P/400)/Q(.392)<Q(.013)
assert 2*a*S(77*p/a)-77*P/(4*a)>470 and 154*P+77*P/(4*a)<500
assert 18/(470*Q(.434))<Q(.089)
assert (2*F(35,34)**2)**5*F(500,a)<Q(.66)**5
assert 1024*2**34*2**24*34**2*a**9*(10**8*F(500,a)**33+4*F(1,a**100)*F(500,a)**6)<Q(.34)
assert F(45,256)<Q(.196) and F(7,1536)<Q(.005)
assert 3*al/256+F(10,a)<Q(.000052)
print('endpoints comparisons complete')
