from math import factorial
from fractions import Fraction as F
def Q(x):return F(str(x))
def S(x,n=9):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(n+1))
def C(x,n=9):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def up(x):return int(x*10**7)+1
p,P=Q(3.14159),Q(3.14160)
a=131072
h=2*P/a
M=F(4,3)
e=F(1,a*a)
nu=F(1,16384)
al=Q(.5)/a
amax=196608
I=Q(.9271)
assert a==2*65536
assert h<Q(.000048)
assert M**2*(Q(.5)+2*P*P/(3*a)+125*nu/a+e)<Q(.90)
J=M**2*(1-(10-2*p*p/3)*nu)
assert (J-Q(.90)/a)/9>Q(.196)
assert 5*J/(9*(J-Q(.27)**2))<Q(.580)
assert Q(1.4)/(8*a*Q(.034))<Q(.0063)**2
assert 2*Q(1.41422)/p+Q(.031623)+Q(.0063)<Q(.94)
for R,tau,K,b,E in [(1,Q(.45),Q(.14),Q(1.46),Q(.0425)),(Q(1.25),Q(.62),Q(.05),Q(.88),Q(.070))]:
    assert (2*P*R*tau*Q(.94)/(6*I)*(Q(3.8)*b+Q(1.96)))**2<(E-F(2000,a))**2*a*K
assert 8*Q(1.2)*Q(1.073)*P/(6*I)+F(500,a)<Q(5.83)
assert Q(.079)-h>1/Q(12.67) and Q(.231)-h>1/Q(4.33)
assert h*(20000*P/(4*a)+F(47,4))<Q(.001)
assert (1+21*h)**17*8*Q(.1125)+(1+21*h)*(Q(.66)*Q(.79))**8*13*P/4+Q(.070)<Q(1.1)
assert Q(1.1)*6*nu*Q(12.67)/Q(.27)<Q(.019)
assert Q(1.1)*6*nu*Q(4.33)/Q(.98)<Q(.0018)
for tau,B,m,l in [(Q(.45),Q(.0425),Q(1.26),Q(1.15)),(Q(.62),Q(.070),Q(1.73),Q(1.72))]:
    assert 2*tau*Q(1.2)*(Q(1.073)+3*h)/I<m
    assert 300*P*tau/I<650 and (l-F(650,a))**2>24*B*m
assert 21+20000*h<22
t,s=Q(1.15)+22*Q(6.6)/a,Q(1.72)+22*Q(6.6)/a
r1,r2=Q(.8862)*(1+21*h),Q(.807)*(1+21*h)
gt=(t+r1*s)/(1-r1*r2)
gs=s+r2*gt
print('derivatives upper, unit 1e-7',up(gt),up(gs))
assert gt<Q(9.7) and gs<Q(9.7)
assert Q(.272)**2*(1-Q(.272)**2/4)>Q(.269)**2
assert Q(1.25)**2-(Q(2.5625)-Q(1.009)**2)**2/4>Q(.979)**2
assert Q(.359)**2/(2*Q(.359)*Q(.98))+Q(.0001)<Q(.19)
assert (Q(.5625)+Q(.359)**2)/(Q(2.5)*Q(.269))+Q(.0001)<Q(1.04)
assert Q(1.244)**2/(2*Q(.979))+Q(.0001)<Q(.80)
assert (Q(.5625)+Q(1.244)**2)/(Q(2.5)*Q(.979))+Q(.0001)<Q(.87)
assert Q(2.5625)-Q(2.5)*C(Q(.09))<Q(.272)**2
assert Q(2.5625)-Q(2.5)*C(Q(.25),10)>Q(.359)**2
assert 2*S(Q(.525),10)<Q(1.009) and 2*S(Q(.675))>Q(1.244)
assert Q(1.25)*(Q(.17)+Q(.31)+2*h)<Q(.61)
assert Q(.61)*10**4*Q(6.6)*Q(1.04)*Q(.20)/a<Q(.065)
assert Q(1.001)*Q(9.7)*Q(.20)*(Q(.19)+Q(.80))+Q(.065)<Q(2.00)
assert Q(1.001)*Q(9.7)*Q(.20)*(Q(1.04)+Q(.87))+Q(.065)<Q(3.80)
assert 36*Q(.00039)+(1+F(36,a))*(Q(1.34)/Q(.26)+2*P*Q(15.5)*nu/I+Q(.001))<Q(5.3)
assert Q(5.066)*nu/I+Q(5.3)/a<Q(.00039)
assert 49*al/2<(Q(.0098)-e)**2
assert Q(2.62)*al/2<Q(.002239)**2 and 25*e<Q(.001)**2
assert 2*(Q(.051)+3*Q(.00224)*(4*Q(1.34)+Q(2.68))+Q(.00672)*Q(1.34))<Q(.23)
assert (9*Q(.099)+F(31,a))/2+Q(.23)*P+F(3,2)*P*Q(1.34)/a<Q(1.18)
assert 2*Q(.20)*Q(.5)+F(20,a)<Q(.201) and 2*Q(.398)*Q(.5)+F(20,a)<Q(.399)
assert Q(.00039)*(Q(.201)*Q(1.71)+2*P*Q(1.71)+Q(.01))<Q(.009)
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
def J2(w):
    return Q(w)/2-S(2*Q(w))/4
assert 2-2*C(Q(1.461),10)>M*M+Q(.00002)
assert Q(2.5625)-Q(2.5)*C(Q(1.26),10)>M*M+Q(.00002)
assert 2*S(Q(.136))>Q(.27001) and 2*S(Q(.365)/2)>Q(.35901)
assert Q(1.00001)/p*(Q(.423)*J2(1.461)+Q(.58)*J2(.272)+Q(.019)*J2(.365))+F(7,a)<Q(.093)
assert Q(1.56251)/p*(Q(.582)*J2(1.26)+Q(.019)*J2(.365))+F(7,a)<Q(.142)
for row in [(1,.45,4.89,1.84,2,.093,.064,2.60,15.8,41,5.85),(1.25,.62,7.75,2.41,3.80,.142,.080,3.20,22.6,47,7.20)]:
    R,tau,hole,end,shift,mm,q,cost,E1,E2,W=map(Q,row)
    AR=2*R*Q(.196)
    Aup=2*R*Q(.198)
    assert Q(.5)*Aup/p+F(250,a*a)<q
    assert 20*al+P**2*(mm+Q(.00002)+q*(Aup+F(20,a))/p)/(AR-Q(4.5)/a)<cost
    u=Q(1.18)+7*Q(.826)*tau+Q(.315)+shift+hole+end+Q(.03)+Q(.25)
    assert u<20
    u+=cost
    print('E radial upper, unit 1e-7',R,up(u))
    assert u*Q(1.00001)<E1 and E1/AR<E2
    assert cost+Q(1.18)+Q(5.3)*Q(.826)*tau+12000/(Q(.98)*Q(.392)*4*a)+Q(.001)<W
assert Q(.43)/(1+Q(.43)*Q(.099)/(2*p))>Q(.427)
assert Q(.427)/(Q(.43)+Q(1.25)/a)>Q(.98)
assert 2*P*(Q(.43)+Q(1.25)/a)/(Q(.427)*Q(.196)*16384)<Q(.002)
assert 4*P*10000*Q(6.6)/a+2*Q(9.7)*(1/Q(.27)+1/Q(.98))<99
assert P*(26+164*amax*nu)<6400
assert Q(.45)+2*M*nu/I+5*M**2/a+Q(4.5)*Q(.099)+Q(.001)<1
def Bsquare(t):
    y=C(t)
    return 1-F(81,2048)/(1-y)+F(1071,2048)/(1+y)
assert Bsquare(Q(.32))<Q(.72)**2
assert Q(.420)*Q(.9902)-Q(.019)>Q(.396)
assert Q(.579)*Q(.9902)-Q(.019)>Q(.554)
assert Q(.420)*Q(.9898)>Q(.415)
assert Q(.579)*Q(.9898)>Q(.572)
tot,avg,weight=0,0,0
for i,row in enumerate([
    (.28,.04,.102,2.554,.275,.137,.30008,.63),
    (.32,.04,.124,3.105,.312,.215,.34003,.77),
    (.36,.05,.208,4.165,.351,.283,.385,.86),
    (.40995,.05,.247,4.946,.397,.350,.435,.93),
    (.45990,.058,.319,5.506,.442,.410,.489,.975)]):
    lo,d,m,w,t,s,mid,B=map(Q,row)
    assert m/(d-h)<w and m/d>weight
    weight=w
    assert S(lo)>t+Q(.001)
    assert Q(1.25)**2*(1-(Q(.225)+Q(.8)*C(lo,10))**2)>(s+Q(.001))**2
    assert Bsquare(mid)<B*B
    Lt,Ls=(Q(.396),Q(.554)) if i<=1 else (Q(.415),Q(.572))
    assert Q(.999)*Lt*t/Q(.127)>Q(.250)*w
    assert Q(.999)*Ls*s/Q(.158)>Q(.81)*Q(.250)*w*(Q(.72) if i==0 else 1)
    tot+=m
    avg+=m*B
assert tot==1 and avg+21*h<Q(.8805)
for t,l,u in [(Q(1.052),Q(.896),Q(.902)),(Q(1.344),Q(1.153),Q(1.155))]:
    assert Q(.225)+Q(.8)*C(t)>C(u,10)
    assert Q(.225)+Q(.8)*C(t,10)<C(l)
u=Q(1.052)
assert (Q(.8)*S(u,10))**2<Q(.89)**2*(1-(Q(.225)+Q(.8)*C(u,10))**2)
assert 2*S(Q(.526))>Q(1.00301) and 2*S(Q(.672),10)<Q(1.24599)
assert (Q(.8805)+Q(7.5)*h)*(Q(.89)+Q(7.5)*h)<Q(.785)
L=1+15*h
assert L**205<Q(1.16) and amax**2*Q(.785)**102<1
assert 16+23*L<Q(39.02) and Q(5.85)+L*Q(7.20)+1<Q(14.1)
assert 6400*Q(1.89)+15*h*31<12800
gstar=(23+Q(1.16)*(24*Q(39.02)+78*Q(14.1))+L*(6400*Q(.785)**24+Q(.002)*Q(2.01)*23)/Q(.215))/a
assert gstar<Q(.0192)
cost=P*Q(1.69)*Q(.48)*Q(.0192)/Q(.196)
assert cost<Q(.250)
assert cost*Q(3.56)<Q(.890) and cost*Q(.81)*4<Q(.810)
assert Q(.625)+2/Q(.392)<Q(5.73) and Q(5.73)*12<69
assert Q(.43)/Q(.196)<Q(2.194)
assert Q(1.001)*Q(2.194)*2*Q(.0192)<Q(.085)
assert Q(.420)*Q(.9898)-Q(.0018)>Q(.413)
assert Q(.579)*Q(.9898)-Q(.0018)>Q(.570)
assert Q(.413)*Q(.999)**2/Q(.127)>Q(3.22)
assert Q(.570)*Q(.999)*Q(1.249)/Q(.158)>Q(4.45)
assert 2*Q(3.22)*S(Q(.225))*C(Q(1.121))>Q(.60)
assert 2*Q(4.45)*S(Q(.225))*C(Q(.931))>Q(1.1)
assert 32*7*h+2*h+5*Q(.099)/a+2*Q(.054)/a<Q(.011)
assert P/(Q(.392)*a)+Q(1e-10)<Q(.00007)
assert 2*P/(Q(.392)*Q(.49493))<Q(32.4)
assert Q(.540)*Q(.099)<Q(.054)
assert (Q(.25)+Q(.224)**2)*Q(32.4)**2<(18-2*Q(.054)**2/a-Q(1.003)*Q(.054)/2)**2
assert 2*a*S(7*2*p/a)>87 and 28*P<88
assert 18/(87*Q(.434))<Q(.5) and F(18,87)<Q(.207)
assert Q(.501)*(1+2*Q(.011)/Q(.434))<Q(.527)
assert S(Q(.45)-h)>Q(.434)
assert 2*S(Q(1.419)/2,10)<Q(1.31)
assert Q(2.5625)-Q(2.5)*C(Q(1.245))<Q(1.331)**2
assert Q(.225)+Q(.8)*C(Q(.518))>C(Q(.404),10)
for d,high in [(Q(.495),Q(1.183)),(Q(.539),Q(1.009))]:
    width=2*(d+Q(.00007))*S(high,10)
    assert width<Q(.920) and width*C(Q(.225)-h/2,10)<Q(.896) and width*S(Q(.225)+h/2,10)<Q(.210)
def f(y,upper):
    y=Q(y)
    k=9 if upper else 10
    return C(Q(.236),k)*(-C(y,k)+C(y,19-k)**3/3)-S(Q(.236),k)*S(y,k)**3/3
for d,coeff,points in [
    (.49493,3.22,[(.757,.809),(.835,1.112),(1.139,1.183)]),
    (.53893,4.45,[(.643,.657),(.684,.809),(.835,.920),(.948,1.009)])]:
    loss=Q(.30)*S(Q(1.132),10)**2*(Q(.318)+h) if coeff==3.22 else 0
    Z=4*Q(d)**2*Q(.434)/(2*P)*(Q(coeff)*(sum(f(hi,False)-f(lo,True) for lo,hi in points)-4*h)-loss)
    print('Z lower, unit 1e-7',int(Z*10**7))
    assert Z>Q(.028)

assert 4*Q(.501)*88/((a-88)*Q(.434))<Q(.0032)
assert Q(1.08)*(h+Q(.099)/a)*Q(.51)+2*Q(.920)*Q(.51)*(h/2+Q(.054)/(2*a))<Q(.0001)
assert Q(1.531)*Q(.210)+Q(.0001)<Q(.999)*Q(.427)
assert 2*Q(.216)-Q(.13)+Q(.0001)<Q(.999)*Q(.427)
assert 2*Q(1.057)-Q(.13)+Q(.0001)<5*Q(.999)*Q(.427)
assert 47*Q(2.05)<97
D0=Q(4.06)*Q(2.194)*Q(2.002)*Q(.0192)*69
assert D0<24 and Q(4.06)*Q(.48)*Q(2.194)*23+D0<123 and Q(2.194)*23+D0<75
first=(2*97+10*123+10*(97+75))/(Q(.028)*a)
rest=Q(.207)*1100*Q(.920)/Q(.028)*sum((2*(2**k-1)+4)*F(88,a)**j for j,k in [(2,3),(3,5),(5,9),(9,16),(16,33)])+Q('1e-8')
print('first, rest, cost, gstar upper, unit 1e-7',list(map(up,(first,rest,cost,gstar))))
assert first<Q(.857) and rest<Q(.062)
D=Q(.099)/a
assert 2*Q(1.34)/a+Q(1.05)*D<Q(.000022)
assert h+10*D/Q(.27)<Q(.001)
du=Q(.000001)
for l in (F(1),Q(1.25),M):
    for r in (Q(.27),Q(.36),F(1),Q(1.25),M):
        if l==M and r==Q(.27): continue
        hi=(l+2*du)**2+(1+du)**2-(r-3*du)**2
        low=(l-2*du)**2+(1-du)**2-(r+3*du)**2
        assert (l-2*du)**2*(1-du)**2-max(hi**2,low**2)/4>(Q(.10)*(r+3*du))**2
assert 2+4*Q(1.06)*Q(.099)/(Q(.10)*2*p)<8
assert 6*8*Q(1.34)*10/a+11*D<Q(.006)
assert ((Q(1.77)*(20+50*al)+11*Q(.396))/Q(.26)+Q(1.77)*Q(.006)/Q(.26)**2)/2<80
assert 2*12*P*Q(1.06)**2*Q(.085)<8
assert F(1120*8,a)+F(40*490,a)+11*D/Q(.12)+Q(.285)*((141+50*al)/Q(.12)+38/Q(.12)**2)+8<1100
assert (F(8,a)+Q(.273)*P/400)/Q(.392)<Q(.013)
assert 2*a*S(64*p/a)-64*P/(4*a)>397 and 128*P+64*P/(4*a)<405
assert 18/(397*Q(.434))<Q(.105)
assert (2*F(35,34)**2)**5*F(405,a)<Q(.68)**5
assert 1024*2**34*2**24*34**2*a**9*(10**8*F(405,a)**33+4*F(1,a**100)*F(405,a)**6)<Q(.32)
assert F(45,256)<Q(.196) and F(7,1024)<Q(.007)
assert 3*al/256+F(10,a)<Q(.000077)
print('slope comparisons complete')
