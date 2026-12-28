from math import factorial
from fractions import Fraction as F
def Q(x):return F(str(x))
def S(x,n=9):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(n+1))
def C(x,n=9):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def up(x):return int(x*10**7)+1
p,P=Q(3.14159),Q(3.14160)
a=98304
h=2*P/a
M=F(4,3)
e=F(1,a*a)
nu=F(1,16384)
al=Q(.5)/a
amax=131072
I=Q(.9271)
assert a==3*32768
assert h<Q(.000064)
assert M**2*(Q(.5)+2*P*P/(3*a)+125*nu/a+e)<Q(.90)
J=M**2*(1-(10-2*p*p/3)*nu)
assert (J-Q(.90)/a)/9>Q(.196)
assert 5*J/(9*(J-Q(.27)**2))<Q(.580)
assert Q(1.4)/(8*a*Q(.034))<Q(.0073)**2
assert 2*Q(1.41422)/p+Q(.031623)+Q(.0073)<Q(.94)
for R,tau,K,b,E in [(1,Q(.45),Q(.14),Q(1.46),Q(.052)),(Q(1.25),Q(.62),Q(.05),Q(.88),Q(.084))]:
    assert (2*P*R*tau*Q(.94)/(6*I)*(Q(3.8)*b+Q(1.96)))**2<(E-F(2000,a))**2*a*K
assert 8*Q(1.2)*Q(1.073)*P/(6*I)+F(500,a)<Q(5.83)
assert Q(.079)>1/Q(12.67) and Q(.231)>1/Q(4.33)
assert Q(.079)+h+Q(.005)<Q(.085) and Q(.231)+h+Q(.008)<Q(.2434)
assert 21*h/2<Q(.001)
assert h*(20000*P/(4*a)+F(47,4))<Q(.001)
assert (1+21*h)**17*8*Q(.136)+(1+21*h)*(Q(.66)*Q(.79))**8*13*P/4+Q(.084)<Q(1.30)
assert Q(1.30)*6*nu*Q(12.67)/Q(.27)<Q(.023)
assert Q(1.30)*6*nu*Q(4.33)/Q(.98)<Q(.0022)
for tau,B,m,l in [(Q(.45),Q(.052),Q(1.26),Q(1.27)),(Q(.62),Q(.084),Q(1.73),Q(1.90))]:
    assert 2*tau*Q(1.2)*(Q(1.073)+3*h)/I<m
    assert 300*P*tau/I<650 and (l-F(650,a))**2>24*B*m
assert 21+20000*h<23
t,s=Q(1.27)+23*Q(7.8)/a,Q(1.90)+23*Q(7.8)/a
r1,r2=Q(.8862)*(1+21*h),Q(.807)*(1+21*h)
gt=(t+r1*s)/(1-r1*r2)
gs=s+r2*gt
print('derivatives upper, unit 1e-7',up(gt),up(gs))
assert gt<Q(10.6) and gs<Q(10.6)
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
assert Q(.61)*10**4*Q(7.8)*Q(1.04)*Q(.20)/a<Q(.101)
assert Q(1.001)*Q(10.6)*Q(.20)*(Q(.19)+Q(.80))+Q(.101)<Q(2.22)
assert Q(1.001)*Q(10.6)*Q(.20)*(Q(1.04)+Q(.87))+Q(.101)<Q(4.17)
assert 36*Q(.00039)+(1+F(36,a))*(Q(1.34)/Q(.26)+2*P*Q(15.5)*nu/I+Q(.001))<Q(5.3)
assert Q(5.066)*nu/I+Q(5.3)/a<Q(.00039)
assert 49*al/2<(Q(.0112)-e)**2
assert Q(2.62)*al/2<Q(.002589)**2 and 25*e<Q(.001)**2
assert 2*(Q(.051)+3*Q(.00259)*(4*Q(1.34)+Q(2.68))+Q(.00777)*Q(1.34))<Q(.249)
assert (9*Q(.099)+F(31,a))/2+Q(.249)*P+F(3,2)*P*Q(1.34)/a<Q(1.24)
assert 2*Q(.20)*Q(.5)+F(20,a)<Q(.201) and 2*Q(.398)*Q(.5)+F(20,a)<Q(.399)
assert Q(.434)*P*(Q(.91)**2+Q(.91)*Q(.80)+Q(.80)**2)<3
assert Q(.435)*p*(Q(.91)**2+Q(.91)*Q(.80)+Q(.80)**2)>3
assert Q(.435)*Q(1.711)<Q(.745) and Q(.435)/Q(.11)<4
assert Q(.911)**2-Q(.8)**2>Q(.435)**2
AA=Q(1.822)+4*Q(.830)/Q(.435)
BB=Q(3.2)/Q(.435)-Q(1.386)
assert AA**2<4*BB*Q(3.76)
assert (Q(3.76)/(2*Q(.896))-Q(.42))**2>4*Q(.911)**2-Q(.896)**2
assert Q(3.76)*Q(.435)<Q(1.64)
for x in (Q(.626),Q(.896)):
    assert (Q(.31)/(Q(.434)*x)+Q(.462)*x)**2<4*Q(.64)-x*x
assert 5*2*Q(.230)*Q(.896)**2<Q(1.85)
assert 6*2*Q(.230)*Q(.668)**2<Q(1.24)
assert 2*Q(1.127)-Q(.14367)+Q(.0001)<5*Q(.999)*Q(.427)
assert 36*Q(.00039)+F(36,a)*Q(1.34)/Q(.26)+(1+F(36,a))*(2*P*Q(15.5)*nu/I+Q(.001))<Q(.026)
assert (M**3-Q(.36)**3)/3+Q(.001)<Q(.776)
assert Q(.776)/Q(.26)+Q(.026)*Q(.826)<Q(3.015)
assert P*Q(2.4)*Q(.80)*Q(.20)/I<Q(1.4)
assert Q(3.015)+Q(1.4)*Q(.826)<Q(4.2)
assert Q(.00039)*(Q(.201)*Q(1.71)+2*P*Q(1.71)+Q(.01))<Q(.009)
assert Q(1.34)*P+Q(.495)*Q(.5)+Q(.001)<Q(4.5)
assert Q(.392)/P-Q(4.5)/(p*a)>Q(.12)
for R,limits in [(F(1),(.867,.977,1.001,.271)),(Q(1.25),(.977,1.147,1.191,.12))]:
    for r,limit in zip([1,Q(1.25),M,Q(.27)],limits):
        H2=R*R-(R*R+1-r*r)**2/4
        assert H2+Q(.00004)<Q(limit)**2
        if r in (1,Q(1.25)): assert H2-Q(.00004)>(Q(.70)*r)**2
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
assert Q(1.00001)/p*(Q(.424)*J2(1.461)+Q(.58)*J2(.272)+Q(.023)*J2(.365))+F(7,a)<Q(.0935)
assert Q(1.56251)/p*(Q(.583)*J2(1.26)+Q(.023)*J2(.365))+F(7,a)<Q(.143)
for row in [(1,.421,4.89,1.84,2.22,.0935,.064,2.60,14.95,39,5.21),(1.25,.58,7.75,2.41,4.17,.143,.080,3.20,21.6,45,6.28)]:
    R,tau,hole,end,shift,mm,q,cost,E1,E2,W=map(Q,row)
    AR=2*R*Q(.196)
    Aup=2*R*Q(.198)
    assert Q(.5)*Aup/p+F(250,a*a)<q
    assert 20*al+P**2*(mm+Q(.00002)+q*(Aup+F(20,a))/p)/(AR-Q(4.5)/a)<cost
    u=Q(1.24)+Q(4.2)*tau+Q(.008)+shift+hole+end+Q(.03)+Q(.25)
    assert u<20
    u+=cost
    print('E radial upper, unit 1e-7',R,up(u))
    assert u*Q(1.00001)<E1 and E1/AR<E2
    assert cost+Q(1.24)+Q(3.015)*tau+12000/(Q(.98)*Q(.392)*4*a)+Q(.001)<W
assert Q(.43)/(1+Q(.43)*Q(.099)/(2*p))>Q(.427)
assert Q(.427)/(Q(.43)+Q(1.25)/a)>Q(.98)
assert 2*P*(Q(.43)+Q(1.25)/a)/(Q(.427)*Q(.196)*16384)<Q(.002)
assert 4*P*10000*Q(7.8)/a+2*Q(10.6)*(1/Q(.27)+1/Q(.98))<111
assert P*(26+175*amax*nu)<4500
assert M**2*(F(10,a)+126*nu/a+Q(1.25)*e)<Q(.0002)
assert Q(.0001)+2*M*nu/I+5*M**2/a+Q(4.5)*Q(.099)*Q(.00039)+Q(.001)<Q(.01)
def Bsquare(t):
    y=C(t)
    return 1-F(81,2048)/(1-y)+F(1071,2048)/(1+y)
assert Bsquare(Q(.32))<Q(.72)**2
assert Q(.420)*Q(.9888)-Q(.023)>Q(.392)
assert Q(.579)*Q(.9888)-Q(.023)>Q(.549)
assert Q(.420)*Q(.9884)>Q(.415)
assert Q(.579)*Q(.9884)>Q(.572)
tot,avg,weight=0,0,0
for i,row in enumerate([
    (.28,.04,.102,2.555,.275,.137,.30010,.63),
    (.32,.04,.124,3.106,.312,.215,.34004,.77),
    (.36,.05,.208,4.166,.351,.283,.385,.86),
    (.40993,.05,.247,4.947,.397,.350,.435,.93),
    (.45987,.058,.319,5.507,.442,.410,.489,.975)]):
    lo,d,m,w,t,s,mid,B=map(Q,row)
    assert m/(d-h)<w and m/d>weight
    weight=w
    assert S(lo)>t+Q(.001)
    assert Q(1.25)**2*(1-(Q(.225)+Q(.8)*C(lo,10))**2)>(s+Q(.001))**2
    assert Bsquare(mid)<B*B
    Lt,Ls=(Q(.392),Q(.549)) if i<=1 else (Q(.415),Q(.572))
    assert Q(.999)*Lt*t/Q(.127)>Q(.239)*w
    assert Q(.999)*Ls*s/Q(.158)>Q(.80)*Q(.239)*w*(Q(.72) if i==0 else 1)
    tot+=m
    avg+=m*B
assert tot==1 and avg+21*h<Q(.8808)
for t,l,u in [(Q(1.052),Q(.896),Q(.902)),(Q(1.344),Q(1.153),Q(1.155))]:
    assert Q(.225)+Q(.8)*C(t)>C(u,10)
    assert Q(.225)+Q(.8)*C(t,10)<C(l)
u=Q(1.052)
assert (Q(.8)*S(u,10))**2<Q(.89)**2*(1-(Q(.225)+Q(.8)*C(u,10))**2)
assert 2*S(Q(.526))>Q(1.00301) and 2*S(Q(.672),10)<Q(1.24599)
assert (Q(.8808)+Q(7.5)*h)*(Q(.89)+Q(7.5)*h)<Q(.786)
L=1+15*h
assert L**161<Q(1.17) and amax**2*Q(.786)**80<80
assert 15+22*L<Q(37.03) and Q(5.21)+L*Q(6.28)+Q(.01)<Q(11.6)
assert 4500*Q(1.89)+15*h*29<9000
gstar=(22+Q(1.17)*(21*Q(37.03)+59*Q(11.6))+L*(4500*Q(.786)**21+Q(.002)*Q(2.01)*22*80)/Q(.214))/a
assert gstar<Q(.020)
cost=P*Q(.745)*Q(.020)/Q(.196)
assert cost<Q(.239)
assert cost*Q(3.56)<Q(.851) and cost*Q(.80)*4<Q(.765)
assert Q(.625)+2/Q(.392)<Q(5.73) and Q(5.73)*4<23
assert Q(.43)/Q(.196)<Q(2.194)
assert Q(.420)*Q(.9884)-Q(.0022)>Q(.412)
assert Q(.579)*Q(.9884)-Q(.0022)>Q(.570)
assert Q(.412)*Q(.999)**2/Q(.127)>Q(3.22)
assert Q(.570)*Q(.999)*Q(1.249)/Q(.158)>Q(4.45)
assert 2*Q(3.22)*S(Q(.225))*C(Q(1.120))>Q(.60)
assert 2*Q(4.45)*S(Q(.225))*C(Q(.931))>Q(1.1)
assert 32*7*h+2*h+5*Q(.099)/a+2*Q(.054)/a<Q(.015)
assert P/(Q(.392)*a)+Q(1e-10)<Q(.00009)
assert 2*P/(Q(.392)*Q(.49491))<Q(32.4)
assert Q(.540)*Q(.099)<Q(.054)
assert (Q(.25)+Q(.224)**2)*Q(32.4)**2<(18-2*Q(.054)**2/a-Q(1.003)*Q(.054)/2)**2
assert 2*a*S(7*2*p/a)>87 and 28*P<88
assert 18/(87*Q(.434))<Q(.5) and F(18,87)<Q(.207)
assert Q(.501)*(1+2*Q(.015)/Q(.434))<Q(.536)
assert S(Q(.45)-h)>Q(.434)
assert 2*S(Q(1.419)/2,10)<Q(1.31)
assert Q(2.5625)-Q(2.5)*C(Q(1.245))<Q(1.331)**2
assert Q(.225)+Q(.8)*C(Q(.518))>C(Q(.404),10)
for d,high in [(Q(.495),Q(1.179)),(Q(.539),Q(1.005))]:
    width=2*(d+Q(.00009))*S(high,10)
    assert width<Q(.920) and width*C(Q(.225)-h/2,10)<Q(.896) and width*S(Q(.225)+h/2,10)<Q(.210)
def f(y,upper):
    y=Q(y)
    k=9 if upper else 10
    return C(Q(.240),k)*(-C(y,k)+C(y,19-k)**3/3)-S(Q(.240),k)*S(y,k)**3/3
for d,coeff,points in [
    (.49491,3.22,[(.760,.806),(.839,1.109),(1.142,1.179)]),
    (.53891,4.45,[(.646,.654),(.687,.806),(.839,.918),(.951,1.005)])]:
    loss=Q(.26)*S(Q(1.135),10)**2*(Q(.324)+h) if coeff==3.22 else 0
    Z=4*Q(d)**2*Q(.434)/(2*P)*(Q(coeff)*(sum(f(hi,False)-f(lo,True) for lo,hi in points)-4*h)-loss)
    print('Z lower, unit 1e-7',int(Z*10**7))
    assert Z>Q(.0275)

for d,low in [(Q(.495),Q(.760)),(Q(.539),Q(.646))]:
    width=2*(d-Q(.00009))*S(low)
    assert width*C(Q(.225)+h/2)>Q(.626) and width*S(Q(.225)-h/2)>Q(.14367)
assert S(Q(.225)+h/2,10)<Q(.230)*C(Q(.225)+h/2)
assert 4*Q(.501)*88/((a-88)*Q(.434))<Q(.0042)
assert Q(1.08)*(h+Q(.099)/a)*Q(.51)+2*Q(.920)*Q(.51)*(h/2+Q(.054)/(2*a))<Q(.0001)
assert Q(1.541)*Q(.210)+Q(.0001)<Q(.999)*Q(.427)
assert 2*Q(.216)-Q(.13)+Q(.0001)<Q(.999)*Q(.427)
assert 45*Q(1.85)<84
D0=Q(3.76)*Q(2.194)*Q(2.002)*Q(.020)*23
assert D0<8 and Q(1.64)*Q(2.194)*22+8<88 and Q(.665)*Q(2.194)*22+8<41
first=(2*84+10*88+10*(84+41))/(Q(.0275)*a)
rest=Q(.207)*1100*Q(.920)/Q(.0275)*sum((2*(2**k-1)+4)*F(88,a)**j for j,k in [(2,3),(3,5),(5,9),(9,16),(16,33)])+Q('1e-8')
print('first, rest, cost, gstar upper, unit 1e-7',list(map(up,(first,rest,cost,gstar))))
assert first<Q(.851) and rest<Q(.112)
D=Q(.099)/a
assert 2*Q(1.34)/a+Q(1.05)*D<Q(.000029)
assert h+10*D/Q(.27)<Q(.001)
du=Q(.000001)
for l in (F(1),Q(1.25),M):
    for r in (Q(.27),Q(.36),F(1),Q(1.25),M):
        if l==M and r==Q(.27): continue
        hi=(l+3*du)**2+(1+du)**2-(r-4*du)**2
        low=(l-3*du)**2+(1-du)**2-(r+4*du)**2
        assert (l-3*du)**2*(1-du)**2-max(hi**2,low**2)/4>(Q(.10)*(r+4*du))**2
assert 2+4*Q(1.06)*Q(.099)/(Q(.10)*2*p)<8
assert 6*8*Q(1.34)*10/a+11*D<Q(.007)
assert ((Q(1.77)*(20+50*al)+11*Q(.396))/Q(.26)+Q(1.77)*Q(.007)/Q(.26)**2)/2<80
assert 2*4*P*Q(1.13)**2*Q(2.194)*Q(2.002)*Q(.020)<3
assert F(1120*8,a)+F(40*490,a)+11*D/Q(.12)+Q(.285)*((141+50*al)/Q(.12)+38/Q(.12)**2)+3<1100
assert (F(8,a)+Q(.273)*P/400)/Q(.392)<Q(.013)
assert 2*a*S(64*p/a)-64*P/(4*a)>397 and 128*P+64*P/(4*a)<405
assert 18/(397*Q(.434))<Q(.105)
assert (2*F(35,34)**2)**5*F(405,a)<Q(.72)**5
assert 1024*2**34*2**24*34**2*a**9*(10**8*F(405,a)**33+4*F(1,a**100)*F(405,a)**6)<Q(.28)
assert F(45,256)<Q(.196) and F(7,768)<Q(.01)
assert 3*al/256+F(10,a)<Q(.000103)
print('chord comparisons complete')
