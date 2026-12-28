from math import factorial
from fractions import Fraction as F
def Q(x):return F(str(x))
def S(x,n=9):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(n+1))
def C(x,n=9):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def up(x):return int(x*10**7)+1
p,P=Q(3.14159),Q(3.14160)
a=65536
h=2*P/a
M=F(4,3)
e=F(1,a*a)
nu=F(1,512)
xmax=F(1,4)
al=xmax/a
amax=393216
I=Q(.9271)
assert a==2*32768
assert h<Q(.000096)
assert M**2*(F(10,a)+126*nu/a+Q(5.3)*e)<Q(.0003)
J=M**2*(1-(10-2*p*p/3)*nu)
assert (J-Q(.0003)/a)/(9*(1+al))>Q(.196)
assert 5*J/(9*(J-Q(.27)**2))<Q(.580)
assert Q(1.4)/(8*a*Q(.034))<Q(.0089)**2
assert 2*Q(1.41422)/p+Q(.031623)+Q(.0089)<Q(.942)
for R,tau,K,b,E in [(1,Q(.45),Q(.14),Q(1.46),Q(.042)),(Q(1.25),Q(.62),Q(.05),Q(.88),Q(.082))]:
    assert P*R*tau/(6*I)*2/(a/(1000*K)-2)<F(100,a)
    assert (2*P*R*tau*Q(.942)/(6*I)*(Q(3.8)*b+Q(1.96)))**2<(E-F(200,a))**2*a*K
assert 8*Q(1.2)*Q(1.073)*P/(6*I)+F(500,a)<Q(5.83)
assert Q(.079)>1/Q(12.67) and Q(.231)>1/Q(4.33)
assert Q(.079)+h+Q(.005)<Q(.085) and Q(.231)+h+Q(.008)<Q(.2434)
assert 21*h/2<Q(.0011)
assert h*(20000*P/(4*a)+F(47,4))<Q(.0012)
assert amax*nu<=768 and xmax>=F(16384,a)
assert Q(.45)*Q(5.83)<Q(2.65) and Q(.62)*Q(5.83)<Q(3.65)
assert Q(.807)**2+Q(.0012)<Q(.66) and Q(.8862)**2+Q(.0012)<Q(.79)
assert (Q(3.65)+Q(.66)*Q(2.65))/(1-Q(.66)*Q(.79))<Q(11.4)
assert Q(2.65)+Q(.79)*Q(11.4)<13
assert 1+21*h<Q(1.003) and Q(.8862)*Q(4.33)<Q(3.85)
for n in [1,2,3,4,5,6,9,10,11,12,13]:
    delta=Q(.11) if n<=6 else Q(.024)
    j=int(Q(.8529)*n)
    assert j+delta<Q(.8529)*n and Q(.8862)*n<j+1-delta
CS=Q(.282)
assert (2*P*Q(.942)*Q(3.85))**2<CS**2*Q(.10)*a
m6=12*Q(3.85)*h*(1+2/(p*Q(.11)))
assert Q(2.645)**2<7 and Q(2.828)**2<8 and Q(3.605)**2<13
m13=Q(11.4)/p*(sum(CS*(Q(.034)*n+2)/(n*n*Q(r)) for n,r in [(7,2.645),(8,2.828)])+Q(3.85)*h*(1+2/(Q(.024)*p))*sum(F(1,n*n) for n in range(9,14)))
assert 100*a<F(101)*(a-100)
tail=Q(11.4)/p*(CS/Q(3.605)*(Q(.068)+F(4,39))+101*Q(1.003)/a)
print('S upper, unit 1e-7',list(map(up,(m6,m13,tail))))
assert m6<Q(.031) and m13<Q(.033) and tail<Q(.055)
T=(Q(.042)+Q(.031)*Q(.082)+Q(.033)+Q(.055))/(1-Q(.031)*Q(1.003))
assert T<Q(.14) and Q(.082)+Q(1.003)*T<Q(.223)
assert Q(.14)*6*nu*Q(12.67)/Q(.27)<Q(.078)
assert Q(.223)*6*nu*Q(4.33)/Q(.98)<Q(.012)
assert Q(.223)*6<Q(1.34)
for tau,B,m,l in [(Q(.45),Q(.042),Q(1.26),Q(1.15)),(Q(.62),Q(.082),Q(1.73),Q(1.86))]:
    assert 2*tau*Q(1.2)*(Q(1.073)+3*h)/I<m
    assert 300*P*tau/I<650 and (l-F(650,a))**2>24*B*m
assert 21+20000*h<23
t,s=Q(1.15)+23*Q(1.34)/a,Q(1.86)+23*Q(1.34)/a
r1,r2=Q(.8862)*(1+21*h),Q(.807)*(1+21*h)
gt=(t+r1*s)/(1-r1*r2)
gs=s+r2*gt
print('derivatives upper, unit 1e-7',up(gt),up(gs))
assert gt<Q(10.2) and gs<Q(10.2)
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
assert Q(.61)*10**4*Q(1.34)*Q(1.04)*Q(.20)/a<Q(.027)
assert Q(1.0011)*Q(10.2)*Q(.20)*(Q(.19)+Q(.80))+Q(.027)<Q(2.1)
assert Q(1.0011)*Q(10.2)*Q(.20)*(Q(1.04)+Q(.87))+Q(.027)<Q(4.0)
assert 32*Q(.011)+(1+F(32,a))*(Q(1.34)/Q(.26)+2*P*Q(15.5)*nu/I+Q(.001))<Q(5.8)
assert Q(5.066)*nu/I+Q(5.8)/a<Q(.011)
assert Q(2.62)*al<Q(.00317)**2 and 50*e<Q(.000108)**2
assert Q(.46)*(2*Q(.00317)+Q(.000108))+F(6,1)/(8*a*a)<Q(.0031)
assert 2*(Q(.051)+Q(.0031)*(4*Q(1.34)+Q(2.68)+Q(1.34)))<Q(.161)
assert F(31,2*a)+Q(.161)*P+6*P*Q(1.34)/(8*a)<Q(.51)
assert Q(.4)*xmax+F(20,a)<Q(.101) and Q(.796)*xmax+F(20,a)<Q(.20)
assert Q(.20)/Q(.70)<2*p
assert 6*Q(1.34)+(9*Q(.0495)+F(31,a))/(2*p)<Q(8.12)
assert Q(8.12)/Q(.26)+xmax*(1+Q(8.12)/(a*Q(.26)))<32
assert Q(.0495)*P*(Q(.078)+Q(.011))<Q(.02)
assert Q(.434)*P*(Q(.8535)**2+Q(.107)**2/20)<1
assert Q(.437)*p*(Q(.8535)**2+Q(.107)**2/20)>1
assert Q(.437)*Q(1.708)<Q(.747)
assert Q(1.5)*Q(.437)/Q(.107)<Q(6.2) and 6*Q(.437)/Q(.107)**2<230
assert 8/(Q(.392)*a)<Q(.00032)
assert Q(.907)+Q(.00033)+Q(.440)/256<Q(.911)
assert Q(.911)**2-Q(.8)**2>Q(.435)**2
AA=Q(1.822)+4*Q(.830)/Q(.435)
BB=Q(3.2)/Q(.435)-Q(1.386)
assert AA**2<4*BB*Q(3.76)
assert (Q(3.76)/(2*Q(.896))-Q(.42))**2>4*Q(.911)**2-Q(.896)**2
assert Q(3.76)*Q(.437)<Q(1.645)
for x in (Q(.626),Q(.896)):
    assert (Q(.31)/(Q(.434)*x)+Q(.462)*x)**2<4*Q(.64)-x*x
assert 5*2*Q(.230)*Q(.896)**2<Q(1.85)
assert 6*2*Q(.230)*Q(.668)**2<Q(1.24)
assert 2*Q(1.132)-Q(.143)+Q(.0003)<5*Q(.999)*Q(.427)
assert 32*Q(.011)+F(32,a)*Q(1.34)/Q(.26)+(1+F(32,a))*(2*P*Q(15.5)*nu/I+Q(.001))<Q(.58)
assert (M**3-Q(.36)**3)/3+Q(.001)<Q(.776)
assert Q(.776)/Q(.26)+Q(.58)*Q(.826)<Q(3.47)
assert P*Q(2.4)*Q(.80)*Q(.20)/I<Q(1.4)
assert Q(3.47)+Q(1.4)*Q(.826)<Q(4.64)
assert Q(.011)*(Q(.101)*Q(1.71)+2*P*Q(1.71)+Q(.01))<Q(.121)
assert Q(1.34)*P+Q(.001)<Q(4.3)
assert (Q(.392)/P-Q(4.3)/(p*a))*(1-Q(.5)*al)>Q(.12)
for R,limits in [(F(1),(.867,.977,1.001,.271)),(Q(1.25),(.977,1.147,1.191,.12))]:
    for r,limit in zip([1,Q(1.25),M,Q(.27)],limits):
        H2=R*R-(R*R+1-r*r)**2/4
        assert H2+Q(.00015)<Q(limit)**2
        if r in (1,Q(1.25)): assert H2-Q(.00015)>(Q(.70)*r)**2
assert 2*P*Q(.421)*(Q(.867)+Q(.977))<Q(4.89)
assert 2*P*Q(.580)*(Q(.977)+Q(1.147))<Q(7.75)
assert P*(Q(.421)*Q(1.001)+Q(.58)*Q(.271))+20*a*h*h<Q(1.84)
assert P*Q(.58)*(Q(1.191)+Q(.12))+20*a*h*h<Q(2.41)
assert 6*M**2/a<Q(.001)
assert nu*(10-2*p*p/3)/I<Q(.0073)
assert Q(.0073)*(2*P*Q(1.251)+20*a*h*h)<Q(.058)
assert 24*nu<Q(.047)
def J2(w):
    return Q(w)/2-S(2*Q(w))/4
assert 2-2*C(Q(1.461),10)>M*M+Q(.00002)
assert Q(2.5625)-Q(2.5)*C(Q(1.26),10)>M*M+Q(.00002)
assert 2*S(Q(.136))>Q(.27001) and 2*S(Q(.365)/2)>Q(.35901)
assert Q(1.00002)/p*(Q(.436)*J2(1.461)+Q(.58)*J2(.272)+Q(.09)*J2(.365))+F(7,a)<Q(.097)
assert Q(1.56253)/p*(Q(.594)*J2(1.26)+Q(.09)*J2(.365))+F(7,a)<Q(.146)
assert Q(1.461)/p+F(2,a)<Q(.5)
assert Q(.198)*xmax<=Q(.0495) and Q(.0495)/a<Q(.0000008)
assert 16*Q(.0000008)<Q(.00011)
for row in [(1,.421,4.89,1.84,2.1,.097,.20,2.45,14.2,37,23,4.66,1,5.53),
            (1.25,.58,7.75,2.41,4.0,.146,.25,2.95,20.4,42,26,5.41,.58,8.06)]:
    R,tau,hole,end,shift,mm,q,cost,E1,E2,E3,W,uA,caps=map(Q,row)
    AR=2*R*Q(.196)
    Aup=2*R*Q(.198)
    assert Q(.5)*(Aup+F(23,a))/(1-Q(.5)*al)<q
    assert P**2*(mm+Q(.00011)+Q(.001)*(Aup+F(20,a))/p)/(AR-Q(4.3)/a)<cost
    assert uA*Q(.891)>AR
    assert hole+uA*Q(.51)+(uA*Q(.891)-AR)*xmax<caps
    u=Q(4.64)*tau+Q(.02)+shift+end+Q(.25)
    assert u+caps<20
    u+=cost
    print('E radial, E positive upper, unit 1e-7',R,up(u+caps),up((u+(Aup+q)*xmax)/AR))
    assert (u+caps)*Q(1.00001)<E1 and E1/AR<E2 and (u+(Aup+q)*xmax)/AR<E3
    assert 20*al+cost+uA*(Q(.891)*xmax+Q(.51))+Q(3.47)*tau+Q(.011)<W
assert Q(.427)/(1-Q(.427)*Q(.0495)/(2*p))<Q(.440)
assert Q(.427)/(Q(1.25)*256)>Q(.0013)
assert 256*2*P*Q(1.25)*768/(Q(.427)*Q(.196))<19000000
assert 12000/(Q(.0013)*Q(.392)*8*a*a)<Q(.01)

# (38) bounds, valid also for 0.34*a^2 < b <= a^3/64.
assert Q(1.26)*P+Q(2.52)<7
assert Q(2.52)/Q(.26)<10
assert P*(Q(1.26)**2+Q(1.26)+Q(12.6))+Q(2.52)<55
assert 1/Q(.27)<Q(3.71) and Q(1.25)/Q(.27)**2<18
assert 1/Q(.27)+2*Q(1.25)**2/Q(.27)**3<170
assert Q(12.67)*Q(3.71)<Q(47.1)
assert 2540*Q(3.71)+Q(12.67)*18<10**4
assert 2*Q(12.67)*Q(3.71)+18<113
assert 4*2540*Q(3.71)+4*Q(12.67)*18+170<39000
assert 78*P/4<62
assert Q(47.1)*Q(19.5)+F(10**4*62,a)<930
assert Q(3.71)*78/(2*p)+2*113*Q(19.5)/a+F(39000*62,a*a)<Q(46.2)
assert Q(47.1)*62<3000 and Q(1.5)*930<1400
assert Q(1.5)*Q(46.2)+F(3*930,a)<70
for L,r0,r1,c in [(1,.273,.358,1.5),(1.25,1.01,1.243,1.5),(M,.359,1.335,2.5)]:
    for r in [Q(r0),Q(r1)]:
        assert 1-((r*r+1-Q(L)**2)/(2*r))**2>1/Q(c)**2
assert (M*M+1-Q(1.335)**2)/(2*M)>C(Q(1.2),10)
assert Q(.62)*2/I<Q(1.34)
assert Q(.62)*P*Q(2.5)/I<Q(5.3)
assert Q(.62)/I*(Q(2.5)*(Q(4.8)+4*P/a)+5*P/a)<9
assert Q(.20)*(F(7*6002,a*a)+F(55*2806,a)+Q(1.26)*149)<39
assert Q(1.26)*7+Q(2.52)<12
assert (4*Q(.198)+Q(.8))*F(100,17)+4*Q(1.26)*P+5*M/a<26
assert (Q(1.26)*(8*Q(1.34)+26*Q(5.3))+Q(2.52)*Q(1.34))/128<2
assert 2*P*(39+12+2)<350

# Equations on the physical rings.
assert Q(.00015)+2*M*nu/I+5*M**2/a+Q(4.5)*Q(.0495)*Q(.011)+Q(.001)<Q(.01)
def Bsquare(t):
    y=C(t)
    return 1-F(81,2048)/(1-y)+F(1071,2048)/(1+y)
assert Bsquare(Q(.321))<Q(.72)**2
assert Q(.420)*Q(.9969)-Q(.078)>Q(.340)
assert Q(.579)*Q(.9969)-Q(.078)>Q(.499)
assert Q(.420)*Q(.9859)>Q(.413)
assert Q(.579)*Q(.9859)>Q(.570)
tot,avg,weight=0,0,0
for i,row in enumerate([
    (.28,.04,.119,2.983,.275,.137,.30015,.63),
    (.32,.04,.134,3.359,.312,.215,.34005,.77),
    (.36,.05,.209,4.189,.351,.283,.385,.86),
    (.40990,.05,.236,4.730,.397,.350,.435,.93),
    (.45980,.058,.302,5.217,.442,.410,.489,.975)]):
    lo,d,m,w,t,s,mid,B=map(Q,row)
    assert m/(d-h)<w and m/d>weight
    weight=w
    assert S(lo)>t+Q(.001)
    assert Q(1.25)**2*(1-(Q(.225)+Q(.8)*C(lo,10))**2)>(s+Q(.001))**2
    assert Bsquare(mid)<B*B
    Lt,Ls=(Q(.340),Q(.499)) if i<=1 else (Q(.413),Q(.570))
    assert Q(.999)*Lt*t/Q(.127)>Q(.238)*w
    assert Q(.999)*Ls*s/Q(.158)>Q(.80)*Q(.238)*w*(Q(.72) if i==0 else 1)
    tot+=m
    avg+=m*B
assert tot==1 and avg+21*h<Q(.874)
for t,l,u in [(Q(1.052),Q(.896),Q(.902)),(Q(1.344),Q(1.153),Q(1.155))]:
    assert Q(.225)+Q(.8)*C(t)>C(u,10)
    assert Q(.225)+Q(.8)*C(t,10)<C(l)
u=Q(1.052)
assert (Q(.8)*S(u,10))**2<Q(.89)**2*(1-(Q(.225)+Q(.8)*C(u,10))**2)
assert 2*S(Q(.526))>Q(1.00301) and 2*S(Q(.672),10)<Q(1.24599)
assert (Q(.874)+Q(7.5)*h)*(Q(.89)+Q(7.5)*h)<Q(.780)
L=1+Q(7.5)*h
assert L**21<Q(1.016) and L**157<Q(1.12) and 19000000*Q(.78)**78<Q(.08)
assert Q(14.3)+Q(20.5)*L<35 and Q(4.66)+L*Q(5.41)+Q(.01)<Q(10.1)
assert Q(1.89)*350+15*h*26<700
gstar=Q(20.5)+Q(1.016)*10*35+Q(1.12)*68*Q(10.1)+L*(350*Q(.78)**10+Q(.08)*35)/Q(.22)
print('a times gstar upper, unit 1e-7',up(gstar))
assert gstar<1300
cost=P*Q(.747)*1300/(Q(.196)*a)
assert cost<Q(.238)
assert cost*Q(3.56)<Q(.85) and cost*Q(.80)*4<Q(.77)
C0=Q(6.2)*Q(1.25)*P**2/(2*8*a*a*Q(.392)*a)+115*Q(1.25)**2*P**2/(Q(.392)*a)**2+4*Q(6.2)*Q('1e-10')/a
D0=Q(3.76)*1300/Q(.196)*((Q(.44)/256)**2*(231*Q(.44)*(Q(1.001)/2+F(1,12))+Q(1.001)*Q(6.2)/3)+Q(.44)*Q(2.001)*C0)
assert D0<6
assert Q(.420)*Q(.9859)-Q(.012)>Q(.402)
assert Q(.579)*Q(.9859)-Q(.012)>Q(.558)
assert Q(.402)*Q(.999)**2/Q(.127)>Q(3.15)
assert Q(.558)*Q(.999)*Q(1.249)/Q(.158)>Q(4.39)
assert 2*Q(3.15)*S(Q(.225))*C(Q(1.120))>Q(.60)
assert 2*Q(4.39)*S(Q(.225))*C(Q(.930))>Q(1.1)
assert 47*h+2*h+5*Q(.0495)/a+2*Q(.224)/a<Q(.005)
assert P/(Q(.392)*a)+Q(1e-10)<Q(.00013)
assert 2*P/(Q(.392)*Q(.49487))<Q(32.4)
assert Q(.540)*Q(.0495)<Q(.224)
assert (Q(.25)+Q(.224)**2)*Q(32.4)**2<(18-2*Q(.224)**2/a-Q(1.003)*Q(.224)/2)**2
assert 2*a*S(7*2*p/a)>87 and 28*P<88
assert 18/(87*Q(.434))<Q(.5) and F(18,87)<Q(.207)
assert Q(.501)*(1+2*Q(.005)/Q(.434))<Q(.536)
assert S(Q(.45)-h)>Q(.434)
assert 2*S(Q(1.419)/2,10)<Q(1.31)
assert Q(2.5625)-Q(2.5)*C(Q(1.245))<Q(1.331)**2
assert Q(.225)+Q(.8)*C(Q(.518))>C(Q(.404),10)
for d,high in [(Q(.495),Q(1.185)),(Q(.539),Q(1.015))]:
    width=2*(d+Q(.00013))*S(high,10)
    assert width<Q(.920) and width*C(Q(.225)-h/2,10)<Q(.896) and width*S(Q(.225)+h/2,10)<Q(.210)
def f(y,upper):
    y=Q(y)
    k=9 if upper else 10
    return C(Q(.230),k)*(-C(y,k)+C(y,19-k)**3/3)-S(Q(.230),k)*S(y,k)**3/3
for d,coeff,points in [
    (.49487,3.15,[(.750,.815),(.830,1.118),(1.133,1.185)]),
    (.53887,4.39,[(.643,.663),(.679,.815),(.830,.926),(.943,1.015)])]:
    loss=Q(.27)*S(Q(1.125),10)**2*(Q(.305)+h) if coeff==3.15 else 0
    Z=4*Q(d)**2*Q(.434)/(2*P)*(Q(coeff)*(sum(f(hi,False)-f(lo,True) for lo,hi in points)-4*h)-loss)
    print('Z lower, unit 1e-7',int(Z*10**7))
    assert Z>Q(.031)

for d,low in [(Q(.495),Q(.750)),(Q(.539),Q(.643))]:
    width=2*(d-Q(.00013))*S(low)
    assert width*C(Q(.225)+h/2)>Q(.626) and width*S(Q(.225)-h/2)>Q(.143)
assert S(Q(.225)+h/2,10)<Q(.230)*C(Q(.225)+h/2)
assert S(Q(.225)-h/2)>Q(.228)*C(Q(.225)-h/2,10)
assert Q(.442)/(3*Q(.228))<Q(.65)
assert Q(1.002)**2+Q(.221)**2<Q(1.03)**2
assert Q(.440)/2+Q(.440)/512+Q(.0001)<Q(.221)
assert 8*2*Q(.230)*Q(.668)**2<Q(1.65)
assert 4*2*Q(.230)*Q(.668)**2<Q(.83)
assert 2*2*Q(.230)*Q(.896)**2<Q(.83)
assert Q(1.08)*(h+Q(.0495)/a)*Q(.51)+2*Q(.920)*Q(.51)*(h/2+Q(.224)/(2*a))<Q(.00012)
assert Q(1.521)*Q(.210)+Q(.0003)<Q(.999)*Q(.427)
assert 2*Q(.223)-Q(.143)+Q(.0003)<Q(.999)*Q(.427)
assert Q(3.70)/8+Q(1.75)*Q(32.4)/a<Q(.464)
assert Q(.25)+Q(.224)**2<((20-16*Q(.224)**2/a-Q(7.41)*Q(.224)/2)/Q(32.4))**2
assert 2*a*S(2*p/a)>Q(12.5) and 4*P<13
assert 20/(Q(12.5)*Q(.434))<Q(3.7)
rho=F(88,a)
assert Q(.501)*(2*rho+14*rho**3)/(1-rho)<Q(.00136)
assert Q(.00136)*2/Q(.434)<Q(.0063)
assert Q(.501)*(1+2*Q(.005)/Q(.434))+Q(.0063)<Q(.520)
assert Q(.83)*42<35 and Q(1.645)*Q(16.5)*Q(.44)/Q(.196)+6<67
assert 34*Q(1.85)+Q(.67)*Q(16.5)*Q(.44)/Q(.196)+6<94
first=(2*35+10*67+10*94)/(Q(.031)*a)
def Pcount(k):return 2*(2**k-1)+4 if k<=3 else 18+16*(2**k-8)
def rbound(j):return F(18,a)*rho**(j-1) if j<=3 else F(20,a)*rho**2*F(13,a)**(j-3)
rest=650*Q(.920)/Q(.031)*sum(Pcount(k)*rbound(j) for j,k in [(2,3),(3,5),(5,9),(9,16),(16,36)])+Q('1e-8')
print('first, rest, cost, D0 upper, unit 1e-7',list(map(up,(first,rest,cost,D0))))
assert first<Q(.828) and rest<Q(.137)
D=Q(.0495)/a
assert 2*Q(1.34)/a+Q(1.05)*D<Q(.000048)
assert h+10*D/Q(.27)<Q(.001)
du=Q(.000001)
for l in (F(1),Q(1.25),M):
    for r in (Q(.27),Q(.36),F(1),Q(1.25),M):
        if l==M and r==Q(.27): continue
        hi=(l+8*du)**2+(1+du)**2-(r-15*du)**2
        low=(l-8*du)**2+(1-du)**2-(r+15*du)**2
        assert (l-8*du)**2*(1-du)**2-max(hi**2,low**2)/4>(Q(.10)*(r+15*du))**2
assert 2+4*Q(1.06)*Q(.0495)/(Q(.10)*2*p)<8
assert 6*8*Q(1.34)*10/a+11*D<Q(.01)
assert Q(1.251)*Q(4.12)*Q(.198)/p+Q(.416)+Q(.000048)<Q(.75)
assert 2*Q(1.334)*(F(7,512)+Q(2.10)*Q(.198))/p+Q(.416)+Q(.000048)<Q(.79)
assert Q(.75)*(20+50*al)+11*Q(.396)<20
assert ((Q(.79)*(20+50*al)+11*Q(.396))/Q(.26)+Q(.79)*Q(.01)/Q(.26)**2)/2<40
assert 2*Q(6.2)*P*Q(1.14)**2*Q(.44)/Q(.196)*Q(2.001)*1300/a<6
assert F(1120*8,a)+F(40*490,a)+11*D/Q(.12)+Q(.285)*((101+50*al)/Q(.12)+20/Q(.12)**2)+6<650
assert (F(8,a)+Q(.273)*P/400)/Q(.392)<Q(.013)
assert 2*a*S(64*p/a)-64*P/(8*a)>397 and 128*P+64*P/(8*a)<405
assert 18/(397*Q(.434))<Q(.105)
assert (2*F(38,37)**2)**5*F(405,a)<Q(.77)**5
assert 1024*2**37*2**24*37**2*a**9*(10**8*F(405,a)**36+4*F(1,a**100)*F(405,a)**7)<Q(.23)
assert F(45,256)<Q(.196) and F(7,512)<Q(.014)
assert 3*al/256+F(10,a)<Q(.000154)
assert Q(.97)*Q(.032)>Q(.031)
assert Q(.97)*Q(3.22)<Q(3.15) and Q(.97)*Q(4.45)<Q(4.39)
assert Q(.97)*Q(.36)>Q(.27)
assert Q(.121)+Q(.058)+Q(.047)+Q(.001)+Q(.0003)<Q(.25)
assert 6+27*32768**2//256==113246214
print('bands comparisons complete')
