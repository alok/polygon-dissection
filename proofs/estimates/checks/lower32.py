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
nu=F(1,64)
xmax=F(1,192)
al=xmax/a
amax=131072
I=Q(.9271)
assert a==3*32768
assert h<Q(.000096)
assert M**2*(F(10,a)+126*nu/a+Q(5.3)*e)<Q(.0003)
J=M**2*(1-(10-2*p*p/3)*nu)
assert (J-Q(.0003)/a)/(9*(1+al))>Q(.1865)
assert 5*J/(9*(J-Q(.27)**2))<Q(.581)
assert J>Q(.27)**2 and 80/(9*(16-9*Q(.27)**2))>Q(.5793)
assert Q(1.4)/(8*a*Q(.034))<Q(.0089)**2
assert 2*Q(1.41422)/p+Q(.031623)+Q(.0089)<Q(.942)
for R,tau,K,b,E in [(1,Q(.45),Q(.14),Q(1.46),Q(.034)),(Q(1.25),Q(.62),Q(.05),Q(.88),Q(.066))]:
    assert P*R*tau/(6*I)*2/(a/(1000*K)-2)<F(100,a)
    assert (2*P*R*tau*Q(.942)/(6*I)*(Q(3.8)*b+Q(1.96)))**2<(E-F(200,a))**2*a*K
assert 8*Q(1.2)*Q(1.073)*P/(6*I)+F(500,a)<Q(5.83)
assert amax*nu<=2048 and xmax>=F(512,a)
assert Q(.215)+h+Q(.004)<Q(.220) and Q(.231)+h+Q(.008)<Q(.2434)
assert 1/Q(.215)<Q(4.66) and Q(4.66)/Q(.004)<1170
assert 1/Q(.231)<Q(4.33)
assert 21*h/2<Q(.001)
assert h*(20000*P/(4*a)+F(47,4))<Q(.001)
assert Q(.45)*Q(5.83)<Q(2.65) and Q(.62)*Q(5.83)<Q(3.65)
def Bsq(t,lower=False):
    y=C(Q(t),10 if lower else 9)
    return 1-F(81,2048)/(1-y)+F(1071,2048)/(1+y)
assert Q(.45)**2<Bsq(.274,True) and Bsq(.494)<Q(.99)**2
assert Bsq(.329)<Q(.54) and Bsq(.439)<Q(.87)
assert C(Q(.494))>Q(.87)
assert 81*2/Q(.13)**2>1071*2
assert Q(4.66)*Q(.110)*(Q(.54)+Q(.87))<Q(.723)
assert 1000/Q(.45)+15*2*Q(4.66)/Q(.45)+4*1170<20000
assert Q(.723)+10*h+Q(.001)<Q(.73)
assert Q(.723)<(Q(.852)-10*h)**2
assert Q(.8862)**2+Q(.001)<Q(.79)
assert (Q(3.65)+Q(.73)*Q(2.65))/(1-Q(.73)*Q(.79))<Q(13.3)
assert Q(2.65)+Q(.79)*Q(13.3)<Q(13.3)
assert 1+21*h<Q(1.003) and Q(.8862)*Q(4.33)<Q(3.85)
near={7:2.645,8:2.828,14:3.741,15:3.872,16:3.999,17:4.123}
for n in range(1,21):
    delta=Q(.11) if n<=6 else Q(.02)
    lo,hi=Q(.8529)*n,Q(.8862)*n
    j=int(lo)
    if n in near:
        assert j+delta<lo<j+1<hi<j+2-delta and Q(near[n])**2<n
    else:
        assert j+delta<lo and hi<j+1-delta
assert 2*Q(.10)*20/a<Q(.02)**2
CS=Q(.231)
assert (2*P*Q(.942)*Q(3.85))**2<CS**2*Q(.10)*a
m6=12*Q(3.85)*h*(1+2/(p*Q(.11)))
m0=Q(3.85)*h*(2+2/(p*Q(.02)))
assert m0<Q(.0084)
m20=Q(13.3)/p*(sum(CS/(n*n*Q(rr)) for n,rr in near.items())+m0*sum(F(1,n*n) for n in range(7,21)))
assert 100*a<F(101)*(a-100) and Q(4.472)**2<20
tail=Q(13.3)/p*(CS/Q(4.472)*(Q(.068)+F(4,60))+101*Q(1.003)/a)
print('S upper, unit 1e-7',list(map(up,(m6,m20,tail))))
assert m6<Q(.021) and m20<Q(.022) and tail<Q(.034)
T=(Q(.034)+Q(.021)*Q(.066)+Q(.022)+Q(.034))/(1-Q(.021)*Q(1.003))
assert T<Q(.095) and Q(.066)+Q(1.003)*T<Q(.162)
assert Q(.095)*6*nu*Q(4.66)/Q(.27)<Q(.155)
assert Q(.162)*6*nu*Q(4.33)/Q(.98)<Q(.068)
assert Q(.162)*6==Q(.972)
for tau,B,m,l in [(Q(.45),Q(.034),Q(1.26),Q(1.03)),(Q(.62),Q(.066),Q(1.73),Q(1.67))]:
    assert 2*tau*Q(1.2)*(Q(1.073)+3*h)/I<m
    assert 300*P*tau/I<650 and (l-F(650,a))**2>24*B*m
assert 21+20000*h<23
t,s=Q(1.03)+23*Q(.972)/a,Q(1.67)+23*Q(.972)/a
r1,r2=Q(.8862)*(1+21*h),Q(.852)
gt=(t+r1*s)/(1-r1*r2)
gs=s+r2*gt
print('derivatives upper, unit 1e-7',up(gt),up(gs))
assert gt<Q(10.7) and gs<Q(10.7)
assert Q(.272)**2*(1-Q(.272)**2/4)>Q(.269)**2
assert Q(1.25)**2-(Q(2.5625)-Q(1.009)**2)**2/4>Q(.979)**2
assert 2*S(Q(.137))>Q(.273) and 2*S(Q(.247),10)<Q(.490)
assert Q(.491)**2<(Q(.26)**2)*(4-Q(.491)**2)
assert (Q(.5625)+Q(.491)**2+Q(.00002))/(Q(2.49998)*Q(.269))<Q(1.20)
assert Q(1.244)**2/(2*Q(.979))+Q(.0001)<Q(.80)
assert (Q(.5625)+Q(1.244)**2)/(Q(2.5)*Q(.979))+Q(.0001)<Q(.87)
assert Q(2.5625)-Q(2.5)*C(Q(.09))<Q(.272)**2
assert Q(2.5625)-Q(2.5)*C(Q(.41),10)>Q(.491)**2
assert 2*S(Q(.525),10)<Q(1.009) and 2*S(Q(.675))>Q(1.244)
assert Q(1.25)*(Q(.32)+Q(.31)+2*h)<Q(.80)
assert Q(.80)*10**4*Q(.972)*Q(1.20)*Q(.20)/a<Q(.020)
assert Q(1.001)*Q(10.7)*Q(.20)*(Q(.26)+Q(.80))+Q(.020)<Q(2.3)
assert Q(1.001)*Q(10.7)*Q(.20)*(Q(1.20)+Q(.87))+Q(.020)<Q(4.5)
assert Q(1.5)*(Q(4.66)*Q(10.7)/Q(.27)+10**4*Q(.972)/a)<310
assert 32*Q(.086)+(1+F(32,a))*(Q(1.34)/Q(.26)+2*P*Q(15.5)*nu/I+Q(.001))<Q(9.6)
assert Q(5.066)*nu/I+Q(9.6)/a<Q(.086)
assert Q(2.62)*al<Q(.000373)**2 and 50*e<Q(.000072)**2
assert Q(.46)*(2*Q(.000373)+Q(.000072))+F(6,1)/(8*a*a)<Q(.0004)
assert 2*(Q(.051)+Q(.0004)*(4*Q(1.34)+Q(2.68)+Q(1.34)))<Q(.110)
assert F(31,2*a)+Q(.110)*P+6*P*Q(1.34)/(8*a)<Q(.35)
assert Q(.4)*xmax+F(20,a)<Q(.0024) and Q(.796)*xmax+F(20,a)<Q(.005)
assert Q(.20)/Q(.70)<2*p
assert 6*Q(1.34)+(9*Q(.00104)+F(31,a))/(2*p)<Q(8.12)
assert Q(8.12)/Q(.26)+xmax*(1+Q(8.12)/(a*Q(.26)))<32
assert Q(.00104)*P*(Q(.155)+Q(.086))<Q(.002)
assert Q(.434)*P*(Q(.8535)**2+Q(.107)**2/20)<1
assert Q(.437)*p*(Q(.8535)**2+Q(.107)**2/20)>1
assert Q(.437)*Q(1.708)<Q(.747)
assert Q(1.5)*Q(.437)/Q(.107)<Q(6.2) and 6*Q(.437)/Q(.107)**2<230
assert 8/(Q(.373)*a)<Q(.00032)
assert Q(.907)+Q(.00033)+Q(.440)/320<Q(.911)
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
assert 32*Q(.086)+F(32,a)*Q(1.34)/Q(.26)+(1+F(32,a))*(2*P*Q(15.5)*nu/I+Q(.001))<Q(4.42)
assert (M**3-Q(.36)**3)/3+Q(.001)<Q(.776)
assert Q(.776)/Q(.26)+Q(4.42)*Q(.826)<Q(6.65)
assert P*Q(2.4)*Q(.80)*Q(.20)/I<Q(1.4)
assert Q(6.65)+Q(1.4)*Q(.826)<Q(7.82)
assert Q(.086)*(Q(.0024)*Q(1.71)+2*P*Q(1.71)+Q(.01))<Q(.926)
assert Q(1.34)*P+Q(.001)<Q(4.3)
assert (Q(.373)/P-Q(4.3)/(p*a))*(1-Q(.5)*al)>Q(.115)
for R,limits in [(F(1),(.867,.977,1.001,.271)),(Q(1.25),(.977,1.147,1.191,.12))]:
    for r,limit in zip([1,Q(1.25),M,Q(.27)],limits):
        H2=R*R-(R*R+1-r*r)**2/4
        assert H2+Q(.00015)<Q(limit)**2
        if r in (1,Q(1.25)): assert H2-Q(.00015)>(Q(.70)*r)**2
assert 2*P*Q(.421)*(Q(.867)+Q(.977))<Q(4.89)
assert 2*P*Q(.581)*(Q(.977)+Q(1.147))<Q(7.76)
assert P*(Q(.421)*Q(1.001)+Q(.581)*Q(.271))+20*a*h*h<Q(1.84)
assert P*Q(.581)*(Q(1.191)+Q(.12))+20*a*h*h<Q(2.41)
assert 6*M**2/a<Q(.001)
assert nu*(10-2*p*p/3)/I<Q(.058)
assert Q(.058)*(2*P*Q(1.251)+20*a*h*h)<Q(.457)
assert 24*nu<=Q(.375)
def J2(w):
    return Q(w)/2-S(2*Q(w))/4
assert 2-2*C(Q(1.461),10)>M*M+Q(.00002)
assert Q(2.5625)-Q(2.5)*C(Q(1.26),10)>M*M+Q(.00002)
assert 2*S(Q(.136))>Q(.27001) and 2*S(Q(.365)/2)>Q(.35901)
assert Q(1.00002)/p*(Q(.489)*J2(1.461)+Q(.581)*J2(.272)+Q(.155)*J2(.5))+F(7,a)<Q(.110)
assert Q(1.56253)/p*(Q(.649)*J2(1.26)+Q(.155)*J2(.5))+F(7,a)<Q(.162)
assert Q(1.461)/p+F(2,a)<Q(.5)
assert Q(.198)*xmax<=Q(.00104) and Q(.00104)/a<Q(.000000011)
assert 16*Q(.000000011)<Q(.00011)
for row in [(1,.421,4.89,1.84,2.3,.110,.20,2.93,17.5,47,33,3.45,1,5.25),
            (1.25,.581,7.76,2.41,4.5,.162,.25,3.45,24.8,54,37,4.36,.581,7.97)]:
    R,tau,hole,end,shift,mm,q,cost,E1,E2,E3,W,uA,caps=map(Q,row)
    AR=2*R*Q(.1865)
    Aup=2*R*Q(.198)
    assert Q(.5)*(Aup+F(25,a))/(1-Q(.5)*al)<q
    assert P**2*(mm+Q(.00011)+Q(.001)*(Aup+F(22,a))/p)/(AR-Q(4.3)/a)<cost
    assert uA*Q(.891)>AR
    assert hole+uA*Q(.35)+(uA*Q(.891)-AR)*xmax<caps
    u=Q(7.82)*tau+Q(.002)+shift+end+Q(1.85)
    assert u+caps<(Q(14.6) if R==1 else Q(21.3))
    u+=cost
    print('E radial, E positive upper, unit 1e-7',R,up(u+caps),up((u+(Aup+q)*xmax)/AR))
    assert (u+caps)*Q(1.00001)<E1 and E1/AR<E2 and (u+(Aup+q)*xmax)/AR<E3
    assert 25*al+Q(.27)+uA*(Q(.891)*xmax+Q(.35))+Q(6.65)*tau+Q(.011)<W
assert Q(.427)/(1-Q(.427)*Q(.00104)/(2*p))<Q(.440)
assert Q(.427)/(Q(1.25)*320)>Q(.001)
assert 320*2*P*Q(1.25)*2048/(Q(.427)*Q(.1865))<65000000
assert 12000/(Q(.001)*Q(.373)*8*a*a)<Q(.01)

# (44)-(46), bounds on the radial average for a true denominator.
H=Q(.32)
edge=Q(.00104)
D=edge/a
epsratio=100/(Q(.373)*a)**2
assert a*Q(.373)/(P*Q(1.251))>9000
assert Q(2.6)*(1-D*(Q(1.001)+Q(1.34)*Q(2.6)/H)/H)>Q(2.50)+Q(1.3)*epsratio*D
mu=Q(.396)*edge/(2*p)*(Q(1.001)*Q(2.6)/H**2+Q(.67)*Q(2.6)**2/H**3+Q(1.3)*epsratio/H)
assert mu<Q(.011) and mu*H<Q(.0036)
dQ=4*Q(.0036)*(1+F(1,9000))+(Q(.495)/(H*p)+F(3,a))*edge*(Q(1.001)+Q(1.34)*Q(2.6)/H)
assert dQ<Q(.021)
assert 3*Q(1.251)+dQ<5
assert Q(.373)**2<Q(1.002)*(Q(.373)-5*P/a)**2
assert Q(1.002)*P**2/Q(.373)*Q(.021)<Q(.56)
assert 5*Q(1.002)*P**2/Q(.373)<140
assert S(Q(.33))>Q(.32) and Q(1.25)*S(Q(.26))>Q(.32)
small=max(Q(1.00002)*J2(.33),Q(1.56253)*J2(.26))/p+F(7,a)
assert small<Q(.0039) and (Q(.495)+F(23,a))/p<Q(.16)
assert P**2*(Q(.0039)+Q(.00011)+Q(.001)*Q(.16))/(Q(.373)-Q(4.3)/a)<Q(.111)
assert Q(.32)/Q(1.34)>Q(.23) and Q(4.02)*edge/Q(.23)<2*p
assert Q(1.001)*D+Q(1.251)*(Q(.0004)+(Q(9.6)+Q(1.4)+310*Q(.20))/a)<Q(.0015)
assert P**2*(Q(1.34)+Q(.001))/(Q(.373)-Q(4.3)/a)<36
assert 3*epsratio*D*(36+140)*Q(1.251)<Q(.001)
bias=Q(.111)+Q(.56)*Q(.162)+36*(Q(.0015)+10*Q(1.251)/a)+Q(.001)
print('mu, dQ, bias upper, unit 1e-7',list(map(up,(mu,dQ,bias))))
assert bias<Q(.27)
assert 25*al<Q(.001)
assert Q(14.6)+Q(.27)+Q(.25)*xmax+Q(.002)<15
assert Q(21.3)+Q(.27)+Q(.25)*xmax+Q(.002)<Q(21.7)
# (38) bounds, with the enlarged support in (43).
assert Q(1.26)*P+Q(2.52)<7
assert Q(2.52)/Q(.26)<10
assert P*(Q(1.26)**2+Q(1.26)+Q(12.6))+Q(2.52)<55
assert 1/Q(.27)<Q(3.71) and Q(1.25)/Q(.27)**2<18
assert 1/Q(.27)+2*Q(1.25)**2/Q(.27)**3<170
assert Q(12.67)*Q(3.71)<Q(47.1)
assert 2540*Q(3.71)+Q(12.67)*18<10**4
assert 2*Q(12.67)*Q(3.71)+18<113
assert 4*2540*Q(3.71)+4*Q(12.67)*18+170<39000
assert Q(13.3)*6<84 and Q(.84)<62
assert Q(47.1)*Q(19.5)+F(10**4*62,a)<930
assert Q(3.71)*84/(2*p)+2*113*Q(19.5)/a+F(39000*62,a*a)<Q(50)
assert Q(47.1)*62<3000 and Q(1.5)*930<1400
assert Q(1.5)*Q(50)+F(3*930,a)<76
for L,r0,r1,c in [(1,.273,.49,1.5),(1.25,1.01,1.243,1.5),(M,.359,1.335,2.5)]:
    for r in [Q(r0),Q(r1)]:
        assert 1-((r*r+1-Q(L)**2)/(2*r))**2>1/Q(c)**2
assert (M*M+1-Q(1.335)**2)/(2*M)>C(Q(1.2),10)
assert Q(.62)*2/I<Q(1.34)
assert Q(.62)*P*Q(2.5)/I<Q(5.3)
assert Q(.62)/I*(Q(2.5)*(Q(4.8)+4*P/a)+5*P/a)<9
assert Q(.20)*(F(7*6002,a*a)+F(55*2806,a)+Q(1.26)*161)<42
assert Q(1.26)*7+Q(2.52)<12
assert (4*Q(.198)+Q(.8))*F(100,17)+4*Q(1.26)*P+5*M/a<26
assert (Q(1.26)*(8*Q(1.34)+26*Q(5.3))+Q(2.52)*Q(1.34))/64<4
assert 2*P*(42+12+4)<380

# Equations on the physical rings.
assert Q(.00015)+2*M*nu/I+5*M**2/a+Q(4.5)*Q(.00104)*Q(.086)+Q(.001)<Q(.05)
assert Bsq(.321)<Q(.72)**2
assert Q(.419)*Q(.9996)-Q(.155)>Q(.26)
assert Q(.419)*Q(.9136)-Q(.095)*6*nu*Q(4.66)/Q(.35)>Q(.26)
assert Q(.5793)*Q(.9136)-Q(.155)>Q(.374)
assert S(Q(.359))>Q(.350)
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
    assert Bsq(mid)<B*B
    Lt,Ls=Q(.26),Q(.374)
    assert Q(.999)*Lt*t/Q(.127)>Q(.154)*w
    assert Q(.999)*Ls*s/Q(.158)>Q(.80)*Q(.154)*w*(Q(.72) if i==0 else 1)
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
assert L**21<Q(1.011) and L**169<Q(1.085) and 65000000*Q(.78)**84<Q(.06)
assert 15+Q(21.7)*L<Q(36.8) and Q(3.45)+L*Q(4.36)+Q(.05)<Q(7.9)
assert Q(1.89)*380+15*h*32<760
gstar=Q(21.7)+Q(1.011)*10*Q(36.8)+Q(1.085)*74*Q(7.9)+L*(380*Q(.78)**10+Q(.06)*Q(36.8))/Q(.22)
print('a times gstar upper, unit 1e-7',up(gstar))
assert gstar<1200
cost=P*Q(.747)*1200/(Q(.1865)*a)
assert cost<Q(.154)
assert cost*Q(3.56)<Q(.549) and cost*Q(.80)*4<Q(.493)
C0=Q(6.2)*Q(1.25)*P**2/(2*8*a*a*Q(.373)*a)+115*Q(1.25)**2*P**2/(Q(.373)*a)**2+4*Q(6.2)*Q('1e-10')/a
D0=Q(3.76)*1200/Q(.1865)*((Q(.44)/320)**2*(231*Q(.44)*(Q(1.001)/2+F(1,12))+Q(1.001)*Q(6.2)/3)+Q(.44)*Q(2.001)*C0)
assert D0<6
assert Q(.419)*Q(.9136)-Q(.068)>Q(.314)
assert Q(.5793)*Q(.9136)-Q(.068)>Q(.460)
assert Q(.314)*Q(.999)**2/Q(.127)>Q(2.45)
assert Q(.460)*Q(.999)*Q(1.249)/Q(.158)>Q(3.61)
assert 2*Q(2.45)*S(Q(.225))*C(Q(1.120))>Q(.46)
assert 2*Q(3.61)*S(Q(.225))*C(Q(.930))>Q(.94)
assert 47*h+2*h+5*Q(.00104)/a+2*Q(.12)/a<Q(.005)
assert P/(Q(.373)*a)+Q(1e-10)<Q(.00013)
assert 2*P/(Q(.373)*Q(.49487))<Q(34.4)
assert Q(.540)*Q(.00104)<Q(.12)
assert 1<2*C(Q(.22505))*Q(.514)
assert Q(.5)+Q(34.4)/a<Q(.501)
assert Q(.514)*Q(34.4)+2*Q(.12)**2/a+Q(1.003)*Q(.12)/2<18
assert Q(.514)*Q(34.4)+16*Q(.12)**2/a+Q(7.41)*Q(.12)/2<20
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
    (.49487,2.45,[(.750,.815),(.830,1.118),(1.133,1.185)]),
    (.53887,3.61,[(.643,.663),(.679,.815),(.830,.926),(.943,1.015)])]:
    loss=Q(.10)*S(Q(1.125),10)**2*(Q(.305)+h) if coeff==2.45 else 0
    Z=4*Q(d)**2*Q(.434)/(2*P)*(Q(coeff)*(sum(f(hi,False)-f(lo,True) for lo,hi in points)-4*h)-loss)
    print('Z lower, unit 1e-7',int(Z*10**7))
    assert Z>Q(.024)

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
assert Q(1.08)*(h+Q(.00104)/a)*Q(.51)+2*Q(.920)*Q(.51)*(h/2+Q(.12)/(2*a))<Q(.00012)
assert Q(1.521)*Q(.210)+Q(.0003)<Q(.999)*Q(.427)
assert 2*Q(.223)-Q(.143)+Q(.0003)<Q(.999)*Q(.427)
assert Q(3.70)/8+Q(2)*Q(34.4)/a<Q(.464)
assert 2*a*S(2*p/a)>Q(12.5) and 4*P<13
assert 20/(Q(12.5)*Q(.434))<Q(3.7)
rho=F(88,a)
assert Q(.501)*(2*rho+14*rho**3)/(1-rho)<Q(.00136)
assert Q(.00136)*2/Q(.434)<Q(.0063)
assert Q(.501)*(1+2*Q(.005)/Q(.434))+Q(.0063)<Q(.520)
assert Q(.83)*54<45 and Q(1.645)*Q(17.4)*Q(.44)/Q(.1865)+6<74
assert Q(45.5)*Q(1.85)+Q(.67)*Q(17.4)*Q(.44)/Q(.1865)+6<118
first=(2*45+10*74+10*118)/(Q(.024)*a)
def Pcount(k):return 2*(2**k-1)+4 if k<=3 else 18+16*(2**k-8)
def rbound(j):return F(18,a)*rho**(j-1) if j<=3 else F(20,a)*rho**2*F(13,a)**(j-3)
rest=710*Q(.920)/Q(.024)*sum(Pcount(k)*rbound(j) for j,k in [(2,3),(3,5),(5,9),(9,16),(16,36)])+Q('1e-8')
print('first, rest, cost, D0 upper, unit 1e-7',list(map(up,(first,rest,cost,D0))))
assert first<Q(.853) and rest<Q(.086)
D=Q(.00104)/a
assert 2*Q(1.34)/a+Q(1.05)*D<Q(.000048)
assert h+10*D/Q(.27)<Q(.001)
du=Q(.000001)
for l in (F(1),Q(1.25),M):
    for r in (Q(.27),Q(.36),F(1),Q(1.25),M):
        if l==M and r==Q(.27): continue
        hi=(l+8*du)**2+(1+du)**2-(r-15*du)**2
        low=(l-8*du)**2+(1-du)**2-(r+15*du)**2
        assert (l-8*du)**2*(1-du)**2-max(hi**2,low**2)/4>(Q(.10)*(r+15*du))**2
assert 2+4*Q(1.06)*Q(.00104)/(Q(.10)*2*p)<8
assert 6*8*Q(1.34)*10/a+11*D<Q(.01)
assert Q(1.251)*Q(4.12)*Q(.198)/p+Q(.416)+Q(.000048)<Q(.75)
assert 2*Q(1.334)*(F(7,64)+Q(2.10)*Q(.198))/p+Q(.416)+Q(.000048)<Q(.87)
assert Q(.75)*(20+50*al)+11*Q(.396)<20
assert ((Q(.87)*(20+50*al)+11*Q(.396))/Q(.26)+Q(.87)*Q(.01)/Q(.26)**2)/2<43
assert 2*Q(6.2)*P*Q(1.14)**2*Q(.44)/Q(.1865)*Q(2.001)*1200/a<6
assert F(1120*8,a)+F(43*490,a)+11*D/Q(.115)+Q(.285)*((107+50*al)/Q(.115)+20/Q(.115)**2)+6<710
assert (F(8,a)+Q(.273)*P/400)/Q(.373)<Q(.013)
assert 2*a*S(64*p/a)-64*P/(8*a)>397 and 128*P+64*P/(8*a)<405
assert 18/(397*Q(.434))<Q(.105)
assert (2*F(38,37)**2)**5*F(405,a)<Q(.77)**5
assert 1024*2**37*2**24*37**2*a**9*(10**8*F(405,a)**36+4*F(1,a**100)*F(405,a)**7)<Q(.23)
assert F(45,256)<Q(.1865) and F(7,512)<Q(.014)
assert 3*al/256+F(10,a)<Q(.000154)
assert Q(.76)*Q(.032)>Q(.024)
assert Q(.76)*Q(3.22)<Q(2.45) and Q(.76)*Q(4.45)<Q(3.61)
assert Q(.76)*Q(.36)>Q(.10)
assert Q(.926)+Q(.457)+Q(.375)+Q(.001)+Q(.0003)<Q(1.85)
assert Q(.132)*710/650*Q(.032)/Q(.024)*F(4,9)+Q(.00001)<Q(.086)
assert 6+27*32768**2//32==905969670
print('lower32 comparisons complete')
