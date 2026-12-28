from math import factorial
from fractions import Fraction as F
def Q(x):return F(str(x))
def S(x,n=9):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(n+1))
def C(x,n=9):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def up(x):return int(x*10**7)+1
p,P=Q(3.14159),Q(3.14160)
a=393216
h=2*P/a
M=F(4,3)
e=F(1,a*a)
nu=F(1,512)
al=Q(.5)/a
amax=589824
I=Q(.9271)
assert a==3*131072 and 27*131072**2//256+6==1811939334
assert a>(Q(4.4)+Q(2.5))**2*90**2
assert h<Q(.00001598)
assert M**2*(Q(.5)+2*P*P/(3*a)+125*nu/a+5*e/4)<Q(.90)
J=M**2*(1-(10-2*p*p/3)*nu)
assert (J-Q(.90)/a)/9>Q(.196)
assert 5*J/(9*(J-Q(.27)**2))<Q(.580)
assert Q(1.4)/(8*a*Q(.034))<Q(.0037)**2
assert 2*Q(1.41422)/p+Q(.031623)+Q(.0037)<Q(.94)
for R,tau,K,b,E in [(1,Q(.45),Q(.14),Q(1.46),Q(.0205)),(Q(1.25),Q(.62),Q(.05),Q(.88),Q(.0365))]:
    assert (2*P*R*tau*Q(.94)/(6*I)*(Q(3.8)*b+Q(1.96)))**2<(E-F(2000,a))**2*a*K
assert 8*Q(1.2)*Q(1.073)*P/(6*I)+F(500,a)<Q(5.83)
assert Q(.079)-h>1/Q(12.67) and Q(.231)-h>1/Q(4.33)
assert h*(20000*P/(4*a)+F(47,4))<Q(.001)
for k,b,V,n,L,B in [(Q(1.4),Q(.36),Q(10.3),10,Q(.670),Q(.00822)),(Q(.10),Q(.034),Q(3.85),20,Q(.677),Q(.00120))]:
    square=(2*P*Q(.94)*V)**2/(a*k)
    assert a>280000*k
    assert square*2*sum(b*b*l+4*b+F(4,l) for l in range(1,n+1))<L**2
    u=B-1004*k*Q(1.001)/(a*p)
    assert u>0 and square*(2*b+F(4,3*n))**2/(p*p*n)<u*u
T=Q(.0205)+Q(.00120)*Q(11.4)
U=Q(.0365)+Q(.00822)*Q(11.6)
gt=(T+Q(.677)*U)/(1-Q(.677)*Q(.670))
gs=U+Q(.670)*gt
print('gt gs upper, unit 1e-7',up(gt),up(gs))
assert gt<Q(.230) and gs<Q(.290)
assert Q(.230)*6*nu*Q(12.67)/Q(.27)<Q(.127)
assert Q(.290)*6*nu*Q(4.33)/Q(.98)<Q(.0151)
assert 36*Q(.011)+(1+F(36,a))*(Q(1.34)/Q(.26)+2*P*Q(15.5)*nu/I+Q(.001))<Q(5.8)
assert Q(5.066)*nu/I+Q(5.8)/a<Q(.011)
assert 49*al/2<(Q(.0057)-e)**2
assert Q(2.62)*al/2<Q(.001299)**2 and 25*e<Q(.001)**2
assert 2*(Q(.051)+3*Q(.0013)*(4*Q(1.34)+Q(2.68))+Q(.0039)*Q(1.34))<Q(.18)
assert (9*Q(.099)+F(31,a))/2+Q(.18)*P+F(6,4)*P*Q(1.34)/a<Q(1.02)
assert Q(.20)+F(20,a)<Q(.201) and Q(.398)+F(20,a)<Q(.399)
assert Q(.62)*(Q(.201)*2+Q(.399)*Q(2.25)+2*P*Q(4.23))+Q(.01)<Q(17.4)
assert 2*P*Q(1.34)*10**4*Q(.290)*6*Q(1.31)*Q(.20)/a<Q(.10)
assert Q(1.34)*P+Q(.495)*Q(.5)+Q(.001)<Q(4.5)
for R,tau,E1,E2 in [(1,Q(.45),43,110),(Q(1.25),Q(.62),44,90)]:
    AR=2*R*Q(.196)
    u=(Q(1.02)+Q(7.5)*Q(.826)*tau+Q(17.4)+Q(.315)+6+Q(.25)+Q(.2)+Q(10.4)+Q(4.5))/(1-Q(4.5)/(a*AR))
    print('E radial upper, unit 1e-7',R,up(u))
    assert u<E1 and E1/AR<E2

assert Q(.43)/(1+Q(.43)*Q(.099)/(2*p))>Q(.427)
assert Q(.427)/(Q(.43)+Q(1.25)/a)>Q(.98)
assert 2*P*(Q(.43)+Q(1.25)/a)/(Q(.427)*Q(.196)*512)<Q(.064)
assert 40*al+Q(4.5)*(1+40/(a*Q(.392)))/(1-Q(4.5)/(a*Q(.392)))<Q(4.52)
assert 7*4*Q(1.34)*P<120
assert 120*100/(Q(.98)*Q(.392)*4*a)<Q(.021)
assert 10*50/(4*a*a)*(1+Q(1.34)*P/Q(.392)+F(110,a))<Q(.001)
assert Q(4.52)+Q(1.02)+Q(5.8)*Q(.826)*Q(.62)+Q(.021)+Q(.001)<Q(8.6)
assert 4*P*10000*Q(1.74)/a+2*Q(19.5)*(1/Q(.27)+1/Q(.98))<186
assert P*(26+280*amax*nu)<1020000
def Bsquare(t):
    y=C(t)
    return 1-F(81,2048)/(1-y)+F(1071,2048)/(1+y)
assert Bsquare(Q(.32))<Q(.72)**2
assert Q(.420)*Q(.9943)-Q(.127)>Q(.290)
assert Q(.579)*Q(.9943)-Q(.127)>Q(.448)
assert Q(.420)*Q(.9833)>Q(.412)
assert Q(.579)*Q(.9833)>Q(.569)
tot,avg,weight=0,0,0
for i,row in enumerate([
    (.28,.04,.102,2.552,.275,.137,.30003,.63),
    (.32,.04,.124,3.102,.312,.215,.34002,.77),
    (.36,.05,.208,4.162,.351,.283,.385,.86),
    (.40998,.05,.247,4.942,.397,.350,.435,.93),
    (.45996,.058,.319,5.503,.442,.410,.489,.975)]):
    lo,d,m,w,t,s,mid,B=map(Q,row)
    assert m/(d-h)<w and m/d>weight
    weight=w
    assert S(lo)>t+Q(.001)
    assert Q(1.25)**2*(1-(Q(.225)+Q(.8)*C(lo,10))**2)>(s+Q(.001))**2
    assert Bsquare(mid)<B*B
    Lt,Ls=(Q(.290),Q(.448)) if i<=1 else (Q(.412),Q(.569))
    assert Q(.999)*Lt*t/Q(.127)>Q(.226)*w
    assert Q(.999)*Ls*s/Q(.158)>Q(.81)*Q(.226)*w*(Q(.72) if i==0 else 1)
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
L=1+15*h
assert L**223<Q(1.056) and amax**2*Q(.785)**111<1
assert 45*(1+L)<Q(90.02) and Q(8.6)*2*(1+L)<Q(34.5)
assert 1020000*Q(1.89)+15*h*54<2060000
gstar=(45+Q(1.056)*(42*Q(90.02)+69*Q(34.5))+L*(1030000*Q(.785)**42+Q(.064)*Q(2.01)*45)/Q(.215))/a
assert gstar<Q(.0173)
cost=P*Q(1.69)*Q(.48)*Q(.0173)/Q(.196)
assert cost<Q(.226)
assert Q(.226)*Q(3.56)<Q(.805) and Q(.226)*Q(.81)*4<Q(.733)
assert Q(.43)/Q(.196)<Q(2.194)
assert Q(1.001)*Q(2.194)*2*Q(.0173)<Q(.077)
assert Q(.420)*Q(.9833)-Q(.0151)>Q(.3978)
assert Q(.579)*Q(.9833)-Q(.0151)>Q(.554)
assert Q(.3978)*Q(.999)**2/Q(.127)>Q(3.12)
assert Q(.554)*Q(.999)*Q(1.249)/Q(.158)>Q(4.34)
assert 2*Q(3.12)*S(Q(.225))*C(Q(1.120))>Q(.60)
assert 2*Q(4.34)*S(Q(.225))*C(Q(.930))>Q(1.1)
assert 39*7*h+2*h+5*Q(.099)/a+2*Q(.054)/a<Q(.005)
assert P/(Q(.392)*a)+Q(1e-10)<Q(.00003)
assert 2*P/(Q(.392)*Q(.49497))<Q(32.4)
assert Q(.540)*Q(.099)<Q(.054)
assert (Q(.25)+Q(.224)**2)*Q(32.4)**2<(18-2*Q(.054)**2/a-Q(1.003)*Q(.054)/2)**2
assert 2*a*S(7*2*p/a)>87 and 28*P<88
assert 18/(87*Q(.434))<Q(.5) and F(18,87)<Q(.207)
assert Q(.501)*(1+2*Q(.005)/Q(.434))<Q(.513)
assert S(Q(.45)-h)>Q(.434)
assert 2*S(Q(1.415)/2,10)<Q(1.31)
assert Q(2.5625)-Q(2.5)*C(Q(1.245))<Q(1.331)**2
assert Q(.225)+Q(.8)*C(Q(.518))>C(Q(.404),10)
for d,high in [(Q(.495),Q(1.185)),(Q(.539),Q(1.015))]:
    width=2*(d+Q(.00003))*S(high,10)
    assert width<Q(.920) and width*C(Q(.225)-h/2,10)<Q(.896) and width*S(Q(.225)+h/2,10)<Q(.210)
def f(y,upper):
    y=Q(y)
    k=9 if upper else 10
    return C(Q(.230),k)*(-C(y,k)+C(y,19-k)**3/3)-S(Q(.230),k)*S(y,k)**3/3
for d,coeff,points in [
    (.49497,3.12,[(.750,.815),(.830,1.118),(1.133,1.185)]),
    (.53897,4.34,[(.635,.663),(.679,.815),(.830,.926),(.943,1.015)])]:
    loss=Q(.24)*S(Q(1.125),10)**2*(Q(.305)+h) if coeff==3.12 else 0
    Z=4*Q(d)**2*Q(.434)/(2*P)*(Q(coeff)*(sum(f(hi,False)-f(lo,True) for lo,hi in points)-4*h)-loss)
    print('Z lower, unit 1e-7',int(Z*10**7))
    assert Z>Q(.033)

assert 4*Q(.501)*88/(Q(.434)*(a-88))<Q(.002)
assert Q(1.015)*Q(.896)<Q(.910)
assert 2*Q(1.0571)<6*Q(.999)*Q(.427)
assert 2*Q(.2101)+Q(.0001)<Q(.999)*Q(.427)
assert Q(2.900)*(Q(.431)+Q(.210))+Q(.896)*Q(.210)<Q(2.05)
D0=Q(4.06)*Q(2.194)*Q(2.002)*Q(.0173)*131
assert D0<41 and Q(4.06)*Q(.48)*Q(2.194)*45+D0<235 and Q(2.194)*45+D0<140
first=(4*226+12*235+14*(226+140))/(Q(.033)*a)
rest=Q(.207)*15000*Q(.920)/Q(.033)*sum((4*(2**k-1)+8)*F(88,a)**j for j,k in [(2,3),(3,5),(5,9),(9,16),(16,40)])+Q('1e-8')
print('first, rest, cost, gstar upper, unit 1e-7',list(map(up,(first,rest,cost,gstar))))
assert first<Q(.684) and rest<Q(.160)
assert 2*Q(1.34)/a+Q(1.05)*Q(.099)/a<Q(.000008)
assert 2*12*P*Q(1.06)**2*Q(.077)<7
assert (F(8,a)+Q(.273)*P/400)/Q(.392)<Q(.013)
assert (2*F(42,41)**2)**5*F(1900,a)<Q(.74)**5
assert 1024*2**41*2**24*41**2*a**9*(10**8*F(1900,a)**40+4*F(1,a**100)*F(1900,a)**8)<Q(.26)
assert F(45,256)<Q(.196) and F(7,3072)<Q(.003)
assert 3*al/256+F(10,a)<Q(.000026)
print('circular comparisons complete')
