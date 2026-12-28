from fractions import Fraction as F
from math import factorial

def q(x): return F(str(x))
def sinlo(x): return sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(8))
def coslo(x): return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(8))
a0=98304
a1=983040
pi=q(3.14160)
h=2*pi/a0
L=1+q(7.5)*h
r=q(.78)
d=q(.1865)
assert h<q(.000064) and L**21<q(1.011) and L**191<q(1.097)
assert (q(.874)+q(7.5)*h)*(q(.89)+q(7.5)*h)<r
assert q(.43)/(1+q(.43)*q(.00104)/6)>q(.427)
assert 2/(1+2*q(1.25)/(q(.427)*a0))>q(1.96)
assert 2*pi/(q(1.96)*d*64)<q(.27)
assert 12000/(q(1.96)*q(.373)*384*a0)<q(.01)
assert q(3.45)+q(4.36)*L+q(.05)<q(7.9) and 15+L*q(21.7)<q(36.8)
assert q(1.89)*380+15*h*27<760
def value(a):
    return (q(21.7)+q(1.011)*10*q(36.8)+q(1.097)*85*q(7.9)+
            q(1.001)*(380*r**10+q(.27)*a*a*r**95*q(36.8))/(1-r))/a
for a in (a0,a1):
    v=value(a)
    print('G upper times 1e8',a,int(10**8*v)+1)
    assert v<q(.0133)
assert F(2,1)/q(.373)<q(5.363)
assert 4*(q(5.363)+q(1.25))<q(26.5)
assert pi*q(.745)*q(.0133)/d<q(.167)
for j,vals in enumerate([(.275,.137,2.983),(.312,.215,3.359),(.351,.283,4.189),
                         (.397,.350,4.730),(.442,.410,5.217)]):
    t,s,w=map(q,vals)
    assert q(.26)*q(.999)*t/q(.127)>q(.167)*w
    assert q(.374)*q(.999)*s/q(.158)>q(.167)*q(.80)*w*(q(.72) if j==0 else 1)
assert pi/(q(.373)*a0)+q(1e-10)<q(.00009)
assert pi/(d*q(.49491))<q(34.4)
assert q(.514)*q(34.4)+2*q(.12)**2/a0+q(1.003)*q(.12)/2<18
assert q(.540)*q(.00104)<q(.054)
assert 32*7*h+2*h+q(5)*q(.00104)/a0+2*q(.054)/a0<q(.015)
assert 2*q(2.45)*sinlo(q(.225))*coslo(q(1.120))>q(.46)
assert 2*q(3.61)*sinlo(q(.225))*coslo(q(.931))>q(.94)
assert q(.167)*q(3.56)<q(.46)+q(.15)
assert q(.167)*q(.80)*4<q(.94)
assert q(2.45)/q(3.22)>q(.76) and q(3.61)/q(4.45)>q(.81)
assert q(.76)*q(.26)>q(.15)
assert q(.76)*q(.030271)>q(.023) and q(.81)*q(.028766)>q(.023)
assert q(.43)/d<q(2.306)
D0=q(3.76)*q(2.306)*q(2.002)*q(.0133)*q(26.5)
assert D0<q(6.2)
assert q(.83)*54<45
assert q(1.64)*q(17.4)*q(2.306)+D0<73
assert q(45.5)*q(1.85)+q(.665)*q(17.4)*q(2.306)+D0<118
first=(2*45+10*73+10*118)/(q(.023)*a0)
rest=q(.112)*710/1100*q(.0275)/q(.023)+q(1e-7)
print('first, rest, D0 upper times 1e7', [int(v*10**7)+1 for v in [first,rest,D0]])
assert first<q(.885) and rest<q(.087) and first+rest<q(.972)
assert (F(8,a0)+q(.273)*pi/400)/q(.373)<q(.013)
assert F(45,256)<d and F(7,768)<q(.01)
assert 6+27*32768**2//32==905969670
print('blocks32 comparisons complete')
