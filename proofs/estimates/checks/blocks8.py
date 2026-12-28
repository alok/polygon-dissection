from fractions import Fraction as F

def q(x):
    return F(str(x))

a0 = 98304
a1 = 393216
pi = q(3.14160)
h = 2*pi/a0
L = 1+q(7.5)*h
r = q(.786)
assert L < q(1.00048)
assert L**73 < q(1.037) and L**167 < q(1.085)
assert (q(.8808)+q(7.5)*h)*(q(.89)+q(7.5)*h) < r
assert q(.43)/(1+q(.43)*q(.0495)/(2*q(3.14159))) > q(.427)
assert 8/(1+8*q(1.25)/(q(.427)*a0)) > q(7.84)
assert 2*pi/(q(7.84)*q(.196)*512) < q(.008)
assert 12000/(q(7.84)*q(.392)*8*a0) < q(.01)
assert 4*pi*10**4*q(1.34)/a0+2*q(10.2)*(1/q(.27)+1/q(.98)) < 100
assert pi*(F(26,a0)+F(175,512)) < q(1.08)
assert q(1.89)*q(1.08)+15*h*26/a0 < q(2.2)
assert q(14.3)+L*q(20.5)<35
assert q(4.66)+L*q(5.41)+q(.01)<q(10.1)
assert q(20.5)+q(5.41)<26

def cost(a, nodes):
    return (q(20.5)+q(1.037)*36*35+q(1.085)*47*q(10.1)
            +q(1.001)*(q(1.1)*a*r**36+nodes*a*a*r**83*35)/(1-r))/a
for a in (a0,a1):
    c = cost(a,q(.008))
    print('G upper times 1e8',a,int(c*10**8)+1)
    assert c < q(.020)
assert cost(a0,q(.064)) > q(.020)  # old cell count with these same cutoffs
assert q(5.103)+10<16 and F(32,a0)<q(.00033)
assert q(.910)+q(10.103)/a0<q(.911)
assert 4*q(10.103)<41
assert pi*q(.745)*q(.020)/q(.196)<q(.239)
for j,row in enumerate([(.275,.137,2.555),(.312,.215,3.106),(.351,.283,4.166),
                         (.397,.350,4.947),(.442,.410,5.507)]):
    t,s,p = map(q,row)
    Lt,Ls = (q(.340),q(.499)) if j<2 else (q(.413),q(.570))
    assert q(.999)*t*Lt/q(.127)>q(.239)*p
    assert q(.999)*s*Ls/q(.158)>q(.239)*p*q(.8)*(q(.72) if j==0 else 1)
assert q(3.15)/q(3.22)>q(.975) and q(4.39)/q(4.45)>q(.975)
assert q(3.15)*2*q(.222)*q(.434)>q(.60)
assert q(4.39)*2*q(.222)*q(.596)>q(1.1)
assert q(.239)*q(3.56)<q(.60)+q(.28)
assert q(.239)*q(.80)*4<q(1.1)
assert q(.975)*q(.028766)>q(.0275)
assert q(.975)*q(.030271)-(q(.28)-q(.975)*q(.26))*(q(.324)+h)/6>q(.0275)
assert q(3.76)*q(2.194)*q(2.002)*q(.020)*41<14
assert 42*q(1.85)<78
assert q(1.64)*q(2.194)*q(20.5)+14<88
assert q(.665)*q(2.194)*q(20.5)+14<44
first=(2*78+10*88+10*(78+44))/(q(.0275)*a0)
assert first<q(.835)
print('first upper times 1e7',int(first*10**7)+1)
assert q(.835)+q(.112)<q(.95)
assert 6+27*32768**2//256==113246214
print('blocks8 comparisons complete')
