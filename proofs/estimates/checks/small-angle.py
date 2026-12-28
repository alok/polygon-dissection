from fractions import Fraction as f
from math import factorial
def sin(x, n=5):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(n+1))
def cos(x, n=5):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def ataninv(n,k):
    return sum(f((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(k+1))
def expmin(x):
    return sum(x**i/factorial(i) for i in range(12))
p,P=f('3.14159'),f('3.14160')
assert p<16*ataninv(5,5)-4*ataninv(239,2)<16*ataninv(5,4)-4*ataninv(239,1)<P
a=32768
t=f(a,9)
h=2*P/a
D,du,ell,alpha=f('.04773'),f('.2385'),f('1.048'),f('.2')
assert (1+2*D)**2>1+alpha and 4*du*(1+D)<1
eps=f(4,a*a)
assert f(4,1)/t<f(1,350) and 4*ell/(350*a)<f('.000002')
assert alpha+f(8,a)<f('.201')
assert f('.201')/(2*p)+(1+f('.201')/a)*8*f('1.225')/p/350<f('.042')
assert (1-f('.334')*alpha)/(2*P)-f('2.11')/a>f('.148')
assert 2*p*(1-f('.334')*alpha-f('.201')/a)/(1-f('.27')*alpha+2*P*f('2.11')/a)>f('6.18')
assert 2*P*(1-f('.27')*alpha+f('.201')/a)/(1-f('.334')*alpha)<f('6.38')
assert expmin(f('.447'))>f(25,16) and expmin(f('1.387'))>f('4.00001')
assert (1+alpha/4+f('1e-12'))*(1+eps)-f('.99999')*alpha/(2*P)<f('1.019')
assert ell*f('.16')+alpha/(2*p)*((1+f('0.000002'))*(f('.447')/f('.65')+f('1.387')/f('.82'))-f('.99999'))<f('.212')
assert 8*f('1.37')*h+f('1.37')*a*h*h/24<f('.003')
assert f('1.019')+f('.212')+f('.064')+f(16,a)+f('.003')<f('1.30')
assert (1+eps)**2/(2*p)+2*ell*(1+eps)/a<f('.16')
assert (1+eps)**3/(3*p)+2*ell*(1+eps)**2/a<f('.1065')
assert f('6.38')*(f('1.30')+(f('2.01')*f('.1065')+f('.042')*f('.16'))/f('.148'))<f('17.85')
d=f('.00760')
assert ell*2*P/(t*du)<d and 2*t*du>640
b=f('.70')
w=f('.760')/sin(b)
v=f('.760')/sin(b,4)
assert w+d<f('1.19')
assert f('.754')<(v-d)*sin(b-h/2)
assert (w+d)*sin(b+h/2,4)<f('.766')
assert f('.895')<(v-d)*cos(b+h/2)
assert (w+d)*cos(b-h/2,4)<f('.910')
assert f('.810')*du/P-2/t>f('.0608')
assert f('.810')*f('1.096')<f('.889')
assert (1+f('.81')**2*D/2+f('.00001'))<f('1.04')
assert f('1.19')*D/(2*(1+D-f('1e-12')))<sin(f('.028'))
assert f('1.251')*f('.766')+f('.01')<f('.975')
assert f('1.251')*f('.910')+f('.01')<f('1.20')
assert 2*f('.754')*f('.895')>f('1.349')
assert f(3200,1)/(f('1.349')*du)<10000
assert cos(b-h/2,4)+(f('1.19')*D+h)/2<f('.80')
assert sin(2*b-h)>f('.98')
assert 36*d*h*h/(f('.754')*f('.98'))<f('.001')
assert d*(1+(f('1.19')*D+h)/2+72*h*h/f('.98'))<f('.01')
assert f('1.04')**2+f('.889')**2<f('1.43')**2
assert f('1.43')*D<sin(f('.17'))
lo,hi=f('.637'),f('.840')
for x in [2*lo,2*hi]:
    assert sin(x)>f('.95') and -f('.30')<cos(x)<=cos(x,4)<f('.30')
assert 6*(1-(3*h)**2/6)>f('5.999')
q=f('.90')
assert q/(2*f('5.999')*f('.95'))<sin(f('.081'))
assert max(cos(lo,4),sin(hi,4))+q/(2*f('5.999')*f('.95'))+h/2<f('.89')
assert q*(1+2*f('.30')/f('.95'))/(2*f('5.999')*f('.95')*cos(f('.081')))<f('.131')
assert 32*6*h<1
assert q/(f('5.999')*f('.95'))+h/2<f('.17')
assert 1+f('.17')/(1-6*h)+f('.17')+f('.34')*6*h/(1-6*h)<f('1.36')
assert f('.910')+f('1.36')*6*d<f('.98')
assert f('.081')+16*h<f('.085')
assert f('.98')<1-D**2/6
# Angle average on 1024 subinterval midpoints
assert (f('.5')+f('1.5')*h*9)/((hi-lo)*f('.869'))+f(9,1024)<f('2.90')
assert f('.671')<b-h/2-f('.028') and b+h/2+f('.028')<f('.729')
for low,high,k,H in [('.671','.729','1.43','.60'),('.552','.925','1','.52')]:
    for x in (0,D):
        T=1+x
        assert 2*T*sin(f(low)/2)-f(k)*x-f('1e-12')>f('.49')
        assert 2*T*sin(f(high)/2,4)+f(k)*x+f('1e-12')<f('.99')
        assert T*T*sin(f(low))-f(k)*T*x-f('1e-12')>f(H)
    assert 2*sin(f(low))<f(k) or 2*sin(f(low))>f(k)*(1+2*D) or f(k)==1
# For k=1 the quadratic term is negative and minima occur at the ends too.
def reserve(H):
    return alpha+f('6.18')*f(H)*(1-f('.37')*alpha-f(1,a))
assert reserve('.60')>f('3.63') and reserve('.52')>f('3.17')
def costs(u,a0=a):
    t=f(a0,u)
    L=f('.0608')
    z=f('2.90')/u
    return ((22+36*z)*f('17.85')/(L*t),(6+28*z)*10000*36*ell*(2*P)**3/(L*t**3),256*10000*36*6*ell*(2*P)**4/(L*t**4*(1-12*h)))
def up(x): return -(-x*10**6//1)
for u in range(5,10):
    x,y,z=costs(u)
    print('u, first*q, second*q, b*tail*q, all*q, sans main*q; q=10^6', u,*[up(v) for v in (x,y,z,x+y+(z+f('.005'))/u,x-22*f('17.85')*u/(a*f('.0608'))+y+(z+f('.005'))/u)])
    assert z+f('.005')<1
    assert x+y+(z+f('.005'))/u<f('3.63')
    assert x-22*f('17.85')*u/(a*f('.0608'))+y+(z+f('.005'))/u<f('3.17')
assert sum(costs(9,26000)[:2])>reserve('.60')
print('small angles checked')
