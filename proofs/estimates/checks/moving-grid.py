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
t=f(a,32)
h=2*P/a
D,du,ell,alpha=f('.024405'),f('.2440'),f('1.0245'),f('.1')
assert (1+2*D)**2>1+alpha and 4*du*(1+D)<1
eps=f(2,a*a)
assert f(2,1)/t<f(1,350) and 4*ell/(350*a)<f('.000002')
assert alpha+f(8,a)<f('.101')
assert f('.101')/(2*p)+(1+f('.101')/a)*8*f('1.225')/p/350<f('.027')
assert (1-f('.334')*alpha)/(2*P)-f('2.11')/a>f('.153')
assert 2*p*(1-f('.334')*alpha-f('.101')/a)/(1-f('.27')*alpha+2*P*f('2.11')/a)>f('6.22')
assert 2*P*(1-f('.27')*alpha+f('.101')/a)/(1-f('.334')*alpha)<f('6.34')
assert expmin(f('.447'))>f(25,16) and expmin(f('1.387'))>f('4.00001')
assert (1+alpha/4+f('1e-12'))*(1+eps)-f('.99999')*alpha/(2*P)<f('1.010')
assert ell*f('.16')+alpha/(2*p)*((1+f('0.000002'))*(f('.447')/f('.65')+f('1.387')/f('.82'))-f('.99999'))<f('.187')
assert 8*f('1.37')*h+f('1.37')*a*h*h/24<f('.003')
assert f('1.010')+f('.187')+f('.032')+f(8,a)+f('.003')<f('1.233')
assert (1+eps)**2/(2*p)+2*ell*(1+eps)/a<f('.16')
assert (1+eps)**3/(3*p)+2*ell*(1+eps)**2/a<f('.1065')
assert f('6.34')*(f('1.233')+(f('2.01')*f('.1065')+f('.027')*f('.16'))/f('.153'))<f('17.0')
d=f('.0258')
assert ell*2*P/(t*du)<d and t*du>240
B0,B1=f('.752'),f('.930')
A=f('.70')
l0=1-f('1e-12')
assert A/sin(B0)+d<f('1.052')
assert A/sin(B0)*D/(2*l0)<sin(f('.013'))
assert (1-cos(h/2))*A+sin(B1,4)*d+f('1.052')*h/2<f('.022')
assert f('.500')<A*cos(B1)/sin(B1,4)-cos(B0,4)*d-f('1.052')*h/2
assert A*cos(B0,4)/sin(B0)+cos(B0,4)*d+f('1.052')*h/2<f('.770')
assert f('.47')*du/P-2/t>f('.0345')
assert f('.47')*f('1.049')<f('.494')
assert 1+f('.47')**2*D/2+f('.00001')<f('1.004')
assert f('2.008')<3*f('.678')
assert f('1.251')*f('.722')+f('.030')<f('.94')
assert f('1.251')*f('.770')+f('.030')<1
assert 2*f('.678')*f('.500')>=f('.678')
assert max(sin(B1+h,4),cos(B0-h,4))+(f('1.052')*D+h)/2<f('.82')
assert min(sin(2*B0-h),sin(2*B1+h))>f('.95')
assert 25*d*h*h/(f('.678')*f('.95'))<f('.001')
assert d*(1+(f('1.052')*D+h)/2+50*h*h/f('.95'))<f('.030')
assert f('1.004')**2+f('.494')**2<f('1.13')**2
assert f('1.13')*D<sin(f('.17'))
lo,hi=f('.655'),f('.875')
for x in [2*lo,2*hi]:
    assert sin(x)>f('.96') and -f('.26')<cos(x)<=cos(x,4)<f('.26')
assert 5*(1-(5*h/2)**2/6)>f('4.999')
q=f('.90')
assert q/(2*f('4.999')*f('.96'))<sin(f('.095'))
assert max(cos(lo,4),sin(hi,4))+q/(2*f('4.999')*f('.96'))+h/2<f('.895')
assert q*(1+2*f('.26')/f('.96'))/(2*f('4.999')*f('.96')*cos(f('.095')))<f('.146')
assert 32*5*h<1
assert q/(f('4.999')*f('.96'))+h/2<f('.19')
assert 1+f('.19')/(1-5*h)+f('.19')+f('.38')*5*h/(1-5*h)<f('1.39')
assert f('.770')+f('1.39')*5*d<f('.96')
assert f('.095')+19*h<f('.099')
assert f('.96')<1-D**2/6 and f('1.13')<f('1.14')*(1-(f('1.14')*D)**2/6)
assert (f('.5')+f('1.5')*h*32)/((hi-lo)*f('.854'))+f(32,2048)<f('2.8')
assert sin(f('.013'),4)/cos(f('.013'))*cos(B0,4)/sin(B0)<f('.015')
assert (f('.57')+4*h*32)/((B1-B0)*f('.985'))+f(32,2048)<f('3.47')
assert f('.738')<B0-h-f('.013') and B1+h+f('.013')<f('.944')
for low,high,k,H in [('.738','.944','1.13','.65'),('.556','.974','1','.52')]:
    for x in (0,D):
        T=1+x
        assert 2*T*sin(f(low)/2)-f(k)*x-f('1e-12')>f('.49')
        assert 2*T*sin(f(high)/2,4)+f(k)*x+f('1e-12')<f('.99')
        assert T*T*sin(f(low))-f(k)*T*x-f('1e-12')>f(H)
def reserve(H):
    return alpha+f('6.22')*f(H)*(1-f('.37')*alpha-f(1,a))
assert reserve('.65')>f('3.98') and reserve('.52')>f('3.21')
# Variation. All figures in units Dw.
assert f('1.52')*D/f('.999')<sin(f('.10'))
assert 2*ell*P*f('1.5')**2*D<f('.36')
assert f('.36')+f('1.03')*(28+f('1.4'))<31
assert f('1.03')/f('.15')+alpha<8
assert 8*42+(28*f('1.03')+31)/f('.15')+10*f('.25')*31/f('.15')**2+28+28<4300
assert f(4300)/f('.678')/du<26000
# Angle count for the variation term. Need |cos|<.60 and number <= 2+3bD/r
assert f('2.52')+f('2.52')**2*D/(2*l0)<f('2.60')
assert f('2.52')+f('2.52')**2*f('.024')/(2*f('1.025'))>f('2.56')
for r in (8*D,f('1.067')):
    assert r/(2*l0)+f('2.60')*D/r<f('.594')
assert f('5.1')/(f('.80')*p)<3
assert ell*(8+f('1.51'))<10
assert ell*(1+f('1.51')/8)*(3+f('2.14')/(a*du))<10
def price(u,a0=a):
    L=f('.0345')
    t=f(a0,u)
    m=f('3.47')/u
    z=f('2.8')/u
    x=(22*m+36*z)*17/(L*t)
    y=(6*m+28*z)*26000*25*ell*(2*P)**3/(L*t**3*u)
    v=(6*m+60*z)*26000*125*ell*(2*P)**4/(L*t**4*u)
    w=512*26000*625*ell*(2*P)**5/(L*t**5*u*(1-10*h))
    return x,y,v,w
def up(x): return -(-x*10**6//1)
x,y,v,w=price(32)
print('first, second, third, b*tail, total, small only, in 1e-6:',*[up(r) for r in (x,y,v,w,x+y+v+(w+f('.005'))/10,x*f('100.8')/f('177.14')+y+v+(w+f('.005'))/10)])
assert w+f('.005')<1
assert x+y+v+(w+f('.005'))/10<f('3.21')
assert x*f('100.8')/f('177.14')+y+v+(w+f('.005'))/10<f('3.21')
assert sum(price(32,22000)[:3])>reserve('.65')
print('moving grid bounds checked')
