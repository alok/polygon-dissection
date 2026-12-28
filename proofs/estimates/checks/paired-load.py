from fractions import Fraction as f
from math import factorial
def s(x,n=5):
    return sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(n+1))
def c(x,n=5):
    return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(n+1))
def atan(n,j):
    return sum(f((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(j+1))
p,P=f('3.14159'),f('3.14160')
assert p<16*atan(5,5)-4*atan(239,2)<16*atan(5,4)-4*atan(239,1)<P
a=11000
D0,D,l,L=f('.11237'),f('.11238'),f('1.11236'),f('1.11238')
h=2*P/a
e=f(4,a*a)
assert (1+2*D0)**2<f(3,2)<(1+2*(D-f(1,10**10)))**2
assert L*h/D0<f('.00566')
assert f(8,a)<f(1,350)
assert f('.502')/(2*p)+(1+f('.502')/a)*8*f('1.225')/(350*p)<f('.091')
assert (8*f('1.37')*h+f('1.37')*a*h*h/24)<f('.01')
assert f('1.047')+f('.29')+f('.01')+f('.16')+f(16,a)<f('1.52')
assert f('.833')/(2*P)-f('2.11')/a>f('.132')
assert f('6.53')*(f('1.52')+(f('2.01')*f('.1065')*f('.93')+f('.091')*f('.16'))/f('.132'))<f('20.55')
assert ((1-e)**2+l*l-1)/(2*(1-e)*l)>f('.556')
assert c(f('.982'),4)<f('.556')
assert (1-f('.982')/(2*p)-f('.502')/a)/(f('.865')/(2*p)+f('2.11')/a)>f('6.10')
assert (f('.865')+f('.502')/a)*2*P/f('.833')<f('6.53')
# minimum r=.64 for the full-cost class, endpoints of convex cosine expression
for radius in [f('.64'),1+e]:
    assert (L**2+radius**2-(1-e)**2)/(2*L*radius)<f('.557')
assert l*l+f('.64')**2>(1+2*D+e)**2
assert 1-f('.557')**2>f('.83')**2
assert 1-(f('.5')+4*L*e)/(2*p*l*f('.64')*f('.83'))-f(1,a)>f('.864')
beta=f('.681')
t=f('.767')/s(beta,4)-f('.00566')
T=f('.767')/s(beta)+f('.00566')
assert t*s(beta-h/2)>f('.763') and T*s(beta+h/2,4)<f('.771')
assert t*c(beta+h/2)>f('.941') and T*c(beta-h/2,4)<f('.952')
assert T<f('1.225')
assert f('.767')*D/(2*l*s(beta))<s(f('.062')-h/2)
assert beta-h/2-f('.062')>f('.614') and beta+h/2+f('.062')<f('.747')
assert f('.764')*D0/P-f(2,a)>f('.02713')
assert f('.764')*f('1.225')<f('.936')
assert 2*f('.763')*f('.941')>f('1.435') and 3200<f('10000')*f('1.435')*f('.2247')
assert c(beta-h/2,4)+(f('1.225')*D+h)/2<f('.85')
assert f('1.07')*L*h+2*25*L*h**3/f('.97')<f('.01')*D0
assert f('1.251')*f('.771')+f('.24')**2*D/2+f('.01')<f('.98')
assert 2*l*s(f('.614')/2)-f('1.43')*D>f('.49')
assert 2*L*s(f('.747')/2,4)+f('1.43')*D<f('.99')
assert l*l*s(f('.614'))-f('1.43')*D*L>f('.53')
g=f('.725')
assert s(2*g)>f('.985')
assert f('.91')/f('.985')/(2*f('4.999'))<s(f('.093'))
assert c(g,4)+f('.094')<f('.86')
assert g+f('.093')+f('13.25')*h<f('.826') and g-f('13.25')*h>f('.717')
w=f('1.41')*5*L*h
assert w<f('.0045') and f('.952')*D+w<D0
A=f('.771')*D
C=f('.952')*D
z=f('.826')
assert (L*(1-c(z))+A)**2+(L*s(z,4))**2<(f('.997')-w)**2
assert (L*(1-c(z)))**2+(L*s(z,4)+C)**2<(f('.997')-w)**2
assert 2*l*s((g-f('.093')-f('13.25')*h)/2)-D>f('.49')
assert l*l*s(f('.624'))-D*L>f('.53')
H=l*l*s(f('.717'))-L*(max(A*s(z,4),C*c(f('.717'),4))+w)
assert H>f('.718') and f('.718')/L>f('.64')
assert f('.5')+f('6.10')*f('.718')*f('.864')>f('4.28')
assert f('.5')+f('6.10')*f('.53')*(f('.815')-f(1,a))>f('3.12')
slots=f('.02713')*a
first=58*f('20.55')/slots
light=40*f('20.55')/slots
second=34*10000*4*25*L*h**3*a/slots
tail=256*10000*4*125*L*h**4*2*a/slots/(1-10*h)
extra=f('.005')
assert first<f('3.995') and light<f('2.755') and second<f('.261') and tail<f('.012')
assert first+second+tail+extra<f('4.28')
assert light+second+tail+extra<f('3.12')
assert first>f('3.12')  # negative control, omit chord pairing
print('H floor, costs ceiling (1e-6)', int(10**6*H), *[int(10**6*x)+1 for x in [first,light,second,tail,first+second+tail+extra,light+second+tail+extra]])
print('paired loads complete')
