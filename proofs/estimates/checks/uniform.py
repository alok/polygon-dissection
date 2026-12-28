from fractions import Fraction as Q
from math import factorial
from sympy import symbols, expand

def sin(x,n=5):
    return sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(n+1))
def cos(x,n=5):
    return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(n+1))
def lower(x):
    return x.numerator//x.denominator

a=65536
p,P=Q('3.14159'),Q('3.14160')
D,h=Q('.00770'),2*P/a
b=32*a
l=1+Q(1,b**8)
assert 4*32*D>(1-D)**2 and (1-D)**2>4*Q('.246')
assert 2*P/40/Q('.246')<Q('.64') and h<Q('.000096')
delta=Q('.69')+P/(Q('.246')*a)
assert (Q('.69')-P/(Q('.246')*a))*(1-(D*delta)**2/24)*(2-l)>Q('.6897')
assert delta*l<Q('.6903')
cl,ch=Q('.6897'),Q('.6903')
bl,bh=Q('.232')-h/2,Q('.232')+h/2
tl,th=Q('.345'),Q('.765')
assert 2*cl*cos(bh)>Q('1.341') and 2*ch*cos(bl,4)*sin(th,4)<Q('.932')
assert 2*cl*sin(bl)>Q('.316') and 2*ch*sin(bh,4)<Q('.318')
assert Q('.318')*sin(th,4)<Q('.221') and Q('.316')*sin(tl)>Q('.106')
assert 2*ch*sin(th,4)<Q('.957') and 4*cl**2*sin(2*bl)>Q('.84')
assert Q('1.341')*sin(tl)>Q('.453') and cl*sin(tl-bh)>Q('.076')
assert (1+D+Q('.000001'))*Q('1.12')**2*D/2+Q('1.0002')<Q('1.01')
assert Q('1.008')/2+Q('.0002')<Q('.51')
assert Q('1.01')**2+(Q('.51')*Q('2.24'))**2<Q('1.53')**2
assert Q('.932')**2+(Q('1.55')*Q('.221'))**2<1
assert (Q('.51')*Q('2.24')+Q('.691')+Q('.64'))**2*D/Q('1.98')<Q('.024')
assert bh+78*h+delta*D/2<Q('.243') and bh+h+delta*D/2<Q('.235')
assert Q('.025')*cos(Q('.531'))>(Q('1.53')+ch)*l**2*D
assert Q('.017')*cos(Q('.531'))>(1+ch)*l**2*D
assert 2*l*sin(Q('.504'),4)+Q('1.53')*D<Q('.99')
assert sin(tl-Q('.26'))>Q('.084')
assert Q('1.53')*h<Q('.00015')
assert (Q('3.1')*Q('.221')+Q('.0003'))*D/Q('.991')+h<Q('.0056')
assert Q('.0056')/sin(tl)<Q('.017')
assert (Q('3.1')*Q('1.017')+Q('.0003')/Q('.106'))/Q('.991')+Q('.64')/65536/Q('.106')<Q('1.06')*Q('3.1')
assert (Q('1.02')+Q('.0003'))/Q('.991')+Q('.64')/65536<Q('1.06')

def grid():
    B=10**9
    ts=[]
    for t in range(345,765):
        x=Q(t,1000)
        z=lower(B*sin(x))
        g=lower(B*sin(x-Q('.26'))/(Q('.318')*sin(x,4)))
        m=1+2020*B//(1341*z)
        ts.append((z,g,m))
    bounds=[]
    for i in range(160,224):
        total=0
        for z,g,m in ts:
            r=1+1020*(i+1)*B//(100*632*z)
            r2=1+1020*(i+1)*B//(100*316*z)
            total+=g//((m//2)*r2+(m%2)*r)
        bounds.append((Q(i,100)*(Q(total,1000*B)/(2*P)-Q(1,a)),i))
    return min(bounds)
Z,i=grid()
assert Z>Q('.0105')
assert Q('1.02')*Q('1.6')/Q('.316')>5 and Q('.316')*5>1
print("lower WZ/a",lower(Z*10**7),"/10^7, W bin",i)
assert P*l/(Q('.246')*cl)<19
assert 19**2+(57*sin(bh,4))**2<(30-Q('1.001')*2*P)**2
assert 2*a*sin(11*2*p/a)>138 and 44*P<139
assert 30/(138*sin(2*bl))<Q('.5')
assert Q('.501')*78*h/sin(2*bl)<Q('.009')
ee=Q(6,360)+Q(10,b)
assert ee<Q('.0167') and ee/(Q('.246')*a)<Q('.00001')
eta=(1+2*ee/32)/b
assert a*eta/(2*p)+8*(1+eta)*Q('1.008')*ee/p<Q('.05')
assert (1-Q('.34')/32)*(1-D)**2/(2*P)-Q('2.1')/a>Q('.155')
assert 1/(2*p)+Q('2.1')/a<Q('.1592')
assert sum(Q(4**k,factorial(k)) for k in range(12))>50
assert Q('.02')*l+Q('.01541')*4/(Q('.8')*p)<Q('.045')
assert Q('1.02')*(8*h+a*h*h/24)<Q('.001')
assert Q('6.46')*(Q('.95')+(Q('2.001')*Q('.1065')+Q('.05')*Q('.16'))/Q('.155'))<Q('15.6')
assert (1-Q('.01541')/(p*Q('.0839')*Q('.84'))-Q(2,b))*(1-Q('.34')/32-eta)/Q('.1592')>Q('5.7')
assert 2*l*P*Q('1.8')**2*D<Q('.16')
assert 8*48+(32*Q('1.02')+35)/Q('.15')+Q('2.5')*35/Q('.15')**2+16+32<5000
assert Q('.9321')**2+Q('.321')**2<Q('.987')**2
assert Q('.987')+(Q('.957')+Q('.691'))/220<Q('.995')
assert 1024*P/220<15
def err(d):
    return 5000*Q('1.381')*30*(Q(139,a)**(d-1))/(Q('.84')*5)
def fees():
    C=2*Q('1.06')/(Q('.0105')*a)
    first=C*(Q('2.24')/Q('.106')+14*Q('6.2'))*Q('15.6')
    rest=C*Q('6.2')*sum(L*err(d) for d,L in [(3,30),(4,126),(6,510)])
    far=2*16*1024*2**9*5000*Q('1.381')*30*139**7/(Q('.84')*Q('.338')*a**8)*Q(a*a,40)
    return first,rest,far
first,rest,far=fees()
assert first<Q('5.19') and rest<Q('.13') and far<Q('.004')
print("fees, upper /10^6", [1+lower(f*10**6) for f in (first,rest,far)])
x,y,t,s=symbols('x y t s')
assert expand((x-y)*(t-s)-(x*t-y*t+y*s-x*s))==0
assert expand((x+y)**2-4*x*y-(x-y)**2)==0
print("rational checks complete")
