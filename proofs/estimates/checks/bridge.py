from uniform import Q,sin,cos,p,P,a,h,lower,tl,bh,err
B=10**9
b0=10*a
l=1+Q(1,b0**8)
lmin=1-Q(1,b0**8)
D=Q('.02383')
W=Q('1.614')
R=1-D
delta=Q('.6903')*D
c_lower=(Q('.69')-P/(Q('.238')*a))*(1-delta**2/24)*lmin
c_upper=(Q('.69')+P/(Q('.238')*a))*l
assert c_lower>Q('.6897908') and c_upper<Q('.690202')
print("bridge c/D",lower(c_lower*10**8),1+lower(c_upper*10**8),"/10^8")
assert 40*D>R**2 and R**2>4*Q('.238')
assert 2*P*32/(Q('.238')*a)<Q('.013')
assert Q(6*32,9*a)+Q(10,10*a)<Q('.00035')
assert Q('.69')*Q('.238')*a/(2*P)-Q('.5')>1700
assert Q('1.024')*W**2*D/8+2*h<Q('.01')
assert Q('1.01')**2+(Q('.515')*W)**2<Q('1.31')**2
assert (Q('.515')*W+Q('.691')+Q('.013'))**2*D/Q('1.95')<Q('.029')
assert (Q('.515')*W+Q('.00015'))*D/Q('.975')<sin(Q('.0205'))
assert (Q('1.55')*Q('.221')+Q('.00015'))*D/Q('.975')<sin(Q('.0085'))
assert Q('.74')+bh+h+delta/2+Q('.0205')<Q('1.002')
assert Q('.74')+bh+78*h+delta/2+Q('.0085')<Q('1.002')
assert Q('.024')**2+4*Q('1.0241')*sin(Q('.501'),4)**2<Q('.974')**2
assert Q('1.2')*cos(Q('.52'))>1
assert (Q('.29')-bh-h-Q('.7')*delta)>Q('.046')
assert (Q('.29')-bh-78*h-Q('.7')*delta)>Q('.038')
assert Q('.046')*cos(Q('.52'))>Q('1.31')*D*l+1-lmin**2
assert Q('.038')*cos(Q('.52'))>D*l+1-lmin**2
assert Q('1.82')*D/Q('.975')<sin(Q('.05')-P/a)
assert 2*P/(Q('.966')*R**2)<Q('6.826')
assert Q('.96599')/Q('.1592')>Q('6.06')
epsilon=(Q(6,9)+Q(10,100))/a**2
assert (l**2+4*epsilon)/(2*lmin*R)<Q('.513')
assert max(l**2+Q('.05')**2-(R-epsilon)**2,(1+D+epsilon)**2-lmin**2-Q('.05')**2)<Q('.496')*Q('.10')*lmin
assert Q('.101')/(2*p)+8*Q('1.025')*Q('.00035')/p<Q('.018')
assert (1-Q('.034'))*R**2/(2*P)-Q('2.1')/a>Q('.146')
assert Q('.05')*l+Q('.048')*3/(Q('.8')*p)<Q('.108')
assert 4*(Q(6,9)+Q(10,100))/a<Q('.00014')
assert Q('6.84')*(Q('1.04')+(Q('2.001')*Q('.1065')+Q('.018')*Q('.16'))/Q('.146'))<Q('17.4')
assert Q('6.06')*(1-Q(2,10*a))-(Q('6.06')*Q('.050001')/(Q('.84')*p)-Q('.1'))/Q('.054')>Q('5.76')
assert (Q('3.1')*Q('.221')+Q('.0003'))*D/Q('.975')+h<Q('.017')
assert Q('.017')/sin(tl)<Q('.051')
assert (Q('2.10')*Q('1.051')+Q('.0003')/Q('.106'))/Q('.975')+Q('.013')/65536/Q('.106')<Q('1.10')*Q('2.10')
assert P*l/(Q('.238')*Q('.6897'))<Q('19.2')
assert Q('19.2')**2+(Q('57.6')*sin(bh,4))**2<(30-Q('1.001')*2*P)**2
assert 2*l*P*Q('1.8')**2*D<Q('.49')
assert Q('.49')+Q('1.02')*Q('33.6')<35
assert 8*48+(32*Q('1.02')+35)/Q('.145')+Q('2.5')*35/Q('.145')**2+16+32<5200
assert 2*l*sin(Q('.495'),4)+Q('.995')*D<Q('.975')
def bridgegrid():
    total=0
    for t in range(345,740):
        x=Q(t,1000)
        z=lower(B*sin(x))
        g=lower(B*sin(x-Q('.29'))/(Q('.318')*sin(x,4)))
        m=1+2020*B//(1341*z)
        r=1+1030*1614*B//(1000*632*z)
        r2=1+1030*1614*B//(1000*316*z)
        total+=g//((m//2)*r2+(m%2)*r)
    return Q('1.6')*(Q(total,1000*B)/(2*P)-Q(1,a))
ww=bridgegrid()
assert ww>Q('.00855')
print("bridge WZ/a lower", lower(ww*10**7),"/10^7")
C=2*Q('1.1')/(Q('.00855')*a)
first=C*(W/Q('.106')+14*Q('4.66'))*Q('17.4')
rest=C*Q('4.66')*Q('1.04')*sum(L*err(d) for d,L in [(3,30),(4,126),(6,510)])
assert first<Q('5.50') and rest<Q('.13')
print("bridge fees, upper /10^6", [1+lower(f*10**6) for f in (first,rest)])
