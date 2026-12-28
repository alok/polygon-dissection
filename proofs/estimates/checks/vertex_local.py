from fractions import Fraction as F
def q(x):
    return F(str(x))
a = 196608
pi, P = q(3.14159), q(3.14160)
lo, hi = q(2.4), q(4.001)
D = 1/(4*a*lo)
h = 2*P/a
e = F(1,a*a)
c = q(1e-12)
dr = D + 6*e
assert 443**2<a and F(443,90)-q(2.5)>lo
assert 4+F(1,a)<hi and hi/a<F(1,49000)
assert D<q(5.31e-7) and 8*pi*lo>60
assert 8*P/(1-D)**2<q(25.2) and q(25.2)*hi<q(100.83)
assert 16*P**2/(49000*(1-D)**2)<q(.00323)
assert 24/(49000*(1-D)**2)<q(.00050)
assert q(1.00051)+q(1.001)*q(.00323)*F(5,8)<q(1.01)
assert q(1.01)*h+q(.501)*q(.00323)*h/2<q(.0002)
assert q(.946)+q(.00162)+q(.013)<q(.995)
assert (q(.946)+q(.00323))**2+q(.224)**2<q(.977)**2
assert q(1.022)*q(.946)+q(.00323)<q(.971)
assert (1-q(.34)/500)*(1-q(.0005))**2/(2*P)-q(2.003)/a-q(15.4)/49000>q(.158)
assert 1/(2*pi)+q(2.003)/a+q(15.4)/49000<q(.1595)
assert q(.2497)*a*(1-q(.0005))>2000
r=q(.005)
assert (1+dr)**2-(1-c)**2<q(1.07e-6)
assert ((2-dr-c)**2-1)*(1-((dr+c)/r)**2)>4*(1+dr)**2*(1+c)**2*q(.85)**2
# The numerator divided by the actual radius R is at most R+1.07e-6/R, r <= R <= 1.
assert (1+q(1.07e-6)/r)/(2*(1-dr)**2*(1-c)*q(.85))<q(.61)
assert q(.61)*q(2.001)/60<q(.0205)
gap=2*q(.999)**2*pi**2*q(.0895)*q(.9105)
assert gap>q(1.60)
assert q(3.4)-q(1.6)*(1-q(1.6)*e)*(1-1/(lo*a))<q(1.82)
assert 5*(1+D)-q(3.2)*(1-D-q(3.2)*e)*(1-1/(lo*a))<q(1.82)
assert q(.005)*(1+c)*(q(.0051)/pi+F(2,a))<q(.00001)
assert (q(2.002)+8*q(.00323)/6)*h<q(.00007)
z=q(.999)
assert q(.502)*q(.226)/(2*z**2)<q(.057)
assert (2*q(.502)*q(.46)+q(.45)*(q(.501)+q(.225)/60))/z+q(.0001)<q(.71)
C=14*q(4.66)*q(1.02)*q(.225)
m=q(.127)*q(100.83)+q(.37)+C*(q(.501)+q(.225)/60)
d=q(.057)*q(100.83)+q(.71)+C*(q(.22)/(2*z)+q(.45)/60)
assert m<q(20.75) and d<q(8.23)
assert q(14.6)+q(3.74)*hi<q(29.57) and q(3.3)*hi<q(13.21)
fee=2*(q(29.57)*q(20.75)+q(13.21)*q(8.23))/(q(.0012)*a)
print("gap, base, indicator, first",*[float(t) for t in (gap,m,d,fee)])
assert fee<q(6.13)
assert q(.130)/27<q(.005)
assert q(.000074)*F(65536,49000)**3/3**5<q(.0001)
assert q(6.13)+q(.005)+q(.0011)/q(.099)<q(6.15)
print("vertex local comparisons complete")
