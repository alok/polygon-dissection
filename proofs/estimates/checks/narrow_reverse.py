from math import gcd
import narrow_bounds as core
from narrow_bounds import Q, q, PI, pi, d, gt, lt, test, cl, cu, sl, su


def endpoints():
    core.scope = "seams"
    a = 32768
    n, k = 16384, 16385
    N, K = a*n, a*k
    b = (k//gcd(k,2)-1)*a
    test("old bridge cannot cover a=32768",
         gcd(N,K)==a and 2*K % N and n>=3 and a<43691 and
         b==N and b>q(.49)*a*a and K<2*N and 2**14*b<a*N)
    test("strict b<2N cannot become b<=2N", 2**14*(2*N)==a*N)
    test("reverse square condition fails at a=50000",2**30<q(.49)*50000**2)
    test("reverse small range covered",q(.49)*43691**2<2**30)
    test("D control unified",2**30>16000*65536)
    test("positive overlap",16000<q(.49)*a and 16000*a>22*2**24)
    for B,cap in [(32768,.00042),(43691,.00024)]:
        b = q(.49)*B*B
        err = (18*q(1.23)*PI**2/(2*b*B*d)+900*q(1.23)**2*PI**2/(d*B)**2
               +18*q(.625e-9)+40/(b**9*B*d))
        lt("shift plus actual length",err,cap)
    gt("sharper beta",q(.228)-PI/43691,.227928)
    lt("sharper beta",q(.228)+PI/43691,.228072)


def reverse43():
    core.scope = "narrow43 reverse"
    B, b = 43691, 2**30
    h,u = 2*PI/B,q(.000011)
    dh = q(.1737)*65536**2/(2*pi*b)
    lt("D",q(.1737)/128**2+Q(100,b*b),u)
    lt("D/h",dh,.111)
    lt("cancellation", (q(.83)*q(.319)+q(.084))*q(.111),.04)
    lt("angle along arc",q(1.29)+3*q(.319)*u,1.30)
    gt("derivative lower",cl(1.30)*(1-core.tiny)/q(1.251),.17)
    lt("derivative upper",(1+core.tiny)/q(.999),1.83)
    lt("middle turn",q(.215)*q(.111)*2*PI,.151)
    lt("x",49*cu(.22790)+q(.16),48)
    lt("y",147*su(.22810)+q(.16),34)
    lt("round",q(18.12)+q(.32)*q(.151),18.5)
    lt("quadrature",Q(160,B)+Q(100*65536*100,b*b)+65536*u**2/(2*pi),.004)
    lt("t",2*(q(1.001)+3*q(.98)*q(.788))/128+Q(4,128**2)+q(.004),.057)
    lt("P negative",q(.42)*(2*q(.87)+q(.98))+q(.585)*q(.271)+q(.057),1.36)
    lt("P positive x",2*dh,.222)
    lt("Q",Q(6,128**2)*q(1.4)+q(.004),.005)
    lt("angle offset",2*h+q(.32)*u,3*h)
    lt("length",q(2.13)*u/q(.26),.00010)
    for M,C,r,e in [(q(.078),q(.1096),q(2),q(1.36)),
                    (q(.1165),q(.137),q(2.34),q(1.91))]:
        lt("column",(e+(2*M+q(.00036)+q(.005)*q(.14))/(C-r/B))/C,26.5)


def unified():
    core.scope = "narrow-both"
    B, b = 32768, 16000*32768
    u = q(.000011)
    lt("D", q(.1737)/16000+Q(132,b**2), u)
    lt("b eps", Q(132,b),q("3e-7"))
    lt("D/h",q(.1737)*65536/(2*pi*16000),.114)
    lt("quadrature",Q(160,B)+Q(100*65536*132,b*b)+65536*u*u/(2*pi),.005)
    lt("P t",q(.42)*(q(.98)+q(4.5)*q(.228))+q(.585)*q(.271)+q(.059),1.37)
    lt("P s",q(.585)*(q(1.27)+q(4.5)*q(.228))+q(.005),1.91)
    lt("tilt",q(.215)*q(.114)*2*PI,.155)
    lt("round",q(18.12)**2*(2+2*q(.58)),(33-2*q(.301)*q(.155))**2)
    gt("angle derivative",cl(1.311)*(1-u)**2,.24)
    lt("direction perturbation",q(1.251)*(1+u)*q(.302)*u,.001)
    lt("moving read",q(.386)*q(.114),.045)
    lt("fixed read",q(.084)*q(.114),.010)
    lt("reads",2*q(.484)*(q(1.030)+q(1.135)),2.10)


if __name__ == "__main__":
    endpoints()
    reverse43()
    unified()
    if core.errors:
        print("failed tests:",core.errors)
        raise SystemExit(1)
    print("narrow reverse scalar checks complete",core.count)
