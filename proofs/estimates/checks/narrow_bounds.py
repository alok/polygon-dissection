from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
import sys

errors = []
count = 0
scope = "setup"


def q(x):
    return Q(str(x))


def fmt(x):
    return format(float(x), ".13g")


def test(tag, ok, *numbers):
    global count
    count += 1
    if not ok:
        errors.append((scope, tag))
        print("FAILED", scope, tag, *(fmt(x) for x in numbers), flush=True)


def lt(tag, actual, target):
    actual, target = q(actual), q(target)
    test(tag, actual < target, actual, target)


def gt(tag, actual, target):
    lt(tag, target, actual)


@lru_cache(None)
def series(x, parity, last):
    # Remainder after term last has alternating sign from the next term.
    x = q(x)
    if not 0 <= x <= 4 or last < 5:
        raise ValueError(x)
    return sum((-1)**i*x**(2*i+parity)/factorial(2*i+parity) for i in range(last+1))


def sl(x): return series(x, 1, 11)
def su(x): return series(x, 1, 12)
def cl(x): return series(x, 0, 11)
def cu(x): return series(x, 0, 12)


def atan_series(x, last):
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(last+1))


pi, PI = q(3.14159), q(3.14160)
# Machin's identity
gt("pi lower", 16*atan_series(Q(1, 5), 11)-4*atan_series(Q(1, 239), 12), pi)
lt("pi upper", 16*atan_series(Q(1, 5), 12)-4*atan_series(Q(1, 239), 11), PI)
d = q(.1735)
tiny = Q(1, 10**20)
X, Y = q(.650), q(.151)
be, bt = q(.22790), q(.22810)
width = q(.315)


def sine_sq_int_up(l, r):
    return (r-l)/2-(sl(2*r)-su(2*l))/4


def grid_integral(lo, hi, shift):
    # Integral sin(theta)^2 sin(theta-shift) dtheta from below.
    positive = cl(lo)-cu(lo)**3/3-cu(hi)+cl(hi)**3/3
    return cl(shift)*positive-su(shift)*(su(hi)**3-sl(lo)**3)/3


def initial(B, small):
    h, amax = 2*PI/B, 43691 if small else 65536
    al = 1/(q(.49)*B)
    b = q(.49)*B**2
    u = q(.000011 if small else .000009)
    fee = q(.005 if small else .004)
    penalty = q(.059 if small else .052)
    et = q(1.37 if small else 1.36)
    sq_err = q(.00018 if small else .000145)
    qerr = q(.006 if small else .005)
    lt("h", h, .000192 if small else .000144)
    gt("bD", d*B, 5685 if small else 7580)
    lt("alpha", al, Q(1, 16000 if small else 144**2))
    lt("D+epsilon", q(.1737)*al+132/b**2, u)
    lt("D/h", q(.1737)/(2*pi*q(.49)), .057)
    lt("b eps", 132/b, q("3e-7") if small else q("2e-7"))
    lt("integration", Q(160, B)+100*amax*132/b**2+amax*u*u/(2*pi), fee)
    lt("t correction", 2*(q(1.001)+3*q(.98)*q(.788))/(126 if small else 144)+4*al+fee, penalty)
    x = q(.1737)/(pi*q(.49))
    lt("x", x, .113)
    lt("t negative", q(.42)*(2*q(.87)+q(.98))+q(.585)*q(.271)+penalty, et)
    lt("s negative", q(.585)*(q(.12)+2*q(.98)+q(1.15))+fee, 1.91)
    lt("t positive", q(.42)*(q(.98)+q(4.5)*x)+q(.585)*q(.271)+penalty, et)
    lt("s positive", q(.585)*(q(1.27)+q(4.5)*x)+fee, 1.91)
    lt("Q remaining", 6*al*q(1.4)+fee, qerr)
    lt("Hmax squared", 16*u, sq_err)
    for r, ang in [(q(1), q(1.351)), (q(1.25), q(1.16)), (q(1), q(.272))]:
        r2 = (r-u)**2+(1-u)**2-2*(r+u)*(1+u)*cu(ang)
        gt("moment support "+str(ang), r2, (q(1.25 if ang > 1 else .27)+u)**2)
    def j(x):
        return q(x)/2-sl(2*q(x))/4
    lt("Mt", (1+u)**4*(q(.42)*j(1.351)+q(.585)*j(.272))/pi+Q(7,B), .078)
    lt("Ms", (q(1.25)+u)**2*(1+u)**2*q(.585)*j(1.16)/pi+Q(7,B), .1165)
    for M, C, den, e in [(q(.078), q(.1096), q(2), et),
                         (q(.1165), q(.137), q(2.34), q(1.91))]:
        z = (e+(2*M+2*sq_err+qerr*q(.14))/(C-den/B))/C
        lt("column", z, 26.5)
        print(scope, "column", fmt(z))
    lt("determinant window", q(1.25)*q(.1737)*(1+q("1e-8"))/pi, .070)
    lt("determinant sum", q(1.251)**2/B+4*q(1.251)*q(.070), .351)
    v = (13*(14+5*al)+q(70.2)*(3+5*al))*(2*q(.783)+Q(11000,B))+300*PI*q(.783)+Q(225000,B)
    vmax = 1510 if small else 1480
    lt("variation", v, vmax)
    lt("u+Su", vmax+30*h*q(26.5)*q(.435), 1550)
    lt("u sup", q(26.5)*q(.783), 20.75)
    lt("inverse density", 1/(q(.2)-h), 5.01)
    lt("avg derivative", q(.2)*q(.819)/(q(.2)-h)+q(5.01)*h, .821)
    lt("contraction", (q(.89)+15*h)*(q(.821)+15*h), .74)
    gt_lim, gs_lim = (375, 390) if small else (365, 380)
    gtval = 12*q(20.75)*(1+30*h)**25+q(.74)**12*1550/q(.52)
    lt("gt", gtval, gt_lim)
    lt("gs", gt_lim*(1+30*h)+q(26.5)*q(.435), gs_lim)
    lt("kernel mass", q(5.79)*q(.318)*(2+30*h)*gs_lim, 1450)
    lt("kernel shift", 8/(d*B)+q(.625)*q("1e-9"), .0015 if small else .00106)
    bias = 18*q(1.23)*PI**2/(2*b*B*d)+900*q(1.23)**2*PI**2/(d*B)**2+18*q(.625e-9)
    lt("quadratic bias", bias, .00042 if small else .00024)
    for R, arc in [(q(1), q(1.70)), (q(1.25), q(1.36))]:
        z = (arc-q("3e-9"))/2
        gt("disk arc", R*z*(1-(z*u)**2/6), .842)
    raw = PI*q(5.79)*q(1.70)*q(5.01)*q(.475)*gs_lim/B
    lt("t fee", raw, .89 if small else .65)
    lt("s fee", raw*q(.8), .72 if small else .52)
    low_cos = q(.225)+q(.8)*cu(.28)
    gt("s low H", q(1.25)**2*(1-low_cos**2), (q(.137)+q(.842)*u+tiny)**2)
    gt("s low old", q(.58)*q(.137)*q(.996)/q(.139), .56)
    gt("t low", q(3.60)*sl(.279), .98)
    if small:
        lt("t upper transfer", q(.89)**2, .80)
        lt("s lower transfer", q(.72)/(q(.8)*sl(.28)), 3.27)
        gt("s low actual", (q(5.15)-q(3.27))*q(.10)-q(3.27)*q(.001), .18)
    print(scope, "variation, gt, cross, bias", *(fmt(x) for x in [v, gtval, raw, bias]))
    return u, h, al


def grid_table(B, small, u, h):
    if small:
        tables = [
            (.372, 3.60, [(.655,.712,.89),(.712,.814,0),(.825,.99,0),(.99,1.104,.09)]),
            (.416, 5.15, [(.479,.634,.72),(.634,.663,0),(.672,.925,0)])]
    else:
        tables = [
            (.377, 3.60, [(.650,.727,.65),(.727,.796,0),(.842,1.071,0)]),
            (.423, 5.15, [(.492,.646,.65),(.692,.900,0)])]
    shift = q(.230 if small else .244)
    ctol = q(.00056 if small else .00042)
    zmin = q(.0197 if small else .0156)
    wmax = q(.16 if small else .14)
    gt("beta lower", q(.228)-h/2, be)
    lt("beta upper", q(.228)+h/2, bt)
    gt("tan lower", sl(be)/cu(be), .2318)
    lt("tan upper", su(bt)/cl(bt), .2323)
    gt("sin2beta", sl(2*be), .44)
    for c, coeff, intervals in tables:
        c, C = q(c), q(coeff)
        c0, c1 = c-ctol, c+ctol
        gt("c lower", (1-tiny)*(c-PI/(B*d))*(1-u*u/6), c0)
        lt("c upper", (1+tiny)*(c+PI/(B*d)), c1)
        gt("c cutoff", c0, .37)
        lo, hi = q(intervals[0][0]), q(intervals[-1][1])
        smin, smax = 2*c0*sl(lo), 2*c1*su(hi)
        gt("s_min", smin, .38 if small else .398)
        lt("s_max", smax, .667)
        gt("X min", smin*cl(bt), .37 if small else .38)
        lt("X max", smax*cu(be), X)
        gt("Y min", smin*sl(be), .080)
        lt("Y max", smax*su(bt), Y)
        gt("actual area", smin*smin*sl(2*be), .060)
        lt("axis separation", hi-lo+q(.002), 2*be)
        I, W = q(0), q(0)
        for x, y, w in intervals:
            x, y, w = q(x), q(y), q(w)
            gt("W positive", C*sl(x-shift), w)
            I += C*grid_integral(x,y,shift)-w*sine_sq_int_up(x,y)
            W += C*(cu(x-shift)-cl(y-shift))-w*(y-x)
        margin = 8 if small else 6
        z = 4*c0**2*sl(2*be)*I/(2*PI)-margin*q(.667)**2*q(5.15)/B
        w = W/(2*pi)+margin*q(5.15)/B
        gt("Z original grid", z, zmin)
        lt("sum original W", w, wmax)
        print(scope, "grid", fmt(C), "Z lower", fmt(z), "sum W upper", fmt(w))
        if not small:
            oldc, oldz = (q(.2997), q(.01131)) if C < 4 else (q(.3397), q(.01104))
            lt("old deduction", sine_sq_int_up(lo,q(intervals[0][1])), .051)
            scale = sl(.45585)/su(.45590)*(c0/oldc)**2
            zold = oldz*scale-q(.23)*q(.051)*4*q(.424)**2*su(.457)/(2*pi)-6*q(.667)**2*q(5.15)/B
            gt("old-grid implication", zold, zmin)
    gt("t coefficient", q(.405)*q(.999)*(1-u)**2/q(.111), 3.60)
    gt("s coefficient", q(.58)*q(.999)*(1-u)*(q(1.25)-u)/q(.139), 5.15)
    gt("s low avoids", q(.225)+q(.8)*cl(.48), cu(.40))
    lt("s high avoids", q(.225)+q(.8)*cu(1.08), cl(.90))
    if small:
        gt("large t 1", 2*q(3.60)*sl(.227)*cl(.99), .80)
        gt("large t 2", 2*q(3.60)*sl(.227)*cl(1.104), .71)
        gt("large s", 2*q(5.15)*sl(.227)*cl(.925), .72)
    else:
        gt("large t", 2*q(3.60)*sl(.227)*cl(1.071), .65)
    return zmin, wmax


def directions(B, small, u, h):
    # Actual angle windows. The cosine test includes the four u radial margin.
    if small:
        bands = [(1,.425,1.045,1.051,1.334), (1.25,.249,.893,.898,1.155)]
        fine = [(3.60,[(.50,1.030,0),(1.066,1.296,.81)]),
                (5.15,[(.42,.875,0),(.915,1.13,.72)])]
        angle = q(.015)
        gnum, knum, g0, g1, k0, k1 = 13,11,163,164,138,139
        determinant, step, resolution = q(.82),q(.301),33
    else:
        bands = [(1,.406,1.040,1.054,1.315), (1.25,.248,.890,.904,1.144)]
        fine = [(3.60,[(.51,1.01,0),(1.09,1.27,.65)]),
                (5.15,[(.46,.86,0),(.94,1.12,.65)])]
        angle = q(.020)
        gnum, knum, g0, g1, k0, k1 = 18,17,226,227,213,214
        determinant, step, resolution = q(.56),q(.318),37
    for R,l,x,y,r in bands:
        R = q(R)
        gt("angle lower", 1+R*R-2*R*cu(l), (q(.27)+4*u)**2)
        lt("hole left", 1+R*R-2*R*cl(x), (1-4*u)**2)
        gt("hole right", 1+R*R-2*R*cu(y), (1+4*u)**2)
        lt("angle upper", 1+R*R-2*R*cl(r), (q(1.25)-4*u)**2)
    for i,(C, intervals) in enumerate(fine):
        C, L = q(C), q(0)
        for x,y,w in intervals:
            x,y,w = q(x),q(y),q(w)
            gt("fine positive", C*sl(x-angle), w)
            L += C*(cl(x-angle)-cu(y-angle))-w*(y-x)
        zz = L/(2*PI)-4*q(5.15)/B
        gt("fine Z", zz, (.29 if i == 0 else .32) if small else .26)
        print(scope, "fine", fmt(C), "Z lower", fmt(zz))
    gt("late Z", q(.12)/(2*PI)-Q(2,B), .018)
    lt("coarse angular error", 3*h+6*u, .001)
    lt("first six angular errors", (4*knum+gnum+2)*h+5*u, angle)
    lt("late angular errors", (34*knum+gnum+2)*h+5*u, .075 if small else .087)
    if small:
        gt("reversed pairing t", q(3.60)*(cl(.485)-cu(.815)),
           q(.230)*(q(3.60)*su(1.281)-q(.81))+4*h*q(3.60))
        lt("reversed pairing s", (q(.16)+2*h)*q(5.15)/(2*pi), .16)
        for x in (1,2.126,.97,2.10,1.2,1.44):
            gt("angular determinant", sl(x), .82)
            lt("absolute cosine", max(cu(x),-cl(x)), .58)
        lt("rounded pair", q(18.12)**2*(2+2*q(.58)), (33-2*q(.078)*step)**2)
    else:
        for x in (q(.88), q(2.54)):
            gt("angular determinant", sl(x), .56)
        lt("rounded pair", 2*(q(18.12)+q(.32)*q(.078)), 37)
    lt("coarse round", PI*(1+tiny)/(d*q(.37)), 49)
    lt("coarse norm", q(.5)+Q(98,B), .5031)
    lt("coarse slope perturbation", q(.215)*q(.057)*2*PI, .078)
    lt("coarse horizontal", 49*cu(be)+q(.1), 48)
    lt("coarse vertical", 147*su(bt)+q(.1), 34)
    lt("coarse remainder", (48**2+34**2)*q(.667)**2, 40**2)
    gt("g lower", 4*pi*gnum*(1-(gnum*h)**2/6), g0)
    lt("g upper", 4*PI*gnum, g1)
    gt("kappa lower", 4*pi*knum*(1-(knum*h)**2/6), k0)
    lt("kappa upper", 4*PI*knum, k1)
    lt("fine round", PI*(1+tiny)/d, 18.12)
    lt("first fine coefficient", 40/(g0*determinant), .300 if small else .317)
    lt("next fine coefficient", resolution/(k0*determinant), .292 if small else .311)
    lt("actual fine chord", max(40/(g0*determinant),resolution/(k0*determinant))+q(18.12)/B, step)
    lt("prefix", q(3.1)*step*g1/B, .007)
    lt("end of corrections", Q(40,B)+Q(resolution*g1*k1,B**3), .0013)
    lt("half horizontal", q(.667)+q(.007)+step, .993)
    lt("old word dx", q(.5031)+q(.0013)/q(.37)+q(.5031)*h/cl(bt), .51)
    lt("old word dy", q(.5031)+q(.0013)/q(.08)+q(.5031)*h/sl(be), .53)
    lt("old word endpoint", q(1.51)*X, .982)
    lt("projection", q(1.5)*h+q(1.011)*(q(1.001)+q(1.5)*h)*u+q(1.011)**3*u*u/6, .0004)
    lt("eta weight", q(.723)*q(.057), .042)
    lt("eta zero weight", q(.084)*q(.057), .005)
    lt("new endpoint", Y/2+q(.007)+q(.0004), .084)
    if small:
        lt("weighted count", q(.1518)/width+Q(1,1024), .484)
        lt("four reads", 2*q(.484)*(q(1.015)+q(1.13)), 2.10)
    else:
        lt("weighted count", q(1.13)*(q(.167)/width+Q(1,1024)), .602)
    lt("scale change", q(.848)*3*h, .00049 if small else .00037)
    lt("old reading", (Y+q(.51)*q(.00049)+q(.0026)+q(.0008))/width+Q(1,1024), .52)
    lt("fold reading", (q(1.06)*Y+q(.0008))/width+Q(1,1024), .52)
    return resolution*g1, k1


def kernel(B, small, u, al):
    r = q(.842)
    xmin = q(.37 if small else .38)
    gt("rows", 4*q(.2318)*xmin, .320)
    gt("columns", 6*xmin, 2.002)
    for rows,cols,x,y in [(3,4,.650,.151), (3,5,.501,.117), (3,6,.401,.094),
                           (4,5,.461,.107), (4,6,.401,.107)]:
        lt("count "+str((rows,cols)), 2*q(x)*q(y)*((rows*cols+1)//2), 1.19)
    lt("four-row Y", q(.32)/3, .107)
    lt("four-row X", q(.32)/3/q(.2318), .461)
    lt("narrow double", max(4*2*Y*X,6*q(.23255)*q(.501)),1.19)
    gt("sqrt upper", q(.524)**2, r*X/2)
    disk = PI*r*r+4*X*q(.524)/3+2*Y*(2*r+X)
    lt("disk", disk, 3.40)
    lt("two columns", q(.466)**2, q(.64)-X**2)
    gt("free constant lower", q(.47)*xmin*(q(1.60)+2*q(.466)-4*Y), .33 if small else .34)
    lt("free constant upper", q(.475)*q(3.40), 1.62)
    area = PI*r*r+2*r*(X+2*Y)+2*X*Y
    moment = X*(r+Y)**2+2*r*Y**2+4*r**3/3+PI*Y*r*r
    lt("cap area", area, 4.04)
    lt("cap moment", moment, 1.82)
    lt("cap width", 2*r+X, 2.34)
    lt("cap total", q(1.82)+q(.16)*q(4.04)+q(2.34)*q(.16)**2+q(.318)*q(3.4),3.62)
    D0 = q(2.10 if small else 1.20)
    lt("cap shift", q(3.4)*q(.00042 if small else .00024)*1450,D0)
    lt("support angle", q(2.13)*u/q(.26), .0001)
    lt("shell", q(2.13)/cl(.001), 2.2)
    lt("length", 4*q(2.2)+4*PI*q(.01), 10)
    lt("kernel oscillation", 4*PI*36*1450/B, 21 if small else 16)
    lt("total oscillation", 20*10*13+2*10*13+13*(40+50*al)+q(70.2)*(30+50*al)+1+21, 5600)
    en = q(1.19)*q(26.5)+q(.475)*q(2.001)*q(26.5)*q(3.62)+7*D0
    pe = q(1.19)*q(26.5)+q(.65)*q(2.001)*q(26.5)*q(.318)+D0
    lt("entry", en, 138 if small else 132)
    lt("period", pe,45 if small else 44)
    print(scope,"disk, entry, period",fmt(disk),fmt(en),fmt(pe))


def check_fees(B, small, zmin, wmax, coeff, factor):
    def price(k):
        vmin = q(.29 if small else .26) if k<=6 else q(.018)
        return 6*q(.52)+(q(2.10) if small else 4*q(.602))*(2**(k-1)-1)*wmax/vmin
    for k,limit in [(3,6.60),(4,11.24),(6,39.1)] if small else [(4,12.21),(6,43.4)]:
        lt("positions "+str(k),price(k),limit)
    for k in [10,18,36]:
        lt("late position count",price(k),10*2**k)
    def rad(k):
        return Q(coeff,B**2)*Q(factor,B)**(k-2)
    lt("w3",rad(3),q("2.14e-8") if small else q("2.16e-8"))
    first = ((276 if small else 264)+(45 if small else 44)*price(3))/(zmin*B)
    tail = Q(5600)/zmin*sum(price(k)*rad(j) for j,k in [(3,4),(4,6),(6,10),(10,18),(18,36)])+q("1e-8")
    lt("first cost", first, .89 if small else .85)
    lt("remaining near", tail, .08 if small else .10)
    lt("edits",Q(6*2**42*2*B**3,B**100)/q(.03),q("1e-8"))
    print(scope,"first, other near",fmt(first),fmt(tail))


def remote(B, small, u, al):
    rf = Q(756,B)
    gt("remote multiplier",120*(2*pi-PI*al)*(1-rf*rf/24),753)
    lt("remote multiplier",120*(2*PI+PI*al),756)
    cm = q(.36 if small else .37)
    gt("c* min",q(.38 if small else .398)/(2*su(.551)),cm)
    lt("c* max",q(.667)/(2*sl(.549)),.64)
    er, ey = (q(50.4),38) if small else (q(49),37)
    lt("rounding",PI*(1+tiny)/(cm*d),er)
    lt("horizontal",er*cu(be)+q(1.004)*PI,53)
    lt("vertical",3*er*su(bt)+q(1.004)*PI,ey)
    z = q(.012 if small else .009)
    lt("angle",Q(379,B),z)
    lt("predivide",Q(1,16)/sl(2*be),.143)
    lt("slope",((ey+53*z)/(2*cl(bt))+(53+ey*z)/(2*sl(be)))/753,.19)
    lt("ratio",q(.19)+2*er/B,.20)
    gt("endpoint", (q(.790)/q(.667)-q(.20))**2,1-3*sl(be)**2/4)
    lt("fold",q(.5)+q(.20)/sl(be),1.39)
    lt("half",q(.038)+q(.790)+q(.64)*q(.20),1)
    lt("through",q(.061)+q(.790),.86)
    lt("reference",8/(d*B)+q(.273)*PI/(400*d),.026)
    l,r,v,w = map(q,(.00743,.00857,.0077,.0091) if small else (.00757,.00843,.0078,.009))
    gt("correction min",(q(.008)-PI/(B*d))*(1-tiny)*(1-u**2/6),l)
    lt("correction max",(q(.008)+PI/(B*d))*(1+tiny),r)
    gt("correction step min",2*l*sl(.549),v)
    lt("correction step max",2*r*su(.551),w)
    lt("correction length",2*q(.038)/(v*q(.44))+1,33)
    lt("remote ordinary",16*5600/q(.060),3*10**7)
    k = 37
    C = 32*2**k*2**26*k*k*B**4
    first = C*3*10**7*rf**(k-1)
    second5 = Q(C*2,B**100)**5*rf**(k-1)
    rat1 = 2*Q(38,37)**2*rf
    rat25 = (2*Q(38,37)**2)**5*rf
    f = q("1e-8" if small else "1e-6")
    r1,r2 = (q(.05),q(.999)) if small else (q(.04),q(.96))
    lt("first remote",first,f)
    lt("second remote, fifth powers",second5,f**5)
    lt("ratio 1",rat1,r1)
    lt("ratio 2, fifth powers",rat25,r2**5)
    lt("remote sum",f/(1-r1)+f/(1-r2),.0003)
    print(scope,"remote first, ratios (second to fifth power)",fmt(first),fmt(rat1),fmt(rat25))
    # A coarser multiplier can fail even with arbitrarily small edit amplitude.
    gt("negative control replacing 120 by 128", (2*Q(38,37)**2)**5*Q(804,32768),1)


def double(B):
    global scope
    small = B == 32768
    scope = "narrow32" if small else "narrow43"
    u,h,al = initial(B,small)
    z,w = grid_table(B,small,u,h)
    c,r = directions(B,small,u,h)
    kernel(B,small,u,al)
    check_fees(B,small,z,w,c,r)
    remote(B,small,u,al)


def single():
    global scope
    scope = "middle32"
    B = 32768
    h = 2*PI/B
    D = q(.00770)
    du = q(.246)
    gt("D bound", 4*32*D, (1-D)**2)
    gt("uD", (1-D)**2/4,du)
    gt("bD",B*du,8060)
    epsb = Q(6,360)+Q(10,32*B)
    lt("eps b",epsb,.0167)
    lt("eps/D",epsb/(B*du),.00001)
    lt("eta",Q(1,32)+2*epsb/32**2,.0314)
    lt("Q remainder",q(.0314)/(2*pi)+q(8.001)*q(1.008)*q(.0167)/pi,.05)
    C = (1-q(.34)/32)*(1-D)**2/(2*PI)
    gt("lower Q",C-q(2.051)/B,.1549)
    lt("negative control: old rounded endpoints alone do not imply .155",
       (1-q(.34)/32)*(1-D)**2/(2*pi)-q(2.051)/B,.155)
    lt("inverse C",1/C,6.46)
    lt("upper Q",1/(2*pi)+q(2.051)/B,.1593)
    lt("P endpoint",q(1.02)*(8*h+B*h*h/24),.002)
    lt("P error",4*epsb/32,.0021)
    lt("P total",q(.88)+q(.045)+q(.002)+q(.01)+q(.0021),.95)
    lt("third moment",1/(3*pi)+q(2.001)/B,.1065)
    lt("E",q(6.46)*(q(.95)+(q(2.001)*q(.1065)+q(.05)*q(.16))/q(.1549)),15.6)
    coeff = (1-q(.01541)/(pi*q(.0749)*q(.84))-Q(2,32*B))*(1-q(.34)/32-q(.0314)/B)/q(.1593)
    gt("edge weight",coeff,5.7)
    lt("W",2*PI*q(.49)/du,12.6)
    lt("WD",q(1.6)*D+h,.01252)
    lt("h^2/D",4*PI**2*q(.49)/(du*B),.00242)
    lt("W^2 D",q(2.56)*D+q(3.2)*h+q(.00242),.023)
    lt("start x",q(1.00002)+q(1.008)*(q(.023)/8+q(.01252)/2),1.01)
    lt("start y",q(1.008)/2+q(1.001)*h/q(1.6),.51)
    z0,z1,bl,bh = map(q,(.6896,.6904,.2319,.2321))
    gt("beta min",q(.232)-h/2,bl)
    lt("beta max",q(.232)+h/2,bh)
    gt("c min",(q(.69)-PI/(du*B))*(1-tiny)*(1-(D*q(.691))**2/24),z0)
    lt("c max",(q(.69)+PI/(du*B))*(1+tiny),z1)
    gt("X lower",2*z0*cl(bh),1.341)
    lt("X upper",2*z1*cu(bl)*su(.760),.927)
    gt("Y lower",2*z0*sl(bl),.316)
    lt("Y upper",2*z1*su(bh),.318)
    gt("Y min",q(.316)*sl(.345),.106)
    lt("Y max",q(.318)*su(.760),.220)
    lt("s",2*z1*su(.760),.953)
    gt("area",4*z0**2*sl(2*bl),.84)
    # Recompute the two grids directly with rational downward rounding.
    for high,offset,order,threshold in [(780,245,65536,.00121605),(760,266,B,.00098)]:
        S = 0
        for i in range(345,high):
            z = series(Q(i,1000),1,5)
            m = 1+q(2.02)//(q(1.341)*z)
            item = q(.316)*z*series(Q(i-offset,1000),1,5)/m
            S += (10**9*item)//1
        lower = Q(S,10**12)/(2*PI)-q(.05)/order
        gt("grid "+str(high),lower,threshold)
        print(scope, "grid lower",high,fmt(lower))
    gt("Z by deletion",q(.00121605)-q(.05)/65536-(q(.02)*q(.51)+q(.415)*q(.021))*q(.224)/(6*pi),.00098)
    lt("rounding",PI*(1+tiny)/(du*z0),19)
    gt("digit round", (30-q(1.004)*2*PI)**2, 19**2+(57*su(bh))**2)
    gt("contraction lower",44*pi*(1-(11*h)**2/6),138)
    lt("contraction upper",44*PI,139)
    lt("next digit",30/(138*sl(2*bl)),.5)
    rho = Q(139,B)
    lt("digit",q(.5)+Q(38,B),.502)
    lt("even drift",2*q(.502)*rho/(1-rho),.0044)
    lt("tilt",bh+111*h,.255)
    lt("paired y",q(.5)+(q(.0044)+q(.502)*su(.255))/sl(bl),1.10)
    lt("paired x",q(.927)+q(.0044)*q(.953),.932)
    lt("end x",1+q(.0044)/cl(bh),1.005)
    lt("end y",q(.5)+q(.0044)/sl(bl),.520)
    gt("first half",z0*sl(.112),.077)
    lt("radial excess",(q(1.001)+q(.51)+q(.691)/q(1.6))**2*q(.023)/q(1.98),.044)
    wide = q(.691)*D/2+(q(.51)*q(.01252)+q(.691)*D)/q(.98)
    lt("six angle",57*h+wide,.026)
    lt("eleven angle",112*h+wide,.0367)
    lt("six local",57*h+q(.691)*D/2+q(1.032)*D/q(.98),.022)
    lt("axes",q(.415)+2*q(.022),2*bl)
    lt("full angle",q(.760)+bh+q(.0367),1.029)
    lt("source",q(.00771)**2+4*q(1.008)*su(q(1.029)/2)**2,q(.99)**2)
    gt("all H",q(.992)*sl(q(.345)-bh-q(.0367)),.075)
    # For c>0, sin(x-c)/sin x increases. For sin(x+c)/sin x it decreases.
    gt("last H",q(.992)*sl(q(.345)-bh-q(.0367)),q(.94)*su(q(.345)-q(.266)))
    gt("six H",q(.992)*sl(q(.760)-bh-q(.026)),su(q(.760)-q(.266)))
    lt("projection",q(1.01)*h+q(.51)*q(12.6)*h*h/2,.0002)
    gt("derivative",(1-q(1.00001)*D)**2-(q(.51)*q(.01252)+q(.0002)*D)**2,q(.991)**2)
    lt("G slope",q(.511)**2/(2*q(.991)),.133)
    lt("G intercept",(3*q(.511)*q(.225)+q(.225)**2/q(1.6))/q(.991)+(q(.511)+q(.225)/q(1.6))/65536,.39)
    lt("H span",(q(3.1)*q(.224)+q(.0004))*D/q(.991)+h,.0057)
    lt("new reading",(q(.224)+q(.6)*q(.318)*q(.0057)+q(.0004))/q(.991)+Q(1,65536),q(1.04)*q(.225))
    lt("zero reading",(q(2.10)*q(.224)+q(.0004))/q(.991)+Q(1,65536),q(2.10)*q(1.04)*q(.225))
    lt("zero tilt",q(.502)*h/sl(2*bl),.009)
    for W in [q(1.6),q(12.6)]:
        cost = 2*q(15.6)/(q(.00098)*B)*(q(.133)*W+q(.39)+q(20.76)*q(1.04)*q(.225)*(q(.51)+q(.225)/W))
        lt("entry and first",cost,4.6)
        print(scope,"first",fmt(W),fmt(cost))
    lt("oscillation",5000*q(1.625)*q(1.381)*30*q(.318)/(q(.84)*3),43000)
    rest = 2*q(1.04)*q(.225)*43000/(q(.94)*q(.00098)*B)*(q(36.76)*rho**2+q(132.76)*rho**3+q(8192.76)*rho**5)
    lt("next three",rest,.47)
    gt("J0",z0*du*B/(2*PI*(1+tiny)),880)
    gt("short ratio low",(Q(1,256)-Q(1,1760))*(1-D*D/6),Q(1,300))
    lt("short ratio high",(Q(1,256)+Q(1,1760))/(1-D*D/6),Q(1,220))
    lt("return length",q(.501)/q(.106)+1/q(1.6),6)
    lt("return y",q(.501)+2*q(.220)/q(1.6),.78)
    lt("return norm",(q(.927)+q(.00242))**2+q(.22)**2,q(.957)**2)
    lt("remote source",2*(1+tiny)*su((q(.760)+bh+2*h+q(.691)*D/2)/2)+q(.99)*D,.99)
    lt("remote steps",q(.957)+(q(.953)+q(.691))/220,.99)
    far = (48*q(12.6)+2*16*1024*2**12)*5000*13*q(1.381)*30*139**10*q(.49)/(q(.84)*q(.338)*B**9)
    lt("return and far",far,.002)
    lt("sum",q(4.6)+q(.47)+q(.003)/q(.075),5.7)
    print(scope,"other near, far",fmt(rest),fmt(far))
    gt("N large via b",q(.49)*B**2/22,2**24)
    gt("360b condition",3*B,360*22)
    gt("power range",2**24,21*1600)
    test("sharp arithmetic endpoint: 2^14 b<aN uses strict b<2N", 2**14*2 == B)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv)>1 else "all"
    if mode not in ("32","43","mid","all"):
        raise SystemExit("use 32, 43, mid or all")
    if mode in ("32","all"): double(32768)
    if mode in ("43","all"): double(43691)
    if mode in ("mid","all"): single()
    if errors:
        print("failed tests:", len(errors), "out of", count, errors)
        raise SystemExit(1)
    print("narrow scalar checks complete", mode, count)
