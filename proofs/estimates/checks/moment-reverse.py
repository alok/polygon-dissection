from moment import Q,F,a,d,h,C,c,S,s,p,P,hi,J,radial,extra,mt,ms
N=2**34
u=Q(.000008)
al=F(750000,N)
assert al<F(1,151**2) and al*Q(.1737)+F(100,N*N)<u
assert 6*al*Q(1.3)+Q(.001)<Q(.004) and 16*u<Q(.00013)
assert 38*26*h+4*u+3*Q(.301)*u+7*h<Q(.01594)<Q(.244)-Q(.22801)
assert 160/F(a)+F(750000*100*100,N*N)+750000*u*u/(2*p)<Q(.000415)
assert (Q(.148)+2*h)/(1-Q(1.001)*u)<Q(.149)*(1-u*u/6)
for r,m,t,M in [(1,mt,1.351,Q(.0774)),(Q(1.25),ms,1.16,Q(.1156))]:
    assert (r-u)**2+(1-u)**2-2*(r+u)*(1+u)*c(t)>Q(1.25001)**2
    assert m*(1+u)**4<M
assert (1-u)**2*2-2*(1+u)**2*c(.272)>Q(.27001)**2
assert 2*(Q(1.001)+3*Q(.98)*(Q(.148)+Q(.64)))/151+4*al+Q(.001)<Q(.046)
assert Q(.42)*(2*Q(.87)+Q(.98))+Q(.585)*Q(.271)+Q(.046)<Q(1.35)
assert Q(.42)*(2*Q(.87)+3*Q(.98))+Q(.585)*Q(.271)+Q(.046)<Q(2.18)
assert Q(.585)*(Q(.12)+2*Q(.98)+Q(1.15))+Q(.001)<Q(1.9)
assert Q(.585)*(Q(.12)+2*Q(.98)+3*Q(1.15))+Q(.001)<Q(3.24)
target=Q(27.6)
for v in [a,524288]:
    x=Q(.1737)*v*v/(p*N)
    for M,C0,q0,e in [(Q(.0774),Q(.1096),2,max(Q(1.35),Q(.42)*(Q(.98)+Q(4.5)*x)+Q(.585)*Q(.271)+Q(.046))),
                     (Q(.1156),Q(.137),Q(2.34),max(Q(1.90),Q(.585)*(Q(1.27)+Q(4.5)*x)+Q(.001)))]:
        z=(e+(2*M+Q(.00026)+Q(.004)*Q(.14))/(C0-Q(q0)/a))/C0
        print("small",v,hi(x),hi(e),hi(z*a/v))
        assert z*a<target*v
for M,C0,q0,e in [(Q(.0774),Q(.1096),2,Q(2.18)),(Q(.1156),Q(.137),Q(2.34),Q(3.24))]:
    z=(e+(2*M+Q(.00026)+Q(.004)*Q(.14))/(C0-Q(q0)/a))/C0
    print("large",hi(z*a/524288))
    assert z*a<target*524288
var=(13*(14+5*al)+280*(3+5*al))*(2*Q(.783)+F(220,a))+300*P*Q(.783)+F(4500,a)
assert var<2400 and Q(27.6)*Q(.783)<Q(21.62)
g=14*Q(21.62)*(1+30*h)**29+Q(.74)**14*2450/Q(.52)
assert g<378 and (1+30*h)*g+Q(27.6)*Q(.435)<392
paid=P*Q(5.79)*Q(1.7)*Q(5.01)*Q(.475)*392/a
assert paid<Q(.074) and Q(5.79)*Q(.318)*(2+30*h)*392<1450
assert 4*P*24*1450/a<2
disc=Q(2.836132)*(Q(.475)*target*Q(2.001)*Q(.318)+12*Q(.000060)*1450)
main=(22*Q(.969)*target+32*disc)/(Q(.00422)*a)
assert main<Q(.868)
for z,w in [(Q(.00422),Q(.95)),(Q(.00499),Q(.59))]:
    ratio=Q(.912)*Q(.00422)/z+(Q(.074)+F(1,a*a))/w+Q(1e-8)
    print("reverse transfer, disk, main, total",hi(g),hi(disc),hi(main),hi(ratio))
    assert ratio<Q(.991)
assert F(1,2)*2500-1>500 and 2500**3<N
print("reverse checks completed")
