# Rigorous checks (python-flint ball arithmetic) of every numerical constant in the proof outside verify_arb.cpp.
from flint import arb, ctx
ctx.prec=128
c=arb(908)/1000; need=arb(695)/100000
def ok(cond,name):
    assert cond, name; print("ok ", name)
pi=arb.pi(); sq=(2/pi).sqrt()
# Prop 4, h<=9s:  1-c-c*beta/3 >= 0.0133 > 0.00695*7/4  (beta<=0.26)
ok(1-c-c*arb(26)/100/3 > arb(133)/10000 and arb(133)/10000 > need*arb(7)/4,"tilt bracket .0133 > .01216")
# Prop 4, h>=9s: constant .7245 >= c*sqrt(2/pi); v>=.9202 branch
ok(arb(7245)/10000 > c*sq,".7245 >= .908 sqrt(2/pi)")
ok(arb(9202)/10000-c > need*arb(7)/4,".9202-.908 > .00695*7/4")
# sup_{0<v<=.9202} -log(1-v)(.7245 e^-v + .00695)/(.092 v) < 9, by monotone bracketing on a grid
N=20000; V=arb(9202)/10000; worst=arb(0)
L=lambda v:-(1-v).log(); g=lambda v:arb(7245)/10000*(-v).exp()+need
for i in range(N):
    v0=V*i/N; v1=V*(i+1)/N
    # -log(1-v)/v is increasing; g decreasing
    r=(L(v1)/v1)*g(v0)/(arb(92)/1000)
    worst=max(worst.upper(),r.upper()) if i else r.upper()
ok(worst<9,"large-X supremum %s < 9"%worst.str(5))
# Section 6
ok(1-(-arb(242)/100).exp()>c,"s>2.2: 1-e^{-s^2/2} > .908")
Phi=lambda x:(1+(x/arb(2).sqrt()).erf())/2
ok(2*Phi(arb(7)/4)-1-arb(11)/100*arb(22)/10/30>c,"7/4<=s<=2.2 branch")
p=(arb(180)/1764-1+(-arb(5)).exp()).exp(); ok(p<arb(4102)/10000,"Pr(l_W<6 eta) < .4102 (%s)"%p.str(6))
mix=arb(4102)/10000*arb(30)/100+arb(5898)/10000*arb(13)/100; ok(mix<arb(1998)/10000,"mean word change < .1998 eta")
ok(need-(arb(11)/100+c*arb(1998)/10000)/42>0,"hypothesis (a) final margin %s"%(need-(arb(11)/100+c*arb(1998)/10000)/42).str(4))
ok(need-arb(1091)/10000*(1+c)/30>0,"hypothesis (b) final margin %s"%(need-arb(1091)/10000*(1+c)/30).str(4))
# Section 1 remark: 9/14 and 2/3 limits of D/H_lab (exact multinomial count)
from fractions import Fraction as F
from itertools import product
for n,lim in [(3,F(9,14)),(2,F(2,3))]:
    E=F(0)
    for w in product(range(n),repeat=n):
        m=max(w.count(0),w.count(1)); E+=F(m,n**n)
    ok(1/E==lim,"t->0 limit of D/H_lab for n=%d is %s"%(n,lim))
