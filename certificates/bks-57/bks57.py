"""Rational BKS bound 0.570025. All comparisons exact."""
from fractions import Fraction as Q
from math import comb,factorial
from functools import lru_cache
target=Q(151,200)
cap=Q(67,100);qcap=Q(103,100);lcap=Q(7,4)
# end of near lattice window
for T in [lcap,Q(199,100)]:
    assert 9*(4-T*T)>13*(8*target-3*T)**2
for v in [qcap,Q(4,3)]:
    assert (2-v*v) > (4*target-2*v)**2
assert target**2 >= Q(57,100)
assert Q(1,2)*(1-Q(3,256))**2+Q(1,8) > target**2
eps=Q(2,1000)
assert Q(9,16)*(1-eps)**2-Q(3,4)*eps+Q(3,128)>target**2
assert 3*Q(1,100)**2 < Q(2,1000)*Q(65,100)**4
beta=Q(9,5)
def num(a,branch):
    s=1-a*a
    v=branch*(qcap-a)**2*s
    U=3*s*s-2*v-a*a*s
    V=15*s**3-30*s*v+16*(qcap-a)**2*v-a*a*(3*s*s-2*v)
    return 2*beta**4*(a+beta)**2*(a-target)+2*beta**2*(a+beta)*U+(2*a+3*beta)*(beta**2*U-V)
def bern(degree,branch):
    # Ordinary power coefficients via Lagrange interpolation at 0,1,...,degree.
    f=lambda t:num(cap+t*(target-cap),branch)
    v=[Q(0)]*(degree+1)
    for k in range(degree+1):
        p=[f(k)]
        for j in range(degree+1):
            if j!=k:
                p=[(r-j*s)/(k-j) for r,s in zip([0]+p,p+[0])]
        v=[s+t for s,t in zip(p,v)]
    assert sum(a*(degree+1)**i for i,a in enumerate(v))==f(degree+1)
    return [sum(v[j]*comb(i,j)/comb(degree,j) for j in range(i+1)) for i in range(degree+1)]
for branch in range(2):
    coeff=bern(7,branch)
    print('Bernstein',branch,'lower floors ×1000',[int(v*1000//1) for v in coeff])
    assert min(coeff)>0
c=Q(797884,10**6)
assert c*c*355<226
@lru_cache(None)
def fp(v):
    u=-v/4+v**3/24-v**5/20
    assert 0<=v<=1 and u<=0
    r=c*sum(u**i/factorial(i) for i in range(6))
    assert r>0
    return Q(int(r*1000000),1000000)

def replay(al,ah,bl,bh,cut=0):
    if al+bl>qcap or bl>ah:return 0
    ah=min(ah,qcap-bl)
    bh=min(bh,ah,qcap-al)
    assert 1-ah*ah-2*bh*bh>=0
    A=fp(ah*ah);B=fp(bh*bh)
    C=fp(min(bh,(lcap-al-bl)/2)**2)
    D=fp(min(bh,lcap-al-2*bl)**2)
    # raw coefficient weights a²,b² are upper bounds, F(a) ≤ F(b) ≤ F(c) ≤ F(d)
    h1=ah*ah*A+bh*bh*B+(1-ah*ah-bh*bh)*C
    h2=ah*ah*A+2*bh*bh*B+(1-ah*ah-2*bh*bh)*D
    if min(h1,h2)>target:return 1
    t2=1-2*ah*bh
    assert t2>0
    G=fp(min(Q(1),max(bh,ah-bl)**2/t2))
    if t2*G*G>(2*target-al-bl)**2:return 1
    if cut>22:raise ValueError(al,ah,bl,bh,float(h1),float(h2))
    if ah-al>=bh-bl:
        m=(al+ah)/2
        return replay(al,m,bl,bh,cut+1)+replay(m,ah,bl,bh,cut+1)
    m=(bl+bh)/2
    return replay(al,ah,bl,m,cut+1)+replay(al,ah,m,bh,cut+1)
print("leaves", replay(Q(0),cap,Q(0),qcap/2))
