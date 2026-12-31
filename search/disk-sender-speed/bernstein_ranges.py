"""Bernstein coefficients of the three cofactors on several ranges of s and p = pi/2.
All must be positive (neg 0)."""
import sympy as sp, pickle
from sympy import Rational as Rt, binomial
s,p,x,y=sp.symbols('s p x y')
# cofactors, recomputed (no pickle)
r=sp.symbols('r')
sig=1+s
tau0=p+p*s+(2-p)*s**2
b=p+2*s+(4-2*p)*s**2
Q=p**2+(4*p-p**2)*s+(8-4*p)*s**2
a0=2*s*(p-1+(2-p)*s)
L=Q**2+r**2*(1-s)*sig*tau0**2
Rr=Q*a0+2*(1-s)*r*tau0*b
out={}
for name,rr,fac in [('I',p,s*(1-s)),('II',p-s,s*(1-s)),('III',sp.Integer(1),(1-s))]:
    P=sp.expand((Q*sig*Rr**2-L**2).subs(r,rr))
    big=sp.cancel(P/fac); assert sp.expand(big*fac-P)==0
    out[name]=(1,big)
def bern_coeffs(P, n, m):
    # P polynomial in x,y of degree <= (n,m); return Bernstein coefficient matrix c[i][j] so that
    # P = sum c[i][j] x^i (1-x)^(n-i) y^j (1-y)^(m-j)   (binomials absorbed)
    poly=sp.Poly(P,x,y)
    a=[[Rt(0)]*(m+1) for _ in range(n+1)]
    for (i,j),c in poly.terms():
        a[i][j]=c
    # x^i = x^i (x+(1-x))^(n-i) = sum_k C(n-i,k-i) x^k (1-x)^(n-k)
    c=[[Rt(0)]*(m+1) for _ in range(n+1)]
    for k in range(n+1):
        for l in range(m+1):
            tot=Rt(0)
            for i in range(k+1):
                for j in range(l+1):
                    if a[i][j]!=0:
                        tot+=a[i][j]*binomial(n-i,k-i)*binomial(m-j,l-j)
            c[k][l]=tot
    return c
def test(name, lo, hi, p0, dl, extra=0):
    big=out[name][1]
    P=sp.expand(big.subs({s:lo+(hi-lo)*x, p:p0+dl*y}))
    n=sp.Poly(P,x).degree()+extra; m=sp.Poly(P,y).degree()
    c=bern_coeffs(P,n,m)
    mn=min(min(row) for row in c)
    neg=sum(1 for row in c for v in row if v<0)
    print(name,lo,hi,'deg',n,m,'min',float(mn),'neg',neg)
    return c

for p0,p1 in [(Rt(3,2),Rt(8,5)),(Rt(157,100),Rt(63,40))]:
    print('p in',p0,p1)
    for sp_ in [Rt(1,2),Rt(3,5)]:
        test('I',0,1,p0,p1-p0)
        test('II',0,sp_,p0,p1-p0)
        test('III',sp_,1,p0,p1-p0)
