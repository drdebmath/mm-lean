import sympy as sp, json
from sympy import Rational as Rt, binomial, ilcm
from functools import reduce
s,p,r,x,y=sp.symbols('s p r x y')
sig=1+s
tau0=p+p*s+(2-p)*s**2
b=p+2*s+(4-2*p)*s**2
Q=p**2+(4*p-p**2)*s+(8-4*p)*s**2
a0=2*s*(p-1+(2-p)*s)
L=Q**2+r**2*(1-s)*sig*tau0**2
Rr=Q*a0+2*(1-s)*r*tau0*b
def bern_coeffs(P, n, m):
    poly=sp.Poly(P,x,y)
    a=[[Rt(0)]*(m+1) for _ in range(n+1)]
    for (i,j),c in poly.terms(): a[i][j]=c
    c=[[Rt(0)]*(m+1) for _ in range(n+1)]
    for k in range(n+1):
        for l in range(m+1):
            c[k][l]=sum(a[i][j]*binomial(n-i,k-i)*binomial(m-j,l-j) for i in range(k+1) for j in range(l+1) if a[i][j]!=0)
    return c
def pw(v,e):
    if e==0: return None
    if e==1: return v
    return f"{v} ^ {e}"
out=[]
cases=[('I',p,0,1,s*(1-s)),('II',p-s,0,Rt(1,2),s*(1-s)),('III',sp.Integer(1),Rt(1,2),1,(1-s))]
for name,rr,lo,hi,fac in cases:
    P=sp.expand((Q*sig*Rr**2-L**2).subs(r,rr))
    big=sp.cancel(P/fac)
    assert sp.expand(big*fac-P)==0
    Pxy=sp.expand(big.subs({s:lo+(hi-lo)*x, p:Rt(3,2)+y/10}))
    n=sp.Poly(Pxy,x).degree(); m=sp.Poly(Pxy,y).degree()
    c=bern_coeffs(Pxy,n,m)
    den=reduce(ilcm,[v.q for row in c for v in row])
    assert all(v>0 for row in c for v in row)
    lines=[]
    rows=[]
    for i in range(n+1):
        terms=[]
        for j in range(m+1):
            fs=[str(int(c[i][j]*den))]+[t for t in [pw('Y',j),pw("Y'",m-j)] if t]
            terms.append(" * ".join(fs))
        lines.append(f"/-- Row {i} of the Bernstein form of case {name}. -/")
        lines.append(f"def bern{name}_{i} (Y Y' : ℝ) : ℝ :=")
        lines.append("  "+"\n  + ".join(terms))
        lines.append("")
        rows.append(" * ".join([t for t in [pw('X',i),pw("X'",n-i)] if t]+[f"bern{name}_{i} Y Y'"]))
    lines.append(f"/-- The cofactor of case {name} in the Bernstein basis (scaled by `{den}`). -/")
    lines.append(f"def bern{name} (X X' Y Y' : ℝ) : ℝ :=")
    lines.append("  "+"\n  + ".join(rows))
    lines.append("")
    unf=" ".join([f"bern{name}"]+[f"bern{name}_{i}" for i in range(n+1)])
    out.append((name,str(den),n,m,"\n".join(lines),unf))
json.dump(out,open('gen.json','w'))
