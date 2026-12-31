import sympy as sp, pickle
s,p,r=sp.symbols('s p r')
sig=1+s
tau0=p+p*s+(2-p)*s**2
b=p+2*s+(4-2*p)*s**2
Q=p**2+(4*p-p**2)*s+(8-4*p)*s**2
a0=2*s*(p-1+(2-p)*s)
L=Q**2+r**2*(1-s)*sig*tau0**2
Rr=Q*a0+2*(1-s)*r*tau0*b
out={}
for name,rr in [('I',p),('II',p-s),('III',sp.Integer(1))]:
    P=sp.expand((Q*sig*Rr**2-L**2).subs(r,rr))
    fl=sp.factor_list(P)
    print(name, fl[0], [(g if sp.Poly(g,s).degree()<3 else ('big',sp.Poly(g,s).degree(),sp.Poly(g,p).degree()),m) for g,m in fl[1]])
    big=[g for g,m in fl[1] if sp.Poly(g,s).degree()>=3][0]
    out[name]=(fl[0],big)
    import numpy as np
    f=sp.lambdify((s,p),big)
    xs=np.linspace(0,1,11)
    print('  values at p=pi/2:',[float(f(x,np.pi/2)) for x in xs])
    print('  nterms',len(sp.Poly(big,s,p).terms()))
pickle.dump(out,open('big.pkl','wb'))
