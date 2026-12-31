"""Referee arithmetic for Theorem A / Corollary B of the closure report."""
from math import gcd
def lcm_upto(K):
    r=1
    for i in range(2,K+1): r=r*i//gcd(r,i)
    return r
ok=True
for K in range(1,201):
    Lam=lcm_upto(K); b=3*2**(16*K)-2
    D=-(-16*K//Lam)*Lam
    m=b+K+1+Lam
    Nst=2*K*m+K*K*D+4
    NK=6*K*2**(16*K)+K*K*(16*K+3**K)+4   # N_K of trees-known-n.md
    if not (Lam<=3**K and Nst<=2**(20*K) and D<=16*K+3**K): ok=False; print('FAIL',K)
    if K<=4: print(K,'Lam',Lam,'D',D,'N*',Nst,'N_K',NK,'N*<=N_K',Nst<=NK)
    s0=(Nst-K*K*D-4)//(2*K)
    if K<=3: print('   at n=N*: s0 =',s0,' m_K =',m,' m_K+1<=s0 ?',m+1<=s0)
print('Lam<=3^K, D<=16K+3^K and N*_K<=2^{20K} for K<=200:',ok)
bad=[K for K in range(1,201) if (lambda Lam,b,D: 2*K*(b+K+1+Lam)+K*K*D+4 > 6*K*2**(16*K)+K*K*(16*K+3**K)+4)(lcm_upto(K),3*2**(16*K)-2,-(-16*K//lcm_upto(K))*lcm_upto(K))]
print('K<=200 with N*_K > N_K (so (H) for N_K<=n<N*_K is not covered):', bad)
