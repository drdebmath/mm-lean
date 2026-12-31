# For 3 robots on an n-ring, no multiplicity detection, RR: find a simple rule + injective start
# such that every RR order and every orientation choice gathers.
import itertools, sys
def view(c,p,o,n):
    occ=set(c)
    return tuple(1 if (p+o*z)%n in occ else 0 for z in range(n))
def rule_near(v,n):
    # move toward the nearest occupied node (other than own), prefer fwd on tie? -> return candidates
    # candidate rule: if v[1] and not v[-1]: fwd; if v[-1] and not v[1]: bwd; if both: stay;
    # else nearest occupied distance d: fwd if v[d] and not v[-d]; bwd if v[-d] and not v[d]; tie -> fwd
    if v[1] and v[n-1]: return 0
    if v[1]: return 1
    if v[n-1]: return -1
    for d in range(2,n//2+1):
        a,b=v[d],v[(n-d)%n]
        if a and not b: return 1
        if b and not a: return -1
        if a and b: return 1
    return 0
def solves(n,start,rule,T=60):
    for perm in itertools.permutations(range(3)):
        # states: set of configs at time t
        S={tuple(start)}
        for t in range(T):
            j=perm[t%3]
            S2=set()
            for c in S:
                for o in (1,-1):
                    m=rule(view(c,c[j],o,n),n)
                    c2=list(c); c2[j]=(c[j]+o*m)%n; S2.add(tuple(c2))
            S=S2
        if not all(len(set(c))==1 for c in S): return False
    return True
for n in range(5,9):
    for s in itertools.combinations(range(n),3):
        if s[0]!=0: continue
        if solves(n,s,rule_near): print("near",n,s)

def first(n,start,rule):
    worst=0
    for perm in itertools.permutations(range(3)):
        S={tuple(start)}; t=0
        while not all(len(set(c))==1 for c in S):
            j=perm[t%3]; S2=set()
            for c in S:
                for o in (1,-1):
                    m=rule(view(c,c[j],o,n),n); c2=list(c); c2[j]=(c[j]+o*m)%n; S2.add(tuple(c2))
            S=S2; t+=1
        worst=max(worst,t); print(perm,t,len(S))
    return worst
print(first(6,(0,2,4),rule_near))
