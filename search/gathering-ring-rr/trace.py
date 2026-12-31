from gring import *
n,k=5,4; start=(0,0,1,3); perm=(0,2,1,3)
# find a non-gathering cycle by DFS
path=[]; onstack={}
def dfs(state):
    conf,ph=state
    if len(set(conf))==1: return None
    if state in onstack: return path[onstack[state]:]
    onstack[state]=len(path); path.append(state)
    j=perm[ph]; occ=frozenset(conf)
    for y in sorted(moves(occ,n,conf[j])):
        c2=list(conf); c2[j]=y
        r=dfs((tuple(c2),(ph+1)%k))
        if r: return r
    path.pop(); del onstack[state]
    return None
cyc=dfs((start,0))
for conf,ph in path:
    occ=frozenset(conf); t,_,_=task(occ,n)
    j=perm[ph]
    print(conf, "next robot", j, "at", conf[j], "task T%d"%t, "options", sorted(moves(occ,n,conf[j])))
print("cycle back to", cyc[0])
