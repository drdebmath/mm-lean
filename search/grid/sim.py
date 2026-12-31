"""Simulator/verifier for FSYNC, phi=1, no-chirality luminous robots on an m x n grid.
Algorithm = function rule(view) -> (new colour, dir index) evaluated on the CANONICAL view (so the rule table is a
function of the view up to the 8 symmetries).  The real move is frame(dir) for each frame realising the canonical
view; if these differ the adversary would choose: we report that as an error (we only accept deterministic algorithms)."""
from core import *
NAMES=['O','N','E','S','W']
OPP={1:3,3:1,2:4,4:2}
def run(rule, init, m, n, maxsteps=None, trace=False):
    conf=tuple(sorted(init)); dims=(m,n)
    visited={(r,c) for r,c,_ in conf}
    seen=set(); t=0
    maxsteps=maxsteps or 20*m*n+100
    views=set()
    while True:
        M=occ(conf); new=[]; enabled=False
        for (r,c,k) in conf:
            v,fr=canon(M,(r,c),k,dims)
            views.add(v)
            nk,d=rule(v)
            moves={f(OFF[d]) for f in fr}
            if len(moves)!=1: return ('AMBIGUOUS',t,(r,c,k),v,(nk,d))
            e=moves.pop()
            q=(r+e[0],c+e[1])
            if not(0<=q[0]<m and 0<=q[1]<n): return ('OFFGRID',t,(r,c,k),v)
            if nk!=k or d!=0: enabled=True
            new.append((q[0],q[1],nk))
        if trace: print(t,conf)
        if not enabled:
            return ('OK' if len(visited)==m*n else 'STOP-UNEXPLORED', t, len(visited), m*n, views)
        conf=tuple(sorted(new)); visited|={(r,c) for r,c,_ in conf}
        t+=1
        if conf in seen or t>maxsteps: return ('LOOP',t)
        seen.add(conf)
