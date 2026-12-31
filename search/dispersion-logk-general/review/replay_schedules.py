"""Referee replay of the probing-schedule claims (independent of check_cover.py).

Presence sets P (instants at which the prober is at the probed node u, instant 0 = at w).
Model A (periodic): oscillator at u at all t with (t+phase) mod L in R, L <= Lmax.
Model B (window, KKMS-style wording "visited once in every 6 consecutive rounds"):
  any visit set V with consecutive gaps <= 6 (and a visit in the first 6 instants).
  A single bouncer cannot be robust in Model B unless P contains 6 consecutive instants;
  we search for an explicit evading V by DP over the instants 0..T.
"""
from itertools import combinations

def bounce(n_first, wait, n_second):
    P, t = [], 1
    for _ in range(n_first): P.append(t); t += 2
    t += wait
    for _ in range(n_second): P.append(t); t += 2
    return set(P), t

def periodic_misses(P, Lset):
    out = []
    for L in Lset:
        for s in range(1, L + 1):
            for R in combinations(range(L), s):
                for ph in range(L):
                    if not any((t + ph) % L in R for t in P):
                        out.append((L, R, ph))
    return out

def window_evader(P, T, W=6):
    # reach[t] = predecessor of a visit at t (t not in P) with all gaps <= W, first visit < W
    prev = {}
    for t in range(0, T + W + 1):
        if t in P: continue
        if t < W: prev[t] = None; continue
        for s in range(t - W, t):
            if s in prev: prev[t] = s; break
    ends = [t for t in prev if t > T]
    if not ends: return None
    t, V = ends[0], []
    while t is not None: V.append(t); t = prev[t]
    return sorted(V)

if __name__ == "__main__":
    pair = set(range(1, 8))
    lone6, T6 = bounce(6, 1, 6)
    lone3, T3 = bounce(3, 1, 3)
    for name, P, T in [("pair", pair, 8), ("lone 6+wait+6", lone6, T6), ("lone 3+wait+3", lone3, T3)]:
        m_all = periodic_misses(P, range(1, 7))
        m_even = periodic_misses(P, (2, 4, 6))
        print(f"{name}: P={sorted(P)}")
        print(f"   periodic L<=6 misses: {len(m_all)}  (periods {sorted({m[0] for m in m_all})})")
        print(f"   periodic L in {{2,4,6}} misses: {len(m_even)}")
        print(f"   window-guarantee evader: {window_evader(P, T)}")

def window_evader_even(P, T, W=6):
    """Same, but consecutive visits differ by an EVEN gap (oscillator in a tree that never pauses)."""
    for start in range(0, W):
        if start in P: continue
        prev = {start: None}
        for t in range(start + 1, T + W + 1):
            if t in P: continue
            for s in range(t - W, t):
                if s in prev and (t - s) % 2 == 0: prev[t] = s; break
        ends = [t for t in prev if t > T]
        if ends:
            t, V = ends[0], []
            while t is not None: V.append(t); t = prev[t]
            return sorted(V)
    return None

if __name__ == "__main__":
    for name, P, T in [("lone 6+wait+6", bounce(6,1,6)[0], bounce(6,1,6)[1]), ("lone 3+wait+3", bounce(3,1,3)[0], bounce(3,1,3)[1]),
                       ("naive bouncer x12", set(range(1, 25, 2)), 25)]:
        print(f"{name}: even-gap window evader: {window_evader_even(P, T)}")
