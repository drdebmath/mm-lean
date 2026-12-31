"""Exhaustive check of the probing schedules used at a sink centre / tree head.

A prober standing at w checks a neighbour u; detection = prober and an oscillating
settler at u at the same instant. Presence sets (instants, prober at w at instant 0):
  pair    : a at u at 1,3,5,7 ; b at 2,4,6                      (1..7 consecutive)
  wait7   : lone prober at a LOW u waits there 7 instants (1..7) -- referee's fix (E9)
  lone12  : 6 bounces, wait at w, 6 bounces: u at 1,3,..,11,14,..,24
  lone6   : 3 bounces, wait at w, 3 bounces: u at 1,3,5,8,10,12 (earlier report, 14 rounds)
Checks:
 (A) every periodic pattern of period L <= 6 (any residue set, any phase);
 (B) every visit sequence whose consecutive gaps are EVEN and <= 6 (a KKMS oscillator
     that never pauses walks a closed walk in a bipartite tree, so gaps are even);
 (C) every visit sequence with gaps <= 6 of ARBITRARY parity (an oscillator that
     starts, stops or pauses inside the window): only consecutive-presence schedules
     survive; an evader is printed for the others.
"""
from itertools import combinations

S = {
    "pair": set(range(1, 8)),
    "wait7": set(range(1, 8)),
    "lone12": set(range(1, 12, 2)) | set(range(14, 25, 2)),
    "lone6": {1, 3, 5, 8, 10, 12},
}

def periodic_misses(pres):
    m = 0
    for L in range(1, 7):
        for size in range(1, L + 1):
            for R in combinations(range(L), size):
                for ph in range(L):
                    if not any(((t + ph) % L) in R for t in pres):
                        m += 1
    return m

def evader(pres, gaps):
    """DFS for a visit sequence covering [0, max(pres)+7] with given allowed gaps
    (first visit at instant <= 6) that avoids every presence instant."""
    T = max(pres) + 7
    def go(t):
        if t > max(pres):
            return [t]
        for g in gaps:
            nt = t + g
            if nt not in pres:
                r = go(nt)
                if r: return [t] + r
        return None
    for s in range(0, 7):
        if s not in pres:
            r = go(s)
            if r: return r
    return None

if __name__ == "__main__":
    for name, pres in S.items():
        print(f"{name:7s} window={max(pres)+1:2d}  (A) periodic misses={periodic_misses(pres):2d}"
              f"  (B) even-gap evader={evader(pres, (2,4,6))}"
              f"  (C) any-gap evader={evader(pres, (1,2,3,4,5,6))}")
