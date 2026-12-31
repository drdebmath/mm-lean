"""Randomised check of Lemma S (shared scan at a sink centre c), abstract level.

State at c: pointer P (all ports < P are 'done'), the crew (unsettled agents at c).
Ports 1..H of c lead to distinct nodes. Each node is: free, PERM (a member of some
sink: never moves again), or LIVE (a node of a non-sink DFS tree).
Each block: the crew probes the next b = max(1, crew//2) ports from P that are not yet
resolved. Outcome per probed port:
  free -> a crew member settles (becomes PERM, owned by c);
  PERM -> skipped for good;
  LIVE -> meeting: scanning of that port is retried after the meeting is resolved; we
          model resolution adversarially as: after a random delay the LIVE node becomes
          free and its DFS's d robots join the crew (they collapse into the sink).
The adversary also adds PERM nodes anywhere (other sinks settling) and new LIVE nodes
anywhere, subject to: total agents = k, so (#PERM + #LIVE + #crew + #elsewhere) <= k at
every instant. Asserted: P <= H + 1 with H = 2k after every block (ports suffice);
at the end P - 1 <= #PERM <= k; blocks <= 3k + 10*meetings + 5. Printed: max blocks/k.
Not modelled: races between a free probe and a real DFS entering the node (E5a of the
review), head groups of real DFSs on empty KKMS nodes (E6), one-meeting-at-a-time (E2).
"""
import random

def run(k, seed):
    rnd = random.Random(seed)
    H = 2 * k
    state = {}            # port -> 'PERM' | ('LIVE', d)
    budget = k            # agents not yet placed anywhere near c (adversary pool)
    crew = rnd.randint(1, max(1, k // 3)); budget -= crew
    P, settled, perm_skips, meetings, blocks = 1, 0, 0, 0, 0
    pending = {}          # port -> rounds until resolution
    while crew > 0:
        # adversary moves
        if budget > 0 and rnd.random() < 0.3:
            p = rnd.randint(1, H)
            if p not in state:
                if rnd.random() < 0.5:
                    state[p] = 'PERM'; budget -= 1
                else:
                    d = rnd.randint(1, budget); state[p] = ('LIVE', d); budget -= d
        b = max(1, crew // 2); blocks += 1
        q, probed = P, 0
        while probed < b and q <= H:
            s = state.get(q)
            if q in pending:
                pending[q] -= 1
                if pending[q] <= 0:
                    d = state[q][1]; del state[q]; del pending[q]; crew += d
                q += 1; probed += 1; continue
            if s is None:
                if crew > 0:
                    state[q] = 'PERM'; crew -= 1; settled += 1
                probed += 1
            elif s == 'PERM':
                probed += 1
            else:
                pending[q] = rnd.randint(1, 5); meetings += 1; probed += 1
            q += 1
        # advance pointer over resolved ports only
        while P <= H and P not in pending and state.get(P) == 'PERM':
            if P <= H: pass
            P += 1
        assert P <= H + 1, "ran out of ports"
        if q > H and crew > 0 and not pending:
            raise AssertionError("no free port among 1..H")
    perm_total = sum(1 for v in state.values() if v == 'PERM')
    assert P - 1 <= perm_total <= k + 0, (P, perm_total)
    assert blocks <= 3 * k + 10 * meetings + 5, (blocks, k, meetings)
    return P - 1, settled, meetings, blocks

if __name__ == "__main__":
    worst = 0
    for k in (2, 3, 5, 10, 40, 200):
        for seed in range(300):
            P, s, m, b = run(k, seed)
            worst = max(worst, b / k)
    print("all runs OK; max blocks/k =", round(worst, 2))
