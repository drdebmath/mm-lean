"""An adaptive (block-history dependent) protocol beats the centre-tracking adversary (CTA)
in O(n) rounds, so CTA alone cannot give a super-linear bound for adaptive algorithms.

Agents (sigma = opposite; A's L = +1, B's L = -1), n even, initial gap g0 odd, distinct labels
m_A != m_B in [1, n/8]. Each agent sees only its own moved/blocked bits (under CTA with g odd
there are no single blocks: every block is a pin, seen by both).
Protocol (per agent, own frame):
  P1: go L until blocked; P2: go R until blocked, D := rounds spent moving in P2 (= (n-2)/2);
  P3: go R for m rounds then L until blocked; T3 := rounds in P3 until the block;
      other's label is smaller iff T3 - D == m ... (max(m_A, m_B) = T3 - D)
  P4: if my label is the smaller: go L forever, else go R forever.
"""
import sys

def agent_factory(m):
    st = {"phase": 1, "t": 0, "D": None, "T3": None, "dir": +1, "small": None}
    def step(blocked_last):
        # called at each round with whether the previous move failed; returns +1 (L) / -1 (R)
        ph = st["phase"]
        if ph == 1:
            if blocked_last:
                st["phase"], st["t"] = 2, 0
                return step(False)
            return +1
        if ph == 2:
            if blocked_last and st["t"] > 0:
                st["D"] = st["t"] - 1
                st["phase"], st["t"] = 3, 0
                return step(False)
            st["t"] += 1
            return -1
        if ph == 3:
            if blocked_last and st["t"] > m:
                T3 = st["t"] - 1
                mx = T3 - st["D"]
                st["small"] = (mx != m)
                st["phase"] = 4
                return step(False)
            st["t"] += 1
            return -1 if st["t"] <= m else +1
        return +1 if st["small"] else -1
    return step

def run(n, mA, mB, g0):
    A, B = agent_factory(mA), agent_factory(mB)
    pA, pB = 0, g0
    C2 = pA + pB
    bA = bB = False
    minA = maxA = pA; minB = maxB = pB
    for t in range(60 * n):
        xa, xb = A(bA), B(bB)
        a, b = xa, -xb
        g = pB - pA
        blockA = blockB = False
        if a == -b:
            if (g == 1 and a == +1) or (g == n - 1 and a == -1):
                blockA = blockB = True
            elif (g == 2 and a == +1) or (g == n - 2 and a == -1):
                c2 = pA + pB
                if abs(c2 + b - C2) <= abs(c2 + a - C2):
                    blockA = True
                else:
                    blockB = True
        if not blockA: pA += a
        if not blockB: pB += b
        C2 += a + b
        bA, bB = blockA, blockB
        assert (pA - pB) % n != 0 and 1 <= pB - pA <= n - 1
        minA, maxA = min(minA, pA), max(maxA, pA)
        minB, maxB = min(minB, pB), max(maxB, pB)
        if maxA - minA >= n and maxB - minB >= n:
            return t + 1
    return None

if __name__ == "__main__":
    for n in [16, 64, 256, 1024]:
        worst = 0
        M = max(2, n // 8)
        for mA in range(1, M + 1):
            for mB in range(1, M + 1):
                if mA == mB:
                    continue
                r = run(n, mA, mB, g0=n // 2 + 1 if (n // 2) % 2 == 0 else n // 2)
                assert r is not None, (n, mA, mB)
                worst = max(worst, r)
        print(f"n={n}: both agents loop under CTA by round {worst}  (= {worst/n:.2f} n)", flush=True)
