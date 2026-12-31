# Referee report: `proof/trees-known-n-every-n-closure.md` (Theorem A, `Omega(log log n)` for every large `n`)

Referee: independent agent, 22 October 2026. Scripts: `search/trees-every-n/review/`
(`pumpcheck.c`, `endtoend.py`, `arith.py`). Total CPU time about 3 minutes on one core.
The report under review was not edited.

## 0. Verdict

**Theorem A and Corollary B are correct.** I found no mathematical error in the new step
(Lemma P) or in how it is put together with the inherited unfolding lemma (Lemma 3 of
`proof/trees-known-n.md`). The conclusion stands: a robot with `K` states is not correct at any
size `n >= N*_K`, and `N*_K <= 2^{20K}`. Hence `K(n) > (log2 n)/20` for every `n >= 2^{20}`, so
`Omega(log log n)` bits are needed for exploration with stop on trees of maximum degree 3 when
`n` is known exactly. The remaining risk is the one the report names: Lemma 3, which has been
refereed but not peer reviewed or formalised. My confidence in Theorem A given Lemma 3 is about
97%. Overall it is about 90%, the same as the report's.

There are four small corrections (R1–R4) and two remarks on wording (R5–R6). None of them
affects the result.

| Claim | Verdict |
|---|---|
| Lemma P (corridor pumping), statement and proof | **VERIFIED.** Checked line by line, and by an independent exhaustive check for `K <= 3` (1,259,712 robots). |
| The robot halts on `T_L` from `w0` | **VERIFIED.** It follows from the definition of correctness at size `n`. |
| `T_{L'}` meets the hypotheses of Lemma 3 / Corollary 0 | **VERIFIED.** It is `16K`-deep and coloured, `w0` is a leaf of it, and the E1 bad case does not occur. |
| The size bound `2K\|T_{L'}\| + K^2 D + 4 <= N*_K <= n` | **VERIFIED.** |
| Theorem A | **VERIFIED.** |
| Corollary B: `N*_K <= 2^{20K}`, `K(n) > (log2 n)/20`, and the bit bound | **VERIFIED.** Checked exactly for `K <= 200`, and the analytic argument is correct. |
| 4.3: (H) holds; (S) is true vacuously | **VERIFIED, with an off-by-one (R1) and a missing range remark (R2).** |
| 4.3: `n` known up to a constant factor | **VERIFIED** (trivial). |
| Literature | **Acceptable, with one citation error (R3).** Lemma P is a classical unary 2DFA fact (R4), which does not affect novelty. |

## 1. Lemma P, step by step

**Model and ports.** The lower-bound argument picks the tree *and* its port numbering, since
correctness at size `n` quantifies over all port numberings. So fixing the convention on the path
(port 0 towards `ell`, port 1 towards the tip) is legitimate. The question "what if the ports at
path nodes differ" does not arise: the adversary is us. The robot does see the degree, as the
input to `delta`.

The maps in the proof are right:
- forward arrival at an inner path node gives `delta(q,0,2)`;
- backward arrival gives `delta(q,1,2)`, including the arrival at `v_{L-1}` from the tip;
- arrival at the tip gives `delta(q,0,1)`;
- arrival at `ell` gives `delta(q,p_ell,deg ell)`.

At `v_i` the exit is `lambda(q) mod 2`, and at the tip it is port 0. None of these depends on
`L`.

**Turning around inside the path.** This is covered. Inside the corridor the state evolves by
the single map `sigma` whichever way the robot moves, so a walk that reverses in the middle is
just the free walk with a non-monotone `d_t`.

**Halting inside the path.** This is covered by the case `rho < infinity` (forward phase) and its
mirror image (tip phase). If `rho < infinity` then `rho <= K-1`, so the robot stays at least
`L-1-(K-1) >= 2` positions away from the far end. The lemma only needs the halting *status*,
which is the same for `L` and `L'`. The stronger statement, that the halt position is periodic
when measured from `ell` before the first tip visit and from the tip after it, is also true and
was confirmed by my checker.

**(F1) and (F2).** Both are correct.
- (F1) follows from `d_{mu+jp+r} = d_{mu+r} + j Delta`.
- (F2) needs `T(h) >= mu`, which holds since `h > M+` forces `T(h) > mu+p`. The converse
  direction, `t' - p >= T(h)`, is right.
- So the state before the robot first reaches level `h` depends only on `h mod Delta`. Since
  `0 < |Delta| <= p <= K`, `Delta` divides `Lambda_K`. The case `Delta = 0` is treated
  separately, under (F1).

**Threshold.** Every case uses only `L-1 > K >= |M+|, |M-|`, that is, `L >= K+2`.
- Forward phase, `Delta <= 0`: the maximum position is `1+M+ <= K+1 <= L-1`, so the robot never
  reaches the tip.
- Tip phase, `Delta >= 0`: the minimum position is `L-1+M- >= L-1-K >= 1`, so the robot never
  reaches `ell`.

The four forward cases and their mirror images in the tip phase are exhaustive.

**Tip iterations.** The return map `g` acts on non-final tip states. Within `K` returns there is
either an exit, a halt or a repeated tip state, and a repeated tip state means a deterministic
cycle. The exit state depends on `L` only through `(L-1) mod Delta` (forward) and
`(L-1) mod |Delta'|` (tip phase), so only through `L mod Lambda_K`.

**Gluing the runs.** The run alternates between stretches in `C` and excursions into the
corridor. The excursion outcome is a function of the exit state at `ell`, so induction gives
identical behaviour on `C`. The statement "same order and same states" holds, with different
timing. **Correct.**

## 2. The assembly (Theorem A)

- **The robot halts on `T_L` from `w0`.** Correctness at size `n` means that on every `n`-node
  tree, with every port numbering and from every start node, the robot visits all nodes and then
  stops. `T_L` with the chosen ports is such a tree, and `|T_L| = b_K + L = n`. Since
  `n >= N*_K >> b_K + K + 2`, we have `L >= K+2`. Only halting is used. **Correct.**
- **Choice of `L'`.** `L' in [K+2, K+1+Lambda_K]` with `L' = L mod Lambda_K`. Lemma P applies
  with `C = B`, `ell` a leaf of `B`, `p_ell = 1` and start `x = w0 != ell`. **Correct.**
- **The hypotheses of Lemma 3 for `T_{L'}`:**
  - *`16K`-deep:* nodes at distance `< 16K` from `c` are internal nodes of the ball. `ell` and
    the path lie at distance `>= 16K`.
  - *Coloured:* the only edges with two degree-3 ends are internal edges of `B`, where
    port = colour.
  - *`w0` is a leaf:* it is a ball leaf other than `ell`.
  - *E1:* the degree-2 terminals are `ell` (one internal neighbour) and `v_1, ..., v_{L'-1}`
    (none), so the bad case of E1 (two internal neighbours with the same colour) cannot occur.
    Choosing reduced colour words on the path, as in 4.4, makes the embedding injective, and
    every path word extends the word of `ell`, so `T ∩ beta_j = T_j`. The referee's fix (b)
    covers it anyway.
  - *Path nodes inside a plug:* the path is part of the plug `T_{j}`. Its nodes are terminals at
    depth `> 16K` and are copied with their ports. Walks along the path are excursions of length
    1 between terminals of one principal subtree, so they belong to short trips, and (C3) is
    unaffected.
  - *The failing tree:* the start node `gamma_0(w0) = w0` keeps degree 1 in `T''`. The run halts
    there with unvisited nodes, which contradicts correctness from that start.

  **Correct.**
- **Sizes.** `|T_{L'}| = b_K + L' <= m_K`, so `2K|T_{L'}| + K^2 D + 4 <= N*_K <= n`. **Correct.**
- **Robots with fewer than `K` states.** These are covered by padding with unreachable states,
  or because `N*_K` is increasing in `K`. Corollary B needs this implicitly, and it holds.

## 3. Arithmetic (`arith.py`)

- `Lambda_K <= 3^K` (Hanson 1972), `D <= 16K + 3^K` and `N*_K <= 2^{20K}` hold for every
  `K <= 200`, checked exactly with integers.
- `N*_1 = 393,238`, as stated.
- The analytic proof is right: `12K <= 2^{4K}`, and the cubic term grows by a factor of at
  most 24 per step.
- Corollary B: put `K = floor((log2 n)/20) >= 1`. Then `n >= 2^{20K} >= N*_K`, so
  `K(n) >= K+1 > (log2 n)/20`, and `ceil(log2 K(n)) > log2 log2 n - 4.322`. The report's
  `-4.33` is a valid, slightly weaker bound.

## 4. Independent computer checks

1. **`pumpcheck.c`.** I wrote this from scratch, without reading `pump.py`'s logic. It is a
   generic port-graph simulator on `ell, v_1, ..., v_L`: the state is updated by
   `delta(q, entry, deg)`, with the entry port computed from the adjacency. It compares the
   excursion outcome (the exit state at `ell`, halt, or loop) for `L` and `L + Lambda_K`, with
   `L >= K+2`, over `L in [K+2, K+2+3 Lambda_K)`, and it also compares the halt position.

   | `K` | robots | how chosen | outcome violations |
   |---|---|---|---|
   | 1 | 4 | exhaustive | 0 |
   | 2 | 1,024 | exhaustive | 0 |
   | 3 | 1,259,712 | exhaustive (all parities of `lambda`, all `delta(.,0,2)`, `delta(.,1,2)`, `delta(.,0,1)`, all final sets) | 0 |
   | 4 | 300,000 | random | 0 |
   | 4 | 100,000 | random permutation robots (long orbits) | 0 |
   | 5 | 100,000 | random | 0 |
   | 5 | 20,000 | random permutation robots | 0 |
   | 6 | 4,000 | random | 0 |
   | 6 | 3,000 | random permutation robots | 0 |
   | 7 | 200 | random | 0 |
   | 7 | 200 | random permutation robots | 0 |

   There were also **0** halt-position violations in every run.
   - *Sensitivity check:* with a wrong period (`Lambda = 3` for `K = 3`, `Lambda = 4` for
     `K = 4`) the checker finds 2,637 and 780 violations, so it can detect failures.
   - *Threshold:* the largest `L` at which periodicity fails is exactly `K` for `K <= 3`
     (exhaustive), and at most `K` in the random samples. So `K+1` would suffice empirically,
     which agrees with the report's remark.
2. **`endtoend.py`.** This runs whole trees. The core is either a ball of radius 1–3 in `Gamma`
   with the ports of Section 3, or a random tree with random ports, with `p_ell` at either end of
   `ell`'s port list. The robot is a random Moore robot with `K = 1..6` states and
   `lambda in 0..5`. The script compares the halting status *and the full sequence of
   (core node, state) pairs* for `L0`, `L0 + Lambda_K` and `L0 + 2 Lambda_K`.
   - 60,000 instances: 16,434 halting, 5,217 that reach the tip, 603 that reach the tip and then
     halt.
   - **0 violations.**

## 5. Errors, gaps and fixes

- **R1 (4.3, first bullet; off by one).** "fewer than `m_K + 1 <= s_0` nodes" is false at
  `n = N*_K`: there `s_0 = floor((n - K^2 D - 4)/(2K)) = m_K` exactly (verified for `K <= 3`).
  - *Fix:* write "with at most `m_K <= s_0` nodes", which is what (H) needs.
- **R2 (4.3; the range of `n`).** (H) and (S) of the every-n report are stated for `n >= N_K`,
  with `N_K = 6K 2^{16K} + K^2(16K + 3^K) + 4`, while Theorem A is proved for `n >= N*_K`.
  `arith.py` checks that `N*_K <= N_K` for every `K <= 200` (`N*_1 = 393,238`,
  `N_1 = 393,239`), and it also follows analytically from `D < 16K + Lambda_K` and
  `3^K >= (1 + 2/K) Lambda_K + 1`. So the claim holds.
  - *Fix:* state `N*_K <= N_K` explicitly in 4.3.
- **R3 (Section 2; citation).** Geffert, Mereghetti and Pighizzini, "Converting two-way
  nondeterministic unary automata into simpler automata", appeared in **Theoretical Computer
  Science 295 (2003) 189–203** (MFCS 2001), not in *Information and Computation*. Chrobak 1986
  (TCS 47) is about *one-way* unary NFAs.
  - *Fix:* correct the venue, and cite for two-way deterministic periodicity Mereghetti and
    Pighizzini, SIAM J. Comput. 30 (2001), and Kunc and Okhotin, DLT 2011 (LNCS 6795,
    pp. 324–336), which describes exactly the periodicity of unary 2DFA behaviour.
- **R4 (Section 2; Lemma P is classical in substance).** The excursion function is the behaviour
  of a `K`-state 2DFA on the unary word of length `L` between two endmarkers. Here `ell` plays
  the left endmarker, and leaving through it is "returning to the left endmarker". That such a
  behaviour is ultimately periodic, with period dividing `lcm(1..K)`, is standard for unary
  2DFAs (Kunc–Okhotin give the exact form). The self-contained proof is welcome and correct.
  - *Fix:* say that Lemma P is a known type of result, and that the new part is applying it to
    tree exploration with known `n`. Novelty of Theorem A is unaffected.
- **R5 (4.1, forward phase; cosmetic).** The interval "`[1-K+1, K]`" would read better as
  `[2-K, K]`. Also, "`rho < mu + p`" should say that the first final state occurs before the
  first repeated state.
- **R6 (4.4; wording).** The sentence "the rest of the proof of Lemma 3 uses only these facts"
  should also mention that path nodes are terminals at depth `> 16K`, and so lie inside the plug
  and are never on a corridor. Section 2 above checks this.

There are no other gaps. In particular, these are fine:
- The every-start correctness notion is used only from one leaf, so the result holds for weaker
  notions of correctness.
- The Moore convention with start port 0 is harmless, because the start node is a leaf in every
  tree used.
- The "constant factor" extension is immediate: a robot correct on `[N/c, N]` is correct at size
  `N`.

## 6. Literature check (referee)

I searched for exploration with stop on trees for an agent that knows `n`. The searches returned:
- Diks et al. 2004 (`Omega(log log log n)` for stop, `n` unknown);
- Ambühl et al. TALG 2011 (`O(log n)`);
- Cohen et al. (label-guided exploration);
- Bojko et al., *Tree exploration in dual-memory model* (arXiv 2112.13449, MFCS 2022);
- the collaborative-exploration lower bounds (arXiv 1610.01753).

None of them treats exploration with stop when `n` is known, and none improves
`Omega(log log log n)` for stop. On unary two-way automata, the references in R3 and R4 were
confirmed (bibliographic records and abstracts only).

**Verdict:** I found nothing that anticipates Theorem A. Confidence about 85%, as in the report.

**Not accessed:** the full texts of Kunc–Okhotin and Geffert–Mereghetti–Pighizzini (behind
paywalls), and Google Scholar "cited by" lists.

## 7. What remains open

These are unchanged from the report:
- the gap between `Omega(log log n)` and `O(log n)`;
- the extension to maximum degree `Delta > 3`, which has not been written out;
- a Lean formalisation of Lemma P, which I recommend: it is elementary and its exhaustive check
  above is a good test oracle.
