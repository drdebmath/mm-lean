# Tree exploration with stop when `n` is known exactly: `Omega(log log n)` bits for every large `n`

**This file closes the gap left by `proof/trees-known-n-every-n.md` (Theorem 6, statement (S), and
hypothesis (H) of its Corollary 4.1).** It answers item 2 of Section 7 of `proof/trees-known-n.md`.

## 0. Status

**Solved (up to the inherited unfolding lemma). Refereed and accepted:
`proof/trees-known-n-every-n-closure-review.md`; its corrections R1–R6 are applied (Section 8).** For every `K >= 1` and every

```
n >= N*_K := 2K (b_K + K + 1 + Lambda_K) + K^2 D + 4      (<= 2^{20K}),
```

no robot with `K` states explores with stop every `n`-node tree of maximum degree 3. Hence, for
**every** `n >= 2^{20}`,

```
K(n) > (log2 n)/20 ,      i.e.  ceil(log2 K(n)) >= log2 log2 n - log2 20      bits.
```

So `Omega(log log n)` bits are necessary for exploration with stop on trees when `n` is known
exactly, for every large `n`, not only for infinitely many `n`. Since an upper bound `O(log n)` is
known, the gap for this variant is now the same as for the variant "nothing known":
`Omega(log log n)` versus `O(log n)`.

**How.** Hypothesis (H) of the previous report is *true*: a robot correct at size `n` must halt on
an `n`-node tree made of the ball of radius `16K` with a long path attached; a **corridor pumping
lemma** (Lemma P below, a two-way-automaton argument on the path) shortens the path, modulo
`Lambda_K = lcm(1..K)`, to a tree with fewer than `b_K + K + 2 + Lambda_K` nodes, on which the robot
still halts. The unfolding lemma of `proof/trees-known-n.md` (Lemma 3 there, Corollary 0 of the
every-n report) then gives a failing tree with exactly `n` nodes. The gap statement (S) is not
attacked directly: the robots it describes simply do not exist, because property (i) of Theorem 6
already fails on the tree `T_{L'}` built below.

**Confidence.** About 90%. Lemma P is elementary and classical in substance (ultimate periodicity of unary two-way automata); what is new is its use here; its proof is complete and it was
checked exhaustively for `K <= 2` and on random robots for `K <= 7` (0 violations). The other
ingredient is the unfolding lemma of `proof/trees-known-n.md`, which was refereed
(`proof/trees-known-n-review.md`); it is applied here to a tree with a path, a case for which we
check the referee's hypothesis issue E1 by hand (Section 4.4) and by a stress test with the
referee's independent checker (0 failures on 1,041 in-hypothesis halting instances, 484 of them with the
path entered). The referee's independent checks (`pumpcheck.c`: exhaustive for `K <= 3`, 1,259,712
robots at `K = 3`, random up to `K = 7`; `endtoend.py`: 60,000 whole-tree instances) found 0
violations. The remaining risk is in the inherited Lemma 3, not in the new step.

---

## 1. The model

As in `proof/trees-known-n.md` and `proof/trees-known-n-every-n.md`, i.e. the model of
[Diks2004Tree]:

* **Trees.** Finite, anonymous, maximum degree 3. At a node of degree `d` the ports are
  `0, ..., d-1`, and the two ends of an edge are numbered independently (the adversary chooses the
  numbering).
* **Robot.** One deterministic robot, a Moore machine with `K` states: an initial state, a set of
  final states, an output map `lambda` (it leaves a node of degree `d` by port `lambda(s) mod d`;
  at the start node by port 0) and a transition map `delta(s, entry port, degree of new node)`.
  It stops when it enters a final state. Memory is `ceil(log2 K)` bits.
* **Task.** The robot is *correct at size `n`* if, on every `n`-node tree, from every start node, it
  visits every node and then stops. `K(n)` is the least number of states of a robot correct at
  size `n`. The robot "knows `n`" in the sense that it may depend on `n` (a family `A_n`).
* **Not counted:** nothing else; there are no pebbles, no node memory, no randomness.

Notation (as in the earlier reports): `Gamma` is the 3-regular tree with edge colours
`{0,1,2}`; `b_K = 3*2^{16K} - 2` is the size of the ball of radius `16K` in `Gamma`;
`Lambda_K = lcm(1, ..., K) <= 3^K`; `D` is the least multiple of `Lambda_K` that is `>= 16K`.

## 2. The literature

The literature check of `proof/trees-known-n.md`, of its review and of
`proof/trees-known-n-every-n.md` (Section 2) covers the question; the table is repeated with the one
classical tool that the new step uses.

| Paper | Model | Result | Answers or implies the question? |
|---|---|---|---|
| Diks, Fraigniaud, Kranakis, Pelc, SODA 2002 / J. Algorithms 51 (2004) [Diks2004Tree] | trees, stop/return, `n` unknown | stop: `Omega(log log log n)` bits; return: `Omega(log n)` | No: compares trees of *different* sizes; nothing for known `n`. |
| Ambühl, Gasieniec, Pelc, Radzik, Zhang, TALG 2011 [Ambuhl2011Tree] | trees, return | `O(log n)` bits | Upper bound only (also for stop). |
| Fraigniaud, Ilcinkas, Peer, Pelc, Peleg, TCS 2005 [Fraigniaud2005Automaton] | graphs, perpetual | traps | No (graphs). |
| Disser, Hackfeld, Klimm, JACM 2019; Bojko et al., MFCS 2022 | graphs / dual memory | restate `Omega(log log log n)` for tree stop | No; confirm the question open in 2022. |
| `proof/trees-known-n.md` (ours, refereed) | as above | `Omega(log log n)` for "nothing known"/"bound `N`"; for exact `n`: `omega(1)`, and `(1-o(1)) log log log n` infinitely often; Lemma 3 (unfolding) | Gives the tool used here. |
| `proof/trees-known-n-every-n.md` (ours) | as above | `Omega(log log n)` for every large `n` under hypothesis (H) | This report proves (H). |
| Unary two-way automata: Mereghetti, Pighizzini, SIAM J. Comput. 30 (2001); Geffert, Mereghetti, Pighizzini, Theoret. Comput. Sci. 295 (2003) 189–203; Kunc, Okhotin, DLT 2011 (LNCS 6795, 324–336). (Chrobak, TCS 47 (1986), is about *one-way* unary NFAs.) | 2DFA/2NFA on unary words | the behaviour of a `K`-state unary 2DFA between two endmarkers is ultimately periodic, with period dividing `lcm(1..K)`; Kunc–Okhotin describe exactly this periodicity | **Lemma P is classical in substance**: the excursion function is the behaviour of a `K`-state 2DFA on the unary word of length `L`, with `ell` as the left endmarker. We give a self-contained proof with the explicit threshold `K+2`. The novelty is only its use for tree exploration with known `n`. |

**Verdict.** No published result treats exploration with stop on trees when `n` is known exactly;
the bound proved here is, to our knowledge, new (confidence about 85%, as in the earlier reports;
the referee's literature search found nothing that anticipates Theorem A). Lemma P itself is a known
kind of result (see the table); what is new is its use here.

**Not accessed in this session.** Web search was unavailable (session limit), so no new forward
citations after the 2026-10-20 check of the every-n report were looked for. The 2003 paper of
unary-automata references were confirmed by the referee from bibliographic records and abstracts
only; none is used in any proof.

---

## 3. The method

1. **The tree.** Let `B` be the ball of radius `16K` in `Gamma` (centre `c`), with port = colour on
   every edge between two degree-3 nodes. Fix a leaf `ell` of `B` and another leaf `w0`. For
   `L >= 1` let `T_L` be `B` with a path `v_1 - v_2 - ... - v_L` attached at `ell` (edge
   `ell - v_1`). Ports: at `ell` the edge to its parent has port 0, the edge to `v_1` port 1; at
   `v_i` (`i < L`) port 0 leads towards `ell` and port 1 towards `v_{i+1}`; the tip `v_L` has the
   single port 0. Then `|T_L| = b_K + L`, `T_L` has maximum degree 3, and it is `16K`-deep (every
   node at distance `< 16K` from `c` has degree 3).
2. **Pumping (Lemma P).** For `L, L' >= K + 2` with `L = L' (mod Lambda_K)`, the robot halts on
   `T_L` from `w0` iff it halts on `T_{L'}` from `w0`.
3. **Unfolding (inherited).** If the robot halts on the `16K`-deep tree `T_{L'}` from the leaf `w0`,
   it fails on a tree of every size `>= 2K |T_{L'}| + K^2 D + 4`.

Put together: a robot correct at size `n` halts on `T_{n - b_K}` (an `n`-node tree), so by Lemma P
it halts on a short `T_{L'}`, so by unfolding it fails at size `n`: a contradiction once `n` is
large compared with `|T_{L'}|`.

---

## 4. The result

### 4.1 The corridor pumping lemma

Let `C` be a finite tree of maximum degree 3, `ell` a node of `C` of degree at most 2, `p_ell` a
port number at `ell`, and let `C_L` be `C` with the path `v_1 ... v_L` attached at `ell` through
port `p_ell` of `ell`, with the port convention of Section 3 on the path. The degrees and port
numbers of all nodes of `C` are the same in all `C_L` (`L >= 1`).

**Lemma P (corridor pumping).** Let `R` have `K` states and let `x` be a node of `C`. If
`L, L' >= K + 2` and `L = L' (mod Lambda_K)`, then `R`, started at `x`, halts on `C_L` iff it halts
on `C_{L'}`. More precisely, the two runs visit the nodes of `C` in the same order and in the same
states.

*Context.* In substance this is the classical ultimate periodicity of unary two-way automata
(Mereghetti–Pighizzini 2001; Kunc–Okhotin 2011): the excursion function is the behaviour of a
`K`-state 2DFA on the unary word of length `L`, with `ell` as the left endmarker. We give a
self-contained proof with an explicit threshold; the new part is its use for exploration.

*Proof.* **Corridor dynamics.** Write the path positions as `1..L`, with `ell` as position `0`. At a
position `1 <= i <= L-1` the robot in state `q` leaves by port `lambda(q) mod 2`: forward (to
`i+1`) if `lambda(q)` is odd, backward if even. Put `eps(q) = +1` or `-1` accordingly and

```
sigma(q) = delta(q, 0, 2)  if lambda(q) is odd,     sigma(q) = delta(q, 1, 2)  if lambda(q) is even,
tau(q)   = delta(q, 0, 1).
```

If it moves to another position in `1..L-1`, the new state is `sigma(q)`; if it moves to the tip
`L` (from `L-1`) the new state is `tau(q)`; at the tip it leaves by port 0 and arrives at `L-1`
in state `delta(e, 1, 2)`; if it moves from position 1 to `ell`, it arrives at `ell` in state
`delta(q, p_ell, deg ell)`, a function of `q` alone. None of these maps depends on `L`.

**Free walks.** For a state `q` let `q_t = sigma^t(q)` and `d_0 = 0`, `d_{t+1} = d_t + eps(q_t)`.
The orbit `(q_t)` has a tail `mu` and a period `p` with `mu + p <= K`; let `rho` be the first `t`
with `q_t` final (`rho = infinity` if none). If `rho < infinity` then `rho < mu + p <= K`. For
`t >= mu`, `d_{t+p} = d_t + Delta` with `|Delta| <= p <= K`. Let `M+` and `M-` be the maximum and
minimum of `d_t` over `t <= mu + p`; `|M+|, |M-| <= K`. Writing `t = mu + jp + r` gives:

* **(F1)** if `Delta <= 0` then `d_t <= M+` for all `t`; if `Delta >= 0` then `d_t >= M-` for
  all `t`.
* **(F2)** if `Delta > 0` and `h > M+`, the first time `T(h)` with `d_t = h` exists, satisfies
  `T(h) > mu + p`, `T(h + Delta) = T(h) + p`, and `q_{T(h+Delta)-1} = q_{T(h)-1}`. Hence the state
  `q_{T(h)-1}` depends only on `h mod Delta`, for `h > M+`. (Proof: `d_t <= M+ < h` for
  `t <= mu+p`; `d_{T(h)+p} = h + Delta`; conversely `d_{t'} = h + Delta` forces `t' > mu + p`
  and `d_{t'-p} = h`, so `t' - p >= T(h)`; finally `T(h) - 1 >= mu`.) The symmetric statement
  holds for `Delta < 0` and levels `h < M-`.

The robot inside the corridor follows the free walk until it arrives at position `0` or `L`, or
halts.

**Forward phase.** Suppose the robot arrives at `v_1` in state `q` (so `q_t`, `x_t = 1 + d_t`).
Let `L >= K + 2`, so `L - 1 > K >= M+`.

* If `rho < infinity` (the first final state occurs before the first repeated state, so
  `rho < mu + p <= K`): within the first `rho <= K - 1` steps the position stays in `[2-K, K]`,
  away from the tip; the robot halts at time `rho` unless it reaches `ell` earlier. Either way the
  outcome (and the halting position, counted from `ell`) does not depend on `L`.
* If `rho = infinity` and `Delta <= 0`: by (F1) the position never exceeds `1 + M+ <= L - 1`, so
  the tip is never reached; the robot returns to `ell` (in a state independent of `L`) or walks
  forever near `ell`.
* If `rho = infinity`, `Delta > 0` and `M- <= -1`: the robot returns to `ell` within the first
  `mu + p` steps, before it can reach the tip; independent of `L`.
* If `rho = infinity`, `Delta > 0` and `M- >= 0`: by (F1) it never returns to `ell`; it reaches the
  tip at time `T(L-1)` and arrives there in state `tau(q_{T(L-1)-1})`, which by (F2) depends only on
  `(L-1) mod Delta`, hence only on `L mod Lambda_K` (`Delta` divides `Lambda_K`).

**Tip phase.** Suppose the robot is at the tip in a non-final state `e`. It arrives at `L-1` in
state `q = delta(e, 1, 2)`; follow the free walk from there, `x_t = L - 1 + d_t`: the tip is level
`+1`, `ell` is level `-(L-1)`, and `L - 1 > K`. By the mirror image of the forward phase, the
outcome is one of: halt within `K-1` steps of the tip (position counted from the tip independent of
`L`); walk forever near the tip; return to the tip in a state `g(e)` independent of `L` (all
positions stay within `K` of the tip, hence in `[1, L]`); or reach `ell` in a state that depends
only on `(L-1) mod |Delta|`. Iterating `g` on tip states: within `K` returns to the tip either a
non-tip outcome occurs or a tip state repeats, and then the robot is in a deterministic cycle and
never leaves the corridor. All of this is independent of `L` except the state at the final return
to `ell`, which depends only on `L mod Lambda_K`.

**Excursion function.** So for every state `s` in which the robot leaves `ell` towards `v_1`, the
*outcome* of the excursion (return to `ell` in state `s'`, halt, or run forever) is the same in
`C_L` and `C_{L'}`. (When the robot arrives at `v_1` its state is `delta(s, 0, 2)` since `L >= 2`.)

**The runs.** The run on `C_L` from `x` alternates between stretches inside `C`, which depend only on
`C` and the current state, and excursions into the corridor, whose outcomes coincide for `L` and
`L'`. By induction on the number of excursions, the two runs agree on `C`, step for step in `C`,
and one halts iff the other does. ∎

*Remark.* The threshold `K + 2` is nearly tight in the checks of Section 5: for `K <= 4` the largest
`L` at which periodicity failed was `L = K`.

### 4.2 The main theorem

**Theorem A.** Let `K >= 1` and `n >= N*_K = 2K (b_K + K + 1 + Lambda_K) + K^2 D + 4`. No robot with
`K` states is correct at size `n`.

*Proof.* Let `R` have `K` states and suppose it is correct at size `n`. Put `L = n - b_K`; then
`L >= K + 2`, and `T_L` (Section 3) has exactly `n` nodes. Since `R` is correct at size `n`, it
halts on `T_L` from the leaf `w0`. Let `L'` be the unique integer in `[K+2, K+1+Lambda_K]` with
`L' = L (mod Lambda_K)`. By Lemma P (with `C = B`), `R` halts on `T_{L'}` from `w0`. The tree
`T_{L'}` is `16K`-deep, `w0` is a leaf of it, and

```
|T_{L'}| = b_K + L' <= b_K + K + 1 + Lambda_K =: m_K .
```

By the unfolding lemma (Lemma 3 of `proof/trees-known-n.md`, in the form of Corollary 0 of
`proof/trees-known-n-every-n.md`; see 4.4 for its hypotheses), `R` fails on a tree of every size
`N' >= 2K m_K + K^2 D + 4 = N*_K`, in particular on a tree with exactly `n` nodes, started at a leaf.
This contradicts correctness at size `n`. ∎

**Corollary B.** `N*_K <= 2^{20K}` for every `K >= 1`. Hence for every `n >= 2^{20}`, taking
`K = floor((log2 n)/20) >= 1`, we get `K(n) >= K + 1 > (log2 n)/20`, and the memory satisfies
`ceil(log2 K(n)) >= log2 log2 n - log2 20 = log2 log2 n - 4.33`.

*Proof of `N*_K <= 2^{20K}`.* `2K b_K <= 6K 2^{16K} <= 2^{20K - 1}` since `12K <= 2^{4K}`. The rest,
`2K(K + 1 + Lambda_K) + K^2 D + 4` with `Lambda_K <= 3^K` and `D <= 16K + 3^K`, is at most
`27 K^3 3^K <= 2^{20K-1}` (true for `K = 1`, and the left side grows by a factor `<= 24` per step,
the right side by `2^{20}`). Numerically, `N*_1 = 393,238 <= 2^{20}`, and the inequality was checked
exactly for `K <= 60`. ∎

### 4.3 Consequences

* **The survey's question (`trees-stop`, `n` known exactly):** yes, `Omega(log log n)` bits for
  **every** large `n`; explicitly `K(n) > (log2 n)/20` for all `n >= 2^{20}`.
* **Hypothesis (H) of `proof/trees-known-n-every-n.md` holds:** a `K`-state robot correct at size
  `n >= N*_K` would halt on a `16K`-deep tree with at most `m_K <= s_0` nodes (at `n = N*_K`,
  `s_0 = m_K` exactly). Theorem A is proved for `n >= N*_K`, and `N*_K <= N_K`, the threshold of
  (H) and (S) there (`N*_1 = 393,238`, `N_1 = 393,239`; checked exactly for `K <= 200` by the
  referee, and analytically from `D < 16K + Lambda_K` and `3^K >= (1 + 2/K) Lambda_K + 1`), so the
  whole range `n >= N_K` of (H) and (S) is covered. Statement (S)
  of its Theorem 6 is therefore true (vacuously: no such robot exists), and Theorem 4/Corollary 4.1
  there become unconditional.
* **Knowing `n` up to a constant factor** (`N/c <= n <= N`): a robot for that range is correct at
  size `N`, so the same bound holds. The summary table of `proof/trees-known-n.md` becomes:

  | Knowledge | Stop: lower bound | Stop: upper bound |
  |---|---|---|
  | nothing | `Omega(log log n)` | `O(log n)` |
  | upper bound `N` | `Omega(log log N)` | `O(log N)` |
  | `n` exactly | **`Omega(log log n)` for every `n >= 2^{20}`** (`K(n) > (log2 n)/20`) | `O(log n)` |
  | `N/c <= n <= N` | **`Omega(log log N)`** | `O(log N)` |

  So knowing `n` does not lower the stop lower bound below what is known without knowledge.
* **Recommended survey wording.** *Stop, `n` known exactly: `Omega(log log n)` bits for every
  large `n` (a robot with `K` states fails at every size `n >= 2^{20K}`), against `O(log n)`.
  Knowing `n` does not help below this bound.*

### 4.4 The hypotheses of the inherited unfolding lemma, for `T_{L'}`

Lemma 3 of `proof/trees-known-n.md` is stated for **coloured** `16K`-deep trees: maximum degree 3,
and every edge between two degree-3 nodes has the same port number at both ends. `T_{L'}` is
coloured: its degree-3 nodes are the internal nodes of `B`, whose edges carry port = colour.

The referee's correction E1 (`proof/trees-known-n-review.md`) concerns the embedding of `T` in
`Gamma` ("edges at terminals get the colour of their internal end; the second edge of a degree-2
terminal gets any other colour"): it can fail to be injective when a degree-2 terminal has **two
internal neighbours**, because both edges may receive the same colour. In `T_{L'}` the degree-2
terminals are `ell` (neighbours: its parent, internal, and `v_1`, a terminal) and `v_1..v_{L'-1}`
(no internal neighbour). So the bad case does not occur: give the edge `ell - v_1` a colour other
than that of `ell`'s parent edge, and each further path edge a colour other than that of the
previous one. Then the colour word of every node is reduced, the embedding is injective, and
`T ∩ beta_j = T_j` holds. Moreover, the path nodes are terminals at depth `> 16K`, so they lie
inside a plug (they are copied with their ports) and never on a corridor; walks along the path are
excursions of length 1 between terminals of one principal subtree, i.e. parts of short trips, so
(C3) is unaffected. The rest of the proof of Lemma 3 uses only these facts. (Alternatively,
the referee's fix (b), plugs as abstract copies, covers every coloured deep tree.) The stress test
of Section 5.3 checks this case directly.

### 4.5 Why this does not contradict the obstructions of the every-n report

* **Theorem 5 there** (upward closure is false) is about moving a failure upwards in size by
  padding; the present proof never pads a fully explored tree. The failure at size `n` comes from
  the unfolding of a *halting* run, as in Theorem 4 there.
* **Theorem 7 there** (the corridor trap fails) shows that a robot *can* explore two long corridors.
  Here the corridor is not a trap: it is used only to transport a halting run from size `n` to a
  small size, and Lemma P makes no claim about which nodes are visited.

---

## 5. Computer checks

Code in `search/trees-every-n/`, run with the project venv; total CPU
time about 5.5 minutes on one core.

1. **`pump.py`, part A (Lemma P, excursion function).** For every robot and every entry state `q0`,
   the outcome of an excursion entering `v_1` in state `q0` (exit state, halt with its position
   counted from `ell` before the first tip visit and from the tip after it, or loop) was computed
   for `L` in `[K+2, K+2+c Lambda_K)`. Exhaustive for `K <= 2` (all parities of `lambda` and all
   corridor-relevant transitions and final sets: 1,028 robots), random for `K = 3..7`
   (2,000 / 2,000 / 2,000 / 600 / 600 robots). **0 violations** of "`L = L' (mod Lambda_K)` implies
   the same outcome".

   (A first version reported violations; they came from a bookkeeping bug that recorded a halt by
   its distance to the *nearer* end, which differs between short and long corridors. With the
   correct bookkeeping, before/after the first tip visit as in the proof, there are none.)
2. **`pump.py`, threshold probe.** For `K = 1..4` (exhaustive for `K <= 2`, 5,000 random robots
   otherwise) the largest `L` with `Out_L != Out_{L + j Lambda_K}` for some `j <= 3` was
   `1, 2, 3, 4` respectively, below the proved threshold `K + 2`.
3. **`pump.py B` (end to end).** 1,500 random instances: random core tree (3 to 11 nodes, random
   ports), path at a node of degree `<= 2`, random robot with `K = 2..6`, random start; the plain
   simulator was run for `L0, L0 + Lambda_K, L0 + 2 Lambda_K` (`L0 >= K+2`). Halting status and the
   set of visited core nodes agreed in every instance (583 halting instances, 0 violations).
4. **`lemma3_path.py` (the unfolding lemma on ball-plus-path trees).** The referee's independent
   checker `search/trees/review/check_unfold.py` (used read-only) checks (C1)-(C3), (I1)-(I3),
   builds `T''` explicitly, validates it as a port-labelled tree of maximum degree 3 and re-runs the
   robot on it with a plain simulator. Its tree class was extended so that a leaf of the ball,
   chosen among the leaves the robot visits, carries a path of 1 to 39 nodes. Robots: "modal"
   robots with short autonomous cycles (so that `H = 48 >= 16 K_eff`) and random 3-state robots.
   Over 6,300 trials: 4,332 trees built, 1,041 halting runs, all in hypothesis; 484 of them entered
   the path; **0 failures** of any check (in particular the robot halts on the explicit `T''` with
   unvisited nodes).

5. **Referee's independent checks** (`proof/trees-known-n-every-n-closure-review.md`, Section 4):
   `pumpcheck.c`, a from-scratch port-graph simulator, compared excursion outcomes and halt
   positions for `L` and `L + Lambda_K`: exhaustive for `K <= 3` (1,259,712 robots at `K = 3`),
   random and random-permutation robots for `K = 4..7`; 0 violations, and it detects wrong periods
   (2,637 and 780 violations for `Lambda = 3, 4`). `endtoend.py` compared the full sequence of
   (core node, state) pairs on whole trees (balls of radius 1–3 of `Gamma` or random cores),
   60,000 instances, 0 violations.

The checks cannot reach the actual sizes (`16K`-balls with `K` large); the general statements rest
on the proofs.

---

## 6. Caveats

* **Inherited lemma.** Theorem A uses Lemma 3 (unfolding) of `proof/trees-known-n.md`, which was
  refereed and stress-tested but is not peer reviewed, and has not been formalised. Lemma P and the
  assembly were refereed with this report.
* **Model.** Maximum degree 3, adversarial ports, Moore machine with input (entry port, degree),
  start port 0, correctness from every start node. Theorem A uses only one start node (a leaf `w0`)
  and one port numbering per tree, so it holds a fortiori for weaker correctness notions that keep
  "from every leaf". A Mealy robot or a different start-port convention changes only constants
  (Lemma P's argument is unchanged; the threshold may move by one).
* **Constants.** `1/20` is not optimised; with the referee's `K_eff` refinement it can improve for
  some robots, but not in the worst case by this method, since the ball of radius `16K` is needed.
* **What "knows `n`" means.** As in the earlier reports: the robot may be designed for `n`; it does
  not have to work at any other size.

## 7. What remains open

* **The upper/lower gap:** `Omega(log log n)` versus `O(log n)` bits for exploration with stop on
  trees, now in every knowledge model (nothing known, bound `N`, `n` exact). This is the classical
  open problem of [Diks2004Tree] in its sharpened form; the present method cannot exceed
  `log log n` because it needs a ball of radius `Theta(K)`.
* **Trees of larger maximum degree:** for unbounded degree the star already gives `log n` bits; for
  fixed degree `Delta > 3` the same argument should go through with `Gamma` the `Delta`-regular
  tree, but this was not written out.
* A Lean formalisation of Lemma P (elementary and self-contained: a natural candidate). (Lemma P and
  Section 4.4 have been refereed.)

## 8. Corrections applied (referee report `proof/trees-known-n-every-n-closure-review.md`)

* **R1** (4.3): "fewer than `m_K + 1 <= s_0`" replaced by "at most `m_K <= s_0`" (equality at
  `n = N*_K`).
* **R2** (4.3): stated that Theorem A holds for `n >= N*_K` and that `N*_K <= N_K`, so the range of
  (H) and (S) of the every-n report is covered.
* **R3** (Section 2): Geffert–Mereghetti–Pighizzini is in Theoret. Comput. Sci. 295 (2003); Chrobak
  1986 is noted as one-way; Mereghetti–Pighizzini (SIAM J. Comput. 2001) and Kunc–Okhotin (DLT 2011)
  cited for two-way periodicity.
* **R4** (Sections 2, 4.1): Lemma P is said to be classical in substance (ultimate periodicity of
  unary two-way automata); the novelty is its use here.
* **R5** (4.1): interval written `[2-K, K]`; `rho < mu + p` explained.
* **R6** (4.4): added that path nodes are terminals at depth `> 16K`, inside a plug, never on a
  corridor.
* The referee's independent checks (`pumpcheck.c`, `endtoend.py`) are cited in Section 5.
