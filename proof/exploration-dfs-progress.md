# Exploration rows 1, 50, 51 (perpetual, general graphs): design and progress

Started 11 Nov 2026.  Lane: `MobilityMatters/Survey/Exploration/IncDFS/`.

## 0. The generated statements (Claims.lean, namespace `exploration`, section `perpetual`)

Model `model_perpetual` (`axes_perpetual`: undirected, static, `termination = perpetual`,
`topology = arbitrary` (connected instances), asynchronous, one agent, `crashes = 0`), goal
`familyGoal`; since c2296a7 the memory of a perpetual variant is measured **until first
coverage** (`memoryHorizon`, `coverageMemory`).  `M.diameter w = graphDiameter w.H = w.H.diam`,
`M.degree w = w.D` (the port bound of the instance, `≥` every degree), `M.size w = w.n`.

* **Row 1** `obligation_Fraigniaud2005Automaton_perpetual_0`:
  `Claim M .finite .finite (.bigO (fun w => M.diameter w * Nat.log2 (M.degree w))) .finite`
  — one algorithm, `bits ≤ C · (D · log₂ Δ) + C` on **every** instance (admitted or not), solving
  every admitted instance.
* **Row 50** `obligation_lb_Fraigniaud2005Automaton_perpetual_0`:
  `NeedsOmega M bits (fun w => M.diameter w * Nat.log2 (M.degree w))` — for every algorithm
  that solves all admitted instances there is `c > 0` and, for every `N`, an admitted `w` with
  `n ≥ N` and `D · log₂ Δ ≤ c · bits + c`.
* **Row 51** `obligation_optimal_memory_perpetual`: `ThetaBound` = ⟨row 1, row 50⟩.

## 1. Upper bound: increasing DFS (row 1)

The agent's state: `lim` (the depth bound of the phase), `cur` (the next port to try at the
current node), `stk` (the ports leading back, one per level).  One activation at a node of
degree `deg` with arrival map `rv`:

* if `|stk| < lim` and `cur < deg`: leave by `cur`, push `rv cur`, `cur := 0`;
* else if `stk = r :: rest`: leave by `r` (back to the parent), `cur := rv r + 1` (`rv r` is the
  port the agent had taken at the parent), pop;
* else (`stk = []`, at the start): `lim := lim + 1`, `cur := 0` (next phase).

(This is Fraigniaud et al.'s Increasing-DFS, Fig. 2, with the arrival map of the view in
place of `coming_from`.)

**DFS lemma** (any port graph, by induction on the remaining depth `k`): from
`(x, ⟨lim, 0, P⟩)` with `|P| + k = lim` the run reaches `(x, ⟨lim, c*, P⟩)` (exhausted:
`c* = deg x` if `k > 0`, else `0`) after visiting every node at `H`-distance `≤ k` from `x`.
Inner induction over the ports `c = 0 … deg x`: go down by `c`, the sub-DFS, come back by
`rev x c` (`rev_spec`), `cur := rev (nbr x c) (rev x c) + 1 = c + 1` (`rev_rev`).

**Phases**: from `(s, ⟨d, 0, []⟩)` the run reaches `(s, ⟨d + 1, 0, []⟩)`, visiting the ball of
radius `d`.  On a connected instance, phase `diam` covers; so the first coverage happens before
`lim` exceeds `diam`, and every state measured (until coverage) has `lim ≤ diam`,
`|stk| ≤ lim`, entries `< Δ ≤ D`, `cur ≤ Δ`.

**Register**: `regD D S = pair (pair lim cur) (pair |stk| (digits of stk in base D + 1))`,
injective on the states whose entries are `≤ D` (the decoding is the inverse on those; every
run keeps them).  Size `O(size lim + size cur + |stk| · size (D + 1)) = O(diam · log₂ D + 1)`
when `D ≥ 2`; when `D ≤ 1` a connected instance has at most two nodes and all is constant.
**Non-admitted instances**: if coverage never occurs (disconnected `H`), every phase still
ends, so `lim` is unbounded in the measured prefix and `registerBits = 0`.

**Horizon**: a register measured at round `t` (no coverage before `t`) is the abstract state of
index `j ≤ J_cov` (every abstract index `< j` occurs at a round `< t`).

## 2. Lower bound (row 50): cube-connected cycles

Instances `CCC(d)`, `d ≥ 4` even: nodes `(x, i)`, `x` a `d`-bit word, `i < d`; port 0 joins
`i ↔ i xor 1`, port 1 joins `2j + 1 ↔ 2j + 2 (mod d)`, port 2 joins `x ↔ x xor 2^i`.  Cubic,
simple, `rev v p = p` (an edge colouring), `n = d · 2^d`, `D = 3` (`log₂ 3 = 1`), diameter
`≤ 3d` (go round the cycle fixing bits, then to the target position).

**Constant view.**  On an edge-coloured cubic instance the view of the lone agent (degree 3,
arrival map the identity, its own memory, nobody else, no board) depends on its memory only.
So the synchronous run of **any** program has a sequence of (state, light) that does not depend
on the instance, and the agent's walk is a fixed word over {0, 1, 2, stay}.

**No repetition before coverage.**  If two rounds `a < a + L` before coverage on `CCC(d)` have
the same (state, light), the sequence is periodic from `a`; then on `CCC(d')` the position after
`a + kL` is `Φ^k(pos_a)` with `Φ(x, i) = (x xor F(i), π(i))` (the maps of the three ports have
this form and the form is closed under composition), `π^p(i) = i` for some `p ≤ d'`, so
`Φ^{2p}(pos_a) = pos_a`: the run visits at most `a + 2 d' L` nodes, fewer than `d' 2^{d'}` for
large `d'` — the solver fails on `CCC(d')`, a contradiction.  Hence the `n ≥ d 2^d` rounds up to
coverage carry pairwise distinct (state, data, entry, register), and
`2^{bits} ≥ |usedMemory| · 2^{registerBits} ≥ n`: `bits ≥ d ≥ diam / 3 = (diam · log₂ 3) / 3`.
So `c = 3` works for every `N` (take `d` even with `d 2^d ≥ N`).

## 3. Status log

* 11 Nov 2026: design written.
* 11 Nov 2026: **row 1 PROVED** — `IncDFS.obligation_Fraigniaud2005Automaton_perpetual_0_generated`
  (`IncDFS/Machine.lean`: `dstep`, `dfs`, `phase`, `run_phase`, `cover`, `lim_mono`, `good_iter`,
  `reach_iter`; `IncDFS/Encode.lean`: `regD`, `decD_regD`, `size_regD_le`; `IncDFS/Engine.lean`:
  `dfsProgram` and the activation plumbing; `IncDFS/Upper.lean`: `confD_index`, `usedRegD`,
  `unboundedD`, `regs_connected`, `regBitsD_le`, `dfs_solves`).  Constant `C = 100`:
  `bits ≤ 100 · (diam · log₂ D) + 100` on every instance.  `R := max_v dist(s, v) ≤ diam`; a
  connected instance with `D ≤ 1` has `R ≤ 1` (`dist_le_one`).  Axioms: `propext`,
  `Classical.choice`, `Quot.sound`.  Next: row 50 (CCC lower bound).
* 11 Nov 2026 (lane 2): all six IncDFS modules build (Machine, Encode, Engine, Upper, CCC,
  Lower; exit 0).  **Gap found in the Lower design**: `model_perpetual` has `team := .any`, so
  an algorithm may have `k > 1` agents and `NeedsOmega` asks for admitted instances of team `k`.
  Fix: on `CCC(2m)` put all `k` agents at node 0; the program is `Silent` (communication none,
  `Algo` carries `Admissible`), so co-located clones see `forgetOthers` views equal to
  `snapC` (extra `= k`) and stay clones (`round_const`).  Lower.lean is being rewritten from
  `hk1 : p.agents = 1` to `hsil : p.Silent`.
* 11 Nov 2026 (lane 2): **rows 50 and 51 PROVED.**  `IncDFS/Lower.lean` now works for a team of
  any size (`hsil : p.Silent` instead of `p.agents = 1`): `computeFixed_forget`, `forget_look`,
  `round_const`, `round_clones`, `run_const`, `run_U`, `run_pos`; then `execC`, `ccc_explores`,
  `ccc_usedMemory_ge` (`n ≤ |usedMemory| · 2^{registerBits}`, counting the rounds `0..T` with
  `T` the first covering round), `ccc_bits_ge` (`2m ≤ bits`), `log2_three`,
  `obligation_lb_Fraigniaud2005Automaton_perpetual_0_generated` (`c = 4`, instance
  `CCC(2(N+2))`), `obligation_optimal_memory_perpetual_generated` (= ⟨row 1, row 50⟩).
  `#print axioms`: propext, Classical.choice, Quot.sound for all three rows.  Tracker rows 1,
  50, 51 updated to PROVED — 11 Nov 2026.  Imports for `MobilityMatters.lean`: the six IncDFS
  modules (`Lower` imports the rest).
