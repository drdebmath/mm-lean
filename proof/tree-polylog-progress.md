# Tree exploration in polylogarithmic memory — progress note

Owner: implementation sub-agent, 10 Nov 2026. Rows (tracker `verify/survey/exploration.md`):
17 (`trees-stop`, `O(log n)`), 19 (`trees-return`, `O(log² n)`), 20 (`trees-return`, `O(log n)`),
22 upper half (= row 20). Order of work: **row 19 first** (simplest algorithm for its bound).

## 0. The generated statements (read in `Formalization/Claims.lean`)

```
obligation_Diks2004Tree_trees_return_0 M _ :=
  Claim M .finite .finite (.bigO (fun w => (Nat.log2 (M.size w))^2)) .finite
```
`Claim` = ∃ alg, agents/colours finite, **`∃ C, ∀ w, M.bits alg w ≤ C * log2(n)^2 + C`**
(every world, admitted or not!), time finite (`TimeHolds .finite = True`), some admitted world,
and `Solves` on every admitted world.  `M.bits = instanceBits = clog₂ |usedMemory| + registerBits`;
`registerBits = sSup (Nat.size '' usedRegs)` over the **whole run** (stop/return variants);
`sSup` of an unbounded set of naturals is `0`.

**Consequence (the non-admitted worlds).**  The bound must hold on every `GraphAgentInstance`,
including non-trees.  A correct tree explorer cannot halt on a component with a cycle, so its run
there is infinite; the design below makes the register **unbounded** on every infinite run (the
outer level `k` is stored and grows), so `registerBits = 0` there; on a run that halts, every branch
count is finite, and a pumping lemma (two distinct non-backtracking walks with the same end give
arbitrarily long non-backtracking walks) shows the non-backtracking walks from the start inject into
the nodes, so `k ≤ log₂ n + 2` and the register is `O(log² n)`.  To make this work on *every* port
graph, the semantics of the algorithm is stated on the **non-backtracking walks** (the universal
cover), never using that `H` is a tree, except at the very end (coverage, finiteness on trees).

## 1. The algorithm (a corrected variant of Diks et al.'s EXPLORE)

Notation: port graph `G`, `rev`, `nbr`; a *branch* `Br(u,c)` = the non-backtracking (NB) walks that
start at `u` with port `c`; its size `ŝ(u,c) ∈ ℕ∞` satisfies
`ŝ(u,c) = 1 + Σ_{c' valid at y, c' ≠ rev(u,c)} ŝ(y,c')`, `y = nbr(u,c)`
(defined by the depth-truncated count `cnt(u,c,R)`, which is stable once `cnt(u,c,R) < R`).
On a tree `ŝ(u,c)` is the number of nodes of the component of `T − u` containing `y`.
`cap_j = 2^j − 1`; `V_j(u,c) = OK ŝ(u,c)` if `ŝ(u,c) ≤ cap_j`, else `FAIL`.

**Explore_j(x,p)** (from `x`, through port `p`, back to `x` arriving by `p`; returns `V_j(x,p)`):
* `j = 0`: return FAIL, no move.
* move through `p`; depth `d := 1`; `a :=` arrival port; count `N := 0`.
* **descent**, at node `w` with parent port `a`, depth `d`:
  1. `N += 1`; *scan* the ports `c ≠ a` of `w` with `Explore_{j−1}(w,c)`, accumulating
     `S` (sum of OK values), `F` (# FAIL), `fp` (a FAIL port), `mx`/`mp` (max OK value / its port,
     first max wins).
  2. `N += S`; if `N > cap_j` → return-mode FAIL; if `F = 0` → return-mode OK `N`;
     if `F ≥ 2` → return-mode FAIL.
  3. `F = 1`: heavy port `h := fp`; one call `va := Explore_{j−1}(w,a)` (the parent side).
     **Push** the entry `(d, a)` iff `va = OK v` with `v ≤ mx` (i.e. `a` is *not* the strict unique
     maximum of the ports `≠ h`, FAIL counting as `+∞`).
  4. move through `h`; `d += 1`; `a :=` arrival port; repeat.
* **return mode** (result `res`), at node `w`, depth `d`, parent port `a` known:
  move through `a`; `d −= 1`; if `d = 0` we are at `x`: deliver `res`.  Otherwise, arrived at `w'`
  by port `h'`: **recovery scan** of the ports `≠ h'` with `Explore_{j−1}` (same accumulators); if the
  top entry has depth `d`, pop it and `a :=` its port; else `a := fp` if `F ≥ 1`, else `a := mp`.

**Correctness of recovery (unconditional, any port graph):** at a non-pushed descent node the parent
port is the strict unique maximum of the values of the ports `≠ h` (FAIL = `+∞`); the recovery scan
recomputes the same values (they depend on `(w, c)` only), and the light children are all OK, so
either the parent is the unique FAIL or the unique arg-max.  Pushed nodes are popped exactly at
their depth (the entries are a stack along the heavy path, keyed by depth).

**Top level:** for `k = 1, 2, …`: for each port `c` of the start `s`, `Explore_k(s,c)`; if all are OK,
halt (at `s`); else `k += 1`.  On a tree of `n` nodes it halts at `k ≤ ⌈log₂ n⌉` (every branch has
`≤ n−1` nodes) after visiting every node (the OK calls visit their branches).

### Why we do not follow the paper's recovery rule
[Diks2004Tree, proof of Lemma 4.1] stores `ν` only when the parent is not the strict maximum and,
on the way back, takes the strict maximum *if one exists*: when a light child is the strict maximum
(possible when the parent side is small, e.g. just below the start), that rule picks the child.  Our
rule keys each entry by its depth, so the decision to pop is recoverable.

## 2. Memory count

Per frame (level `j`): `O(1)` numbers, each `≤ max(n, 2^{j+1}·n)` (ports `< deg ≤ n−1`, counts,
depths, sums), i.e. `O(j + log n)` bits.  Frames: `≤ k+1` at a time (levels strictly decrease).

Entries: **telescoping bound**.  For a frame `Explore_j(x,p)` let `O = ŝ(y, rev(x,p))` (the outside).
* Doubling: at a pushed node `w`, some light child has value `≥ P(w) = ŝ(w,a)`, so
  `P(next) = 1 + Σ_{c ≠ h} V(c) ≥ 2P(w)+1`; otherwise `P(next) ≥ P(w)+1`.  Pushes need
  `P(w) ≤ cap_{j−1}`.  Hence after `r ≥ 1` pushes `2^r (O+1) ≤ 2^j`, and `P(w) + 1 ≥ 2^r (O+1)`.
* Sub-calls of the scan at `w` have outside `O' ≥ 1 + P(w)`; sub-calls on the parent side or in a
  recovery scan have outside `≥ 1 + ŝ(w,h) ≥ 2^{j−1}+1` (so they never push, nor do their sub-calls).
* With `e(j,O) = max{e : 2^e (O+1) ≤ 2^{j+1}}`: total entries in a frame and its nested frames
  `≤ 2·e(j,O) ≤ 2(j+1)`.  Each entry `(depth ≤ 2^j, port < n)`: `O(j + log n)` bits.

Total register `O((k+1)(k + log n))`; with `k ≤ log₂ n + 2` this is `O(log² n)`.

**Register encoding:** the state (outer frame, list of frames with their entry lists) is flattened to
a `List ℕ` (injectively) and packed as `pair (pair W m) (ofDigits (2^W) l)` with
`W = size (sum l)`, `m = length l`: size `≤ 2(mW) + O(1)`.  Decoding is `Function.invFun`
(the encoding is injective), so no parser is needed.  The register is `≥ k` (first digit), hence
unbounded on every infinite run.

## 3. Lean plan (files, all new, owned by this lane)

* `Survey/Exploration/TreePolylog/Count.lean` — `cnt`, stability, `ŝ : ℕ∞`, the recursion,
  NB walks, the pumping lemma, injectivity on trees (via `parent_unique`), coverage.
* `…/Machine.lean` — frames, the step function, encoding, the program.
* `…/Call.lean` — the call/return simulation lemma (induction on `j`), memory clause.
* `…/Rows.lean` — engine plumbing (fair runs = iterates), `Solves`, bits bound, row 19.

## 4. Status log

* 10 Nov 2026: inventory done; design written (this note).  No Lean yet.
* 11 Nov 2026: Lean files under `MobilityMatters/Survey/Exploration/TreePolylog/`, each built
  with `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.Exploration.TreePolylog.<M>` (exit 0):
  `Count` (cnt, stability, `sz : ℕ∞`, `sz_rec`, `val`), `Machine` (frames, `fstep`, `mstep`, `Fs`),
  `Seg` (segments, scan accumulators), `CallBasic` (definitions `CallSpec`, `RetOK`, `Bm`, the
  telescoping inequality `Bm_tele`, one lemma per transition), `CallScan` (**scan lemma**
  `scan_run`), `CallRet` (**return lemma** `ret_run`).  Next: `CallDesc` (the descent loop) and
  `Call` (the induction on the level).
* 11 Nov 2026 (later): **the call lemma is proved** — `TreePolylog/Call.lean`, `call_spec : ∀ j,
  CallSpec G j` on every port graph (files `CallSem`, `CallPush`, `CallDesc` (descent loop),
  `Call`; all build, no `sorry`).  Remaining: register encoding and its size (`Encode`), the
  syntactic field-bound invariant (`WF`), the top loop and the run on an instance (`Run`), the
  pumping lemma (finite branch ⇒ at most `n` walks) for non-admitted instances, engine plumbing
  and the row theorem (`Rows`).
* 11 Nov 2026 (later): `Encode` (injective packing `regOf = pack ∘ stCode`, `size_pack_le`,
  `k_le_regOf`) and `WF` (syntactic field bounds `FrameOK`, chain of levels, `mstep_wf`) build.
  Next: `Run` (top loop), `NBWalk` (walks, reversal, pumping ⇒ a finite branch has at most `n`
  walks; on a tree every branch is finite), `Rows`.
* 11 Nov 2026 (later): `Run` (top loop: `level_ports`, `run_halts`, `run_levels`), `NBWalk`
  (walks, reversal, **pumping lemma** `pump`), `NBCount` (`card_wset`, **`sz_le_card`**: a finite
  branch has at most `|V|` walks; `sz_ne_top_of_tree`) build, no `sorry`.  Next: `Rows` (the
  program in the engine, fair runs = iterates, `Solves`, the bits bound on every world, row 19).
* 11 Nov 2026 (later): `Engine` (program `polyProgram`, activation = `Fs`, fair runs), `Size`
  (register size), `World` (`size_halting`: every register of a halting run has at most
  `10000·log₂²n + 10000` bits; `good_of_tree`) build.  Next: `Rows` (usedRegs/usedMemory, the
  unbounded case, `Solves`, row 19).

## 5. Final status (11 Nov 2026)

**Row 19 PROVED** — `TreePolylog.obligation_Diks2004Tree_trees_return_0_generated`
(`MobilityMatters/Survey/Exploration/TreePolylog/Rows.lean`), the generated statement exactly:
`Claim model_trees_return .finite .finite (.bigO (fun w => (Nat.log2 (size w))^2)) .finite`, with
`C = 10000`.  Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`.

Theorem map:
* `Call.call_spec` — the call lemma, on every port graph (scan `CallScan.scan_run`, return
  `CallRet.ret_run`, descent `CallDesc.descent`, push decision `CallPush`);
* `NBWalk.pump`, `NBCount.sz_le_card` — a finite branch has at most `|V|` walks;
  `NBCount.sz_ne_top_of_tree`, `NBCount.tree_cover` — on a tree, branches are finite and cover;
* `WF.mstep_wf` — field bounds; `Encode.regOf_inj`, `Encode.size_pack_le`, `Size.size_regOf_le`;
* `Run.run_halts`, `Run.run_levels` — the top loop; `World.size_halting`, `World.K_le_log`;
* `Engine.step_active`, `Engine.conf_reaches` — the program in the engine;
* `Rows.poly_solves`, `Rows.poly_bits_le`, `Rows.unbounded_of_no_good`.

Deviation from the source, recorded: the recovery rule of [Diks2004Tree] (take the strict
maximum if one exists) can choose a light child when the parent side is small; our frames push
`(depth, port)` exactly when the parent is not the strict unique maximum, and the number of
entries over all frames is bounded by a telescoping argument (`O(log n)` entries).

**Rows 17, 20, 22 (upper half) STATED ONLY** — precise blocker: an `O(log n)`-bit uniform tree
explorer (Ambühl et al., periodicity of Euler-tour strings) with its operational proof.  The
row-19 register is `Θ(k)` frames of `Θ(k + log n)` bits, intrinsically `Θ(log² n)`.  Reusable:
`Engine` (program/engine plumbing), `Encode` (packing), `NBWalk`/`NBCount` and the
unbounded-register argument (the bound on non-admitted instances).

---

# Part II — the `O(log n)` rows (17, 20, 22): design (11 Nov 2026)

Generated statements (read in `Claims.lean`): rows 17 (`trees-stop`) and 20 (`trees-return`) are both
`Claim M .finite .finite (.bigO (fun w => Nat.log2 (M.size w))) .finite` — `O(log n)` bits, for
stop and for return respectively (Diks's own stop bound is not asked for).  Row 22 is
`ThetaBound` = row 20 and row 21 (`TreeDiks.obligation_optimal_memory_trees_return_of_upper`).
One algorithm serves both 17 and 20: it halts at its start after visiting every node.

## II.1 Idea: certify a guessed Euler tour (no recursion, `O(1)` counters)

The basic walk (CHOOSE-NEXT) from the dart `d₀ = (s, 0)`: `d_i = next^i d₀`, step `i ≥ 1` leaves
`v_{i-1}` by port `p_i` and enters `v_i` by port `a_i`; `p_{i+1} = (a_i + 1) mod deg v_i`.
It is **reversible**: leaving `v_i` by `a_i` returns to `v_{i-1}`, entered by `p_i`, and
`a_{i-1} = p_i − 1 mod deg`.  So with `O(log q)` bits the agent can read, from `s`, the
observation (degree, port) of the dart `next^m (v_k, l)` (walk `k` steps of the tour, leave by `l`,
`m − 1` more steps, read, walk back): the query `Q(k, l, m)`.

For `q = 1, 2, 3, …` the agent evaluates a log-space predicate `VERIFY(q)` with queries only, and
halts (at `s`) at the first `q` where it holds.  `VERIFY(q)` guesses a pairing `μ` of the steps
`1..q` (each step with the step that crosses the same edge back) by an **oracle** and **checks**
the guess:

* (V1) `μ` is an involution of `[1, q]` without fixed points, and non-crossing;
* (V2) for every pair `k < j = μ(k)`: `p_j = a_k` (the pair closes through the port it entered by);
* (V3) for every pair `(k, j)` and every opening `k'` directly inside it (innermost enclosing pair is
  `(k, j)`): `p_{k'} ≠ a_k`;
* (V4) every top-level opening `k' ≠ 1` has `p_{k'} ≠ 0`, and `p_{q+1} = 0` (back at `s`, next port 0).

**Soundness (any port graph).** By induction over the nesting: each pair `(k, j)` is a closed
excursion `v_{k-1} → … → v_{k-1}`, and (V2–V3, departures are consecutive residues) its directly
inside sub-excursions leave `v_k` by each port `≠ a_k` exactly once; hence
`sz(v_{k-1}, p_k) = (j − k + 1)/2` (the branch is finite) and every node of the branch is visited.
At the top (V4) the excursions leave `s` by each port once: `Σ_c sz(s, c) = q/2`.  With
`TreePolylog.sz_le_card` (a finite branch has at most `n` walks): `q ≤ 2 n · deg s ≤ 2n²`.  On a tree,
`tree_cover` then gives that every node was visited.  Nothing about the oracle is used.

**Completeness (tree, `q = L` = orbit length = number of darts).** Take `μ_true(k)` = the step that
crosses the dart `rev(d_{k−1})`.  (V1): each dart occurs once per period; non-crossing by the bridge
argument; (V2) by definition; (V3/V4) because each dart occurs once.  **Oracle exactness:** with
`C_k = {j ∈ [1, L] : walks from rev(d_{k-1}) and d_{j-1} agree for L steps}`, periodicity gives
`C_k = μ_true(k) + H`, `H` = the observation periods of the tour.  **`H ⊆ {0, L/2}`:** for `h ∈ H`
the rotation `d_i ↦ d_{i+h}` keeps observations, hence (soundness induction applied to the shifted
walk with `μ_true`) commutes with `rev`: it is a port-preserving automorphism `ψ`.  If `ψ` fixes a
node it fixes a dart, so `h = 0`.  Otherwise take `v` minimizing `dist(v, ψ v) = D ≥ 1` and the port
list `ω` of a shortest path `v → ψ v`; `ψ` carries `ω` from `ψ^i v` to `ψ^{i+1} v`, so `ω^m` is a
non-backtracking walk unless `ψ` inverts an edge (`D = 1`, `ψ² v = v`); on a tree a long
non-backtracking walk is impossible (`length_lt_card`).  So `ψ` inverts an edge, `ψ²` fixes a node,
`2h ≡ 0`.  The oracle: `μ(k)` = the unique element of `C_k`; if `|C_k| = 2` (symmetric tree), use the
first `τ` with `τ ∈ C_τ` (a step across the inverted edge, `μ_true(τ) = τ + L/2`) and choose the
candidate on the same side of the chord `(τ, τ + L/2)` as `k` — correct because `μ_true` is
non-crossing.

**Halting:** first `q` with `VERIFY(q)`: on a tree `q = L = 2(n − 1)` (soundness forces `q/2 = n − 1`).

## II.2 Memory and the non-admitted instances

The register: the current `q`, a program counter, a fixed number `V` of variables (indices `≤ 2q+2`,
ports and degrees `≤ n`), and the query frame (counters `≤ 2q`, one port).  All `O(log q + log n)`.
Halting run: `q ≤ 2n²` by soundness on **any** port graph ⇒ `O(log n)` bits.  Infinite run: `q`
unbounded ⇒ register unbounded ⇒ `registerBits = 0`.  `bits ≤ C · log₂ n + C` on every instance.

## II.3 Lean plan (new directory `Survey/Exploration/TreeLog/`)

1. `Tour`: darts, `next`, the tour, observations, `Q`; reversibility.
2. `Sound`: balanced intervals of a non-crossing matching, the excursion induction, sizes ⇒
   soundness theorem.
3. `Complete`: orbit = all darts once; `μ_true`; non-crossing; `H ⊆ {0, L/2}` (automorphism,
   minimal displacement, pumping); oracle exactness ⇒ `VERIFY(L)`.
4. `Lang`: a structured language (assign / query / if / bounded loop) with total big-step
   semantics, compiled to a flat instruction table; the register machine (pc, store, query frame);
   compiler correctness with the query frame walking and returning to `s`.
5. `Verify`: `VERIFY(q)` as a program, big-step = the specification.
6. `Rows`: top loop over `q`, engine plumbing (as `TreePolylog.Engine`), bits bound, rows 17, 20, 22.

## II.4 Status log (Part II)

* 11 Nov 2026 (session 2): `TreeLog/Walk.lean` (walk from a dart `wk/nd/pd/ar`, `Bal`, `Pairing`,
  `bal_full`, `szP`/`InBrP`, port-shift sums) and `TreeLog/Sound.lean` (**`sound`**: a pairing
  passing (V1)–(V5) certifies `Σ_c sz(s,c) = q/2` and covers every branch at `s`, on any port
  graph) build, no `sorry`.  Next: completeness (`Complete`), then the language/machine.
* 11 Nov 2026 (session 3): `TreeLog/Shift.lean` (**`per_cases`**: a nontrivial observation period
  of the tour of a tree is `L/2` and reverses some step; via the port-preserving node map `fN`
  and `displacement`), `TreeLog/Oracle.lean` (the oracle `muO` from candidate scans; **`muO_eq`**:
  exact on a tree at `q = L`; **`checks_muO`**), `TreeLog/Lang.lean` (structured language with
  clamped store, `eval`, compiler to flat code, **`compile_correct`**), `TreeLog/Verify.lean`
  (`VERIFY(q)` as the program `verifyC`: macros `agrC`, `muC`, `tauC`, enclosure loop, check
  loops; **`verify_spec`**: `bad = 0` iff `AllOk`; **`allOk_iff`**: `AllOk ↔ ChecksA` (the checks
  read through the answers)) all build, no `sorry`.  Store layout: 25 variables of 32
  (`vBad, vTau, vTau', vK, vC, vR, vArg, vJ, vT, vOk, vCnt, vFst, vSnd, vOut, vD1, vP1, vD2, vP2,
  vMk, vMc, vMr, vEnc, vZ, vLo, vHi`), every assignment clamped to `4q + 4`, query answers are
  (degree, port) `≤ n`.  Next: the physical machine (query frame walking the tour and back),
  the generic engine plumbing, rows 17/20/22.
* 11 Nov 2026 (session 3, end): **rows 17, 20 and 22 PROVED.**  New files `TreeLog/Machine.lean`
  (state: mode, level `q`, program counter, store of 32 numbers, query frame (phase, counter,
  port, `k`, `b`, `m`, answer, sweep flag); the query walks forward keeping the port it entered
  by, turns back by `adjD`, reads, and walks back with `prevD` (`prevD_next`); `frame_run`,
  `sim_step`, `verify_run`, `end_sweep`), `TreeLog/Run.lean` (`run_levels`, `run_halts`,
  `run_unbounded`, `halt_bound`: a passing level is `≤ 2·deg s·n + 1` on any port graph),
  `TreeLog/Bound.lean` (register = `pack` of 44 numbers, `bnd_step`: every number stays below
  `4q + 4 + n + Lc + 3`; `q_step`), `TreeLog/Engine.lean` (the program `logProgram`, engine
  plumbing as in `TreePolylog.Engine`), `TreeLog/World.lean` (`size_halting`, `size_deg0`:
  `bits ≤ CL·log₂ n + CL`, `CL = 92·size(Lc + 20) + 2000`), `TreeLog/Rows.lean` (rows).
  Memory count: the halting level is `Q ≤ 2n² + 1`, so each of the 44 packed numbers is
  `≤ (Lc + 20)·n²` and the register has `≤ 92·(size(Lc + 20) + 2 log₂ n + 2) + 828` bits; a run
  that never halts has unbounded level, so `registerBits = 0`.  Axioms of the three rows:
  `propext`, `Classical.choice`, `Quot.sound`.
