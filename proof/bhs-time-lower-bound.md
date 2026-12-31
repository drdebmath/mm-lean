# Black hole search with whiteboards and topological ignorance: the `Ω(n²)` move lower bound

Status — 10 Nov 2026: **PROVED in Lean.**  The generated statement is diagnosed (true for an
empty reason that no solver can repair, `not_programsMet`); the faithful per-class statement
`FaithfulLbTime` is proved (`GeneratedWhiteboardsTime.faithful_lb_time`, `d₀ = 4`,
`c = 64 d²`), non-vacuous (Ignorance-R, `faithful_class_met`), and with the upper half gives the
faithful `Θ(n²)` optimality (`faithful_optimal_time`).  The proof (§4) is formalised in
`Papers/Dobrev2006Time*.lean` (`Dobrev2006TimeLower.lower_bound`).  Axioms: `propext`,
`Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`.

## 0. Summary

* The rows `lb_Dobrev2006Searching_async_whiteboards_1` and the lower half of
  `optimal_time_async_whiteboards` state
  `NeedsOmegaTime (M.onPrograms (TeamAtMostDegreeSucc M)) (n²)`.  In `model_async_whiteboards`
  every instance is admitted, so this quantifies over programs that solve **every** simple
  2-connected graph; there are none, of any team (Theorem 3.4 on a graph of maximum degree
  `max k 3`).  Lean: `GeneratedWhiteboardsTime.not_programsMet`.  Ignorance-R does not change
  this: it is one program per degree class.  The statement is true for an empty reason, and stays
  so for every solver that can ever be formalised.  This is a defect of the generated statement.
* The faithful statement, per degree class like the claims since 5 Nov 2026:
  `FaithfulLbTime M := ∃ d₀, ∀ d ≥ d₀,
     NeedsOmegaTimeT (M.onPrograms (agents ≤ d + 1)) (size²) (degree ≤ d)`.
  Not vacuous: Ignorance-R with `d + 1` agents solves every instance of the class
  (`faithful_class_met`).
* Its proof is [Dobrev2006Searching] Theorem 3.6 (with `d₀ = 4` in the version below).  The
  paper's proof has to be adapted (§3): it gives the algorithm free information ("revealed at no
  cost"), speaks of "stable configurations" and agents that "start waiting", which do not exist
  in an asynchronous execution, and its witness graph (Lemma 3.5) is described for one picture.
  §4 is a proof in the engine's terms with a different graph family (rings of fan cells), whose
  witness is the same ring with the black hole moved.

## 1. The model

`Papers/BlackHoleModel.lean`: a simple 2-connected port-labelled graph with `n` nodes and ports
`Fin D` (`D` the bound the agents are told; the instances of the class have maximum degree at
most `d`, and we use `D = d`); `k` agents start at the home base `h` with distinct identifiers;
asynchronous: a fair schedule `σ : ℕ → Fin k × Bool` (`(i, true)` completes agent `i`'s pending
action, every agent infinitely often); an agent at a node does an atomic action (reads and writes
the whiteboard, sees the degree and its entry port, then waits, leaves by a port, or stops with an
output); an agent in transit arrives when scheduled; at the black hole it is destroyed.  The goal
(since 10 Nov 2026): some agent survives and every survivor stops with a walk that never enters
the black hole and passes through every other node (`SolvedCover`).  The cost of an algorithm on
an instance is the least `m` such that, for every position of the black hole and every fair
schedule, the goal is met after at most `m` moves (departures) (`CostBound`, `cost`).

## 2. The statement

**Theorem T.** Let `d ≥ 4` and let `A` be a protocol for `D = d` (one for every `n`) with a team of
`k ≤ d + 1` agents that solves every simple 2-connected graph of maximum degree at most `d`.  Then
for every `M ≥ 3` there is such a graph with `n = 2Md + 2` nodes on which some fair schedule and
position of the black hole force at least `(M − 2)(2M − 5)` moves before the goal is met
(`Papers/Dobrev2006TimeLower.lower_bound`; the game has `F = 2M − 4` flips, so that the far
cells are never touched, and `Σ_{n=1}^{F−1} (n + 1) ≥ F(F − 1)/2 = (M − 2)(2M − 5)`).

Since `n² = (2Md + 2)² ≤ 4d²(M + 1)² ≤ 64 d² · (M − 2)(2M − 5) + 64 d²` for `M ≥ 3`, this gives
`NeedsOmegaTimeT` with `c = 64 d²` (`faithful_lb_time`).

## 3. The paper's proof, checked

Theorem 3.6 (p. 13): the adversary plays on a ring of `⌈n/(2Δ + 2)⌉` basic cells (a `(Δ + 2) × 2`
ladder with its end pairs collapsed); at the *open* end it sends the first departure from a node
through an unexplored port down the rung and blocks the agent; at the *closed* end it blocks the
bridge; when `Δ` agents are blocked at the open end it *flips*: the open end is closed, its agents
are released, the closed end is opened.  Lemma 3.5: if the open end never flips (and at most
`n − 3` nodes are explored), the algorithm fails on a witness graph in which every dangerous port
leads to the black hole.  Each flip makes `Δ − 1` agents cross the explored middle, which grows by
one cell per flip, so `Σ (Δ − 1)(i − 1)(Δ + 3) = n²/8 + o(n²)` moves.

What has to be repaired for the engine:

1. **Free reveals.**  "Whenever an agent arrives to a node with a dangerous port, all remaining
   unexplored ports are revealed at no cost."  The engine has no such action.  §4 does not use it:
   the cell is designed so that the adversary's choice of *which* label is the dangerous link is
   enough.
2. **"Stable configurations", "start waiting".**  An asynchronous agent that waits keeps acting;
   it may move after any finite number of actions.  §4 replaces Lemma 3.5's hypothesis by: *the
   phase never ends* (infinitely long), and shows that then the set of blocked agents stops
   growing at some time `t*`; the witness is built from the state at `t*` and the agents' whole
   infinite future.
3. **The witness graph.**  Lemma 3.5 attaches a loop at "the two open nodes" with special cases;
   its 2-connectivity and degrees are argued from one figure.  §4's witness is the same ring with
   the black hole moved to the closed boundary and some chords redirected to it: it has a
   Hamiltonian cycle, hence is 2-connected, and its degrees are counted exactly.
4. **Fairness of the adversary.**  Blocking is only legal for a finite time.  §4 makes it explicit:
   either every phase is finite (the schedule is fair, and the count applies), or some phase is
   infinite (the witness argument applies).

No statement of the paper is contradicted; the constant changes (we do not need it).

## 4. The proof

Fix `d ≥ 4`, `s = d − 1`, `M ≥ 2`, `R = M d`, `n = 2R + 2`.

**The graph family (fan-cell rings).**  The nodes are the integers `−R, …, R` (spine positions)
and one more node `b`.  The *home base* is `0`.  For `j = 1, …, M` the *cell* `j` is the positions
`(j − 1)d + 1, …, jd` and the cell `−j` their negatives; in a cell, the position at *offset* `o`
(`1 ≤ o ≤ d`, counted outwards from `0`) is `p_o` for `o ≤ d − 1` and the *hub* `y` for `o = d`.
Edges: the spine `x — x + 1` (`−R ≤ x < R`), `R — b — (−R)`; chords `p_o — y` in every cell for
`o ≤ d − 2` (`p_{d−1}` is the spine neighbour of `y`).  Degrees: `0`, `b`: 2; `p_o` (`o ≤ d − 2`): 3;
`p_{d−1}`: 2; `y`: `2 + (d − 2) = d`.  It is simple, has the Hamiltonian cycle
`−R, …, R, b`, so it is 2-connected, and has maximum degree `d`.

Labels: at `0`: `0` → `+1`, `1` → `−1`.  At `p_o` (`o ≤ d − 2`): `0` inwards (towards `0`), and `{1, 2}`
for the chord and the outward spine link in an order the adversary decides (the *hub bit*).  At
`p_{d−1}`: `0` inwards, `1` outwards (to `y`).  At `y`: `0` inwards (`p_{d−1}`), `o` for the chord of
`p_o`, `d − 1` outwards.  At `b`: `0` → `R`, `1` → `−R`.  The *y-link* of `p_o` is its chord
(`o ≤ d − 2`) or its outward link (`o = d − 1`).

**The adversary.**  State: the explored cells `[−a, c]` (initially `a = c = 0`), the side of the
*open cell* (initially the left: cell `−1`), the number of flips.  The *closed end* is `cd` (open
side left) or `−ad` (open side right), and the *closed boundary* is its outward link.  An agent is
*blocked* when it is in transit on the y-link of a `p` of the open cell, or on the closed
boundary.  The schedule is round robin, `σ(t) = (t mod k, ¬ blocked)`.  The hub bit of a `p` is
decided at the first departure from it through label `1` or `2`: that label becomes the chord
(the y-link); or at the first arrival through its chord or outward link (then label `1` is the
chord).  When `s` agents are blocked on y-links of the open cell, the adversary *flips*: the open
cell joins the explored cells, the open side changes; the blocked agents of the old open cell and
of the old closed boundary are no longer blocked (they are delivered at their next turn).  After
`F = 2M − 4` flips the adversary stops blocking.

**Invariants** (by induction on the run): every agent is at a node of the explored cells or of the
open cell, and its target (if in transit) is there too, or is the hub of the open cell, or is the
node behind the closed boundary; no agent ever arrived at the hub of the open cell or behind the
closed boundary during the current phase; in the open cell, a `p_o` whose hub bit is decided has an
agent blocked on its y-link, and `p_{o+1}` is visited only if `p_o`'s hub bit is decided (the
*frontier prefix*); the open cell was unvisited and undecided when its phase began.

Consequence: in a phase, the agents blocked on y-links of the open cell are on the links of
`p_1, …, p_{m'}` (a prefix), at least one each; and if `p_{d−1}`'s y-link is used then all
`p_1, …, p_{d−2}` have blocked agents, so at least `s` agents are blocked and the flip happens.

**Case 1: some phase never ends.**  Then the set of blocked agents only grows during it, so it is
constant from some `t*` on; let `p_1, …, p_{m'}` (`m' ≤ d − 2`) be the open cell's `p`s with a
blocked agent on the chord.  The *witness* `G_wit`: the same nodes; the spine with `b` moved into
the closed boundary (closed end — `b` — the node behind it) and `R — (−R)` joined directly; the
chords of `p_1, …, p_{m'}` go to `b` instead of the open cell's hub `y_O`.  Degrees: `b` has
`2 + m' ≤ d`, `y_O` has `d − m' ≥ 2`, every other node as before; it has a Hamiltonian cycle (the
spine with `b` moved), so it is simple, 2-connected and of maximum degree at most `d`.  Every link
the agents traverse in the adversary's run, at every time, is the same in `G_wit`
(the changed links are the blocked ones, the links of `y_O`, of `b`, of `±R`, none of which is
traversed: invariants).  Let `σ_wit = σ` before `t*` and round robin with every event `true` from
`t*` on; it is fair.  The run on `G_wit` with the black hole at `b` and `σ_wit` is the adversary's
run in which the blocked agents are destroyed at `b` instead of travelling for ever (`SlowSimRel`
of `BlackHoleModel`, with `σ(t) = slowEvent(σ_wit(t))`).  Since `A` solves `G_wit` with the black
hole at `b`, it meets the goal at some `T`: a survivor stopped with a walk avoiding `b` and passing
through `y_O`.  No agent ever visits `y_O`, so by Lemma 2.1 (`transfer_by`, black hole at `y_O`
instead, the destructions at `b` delayed) the same output is wrong with the black hole at `y_O`,
whose fair execution is then never solved: `A` does not solve `G_wit` (black hole `y_O`), a
contradiction.  So every phase ends.

**Case 2: every phase ends.**  The schedule is fair (blocking stops after `F` flips).  The final
graph `G_final` is the family member with the limit hub bits (undecided: `1` is the chord) and the
black hole at `b`; the adversary's run is the run on `G_final` (the hub bit of a `p` is decided
before it is read).
*Before the `F`-th flip the goal is not met*: the hubs of the cells `±M` are never visited, so by
Lemma 2.1 a solved configuration with the black hole at `b` gives a wrong output with the black
hole at `y_M`, contradicting that `A` solves `G_final` (black hole `y_M`).
*The count*: let `t_i` be the time of the `i`-th flip.  At `t_i` at least `s` agents are blocked on
y-links of the open cell `O_i` (whose target is its hub, in cell `O_i`); at `t_{i+1}` at least `s`
on y-links of `O_{i+1}`, on the other side, `|O_{i+1} − O_i| ≥ i + 1` cells away.  At least
`2s − k ≥ 2(d − 1) − (d + 1) = d − 3 ≥ 1` agents are in both sets.  An agent's *target* (its node,
or the end of the link it is travelling on) changes only when it departs, and then by at most one
cell; so each of these agents departs at least `i` times in `[t_i, t_{i+1})`.  Summing,
at least `Σ_{i=1}^{F−1} (i + 1) ≥ (M − 2)(2M − 5)` moves are made before `t_F`, hence before the
goal is met.  ∎

Two details settled while formalising: the hub bits are decided only at a departure from an
undecided node of the open cell through label 1 or 2, and at a flip (the closing cell's
undecided bits become `false`, which changes no label; at the last flip, all bits), so every
label an agent reads is final (`agree`); and the `n`-th flip time is the first time with `n`
flips, at which the step before saw at least `d − 1` agents blocked at the open hub
(`flip_facts`).

## 5. Literature

| paper | model | result | answers? |
|---|---|---|---|
| Dobrev, Flocchini, Prencipe, Santoro, *Distrib. Comput.* 19 (2006), Thm 3.6 | async, whiteboards, `n` (and `Δ`) known, no topology; teams of `Δ + 1` | `Ω(n²)` moves on `G(Δ, n)`, `3 ≤ Δ ≤ n − 4` | yes: the row's source; proof adapted in §4 (`Δ ≥ 4` here) |
| same, Thm 3.7 | same | Ignorance: `Δ + 1` agents, `O(n²)` | upper half; formalised as Ignorance-R (`proof/bhs-ignorance-repair.md`) |
| Dobrev, Flocchini, Královič, Santoro, TCS 2013 (tokens) | tokens | `Δ + 1` agents with tokens | tokens rows, not this one |
| Balamohan, Dobrev, Flocchini, Santoro, 2016 (tokens) | tokens, `O(1)` tokens | `Δ + 2` agents, `O(mn)`; `Ω(n²/Δ)` for `(2 − ε)Δ` agents | tokens rows |

The proof of §4 is ours (the paper's idea, a different cell); no claim of novelty is made for the
bound itself.

## 6. Formalisation

* Done: `GeneratedWhiteboardsTime.lean` — `not_programsMet` (the generated class has no solver),
  `teamAtMostDegreeSucc_inhabited`, `FaithfulLbTime`, `faithful_class_met`,
  `faithfulOptimal_iff`, `agents_per_class` (agent complexity `d + 1` per class).
* Done: Theorem T (`Papers/Dobrev2006TimeLower.lean`, `lower_bound`), and its use in the
  generated model (`GeneratedWhiteboardsTime.faithful_lb_time`, `faithful_optimal_time`).
  Files (about 5000 lines):
  - `Papers/Dobrev2006TimeGraph.lean` (done, builds, no sorry): `ofLists` (port graphs from
    ordered neighbour lists), `twoConnected_of_cycle` (Hamiltonian cycle ⇒ 2-connected), the node
    type `Nd M d` (`home | bh | cell s j o`, `card_nd = 2Md + 2`), the configurations `Cfg`
    (`gu`: the gap of the spine where `bh` sits; `red`, `m`: chords redirected to `bh`) with
    `Cfg.Ok`, the lists `nb c hub`, `ring c hub hc : PortGraph (Nd M d) d` with `ring_noLoops`,
    `ring_twoConnected`, `ring_adj` (adjacency = `Edge`).  The final graph is `gu` = the right far
    hub, no red; the witness is `gu` = the closed boundary, `red` = the open cell, `m = m'`.
  - `Papers/Dobrev2006TimeAdversary.lean` (done, builds, no sorry): `cF` (the final
    configuration), the explicit lists (`nb_home`, `nb_chord`, `nb_ps`, `nb_hub`), phases `Ph`
    (`flip`, `Shape`), regions (`inK`, `openP`, `KO`, `openHub`, `closedEnd`, `closedTgt`,
    `closedLab`), blocking (`BlockedY`, `BlockedC`, `Blocked`, `openCount`), decisions
    (`departDec`, `finalizeCell`, `finalizeAll`), the play (`ev`, `vstep`, `vrun`), and the
    departure lemma `depart` (every label of every reachable node: to the open hub, behind the
    closed boundary, or a free move one node in/out).
  - `Papers/Dobrev2006TimeInv.lean` (done, builds, no sorry): `GameInv` (positions, transits,
    decided/undecided bits, witnesses of decided bits, the frontier prefix, label 0), kept by an
    action (`gameInv_here`), an arrival (`gameInv_transit`), every event (`gameInv_step`), the
    flip (`gameInv_flip`); `Inv` along the play (`inv_vrun`, with `F + 4 ≤ 2M`, `1 ≤ F`).
  - `Papers/Dobrev2006TimeAgree.lean` (done, builds, no sorry): `dinf` (limit of the
    decisions, `dec_stable`), `σF` (the schedule), `agree`: `run (vnet dinf) bh home P σF t =
    (vrun t).cfg`.
  - `Papers/Dobrev2006TimePhases.lean`, `Dobrev2006TimeWitness.lean` (`cW`, `cW_ok`, `repl`,
    `nb_cW`: witness lists = final lists with the blocked links redirected),
    `Dobrev2006TimeStuck.lean` (`reg_mono`, `dec_const`, `ph_const`, `vstep_noflip`,
    `prefix_exists`, `blockedY_chord`), `Dobrev2006TimeSim.lean` (`chord_index`,
    `closed_index`, `link_facts`, `wit_nbr`, `wit_rev`, and **`game_ends`: Case 1 done** — if the
    protocol solves every ring of fan cells, the game ends) — all build, no sorry.
  - `Papers/Dobrev2006TimeCount.lean` (`not_solved_early`, `idx_nb`, `vp_step`, `vp_interval`,
    `flip_facts`, `vp_at_flip`, `openHub_dist`, `count`), `Papers/Dobrev2006TimeLower.lean`
    (`lower_bound`), `Survey/BlackHoleSearch/GeneratedWhiteboardsTime.lean` (`cost_relabel`,
    `faithful_lb_time`, `faithful_optimal_time`).
  - The plan that was followed:
    1. Phase facts: `a + c` monotone, `+1` per step at most; `Ended` persists; if the game
       ends, `σF` is fair (round robin with `true` after the end).
    2. Stuck case (`¬ ∃ t, Ended F (vrun t).ph`): the phase is constant from some `t₀`; the
       blocked set only grows after `t₀`, so it is constant from some `t*`; no decision after
       `t*`.  Witness `cW := ⟨gu, some (lft, jo), m'⟩`, `gu` = `closedEnd` if the closed side is
       the right (`!lft = false`) else `closedTgt`; `m'` = number of decided chord nodes of the
       open cell (a prefix by `wit` + `frontP`).  Key list lemma: for `y ∈ KO ph₀`,
       `nb cW hub y = (nb cF hub y).map (repl y)`, `repl y w = bh` if (`y` red and `w` =
       open hub) or (`y = closedEnd` and `w = closedTgt`), else `w`.  Simulation:
       `SlowSimRel (net G_wit) bh id id (run G_wit σW t) (vrun t).cfg` with
       `σW t = σF t` (t < t*), `(t mod k, true)` (t ≥ t*), using
       `σF t = slowEvent (net G_wit) bh (run G_wit σW t) (σW t)`.  Then `Solves G_wit bh`
       gives a solved time; `transfer_by` to black hole = open hub (never visited) contradicts
       `Solves G_wit (open hub)`.
    3. Fair case: no `SolvedCover` before the end (transfer to the far right hub); the count
       via the target cell index (`idx`), `2s − k ≥ d − 3 ≥ 1` agents blocked at two
       consecutive flips, distance `≥ i`.
    4. Assembly in `GeneratedWhiteboardsTime.lean`: instance = `ring cF (hubOf dinf)`
       relabelled to `Fin (2Md + 2)`, `D = d`; cost transfer by relabelling; `FaithfulLbTime`
       with `d₀ = 4`, `c = 64 d²`.
  - Design decisions fixed while formalising: hub bits are decided only (a) at a departure from
    an undecided chord node of the open cell through label 1 or 2 (that label becomes the chord),
    (b) at a flip (the closing cell's undecided bits become `false`; at the last flip, all bits);
    the game has `F = 2M − 4` flips so that the far cells (index `M − 1`) are never touched.
