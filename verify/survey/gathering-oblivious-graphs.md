# Gathering by oblivious robots on graphs: the status of the family's obligations

**5 November 2026 (first tracker; assembler; two rows proved).** Before today the family had
no model, no tracker row and no Lean work: nothing under `Survey/`, `Variants/`, `Papers/` or
`Theorems/` treats the gathering of oblivious robots on graphs. The oblivious-robot work on rings
(`Survey/ObliviousExploration/*`, `Papers/Ooshita2022Ring*`, `Papers/Flocchini2013Ring.lean`)
is about **exploration**: its engine (`Assemble/GraphRobots.lean`) gives robots strong
multiplicity detection, and it has no gathering goal, no round-robin order and no view without
multiplicity detection. None of it transfers.

What was added:

* **Assembler** `MobilityMatters/Assemble/ObliviousGraphGathering.lean` (new, this family
  only). The ring is `ZMod n` with `n ≥ 3`. The snapshot covers the whole ring. The frame
  `z ↦ p + s z` has its orientation `s = ±1` chosen by the adversary at every activation (no
  chirality, [Klasing2008Ring] §2). The view is capped by the multiplicity axis (`none`: the
  occupied nodes; `weak`: one or more; `strong`: counts). The schedulers are FSYNC, SSYNC,
  sequential, and round robin (a fixed cyclic order the adversary chooses). Starts are
  `arbitrary` or `dispersed`. The team is a measure of the algorithm, and the instance carries
  the adversary's start for every team size. `Solves` means the start is admitted and every
  admitted execution gathers for good. Time is the worst-case number of complete epochs before
  the robots are gathered for good, and it is a uniform bound when one exists. Proved there:
  executions exist under every scheduler (`execution_exists`), so `Solves` is not vacuous, and
  the one-robot idle program solves every admitted instance (`idle_one_solves`, a
  **degenerate** solver).
* **Generator** (`scripts/generate_models.py`): a new assembler kind `oblgather`
  (`OBLGATHER_AXES`, `LEVEL0["oblgather"]`, a `computed_assumptions` branch, the family
  entry). The generator writes the order only when it is round robin. `--check` passes.
  **4 of 12 variants** now have models: `ring-rr`, `ring-rr-distinct`, `ring-sequential`,
  `ring-ssync-blind`
  (`Survey/GatheringObliviousGraphs/Models.lean`, each with `model_<v>_assumptions` by
  `decide`). The other 8 variants have no model. Their network is `non-vertex-transitive`,
  `hypercube`, `infinite-grid`, `finite-grid`, `tree` or `complete`, or their scheduler is
  `async` (the engine is round based).
* **Proofs** `Survey/GatheringObliviousGraphs/Proofs.lean` (new; not yet imported by
  `MobilityMatters.lean`). Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Generated shapes that cannot host the survey's claims (pitfalls; reported, not exploited):

1. **Per-instance impossibility rows without their start precondition**
   (`∀ alg w, k ≤ agents → ¬ Solves`). The survey's impossibilities hold only from listed
   starts: two adjacent, three consecutive or all nodes for round robin, and starts that are
   not already gathered for the sequential scheduler. The generator states them for every
   instance. In a variant with `initial = arbitrary`, a gathered start is admitted, and the idle
   program solves it. So the rows of `ring-rr` and `ring-sequential` are **false as generated**
   (`Proofs.ring_sequential_row_refuted_by_gathered_start`, an audit and not a result;
   **withdrawn 5 Nov 2026**: the generator now excludes gathered starts, see rows 10–11).
   *Fix (in `scripts/formalize.py`, not done here):* state them on the class of starts the
   precondition names. That needs a start predicate the framework's `Model` does not have: a
   field such as `Model.startClass : World → Prop`, or a family table in `QUESTION_ON` that
   reads `w.start`. *Alternative fix (in the assembler, isolated to this family; not done,
   coordinator's decision):* make a gathered start inadmissible, since a gathering instance is
   then a start not yet gathered. The rows of `ring-sequential` would then be proved **as
   generated** by `ring_sequential_not_solves`.
2. **`Claim` rows with "the start is not one of the unsolvable starts" lost.** The model
   admits every start of the variant, so a non-degenerate claim is false for a shape reason,
   because unsolvable starts exist. Meanwhile the one-robot idle program witnesses every
   `Claim` of the family, with time `0` (a **degenerate witness**, not booked).
3. **`Question` rows and `NeedsOmegaTime` rows under the fixed-team shape**
   (cf. `Survey/Dispersion/FixedTeamShape.lean`). One robot is always gathered, so a
   `Question` ("no algorithm solves every admitted instance") is false for a shape reason.
   `NeedsOmegaTime` is false the same way: the one-robot program has time `0` on rings of every
   size. The survey's bounds are for `k ≥ 3` robots, or for specific starts. The fix is a team
   or start class in the generated statement (`QuestionOn`, and a class-guarded
   `NeedsOmegaTime`).
4. **`open_*` rows that are `True`.** The question names no measure the model can state, so the
   generated `Prop` is `True`. These rows are booked `VACUOUS` and do not count.
5. **`M.team` in `complete-fsync-strong`.** The bounds are `O(log k)` and `Ω(log k)` in the
   team. Under the team convention (`team _ := 0`, the team being the algorithm's `agents`),
   they would be degenerate. That variant has no model anyway.

| status | meaning |
|---|---|
| **PROVED** | the generated obligation is proved over the generated model, as generated |
| **PROVED (SUB-FAMILY: …)** | proved over the generated model with a condition the generated row drops; not a discharge of the row as generated |
| **STATED ONLY** | stated over a generated model, or (**NO MODEL**) over no model yet; not proved |
| **VACUOUS** | the generated `Prop` is `True`: nothing to prove, does not count |

Counts (34 obligations; 5 Nov 2026, after the source exclusion): **3 PROVED** (rows 10–12), **4 VACUOUS** (text-only Unchanged by the generator switch of 6 Nov 2026 (rows 10–12 keep PROVED, rebound to the team-from-instance model).
questions), **27 STATED ONLY**. Of these 27, 8 rows have a generated model and 19 do not.

| # | variant | obligation | kind | paper | statement in words | status | note |
|---|---|---|---|---|---|---|---|
| 1 | `ring-rr` | `obligation_Navarra2025Oblivious_ring_rr_0` | `Claim` | [Navarra2025Oblivious] | some algorithm gathers, under round robin without multiplicity detection, from every admitted start, in `O(n)` epochs | **PROVED** (12 Nov 2026, `RingRRClass.obligation_Navarra2025Oblivious_ring_rr_0`, on the class of Theorem V.1, see §The start classes; the class was corrected by hub task 268, Lean 7f88876d5 — the full ring of `n ≥ 6` nodes with one robot per node is now solvable — and the proof ported; main-table cell corrected with hub task 268) | **6 Nov 2026:** `ClaimT … Bound.finite`, one rule for every team; the one-robot witness no longer exists (a rule must also handle every team of two or more). Earlier: Model `model_ring_rr`. The survey's result excludes the unsolvable starts (pitfall 2), and as generated the row is witnessed only by the degenerate one-robot program. Needs the start class in the statement and the algorithm of Theorem V.1 (at most `n − 3` epochs) in the engine. |
| 2 | `ring-rr` | `obligation_lb_Navarra2025Oblivious_ring_rr_0` | per-start impossibility on `Models.unsolvableStart_ring_rr` (`∀ alg w, admits → instances w → ¬ Solves`) | [Navarra2025Oblivious] | from a start of UC (two adjacent occupied nodes with `k ≥ 3`, three consecutive nodes, every node with `k > n` or `n ≤ 5`, the 5-ring exceptions), no rule gathers under some round-robin order | STATED ONLY (audit, hub task 268, ruling 23 Nov 2026, Lean 7f88876d5: restated per start, Def III.3 p.3, Thms III.2, III.3, Cor III.1, Lemmas III.2, III.3 p.6). Before: **PROVED** (12 Nov 2026, the weaker team-by-team `∀ k ≥ 3, QuestionOnT … (Bound.exact k)`, kept as `RingRR.lb_ring_rr_every_team`, non-vacuity `RingRR.ring_rr_met`) | Class witness PROVED: `RingRR.lb_ring_rr_0_class_admitted` (exactly `…_ring_rr_0_at_model_inhabited`: four robots on two adjacent nodes of the 4-ring). Proof of the row: hub task 1641 (`RingRRPerStart.lean`, assembled from seven pieces in `RingRRUC/`; two 5-ring pieces, #1410 and #1508, are blocked as research-size). Earlier (6 Nov 2026): the team class of the source, team by team; the per-instance form of the generator was false (it covered the solvable starts). |
| 3 | `ring-rr` | `obligation_lb_Navarra2025Oblivious_ring_rr_1` | `NeedsOmegaTime` | [Navarra2025Oblivious] | every solver takes `Ω(n)` epochs on some ring of every size | **PROVED** (12 Nov 2026, `RingRRDistance.obligation_lb_Navarra2025Oblivious_ring_rr_1`, on the class of Theorem V.1, see §Rings under round robin; class corrected and proof ported by hub task 268, Lean 7f88876d5; main-table cell corrected with hub task 268) | **6 Nov 2026:** `NeedsOmegaTimeT` (growth clause), on `solvableStart_ring_rr` since 12 Nov (the vacuity remark of the team model no longer applies). Earlier: False for a shape reason (pitfall 3): the one-robot program takes 0 epochs. The survey's bound uses a solvable start with `n − 1` occupied nodes. |
| 4 | `ring-rr` | `obligation_optimal_time_ring_rr` | `ThetaBoundTime` | [—] | rows 1 and 3 together | **PROVED** (12 Nov 2026, `RingRRClass.obligation_optimal_time_ring_rr`, on the class; class corrected by hub task 268, Lean 7f88876d5; main-table cell corrected with hub task 268) | Inherits rows 1 and 3. |
| 5 | `ring-rr` | `open_ring_rr_gathering_oblivious_graphs_0` | open (text) | [Navarra2025Oblivious] | which sequential schedulers between round robin and arbitrary allow gathering | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | The generated `Prop` is `True` (pitfall 4). |
| 6 | `ring-rr-distinct` | `obligation_Navarra2025Oblivious_ring_rr_distinct_0` | `ClaimTOn` on `Models.solvableStart_ring_rr_distinct` | [Navarra2025Oblivious] | as row 1, from starts with one robot per node | **PROVED** (12 Nov 2026, `RingRRClass.obligation_Navarra2025Oblivious_ring_rr_distinct_0`, see §The start classes; main-table cell corrected with hub task 269) | **6 Nov 2026:** `ClaimT … Bound.finite`, as row 1. Earlier: Model `model_ring_rr_distinct`. As row 1: pitfall 2, and the algorithm is missing. |
| 7 | `ring-rr-distinct` | `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0` | per-start impossibility on `Models.unsolvableStart_ring_rr_distinct` (`∀ alg w, admits → instances w → ¬ Solves`) | [Navarra2025Oblivious] | from three robots on three consecutive nodes (every `n`), or the full 4- or 5-node ring, no rule gathers under some round-robin order | STATED ONLY (audit, hub task 269, ruling 23 Nov 2026, Lean 7f88876d5: restated per start, Def III.3 p.3, Thm III.2 ii p.3, Lemmas III.2, III.3 p.6). Before: **PROVED** (12 Nov 2026, the weaker team-three `QuestionOnT … (Bound.exact 3)`, kept as `RingRRDistinct.questionOnT_ring_rr_distinct`, the 3-ring instance) | Class witness PROVED: `RingRRDistinct.lb_ring_rr_distinct_0_class_admitted` (exactly `…_ring_rr_distinct_0_at_model_inhabited`; the 3-ring, robot `j` on node `j`, rule `near`). Earlier (6 Nov 2026): the source's team class. |
| 8 | `ring-rr-distinct` | `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1` | `NeedsOmegaTime` | [Navarra2025Oblivious] | `Ω(n)` epochs | **PROVED** (12 Nov 2026, `RingRRDistance.obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1`, on the class of Theorem V.1, see §The start classes; main-table cell corrected with hub task 269) | **6 Nov 2026:** `NeedsOmegaTimeT`, on `solvableStart_ring_rr_distinct` since 12 Nov (the vacuity remark no longer applies). Earlier: As row 3 (pitfall 3). The survey's start is the fully occupied ring. |
| 9 | `ring-rr-distinct` | `obligation_optimal_time_ring_rr_distinct` | `ThetaBoundTimeTOn` on the class | [—] | rows 6 and 8 | **PROVED** (12 Nov 2026, `RingRRClass.obligation_optimal_time_ring_rr_distinct`; main-table cell corrected with hub task 269) | Inherits rows 6 and 8. |
| 10 | `ring-sequential` | `obligation_lb_Navarra2025Oblivious_ring_sequential_0` | per-instance impossibility, team of the instance `k ≥ 3` | [Navarra2025Oblivious] | under a fair sequential scheduler without multiplicity detection, no rule run by a team of `k ≥ 3` robots gathers from an admitted (not gathered) start | PROVED — 6 Nov 2026: over the team-from-instance model, as generated (5 Nov 2026: in the fixed-team model, as generated; earlier a sub-family) | `Proofs.obligation_lb_Navarra2025Oblivious_ring_sequential_0_proved`, **as generated** over `model_ring_sequential` = `(ObliviousGraphGatheringTeam.assembleT …).excluding startNotGathered` (6 Nov 2026: the team is the instance's, `3 ≤ M.teamAt alg w`). The engine's adversary (`ring_sequential_not_ringSolves`, Theorem III.1, from every start that is not gathered: a pointer schedule; when the pointed robot alone would complete the gathering, a robot on the other node moves instead, mirror lemma `view_none_mirror`) is applied to `u.run w.k`. Non-vacuity **in the same model**: the class is inhabited (`ring_sequential_class_inhabited`: three robots on three nodes of the 3-ring, admitted), and a rule meets the goal on an admitted instance of the team of two (`ring_sequential_goal_met`: move onto an occupied neighbour; `pair_solves`). |
| 11 | `ring-sequential` | `obligation_optimal_time_ring_sequential` | per-instance impossibility, team of the instance `k ≥ 3` | [—] | the same statement as row 10 | PROVED — 6 Nov 2026: over the team-from-instance model, as generated (5 Nov 2026: in the fixed-team model, as generated; earlier a sub-family) | `Proofs.obligation_optimal_time_ring_sequential_proved`, as row 10 (the generated `Prop` is literally the same); non-vacuity `ring_sequential_goal_met`, `ring_sequential_class_inhabited`. |
| 12 | `ring-ssync-blind` | `obligation_optimal_time_ring_ssync_blind` | per-instance impossibility, team of the instance `k ≥ 2` | [Klasing2008Ring] | under SSYNC without multiplicity detection, no rule run by a team of `k ≥ 2` robots gathers from any start with one robot per node | PROVED — 6 Nov 2026: over the team-from-instance model, as generated | `Proofs.obligation_optimal_time_ring_ssync_blind_proved`, over `model_ring_ssync_blind` = `ObliviousGraphGatheringTeam.assembleT …`, **as generated** (`2 ≤ M.teamAt alg w`). It holds from **every** dispersed start, which is stronger than Proposition 2.1 ("some start"). The adversary activates everyone unless that would gather the robots, and otherwise the group of robot `t mod k` (fair), with orientation `+1` on robot 0's node and `−1` elsewhere; by the mirror lemma a partial activation never gathers. Non-vacuity **in the same model**: the class is inhabited (`ring_ssync_blind_class_inhabited`: two robots on two nodes), and the smaller team meets the goal: the rule that never moves, run by one robot, solves an admitted instance (`ring_ssync_blind_goal_met`; the team of one is the only team that gathers in this variant, which is the content of the row). |
| 13 | `ring-async-weak` | `obligation_Klasing2008Ring_ring_async_weak_0` | `Claim` | [Klasing2008Ring] | odd `k ≥ 3`, non-periodic starts, ASYNC with weak multiplicity detection: gathering in finite time | NOT STATED (audit, hub task 268, ruling 23 Nov 2026 point 3, Lean 7f88876d5: no model, the engine has no asynchronous scheduler, engine finding E1; declaration removed, `RESULT_NOT_STATED`; [Klasing2008Ring] Thm 6.1). Before: STATED ONLY (NO MODEL) | **6 Nov 2026:** `ClaimT` on the team class of the odd teams (Theorem 6.1); the non-periodic starts are not stated. Earlier: Needs ASYNC semantics (stale snapshots) in the engine. There is also pitfall 2 (odd `k`, non-periodic). |
| 14 | `ring-async-weak` | `obligation_lb_Klasing2008Ring_ring_async_weak_0` | `Question` | [Klasing2008Ring] | periodic starts, and edge-symmetric starts of even `k` on even rings, cannot be gathered | NOT STATED (audit, hub task 268, ruling 23 Nov 2026 point 3, Lean 7f88876d5: no model, the engine has no asynchronous scheduler, engine finding E1; declaration removed, `RESULT_NOT_STATED`; [Klasing2008Ring] Thm 3.1 and the even-ring symmetric starts). Before: STATED ONLY (NO MODEL) | Once assembled, the row is false for a shape reason (pitfall 3) and needs `QuestionOn`. |
| 15 | `ring-async-weak` | `obligation_lb_Klasing2008Ring_ring_async_weak_1` | `∀ n ≥ 3, QuestionOnT … (fun w => M.size w = n) (Bound.exact 2)` | [Klasing2008Ring] | on every ring of `n ≥ 3` nodes, no rule run by two robots gathers from every admitted start | NOT STATED (audit, hub task 268, ruling 23 Nov 2026 point 3, Lean 7f88876d5: no model, the engine has no asynchronous scheduler, engine finding E1; declaration removed, `RESULT_NOT_STATED`; [Klasing2008Ring] Prop 2.1(1); a later statement is per start, as rows 2 and 7). Before: STATED ONLY (NO MODEL) | **6 Nov 2026, instance precondition** (`proof/generator-preconditions-2026-11-06.md` §5; `gathering_oblivious_graphs_team_shape` of `scripts/formalize.py`): the per-instance form (every two-robot start fails) was stronger than the source, whose hard start is the adversary's: Proposition 2.1(1), "Gathering any 2 robots is impossible on any ring", argues from two robots at distance 1 (odd), scheduled together. The row is now the team-two impossibility on each ring size, the form of rows 2, 7 and 16; the odd-distance start is the witness, not a class. Not proved: the variant has no model (ASYNC). Ready once ASYNC is assembled with atomic SSYNC rounds among its executions: the SSYNC adversary of row 12 (`ssync_none_not_gathers`, from every dispersed start) with `k = 2` gives a failing start on every ring (weak multiplicity shows nothing before the two robots meet). Earlier, 6 Nov 2026: reads the team of the instance (`M.teamAt alg w = 2`). Earlier: Ready once ASYNC is assembled with atomic SSYNC rounds among its executions: the SSYNC adversary of row 12 with `k = 2` gives it from every dispersed start. With two robots on distinct nodes, weak multiplicity shows nothing more until they are gathered, so the mirror lemma has to be extended to `weak` for singleton nodes. |
| 16 | `ring-async-weak` | `open_ring_async_weak_gathering_oblivious_graphs_0` | `QuestionOnT … (Bound.exact 4)` | [DEmidio2018Characterizing] | even `k`: which node-axis-symmetric starts can be gathered | NOT STATED (audit, hub task 268, ruling 23 Nov 2026 point 3, Lean 7f88876d5: no model, the engine has no asynchronous scheduler, engine finding E1; declaration removed, `OPEN_NOT_STATED`; [DEmidio2018Characterizing] Thm 3.5, an open question). Before: STATED ONLY (NO MODEL) | **6 Nov 2026:** the source's team class (four robots on the ring of seven nodes, Theorem 3.5); the one-robot team no longer falsifies it. No model (ASYNC). |
| 17 | `non-vertex-transitive-rr` | `obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0` | `Claim` | [Cicerone2025NonVertexTransitive] | round robin gathers from every start on every graph that is not vertex-transitive | STATED ONLY (hub task 267: model routed to `assembleNVT`; `ClaimTOn` on `noTerminalOrbit_non_vertex_transitive_rr`, O(ℓd+n) with the parameter `occ`; not bookable until a Lean witness of the class exists) | Needs arbitrary finite graphs with their automorphism orbits in the engine. |
| 18 | `non-vertex-transitive-rr` | `open_non_vertex_transitive_rr_gathering_oblivious_graphs_0` | open (text) | [Cicerone2025NonVertexTransitive] | `O(d)` epochs without a terminal orbit? | OPEN_STATED (hub task 267: `ClaimTOn` O(d) on `noTerminalOrbit_non_vertex_transitive_rr`; not bookable as answered until a Lean witness of the class exists) | The generated `Prop` is `True` (pitfall 4). |
| 19 | `hypercube-rr` | `obligation_Cicerone2025Gathering_hypercube_rr_0` | `ClaimTOn` on the class | [Cicerone2025Gathering] | `O(log n)` epochs on hypercubes, except the unsolvable starts | PROVED (`RowsHypercubeRr.obligation_Cicerone2025Gathering_hypercube_rr_0_at_model`) — hub task 3351, accepted 11 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 12 Nov 2026 (second batch): the source's class is in the reviewed tables (`SOURCE_CLASSES`: `Models.solvableStart_hypercube_rr`, `d ≥ 3` and the start not in `U_H` — the occupied nodes induce a `P₂` or a `P₃`, or every node is occupied; `INSTANCE_CLASS`), so the row is no longer false as generated; missing: algorithm `A_H` (tasks T1–T8). Of the three shapes of `U_H`, `P₂` is proved unsolvable (row 20); `P₃` (Corollary 1) and every node occupied (Theorem 1) are the source's, not re-proved — the class is the source's own, so the row does not rest on them. Before: false as generated (the claim was over every start). **12 Nov 2026 (simulation, `search/hypercube-ah/`):** algorithm A_H as printed does not gather from admitted starts — in Figure 6 class 4.4 (a path of four occupied nodes) the robots on the two inner nodes swap for ever (five robots suffice, from the start `K_{1,3}` with two robots on one leaf); with the inner robot moving to its own end instead, no failure (exhaustive on `Q_3`–`Q_5` with small teams, random up to `Q_6`). The row stays STATED ONLY; a proof would use the corrected algorithm (`proof/cheap-rows-2026-11-11.md` §12.6). | |
| 20 | `hypercube-rr` | `obligation_lb_Cicerone2025Gathering_hypercube_rr_0` | `Question` | [Cicerone2025Gathering] | unsolvable starts exist | NEGATION PROVED — 10 Dec 2026, hub task 773 (Lean 074ca34b5; user decision 10 Dec 2026: stay true to the paper's model and record the refutation): `HypercubeP3Refute.refute_obligation_lb_0` (`Survey/GatheringObliviousGraphs/HypercubeP3Refute.lean`, standard axioms) proves the row false at the index `⟨4, {e₀, 0, e₁}⟩`. The rule `u4` gathers every placement of the P₃ occupancy of Q₄ under every round-robin order and every frame. SOURCE ERROR: [Cicerone2025Gathering] Thm 3 p.7 / Cor. 1 p.8; its proof lets the adversary choose the moving robot mid-run, which the fixed RR order (p.3) does not allow. P₂, the full Q_d (Thm 1) and P₃ on Q₂, Q₃ stay ungatherable; d > 4 is not proved. Earlier: STATED ONLY (hub task 267, 23 Nov 2026: restated per occupancy, indexed by `occClass_hypercube_rr`). The index {000, 100} of Q₃ is proved: `GatheringObliviousGraphs.Hypercube.obligation_lb_Cicerone2025Gathering_hypercube_rr_0_occ3` (same proof as the old row, `w2`, `w3`). Before: PROVED (12 Nov 2026) for the uniform `QuestionT` reading | |
| 21 | `hypercube-rr` | `obligation_lb_Cicerone2025Gathering_hypercube_rr_1` | `NeedsOmegaTimeT` on the class | [Cicerone2025Gathering] | `Ω(log n)` epochs | PROVED (`RowsHypercubeRr.obligation_lb_Cicerone2025Gathering_hypercube_rr_1_at_model`) — hub task 3351, accepted 11 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 13 Nov 2026: **the distance half is proved exactly as generated** (`HypercubeAHDistance.obligation_lb_Cicerone2025Gathering_hypercube_rr_1`: two robots on opposite corners of `Q_d` cannot meet before round `d`, for every rule), but the row is **not booked**: a lower bound counts only with a solver in the same model and class, which is row 19 (`A_H`, in progress: steps 1–3 of the plan in `HypercubeAH*.lean`). Earlier note, 12 Nov 2026 (second batch): restricted to the source's class, the row is no longer vacuous, and the vacuous theorem was withdrawn; it needs Lemma 1 (two robots at distance `d` need `d/2` epochs) and, for non-vacuity, `A_H`. Before: PROVED (VACUOUS), 12 Nov 2026 (first batch). **12 Nov 2026 (simulation, `search/hypercube-ah/`):** algorithm A_H as printed does not gather from admitted starts — in Figure 6 class 4.4 (a path of four occupied nodes) the robots on the two inner nodes swap for ever (five robots suffice, from the start `K_{1,3}` with two robots on one leaf); with the inner robot moving to its own end instead, no failure (exhaustive on `Q_3`–`Q_5` with small teams, random up to `Q_6`). The row stays STATED ONLY; a proof would use the corrected algorithm (`proof/cheap-rows-2026-11-11.md` §12.6). | |
| 22 | `hypercube-rr` | `obligation_optimal_time_hypercube_rr` | `ThetaBoundTimeTOn` on the class | [—] | rows 19 and 21 | PROVED (`RowsHypercubeRr.obligation_optimal_time_hypercube_rr`) — hub task 3351, accepted 11 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 12 Nov 2026 (second batch): on the source's class; rows 19 and 21. Before: false as generated. **12 Nov 2026 (simulation, `search/hypercube-ah/`):** algorithm A_H as printed does not gather from admitted starts — in Figure 6 class 4.4 (a path of four occupied nodes) the robots on the two inner nodes swap for ever (five robots suffice, from the start `K_{1,3}` with two robots on one leaf); with the inner robot moving to its own end instead, no failure (exhaustive on `Q_3`–`Q_5` with small teams, random up to `Q_6`). The row stays STATED ONLY; a proof would use the corrected algorithm (`proof/cheap-rows-2026-11-11.md` §12.6). | |
| 23 | `infinite-grid-rr` | `obligation_Cicerone2025Gathering_infinite_grid_rr_0` | `Claim` | [Cicerone2025Gathering] | round robin gathers on the infinite grid, except two kinds of start | STATED ONLY (hub task 267: model routed to `assembleInfiniteGrid`; `ClaimTOn` on `notUST`, `bigO startDistance`; m+n ≤ 2Δ+2 in the reason) | An infinite network has no finite `size`. A model needs the size measure to be the extent of the start. |
| 24 | `infinite-grid-rr` | `obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0` | `Question` | [Cicerone2025Gathering] | two adjacent occupied nodes cannot be gathered | STATED ONLY (hub task 267: per occupancy, indexed `occClass_infinite_grid_rr`: `some S` one P2 occupancy; `none` = no single rule gathers every placement of both kinds of P3, not one ungatherable occupancy) | Pitfall 3 once assembled. |
| 25 | `grid-async-blind` | `obligation_DAngelo2016Gathering_grid_async_blind_0` | `Claim` | [DAngelo2016Gathering] | ASYNC gathering on finite grids, except the symmetric starts | NOT STATED (audit, hub task 266, 22 Nov 2026: no model, no finite-grid network and no async scheduler; `RESULT_NOT_STATED`; a statement needs the class of Thms 1-5). Before: STATED ONLY (NO MODEL: grid and `async` not assembled) | |
| 26 | `grid-async-blind` | `open_grid_async_blind_gathering_oblivious_graphs_0` | open (text) | [DAngelo2016Gathering] | how many epochs | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | The generated `Prop` is `True` (pitfall 4). |
| 27 | `tree-async-blind` | `obligation_DAngelo2016Gathering_tree_async_blind_0` | `Claim` | [DAngelo2016Gathering] | ASYNC gathering on trees, except the edge-symmetric starts | NOT STATED (audit, hub task 269, ruling 23 Nov 2026, Lean 7f88876d5: no model, no tree network and no async scheduler, engine finding E1; `RESULT_NOT_STATED`; D §4 p.166: a statement needs the class "not Theorem 6"). Before: STATED ONLY (NO MODEL) | |
| 28 | `tree-async-blind` | `obligation_lb_DAngelo2016Gathering_tree_async_blind_0` | `Question` | [DAngelo2016Gathering] | edge-symmetric starts cannot be gathered | NOT STATED (audit, hub task 269, ruling 23 Nov 2026, Lean 7f88876d5: no model, E1; Thm 6 p.166 is per start, a later statement is `∀ alg w, admits → edgeSymmetricTwoCentre w → ¬ Solves`, not the weaker `QuestionT`). Before: STATED ONLY (NO MODEL) | Pitfall 3 once assembled. |
| 29 | `complete-rr` | `obligation_lb_Cicerone2025Gathering_complete_rr_0` | `Question` | [Cicerone2025Gathering] | on complete graphs no start with two or more occupied nodes is gathered | PROVED (`RowsCompleteRr.obligation_lb_Cicerone2025Gathering_complete_rr_0`) — hub task 709, accepted 22 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (audit, hub task 266, 22 Nov 2026: restated as one gatherability question per 0/1 occupancy, [Cicerone2025Gathering] §3 p. 4, Thm 2 p. 6; proved on the occupancy `⟨3, {0, 1}⟩` only, `Complete.complete_rr_occ3`). Before: **PROVED** (12 Nov 2026, the weaker `QuestionT`) | Pitfall 3 once assembled: one robot is always gathered. This is the cheapest network to add (the frames are the permutations fixing the robot's node). |
| 30 | `complete-rr` | `obligation_optimal_time_complete_rr` | `Question` | [—] | the same statement as row 29 | PROVED (`RowsCompleteRr.obligation_optimal_time_complete_rr`) — hub task 709, accepted 22 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (audit, hub task 266, 22 Nov 2026: restated with row 29). Before: **PROVED** (12 Nov 2026) | |
| 31 | `complete-fsync-strong` | `obligation_Cicerone2021Gathering_complete_fsync_strong_0` | `Claim` | [Cicerone2021Gathering] | FSYNC with strong multiplicity detection: `O(log k)` epochs when the least prime factor of `k` exceeds `n − k` | **PROVED** — 12 Nov 2026 (`CompleteClique.obligation_Cicerone2021Gathering_complete_fsync_strong_0`; this cell was stale, corrected with hub task 266, the row is booked PROVED in §Complete graphs) | Pitfall 5 (`M.team`), and pitfall 2. |
| 32 | `complete-fsync-strong` | `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0` | `Question` | [Cicerone2021Gathering] | unsolvable when the least prime factor of `k` is at most `n − k` | PROVED (`RowsCompleteFsyncStrong.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0`) — hub task 708, accepted 22 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (audit, hub task 266, 22 Nov 2026: restated per start on `unsolvableStart_complete_fsync_strong`, Thm 1 p. 6 and Thm 10 p. 13; proved on the instance `w4` only, `Complete.lb_complete_fsync_strong_0_on_w4`). Before: **PROVED** (12 Nov 2026, the weaker `QuestionT`); proof submitted 22 Nov 2026 (hub task 708: `RowsCompleteFsyncStrong.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0`, MobilityMatters/Survey/GatheringObliviousGraphs/Rows/CompleteFsyncStrong.lean; independent automated review ok; coordinator acceptance pending) | Pitfall 3 once assembled. |
| 33 | `complete-fsync-strong` | `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1` | `NeedsOmegaTime` | [Cicerone2021Gathering] | `Ω(log k)` epochs on Fibonacci instances | PROVED (`RowsCompleteFsyncStrong.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1`) — hub task 708, accepted 22 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (audit, hub task 266, 22 Nov 2026: `NeedsOmegaTimeEachOn` on `fibStart_complete_fsync_strong`, Thm 16 p. 20, Cor. 17 p. 21, `c = 3`). Before: STATED ONLY (12 Nov 2026: on the class, the survey's open question); proof submitted 22 Nov 2026 (hub task 708: `RowsCompleteFsyncStrong.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1`, MobilityMatters/Survey/GatheringObliviousGraphs/Rows/CompleteFsyncStrong.lean; independent automated review ok; coordinator acceptance pending) | Pitfalls 3 and 5. |
| 34 | `complete-fsync-strong` | `open_complete_fsync_strong_gathering_oblivious_graphs_0` | open (text) | [Cicerone2021Gathering] | `Ω(log k)` for infinitely many `k` without Fibonacci primes? | STATED ONLY (audit, hub task 266, 22 Nov 2026: `NeedsOmegaTimeT` on the gatherable class, `OPEN_STATED`; an open question, not counted). Before: VACUOUS | The generated `Prop` is `True` (pitfall 4). |
| 35 | `ring-ssync-blind` | `obligation_lb_Klasing2008Ring_ring_ssync_blind_0` | per-instance impossibility, team of the instance `k ≥ 2` | [Klasing2008Ring] | under SSYNC without multiplicity detection, no rule run by a team of `k ≥ 2` robots gathers from any start with one robot per node | PROVED — 25 Nov 2026 (coordinator, at the acceptance of hub task 269): `Proofs.obligation_optimal_time_ring_ssync_blind_proved` proves the row's bound statement `Claims.gathering_oblivious_graphs.obligation_lb_Klasing2008Ring_ring_ssync_blind_0_at_model` (the same proposition as row 12 at the same model, definitionally equal; checked by `example … := Proofs.obligation_optimal_time_ring_ssync_blind_proved`). New row: audit, hub task 269, ruling 23 Nov 2026, Lean 7f88876d5, `CONCRETE_QUESTION_ON` | Prop. 2.1 p.33 (PDF p.7). The same proposition as row 12 (overlaps it); stronger than Prop 2.1 (every admitted start, not the adversary's start); Klasing states ASYNC, its adversary is semi-synchronous. The preview of the same name in `Formalization/Previews/GatheringObliviousGraphs.lean` was retired with this booking. |

## Generator switch (6 Nov 2026): the team comes from the instance

Lane L5 of `proof/team-from-instance-plan.md`.  The models are now
`Assemble.ObliviousGraphGatheringTeam.assembleT` (`scripts/generate_models.py`,
`OBLGATHER_TEAM_FAMILIES`): an instance is a ring instance with the team `k ≥ 1`
(`TeamRingInstance`), an algorithm is **one** rule (`UniformRingProgram`: the move as a function
of `n` and of the view), run by the team of the instance (`model_<variant>_teamAt`) and told
nothing.  The view of the engine has no team in its type, so the rule is exactly the old
program's move (`uniformOf_run`); the robots see the team only through the multiplicities their
view shows.  The source exclusion is `startNotGathered` on the team's start.  The generated
obligations (`scripts/formalize.py`, `gathering_oblivious_graphs_team_shape`) are `ClaimT`,
`QuestionT`, `QuestionOnT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, and the per-instance
impossibilities read `M.teamAt alg w`.

**Team classes from the sources.** Theorem III.1 of [Navarra2025Oblivious] (rows 10, 11) and
Proposition 2.1 of [Klasing2008Ring] (rows 12, 15) are per instance on the team of the
instance (`k ≥ 3`, `k ≥ 2`, `k = 2`).  Theorem III.2 (row 2) is **for every** `k ≥ 3`, from
named unsolvable starts (per start since hub task 268, on `Models.unsolvableStart_ring_rr`).  Row 7
(hub task 269): per start on `Models.unsolvableStart_ring_rr_distinct`.  Row 16 ([DEmidio2018Characterizing]):
four robots (`exact 4`).  Row 13 ([Klasing2008Ring] Theorem 6.1): the odd teams.  Every other
row is on every team (`Bound.finite`).  The complete-graph rows of [Cicerone2021Gathering]
(least prime factor of `k` against `n − k`) keep `Bound.finite` with a note: no model.

**Rebinding.** Rows 10–12 keep PROVED, as generated, over the new models; their non-vacuity
witnesses are rules of the same model (the team of two for rows 10–11, the team of one for
row 12), and the classes `k ≥ 3`, `k ≥ 2` are inhabited by admitted instances.  The four
VACUOUS rows stay VACUOUS; every STATED ONLY row stays STATED ONLY.  Pitfall 3 (the one-robot
team) is gone for the `Question` and `Claim` rows: a `QuestionT`/`ClaimT` on every team asks
one rule for every team.  Pitfall 5 is gone: `M.team w` is the team of the instance.  New
caveat for rows 3 and 8: the `NeedsOmegaTimeT` rows become vacuously true once rows 2 and 7
are proved (no rule solves every admitted instance), so they still need a start class.

Counts: before **3 PROVED, 4 VACUOUS, 27 STATED ONLY**; after **3 PROVED, 4 VACUOUS,
27 STATED ONLY** (no status change).

## The open rows, by value per effort

1. ~~**Rows 10–11, as generated**~~ **DONE (5 Nov 2026)**: the generator excludes gathered
   starts from the models of `ring-rr`, `ring-rr-distinct` and `ring-sequential`
   (`SOURCE_EXCLUSIONS`, `Model.excluding`; not `ring-ssync-blind`, whose only gathered starts
   are those of one robot and whose row 12 would lose its only solver), and both rows are
   proved as generated, with a two-robot non-vacuity witness.  With the exclusion and the
   inhabitation guard of `Claim` (5 Nov 2026), the one-robot program no longer witnesses the
   `Claim` rows of those variants (pitfall 2's degenerate witness is gone).
2. **Row 15** (medium). Add an ASYNC value to the assembler whose executions include the
   atomic SSYNC rounds, and extend the mirror lemma to `weak` for two singleton nodes. The
   adversary of row 12 then gives the row from every dispersed start. This is the cost of the
   ASYNC semantics (rows 13 and 14 need it too).
3. **Rows 2 and 7 with their start class** (medium; needs the formalizer fix of pitfall 1 or
   3). The round-robin impossibility from two adjacent occupied nodes (Theorem III.2) reuses
   the mirror lemma, with the adversary choosing the order and the hidden towers.
4. **Rows 3 and 8 with a team or start class** (medium). The distance argument: under round
   robin a robot moves at most one edge per epoch.
5. **Row 29** (medium). It needs the complete graph in the engine and pitfall 3's `QuestionOn`.
6. **Rows 1 and 6** (large). It needs the algorithm of [Navarra2025Oblivious] Theorem V.1 and
   its `n − 3` epoch bound, plus the start class.
7. **The other networks** (rows 17–28, 31–33; large). Hypercube, grids, trees, arbitrary
   graphs with orbits, and the team as an instance measure for row 31.

## Complete graphs — 12 Nov 2026 (fix queue item 20)

Engine: `Assemble/ObliviousCompleteGathering.lean` (nodes `Fin n`, `n ≥ 3`; the frame of a robot
is a bijection of the nodes sending index `0` to its node, chosen by the adversary at every
activation; the view is the capped count at each frame index; the rule answers a number read
modulo `n` as a frame index, `0` = stay; the team is the instance's).  `network = complete` is a
value of the axis; the two variants are routed to the engine by `VARIANT_MODELS`
(`scripts/generate_models.py`); `Models.lean` regenerated, `models --check` up to date.

| # | obligation | status | Lean theorem | note |
|---|---|---|---|---|
| 29 | `obligation_lb_Cicerone2025Gathering_complete_rr_0` | PROVED (`RowsCompleteRr.obligation_lb_Cicerone2025Gathering_complete_rr_0`) — hub task 709, accepted 22 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (audit, hub task 266, 22 Nov 2026: the row is restated per occupancy; the theorem of 12 Nov proved the former `QuestionT` and is kept as `Complete.questionT_complete_rr`). Before: **PROVED** — 12 Nov 2026 | `Complete.complete_rr_occ3` (one occupancy, not the row) | `K₃`, robots `a, b` on node `0`, `c` on node `1`, round robin `a, c, b`, canonical frames (own node, other occupied node, empty node): the rule is two answers; stay freezes the start, "to the empty node" never gathers three robots on `K₃` (decided invariant), "to the other occupied node" runs a 6-configuration period with two occupied nodes. Non-vacuous: `complete_rr_met` (the rule that never moves gathers one robot). **Fidelity note** (coordinator, 12 Nov 2026): the survey says round-robin gathering on complete graphs is impossible "from every start with two or more occupied nodes" ([Cicerone2025Gathering] Theorem 2); the generated row asks only that no rule gathers *every* admitted start, so the source's claim is stronger than the row (a per-start impossibility). Recorded, not a defect to fix now |
| 30 | `obligation_optimal_time_complete_rr` | PROVED (`RowsCompleteRr.obligation_optimal_time_complete_rr`) — hub task 709, accepted 22 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (audit, hub task 266, 22 Nov 2026: restated with row 29). Before: **PROVED** — 12 Nov 2026 | `Complete.optimal_time_complete_rr_on_occ3` (one occupancy, not the row) | |
| 31 | `obligation_Cicerone2021Gathering_complete_fsync_strong_0` | **PROVED** — 12 Nov 2026: exactly as generated (`ClaimTOn` on `Models.solvableStart_complete_fsync_strong`, time `O(log k)`). Before: STATED ONLY (repaired from the false `ClaimT … finite`) | `GatheringObliviousGraphs.CompleteClique.obligation_Cicerone2021Gathering_complete_fsync_strong_0` | the source's `A_clique` (`CompleteClique.clique`): `m1` to an empty node, then `m2` into the batch of fewest nodes (ties to the larger order, `tOrder`, the same in every frame, `tOrder_perm`). After `m2` the occupied nodes are exactly `B̃` (`occ_next`); with `s ≥ 2` occupied nodes, `s ≤ n − k < lpf k` forbids equal numbers (`s ∣ k`), so two batches and `|B̃| ≤ s/2` (`half`, `occ_bound`); one node within `log₂(n − k) + 2` rounds (`gathers_by`), at most `log₂ k + 2` epochs (`clique_time`). Shorter than the source's argument (no adversary analysis of the batch sizes) |
| 32 | `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0` | PROVED (`RowsCompleteFsyncStrong.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0`) — hub task 708, accepted 22 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (audit, hub task 266, 22 Nov 2026: the row is restated per start of the ungatherable class; the theorem of 12 Nov proved the former `QuestionT` and is kept as `Complete.questionT_complete_fsync_strong`). Before: **PROVED** — 12 Nov 2026; proof submitted 22 Nov 2026 (hub task 708: `RowsCompleteFsyncStrong.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0`, MobilityMatters/Survey/GatheringObliviousGraphs/Rows/CompleteFsyncStrong.lean; independent automated review ok; coordinator acceptance pending) | `Complete.lb_complete_fsync_strong_0_on_w4` (one instance, not the row) | `K₄`, two robots on nodes `0, 1`, FSYNC, mirrored frames (`x, y, z₁, z₂` / `y, x, z₂, z₁`): whatever the rule answers, the two robots stay apart. Non-vacuous: `complete_fsync_strong_met` |
| 33 | `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1` | PROVED (`RowsCompleteFsyncStrong.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1`) — hub task 708, accepted 22 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (audit, hub task 266, 22 Nov 2026: now `NeedsOmegaTimeEachOn` on the Fibonacci starts, the source's Theorem 16; the growth reading on the gatherable class is the open row 34). Before: STATED ONLY — 12 Nov 2026: now on the class of row 31 (`NeedsOmegaTimeT M (log₂ k) instances`); the earlier PROVED (VACUOUS) theorem no longer applies and was removed. On the class the row is the survey's **open question** (an `Ω(log k)` for infinitely many `k` without infinitely many Fibonacci primes); proof submitted 22 Nov 2026 (hub task 708: `RowsCompleteFsyncStrong.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1`, MobilityMatters/Survey/GatheringObliviousGraphs/Rows/CompleteFsyncStrong.lean; independent automated review ok; coordinator acceptance pending) | — | not attempted: open |

## Rings under round robin — 12 Nov 2026 (fix queue item 19, first block)

| # | obligation | status | Lean theorem | note |
|---|---|---|---|---|
| 2 | `obligation_lb_Navarra2025Oblivious_ring_rr_0` | STATED ONLY — 25 Nov 2026 (hub task 268, Lean 7f88876d5): restated per start on `Models.unsolvableStart_ring_rr`; class witness PROVED (`RingRR.lb_ring_rr_0_class_admitted`); proof task hub 1641. Before: **PROVED** — 12 Nov 2026: exactly as then generated (`∀ k ≥ 3`, `QuestionOnT … (Bound.exact k)`), non-vacuous | `RingRR.lb_ring_rr_every_team` (the former team-by-team form, not the row; renamed from `RingRR.obligation_lb_Navarra2025Oblivious_ring_rr_0` in 7f88876d5); non-vacuity of that form `RingRR.ring_rr_met` | [Navarra2025Oblivious] Thm III.2 i): the ring of four nodes, robot `j` on node `j mod 2`, round robin in index order, orientations pointing to the other occupied node; the rule is its answer at the view `[1,1,0,0]`: stay freezes; toward gives the explicit run "robot `j` on `(j + activations) mod 2`", where two consecutive robots are always apart; away never completes a gathering (the only gathering move is a lone robot stepping toward). Non-vacuity: the finalization of GATHERRING (T5–T7): on five nodes, robots on `±1` and `0` empty, the rule `fin5` brings every robot onto `0` in the first epoch under **every** round-robin order (`fin_gathers`) |
| 3 | `obligation_lb_Navarra2025Oblivious_ring_rr_1` | **PROVED** — 12 Nov 2026: exactly as generated, on the class `Models.solvableStart_ring_rr`, **non-vacuous** (GATHERRING meets the goal on every admitted start of the class, `RingRRClass.lb_ring_rr_1_nonvacuous`). Before: STATED ONLY (proof done, non-vacuity pending) Class corrected by hub task 268 (Lean 7f88876d5: the full ring of `n ≥ 6` with one robot per node left UC) and the proof ported (`two_in_class`). | `GatheringObliviousGraphs.RingRRDistance.obligation_lb_Navarra2025Oblivious_ring_rr_1`; non-vacuity `RingRRClass.lb_ring_rr_1_nonvacuous` | the distance argument, for every rule: two robots at distance `⌊n/2⌋` on `n ≥ 6` nodes (in both classes, `two_in_class`); one robot moves at most one edge per round (integer lift, `lift`, `apart`), so the gathering round is at least `⌊n/2⌋`, i.e. `⌊n/4⌋` epochs, and `n ≤ 4 · time + 4` (`time_ge`) |

## The start classes in the reviewed tables — 12 Nov 2026 (fix queue item 19, second block)

The sources claim their algorithms on the starts that are not unsolvable; the impossibility rows
of the same variants are about the other starts.  So the class is not an exclusion of the model
(which would make the impossibility rows false): it is the parameter `instances` of the upper
bounds and of the `Ω` rows only.

* `scripts/generate_models.py`, table `SOURCE_CLASSES`: the definitions, emitted into
  `Models.lean` — `ringRRUnsolvable` (UC of [Navarra2025Oblivious]: `k ≥ 3` on two adjacent nodes,
  three consecutive nodes, every node, the 5-node ring with `k ≥ 5` and four occupied nodes or
  three with a tower next to another occupied node), `solvableStart_ring_rr`,
  `solvableStart_ring_rr_distinct` (not three consecutive, not the full 4- or 5-node ring),
  `solvableStart_complete_fsync_strong` (`2 ≤ k < n`, `n − k < minFac k`).
* `scripts/formalize.py`, `INSTANCE_CLASS` entries with `restrict` (`_restrict_to_instances`):
  `ClaimT` → `ClaimTOn M instances`, `ThetaBoundTimeT` → `ThetaBoundTimeTOn M instances`,
  `NeedsOmegaTimeT M f` → `NeedsOmegaTimeT M f instances`.  Rows: `ring_rr_0`, `lb_ring_rr_1`,
  `optimal_time_ring_rr`, the same three of `ring-rr-distinct`, `complete_fsync_strong_0`,
  `lb_complete_fsync_strong_1`.  A proof counts only bound to the named class.
* `Formalization/TeamFromInstance.lean`: `ClaimTOn` (its negation is `QuestionOnT`,
  `questionOnT_iff_not_claimTOn`), `ThetaBoundTimeTOn`.
* The impossibility rows `lb_…_ring_rr_0` and `lb_…_ring_rr_distinct_0` are per start on their
  complements `unsolvableStart_ring_rr` / `unsolvableStart_ring_rr_distinct` (hub tasks 268, 269,
  Lean 7f88876d5); `lb_…_complete_fsync_strong_0` per start on `unsolvableStart_complete_fsync_strong` (hub task 266).

| # | obligation | status | Lean theorem | note |
|---|---|---|---|---|
| 1 | `obligation_Navarra2025Oblivious_ring_rr_0` | **PROVED** — 12 Nov 2026: exactly as generated (`ClaimTOn` on `Models.solvableStart_ring_rr`), no hypothesis left. Before: STATED ONLY Class corrected by hub task 268 (Lean 7f88876d5) and the proof ported (`RingRRClass.class_ring_rr`). | `GatheringObliviousGraphs.RingRRClass.obligation_Navarra2025Oblivious_ring_rr_0` | GATHERRING (`RingRRRule.gatherRing`) gathers every admitted start of the class within `k (7n + 12) + 2` rounds, so in at most `7n + 14` epochs (`RingRRClass.time_le`): `n ≥ 7` `RingRRV1.gathers_ge7'`, `n = 6` `gathers_six'` (both with Lemma V.1 proved, `RingRRV1.v1Hyp`), `n ≤ 5` `RingRRSmall.gathers_small`; rounds to epochs `RingRRClass.fit_mul_le` |
| 4 | `obligation_optimal_time_ring_rr` | **PROVED** — 12 Nov 2026: exactly as generated (`ThetaBoundTimeTOn` on the class). Before: STATED ONLY | `GatheringObliviousGraphs.RingRRClass.obligation_optimal_time_ring_rr` | rows 1 and 3 |
| 7 | `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0` | STATED ONLY — 25 Nov 2026 (hub task 269, Lean 7f88876d5): restated per start on `Models.unsolvableStart_ring_rr_distinct`; class witness PROVED (`RingRRDistinct.lb_ring_rr_distinct_0_class_admitted`). Before: **PROVED** — 12 Nov 2026, the team-three `QuestionOnT … (Bound.exact 3)` | `RingRRDistinct.questionOnT_ring_rr_distinct` (the 3-ring instance, not the row); non-vacuity of that form `RingRRDistinct.ring_rr_distinct_met` | [Navarra2025Oblivious] Thm III.2 ii): the 3-node ring, robot `j` on node `j` (three consecutive nodes), round robin `0, 1, 2`. A robot of a configuration that is not gathered sees `[1,1,1]`, `[1,1,0]` or `[1,0,1]` (`view_cases`), so the rule is three answers. The adversary takes, at two occupied nodes, a frame whose answer is not "to the other occupied node" if there is one (then no move gathers); otherwise the first robot steps onto the next one's node and the robot activated next is never the lone one (`Inv`, decided one-step statement `inv_step`). Non-vacuity: on the 6-node ring, robots on `0, 2, 4`, the rule `near` (toward the nearest occupied node) gathers within six rounds under all six orders and every orientation (reachable sets decided, `decide +kernel`) |
| 6 | `obligation_Navarra2025Oblivious_ring_rr_distinct_0` | **PROVED** — 12 Nov 2026: exactly as generated (`ClaimTOn` on `Models.solvableStart_ring_rr_distinct`). Before: STATED ONLY | `GatheringObliviousGraphs.RingRRClass.obligation_Navarra2025Oblivious_ring_rr_distinct_0` | as row 1; the dispersed class gives the same hypotheses (`RingRRClass.class_ring_rr_distinct`: a full ring of at least six nodes is dispersed, the full 3-ring is three consecutive nodes) |
| 8 | `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1` | **PROVED** — 12 Nov 2026: exactly as generated, on the class, **non-vacuous** (`RingRRClass.lb_ring_rr_distinct_1_nonvacuous`). Before: STATED ONLY (proof done, non-vacuity pending) | `RingRRDistance.obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1`; non-vacuity `RingRRClass.lb_ring_rr_distinct_1_nonvacuous` | as row 3 (the two-robot start is dispersed) |
| 9 | `obligation_optimal_time_ring_rr_distinct` | **PROVED** — 12 Nov 2026: exactly as generated (`ThetaBoundTimeTOn` on the class). Before: STATED ONLY | `GatheringObliviousGraphs.RingRRClass.obligation_optimal_time_ring_rr_distinct` | rows 6 and 8 |

**Repaired source claim (12 Nov 2026): the 5-ring with four robots.**  [Navarra2025Oblivious]
Theorem III.3 puts the starts of the 5-node ring with three occupied nodes and a tower next to
another occupied node in UC for `k ≥ 5` only.  The start of **four** robots `0, 0, 1, 3` is
gathered by **no** rule: exhaustive search over the rule's values (`search/gathering-ring-rr/
anyrule.py`; the solver agrees with the paper on six starts whose status the paper settles,
listed in the README).  GATHERRING itself fails there deterministically: `{0, 1, 3}` has two
holes of size 1, so task T1 with `n − 2` occupied nodes not consecutive, and move `m1` makes
the two robots of the pair step toward each other while the isolated robot stays; with the
hidden tower the order `0, 2, 1, 3` swaps them forever (`trace.py`).  Theorem V.1 is therefore
false on its stated class; the reviewed class (`fiveRingException`) uses `k ≥ 4` for that case.
**Proved in Lean (12 Nov 2026)**: `GatheringObliviousGraphs.RingRRFive.no_rule_gathers_five_four`
(every rule run by four robots from `0, 0, 1, 3` fails under some round-robin order),
`five_four_admitted_unsolved` (the instance is admitted by `model_ring_rr` and no rule meets the
goal on it), `fiveRingException_start` (the corrected class excludes it); standard axioms.  The
proof is a kernel-checked certificate (a decision tree over the rule's answers at the views that
occur, 352 nodes, 235 leaves, each leaf an order and an eventually periodic run that never
gathers; the checker `ok` is proved sound, `ok_sound`, `leaf_never`).  Note for the authors:
`proof/navarra2025-five-ring-k4.md` (start, order, the loop of GATHERRING).

**GATHERRING checked by simulation** (`gring.py`, Tables I–III as read, every ambiguous
direction the adversary's): from every start of the amended class, every round-robin order,
`n = 3..8` with `k ≤ 4` (and `k ≤ 6` for `n ≤ 5`), dispersed starts `n = 4..9` with `k ≤ 5`: always
gathered, within `n − 3` epochs.

Still open in item 19: GATHERRING (tasks T1–T5 before the finalization proved in `RingRR.lean`)
for rows 1, 4, 6, 9 and the non-vacuity of rows 3, 8.

**GATHERRING in Lean — progress (12 Nov 2026).**

* *Lemma group 0, the distance argument* — done: `RingRRDistance.lean` (rows 3, 8, proofs bound
  to the classes; they count once the algorithm gives non-vacuity).
* *Lemma group 1, the finalization (tasks T5–T8)* — done: `RingRRGather.final_gathers`, for every
  ring, every team, every round-robin order and every orientation, **from any round `t0`**: with
  every robot on `g ± 1`, both occupied, `g` empty, every robot is on `g` from round `t0 + k` on,
  for any rule satisfying `FinalRule` (it answers "toward the occupied side" at the views `W s b c`
  of three consecutive nodes, and stays when alone).  Supporting lemmas: `view_left`,
  `view_right`, `view_alone` (the views on `g − 1, g, g + 1` for every `n`), `final_step`,
  `window_unique` / `window_hit` (round robin activates every robot exactly once in any `k`
  consecutive rounds).
* *Lemma group 2, task T4 (contraction)* — done (12 Nov 2026): `RingRRContract.contract_gathers`.
  With integer offsets from the gathering node `g` the occupied nodes are exactly `[−a, −1]` and
  `[1, b]`, `a + b + 3 ≤ n` (`SH`, `Inv`); for any rule with the answers of move `m4` at these
  configurations (`ContractRule`: the outer end of an island of at least two nodes steps inward,
  everyone else stays) and of tasks T5–T8 (`FinalRule`), under every round-robin order and
  orientation, every robot is on `g` from round `t0 + k (a + b − 1)` on.  Pieces: `shape_step`
  (one move keeps the shape, islands no larger), `inv_step`, `rr_window` / `empties` (a node that
  no activated robot steps onto in a window of `k` rounds is empty at its end), `inv_epoch`
  (`a + b` drops every epoch, or `a = b = 1` is reached), `contract_reach`.
* *Lemma group 3, tasks T1–T3* — next: from every start of the class to the T4/T5 shape in at
  most `n − 5` epochs (the source's Lemmas V.1–V.3).  **Checked first by simulation** (12 Nov 2026,
  `search/gathering-ring-rr/analyse.py`, every start of the amended class, every order, every
  orientation; `n ≤ 10`, `k ≤ 5`, and the full dispersed rings `n = 6, 7, 8`): the per-round
  transitions between tasks are exactly the source's Table II — T3 → {T2, T4} (T3 → T2 only with
  towers), T2 → {T1, T4} (T2 → T1 only on the 6-ring and from the full dispersed ring), T1 →
  {T2, T4, T5} (T1 → T2 only on the 6-ring) — and the measures behave: inside T1 the biggest
  hole never shrinks; inside T2 and T3 the occupied set never shrinks.  Wider simulation of
  GATHERRING on the amended class: no failure for `n ≤ 12`, `k ≤ 4`; `n ≤ 9`, `k = 5`;
  `n = 6`, `k = 6`; dispersed `n ≤ 12`, `k ≤ 6`.  Plan, in the order of the transition DAG:
  (3a) T3 → T2/T4 (one island of `m ≥ 4` nodes, hole ≥ 5: the ends walk out; a robot alone at an
  end leaves a hole of size 1, giving the shape of group 2); (3b) T2 → T1/T4 (one hole ≤ 4 or none:
  a robot between two occupied nodes steps toward the hole; the `n = 6` and full-ring cases);
  (3c) T1 → T2/T4/T5 (the biggest hole grows by two per epoch except the last, the source's Lemma
  V.1; all-islands-of-size-2 and two-holes-of-size-1 cases).  Each stated, like groups 1–2, for
  any rule with the source's answers at those configurations; the infrastructure needed first is
  the occupied set as islands and holes on `ZMod n` with integer offsets, generalizing `SH`.
* *Lemma group 4, assembly* — the rule itself as a `UniformRingProgram` (holes and islands of the
  view), the proofs that it satisfies the answers of groups 1–3, the two claims (`ClaimTOn`, time
  `≤ n` epochs), the two optimalities, and the non-vacuity of rows 3, 8.

**Group 3 — progress (12 Nov 2026).**

* *3a, task T3 (one island of `m ≥ 4` nodes, hole `≥ 5`)* — done: `RingRRIsland.t3_exit`.  For any
  rule with the answers of move `m3` (`IslandRule`: the two ends step out, everyone else stays),
  under every round-robin order and orientation, within `k (n − 4)` rounds the configuration is
  in the shape of task T4 (`RingRRContract.Inv`) or one island with a hole of four nodes
  (`T2h4`).  Pieces: `island_step_*` (an end robot alone leaves a hole of size 1 behind it — the
  T4 shape with `a = 1` or `b = 1`; on a tower it extends the island), `occCount_island` (the
  number of occupied nodes of an island, canonical), `t3_step`, `t3_window` (in every `k` rounds
  the island grows unless task T3 is over: the robots at the left end are activated in the window,
  and until something moves they are at the end).  The bound is `k (n − 4)` rounds, weaker than
  the source's two epochs but `O(n)` epochs, which is what the claims need.
* *3b, task T2 with a hole of one to four nodes, `n ≥ 7`* — done: `RingRRSplit.t2_exit`.  For any
  rule with the answers of move `m2` (`HoleRule`: the ends stay, an inner robot steps toward its
  nearer end, either way at the middle), within `k` rounds the configuration is in the shape of
  task T4 or has two holes of one node (`TwoOnes`, task T1 case (ii)).  While no node empties the
  occupied nodes stay `[l, r]` (`t2_step`); nobody lands on the middle node (`land_ne_mid`), so
  `RingRRContract.empties` empties it within the window.
* *3b′* — done: `RingRRFull.full_exit` (the full dispersed ring, `n ≥ 7`: the first activated
  robot is alone, its node empties, `full_step` gives one island with a hole of one node, and 3b
  applies; `FullRule`: a step to either side) and `RingRRFull.six_exit` (the 6-ring with a hole of
  one node, the source's special case of `m2`, `Hole6Rule`: nobody steps onto `l + 1`, so within
  `k` rounds two holes of one node).
* *3c-i, two holes of one node (task T1 case (ii))* — done for all but one case:
  `RingRRPair.pair_exit` (`n ≥ 6`, not both islands of two nodes; `PairRule`: the ends of the
  islands of at least two nodes step inward): within `k` rounds the shape of task T4.  The end of
  an island of at least three nodes is never stepped onto (`pair_land_ne_l` / `_r`); the first
  end to empty gives holes of two and one nodes (`exit_l`, `exit_r`, and around the outer hole
  `exit_dl`, `exit_dr` with the offsets `wrapZ`).  `n ≥ 6` is needed: on the 5-ring the islands
  have one and two nodes and the island of two swaps forever (the start of `RingRRFive`).
* *3c-i, the 6-ring with two islands of two nodes* — done: `RingRRPair.two2_step` (move `m1`
  case (i), `AllTwoRule`; the eight sub-cases, offsets re-centred by `±6`, `shift6`) and
  `RingRRPair.twoOnes_exit`: from two holes of one node, `n ≥ 6`, the shape of task T4 within
  `3k + 1` rounds (`six_exit` now reports `TwoOnesN`, the form `pair_exit` takes).
* *3c-ii, the general case of task T1* — **blocked** (12 Nov 2026): the source's Lemma V.1 (the
  biggest hole grows every epoch) holds in exhaustive simulation (`lemmaV1.py`, `n ≤ 10`,
  `k ≤ 5`), but its proof does not treat lone robots on towers between two biggest holes (the
  adversary steers them into either hole) or swapping islands of two nodes, and a complete
  argument is not yet found.  Analysis, partial argument and the open step:
  `proof/gatherring-lemma-v1.md`.  It also needs islands and holes of arbitrary configurations
  (new infrastructure).  Group 4 (the claims) depends on it.

**Group 4 — progress (12 Nov 2026; option 2: everything except the general case of T1).**

* `RingRRCyc.lean`: islands and holes of an arbitrary occupancy `A : ZMod n → Prop` (holes as
  `(start, length)`, no / one / two holes, biggest and unique biggest hole, every island of two,
  the shapes `o1`, `o2`, `o3`, `p`), each invariant under the frames `z ↦ p ± z` (`*_of_affine`,
  `affine_iff`).
* `RingRRRule.lean`: **the rule** `gatherRing : UniformRingProgram` (`grMove`: the task by
  Table II, the move by Table III; `mT4`, `mT3`, `mT2` with the 6-ring case, `mT1` with its cases
  (i)–(iii)); a robot's view is the configuration read in its frame (`occV_view`); windows
  (`occ_win`, `win_rep`, `hole_win`).  Checked: `finalRule_gatherRing` (tasks T5–T8, `n ≥ 5`).
* `RingRRCheck.lean`: generic tools (`two_char`, `one_char`, `none_char`, `notO1_of`, `notO2_of`,
  `notP_of`, `notO3_gap`, `occ_near`) and `contractRule_gatherRing` (task T4).
* Found and fixed while checking: `RingRRSplit.HoleRule` admitted an island of three nodes on the
  7-ring, which the source treats as task T6 (three consecutive nodes), not T2; the hypothesis now
  asks `l + 3 ≤ r`, which every use of `t2_exit` provides.
* **All eight rule hypotheses checked for `gatherRing`** (standard axioms, no `sorry`):
  `RingRRRule.finalRule_gatherRing` (T5–T8, `n ≥ 5`), `RingRRCheck.contractRule_gatherRing` (T4),
  `islandRule_gatherRing` (T3), `holeRule_gatherRing` (T2, a hole of 1–4 nodes, `n ≥ 7`),
  `fullRule_gatherRing` (no hole, `n ≥ 7`), `hole6Rule_gatherRing` (the 6-ring special case),
  `pairRule_gatherRing` (two holes of one node, `n ≥ 6`), `allTwoRule_gatherRing` (the 6-ring with
  two islands of two).  Shared tools: `holes_T4`, `holes_island`, `island_facts`,
  `frame_hole_island` (where the hole lies in a robot's frame, through `ZMod.val`),
  `twoOnes_facts`, `big_twoOnes`, `nb_twoOnes`.
* `RingRRShape.lean` (assembly, piece (a), done): `empty_in_hole` (every empty node lies in a
  hole), `island_of_oneHole` (one hole: the witness `IslI` from the node after it),
  `two_holes_shape` (two holes, in the window after the second: the first lies strictly inside),
  `inv_of_twoHoles` (holes of 1 and ≥ 2 nodes: `RingRRContract.Inv`), `to_of_twoOnes` (two holes
  of one node: `RingRRPair.TO`), `inv_of_P` (the shape `p`, `n ≥ 5`: `Inv` with `a = b = 1`).
* `RingRRAssemble.lean` (assembly, `n ≥ 7` done): `InT1`, **`V1Hyp`** (the one hypothesis: from
  task T1 outside case (ii), within `k (n + 6)` rounds the shape of T4/T5, two holes of one node,
  or on the 6-ring one hole of one node — the exit bound of §S6 with the landing shapes of the
  source's Table II), the phases `from_inv`, `from_TO`, `from_handled`, `from_T2`, `from_T3`,
  `from_full`, `gathered_stays`, `from_o2`, `small_island`, and **`gathers_ge7`**: given `V1Hyp`,
  from any configuration of `n ≥ 7` nodes that is not three consecutive nodes, not two adjacent
  nodes with three robots or more, and not every node occupied with a tower, every robot is on
  one node from round `t₀ + k (2n + 12) + 2` on.
* The 6-ring: `from_islI6`, `from_full6`, **`gathers_six`** (given `V1Hyp`, as `gathers_ge7` with
  the 6-ring shapes).  `RingRRSplit.HoleRule` / `t2_exit` now also cover the 6-ring with a hole of
  two nodes (`6 ≤ n` and `7 ≤ n ∨ r − l + 3 ≤ n`; the source's special move is only for a hole of
  one node); `holeRule_gatherRing` re-checked.
* **Still to do for the six rows** (12 Nov 2026, end of this stretch): (1) the rings of 4 and 5
  nodes — the start `p` on the 4-ring (any team: the first mover picks the gathering node, as in
  `final_gathers`), two holes of one node on the 5-ring with single robots on the pair (any team;
  the pair merges into the shape `p`), and four single robots on the 5-ring (task T2, then the
  pair); the 3-ring needs only `from_o2`; (2) the bridge from the generated classes
  (`Models.solvableStart_ring_rr`, `…_distinct`) to the acceptability hypotheses of
  `gathers_ge7` / `gathers_six` (`O3A → onThreeConsecutive`, `O2A ∧ k ≥ 3 → onTwoAdjacent`,
  `NoHoleA → everyNodeOccupied`); (3) rounds to epochs (`EpochsFit σ m T → m k ≤ T` under round
  robin) and the time `ringTime ≤ 2n + 15`; (4) the rows `ClaimTOn`, the two `ThetaBoundTimeTOn`,
  and the non-vacuity of the two `Ω(n)` rows, each with `V1Hyp` as hypothesis; (5) Theorem A of
  §S3–S4 in Lean (the case (iii) part of `V1Hyp`).
* **Lemma V.1 discharged — 12 Nov 2026 (third session).**  `RingRRV1.lean`: Theorem A as on paper
  (`lemmaA`, `lemmaB`, `thmA`), the rule link (`rule_flee`, `rule_into`), the landing from T1
  (`land_flee`, `land_into`, `inv_of_land`: two holes remain, so the exit is `p` or task T4 —
  never `o3`, `o2` or one hole), and the composition by a potential (`Phi`, `phi_step`,
  `phi_drop`, `t1_exit`: T1 outside case (ii) lasts at most `k (6n + 4)` rounds).  **`v1Hyp :
  V1Hyp`** with standard axioms only, hence **`gathers_ge7'`, `gathers_six'`** with no hypothesis:
  GATHERRING gathers every acceptable configuration of rings of `n ≥ 6` nodes within
  `k (7n + 12) + 2` rounds.  `V1Hyp`'s bound changed from `k (n + 6)` to `k (6n + 4)` (the proved
  one) and the gathering bound from `k (2n + 12) + 2` to `k (7n + 12) + 2`; both `O(n)` epochs.
  Item (5) above is done; items (1)–(4) remain, now with no hypothesis to carry.
* **Items (1)–(4) done — 12 Nov 2026 (third session, later): the six rows are booked.**
  (1) `RingRRSmall.lean`: the 4-ring from `p` (`four_p`: on four nodes the view of `p` is
  symmetric, the first mover picks the middle node, the others follow in the epoch; the rule
  facts by `decide` on the views), the 5-ring with two holes of one node and single robots on the
  pair (`five_pair`, merge into `p`) and with four single robots (`five_four`, task T2 by
  `holeRule_five`, then the pair), task T1 is impossible below five nodes and is case (ii) on
  five (`T1_five_le`, `T1_five`), and `gathers_small` (`7k + 1` rounds).  `PairRule` and
  `twoOnes_facts` now hold for `n ≥ 5` (`RingRRCheck`; the gap gives `¬ o3`).  (2)
  `RingRRClass.class_ring_rr`, `class_ring_rr_distinct` and `gathers_inst`: both classes give the
  hypotheses of `gathers_ge7'`, `gathers_six'`, `gathers_small` (`O3A` → three consecutive nodes,
  `O2A` → two adjacent nodes, `NoHoleA` → every node occupied, the 5-ring exception verbatim).
  (3) `covers_len`, `fit_mul_le`, `epochsWithin_le`: under round robin `m` epochs need `m k`
  rounds; `time_le`: at most `7n + 14` epochs (the claims ask `O(n)`; the source says `n − 3`).
  (4) Rows 1, 3, 4, 6, 8, 9 PROVED, exactly as generated, standard axioms only (tables above).
* **Next: the assembly.**  Pieces still needed: (a) from the task predicates of an arbitrary
  configuration to the witnesses the lemmas take (every empty node lies in a hole; two holes of
  sizes 1 and ≥ 2 give `RingRRContract.Inv`; one hole gives `IslI`; …); (b) the small rings
  `n ≤ 6` (the shapes whose lemmas need `n ≥ 5, 6, 7`: the 4-ring `p`, the 5-ring cases, the
  6-ring with a hole of two, the start `o2` with two robots); (c) the T1 hypothesis, as a named
  `Prop` on runs, stated to match the research lane's §S6 (`proof/gatherring-lemma-v1.md`): the
  per-epoch growth on all of T1 is **false** (§S5), so the hypothesis is the exit bound — from a
  configuration of task T1, within `O(n)` epochs a configuration of task T4/T5 (`Inv`), two holes
  of one node, or the 6-ring with one hole; the landing shape is part of the hypothesis because a
  run that leaves T1 into three consecutive nodes would not be handled (that start is unsolvable);
  (d) the time bound: `Bound.bigO size` is `∃ C, time ≤ C·n + C`, so the `O(n)`-epoch bounds of
  §S6 and of parts 1–3 suffice (no statement issue); (e) Theorem A of §S3–S4 in Lean.

**Plan for the next sessions (ranked, 12 Nov 2026).**  (a) GATHERRING on rings: 6 rows (rows 1, 4,
6, 9, and rows 3, 8, which also need the distance argument), about 5 sessions — engine-side
hole/island machinery on `ZMod n` (occupied set, holes, islands, the predicates of Table I as
decidable functions of the view), the transition graph of Table II with a potential (the size of
the biggest hole, the number of islands) and the final two epochs (`fin_gathers` already proves
T5–T7 on the 5-ring; the general one is the same argument).  About 1.2 rows per session.
(b) `A_clique` on complete graphs (row 31): 1 row, about 1.5 sessions (m1, then m2 into the
smallest batch; `|B̃|` at least halves each round; `m < minFac k` and `m ∣ k` force one batch).
About 0.7 rows per session.  Row 33 on its class is the survey's open question.  So (a) first;
its first block is the distance argument (rows 3, 8 for every rule, counted once (a) lands).

## Audit against the sources — 22 Nov 2026 (hub task 266, pilot of the engine `oblgather`: `complete-fsync-strong`, `complete-rr`, `grid-async-blind`)

Contract of 20 Nov 2026, approved with changes the same day; Step 2 of 22 Nov 2026. This section supersedes the status cells of rows 25, 29, 30, 32, 33 and 34 in the earlier sections.

* **Three rows leave PROVED: 29, 30 and 32.** Their theorems of 12 Nov proved `QuestionT`: no rule gathers every admitted start, which one failing start settles. The sources say more. [Cicerone2021Gathering] Theorems 1 and 10 (pp. 6, 13): every start of the ungatherable class fails. [Cicerone2025Gathering] §3 p. 4 and Theorem 2 p. 6: for every occupancy with two or more occupied nodes, no rule gathers all its placements (a single placement can be gatherable: `K₃`, two robots on two nodes). The rows are restated so and are STATED ONLY. `Complete.lean` proves each on one instance or one occupancy; the old facts are kept under the names `questionT_complete_rr` and `questionT_complete_fsync_strong`.
* **Rows 29 and 30 take a family of classes** `instances : ι → M.World → Prop`. A proof counts only at `ι := Σ n, Finset (Fin n)` with `Models.occClass_complete_rr`. An occupancy with no instance (fewer than two occupied nodes, `n < 3`) makes its question true by the inhabitation guard of `MeetsOn`.
* **Row 33** is the source's Theorem 16 on each Fibonacci start (`NeedsOmegaTimeEachOn`, `c = 3`). The class meets the gatherable class at `w5` by the arithmetic criterion; that a rule gathers such starts is row 31 (`CompleteClique`, PROVED).
* **Row 34**, the survey's open question, is stated (`NeedsOmegaTimeT` on the gatherable class); it is an open question and is not counted.
* **Row 25** is NOT STATED: no finite-grid network, no async scheduler. Row 26 stays a `True` placeholder, text only.
* Row 31 was booked STATED ONLY in the first table and PROVED in §Complete graphs; it is PROVED (`CompleteClique.lean`), and the first table is corrected.
* Not proved, follow-up tasks: Theorem 2 for every occupancy (rows 29, 30); Theorem 10's adversary for every ungatherable start (row 32); Theorem 16 (row 33). The sanity witnesses `complete_rr_met` and `complete_fsync_strong_met` use one robot, which the papers exclude (engine finding E5).


## Audit against the sources — 23 Nov 2026 (hub task 267, coordinator step 2b)

hypercube-rr: H1, H3, H4 FAITHFUL; H2 (row 20) restated per occupancy (`occClass_hypercube_rr`, `SOURCE_CLASSES`), STATED ONLY; the accepted proof survives as its index `occ3` ({000, 100} of Q₃). infinite-grid-rr: model routed to `assembleInfiniteGrid` (option A); G1 (row 23) `ClaimTOn` notUST O(d); G2 (row 24) per occupancy (some P2 / none: both P3 kinds), STATED ONLY; G3 `obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1` (new) Ω(d) per start (`NeedsOmegaTimeEachOn`), STATED ONLY (c = 2 is the contract's argument, not a proof); G4 `obligation_optimal_time_infinite_grid_rr` (new) Θ(d) on notUST, STATED ONLY. non-vertex-transitive-rr: model routed to `assembleNVT`; N1 (row 17) O(ℓd+n) on noTerminalOrbit with the parameter `occ`, STATED ONLY, not bookable until a witness; N2 `obligation_lb_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0` (new) Ω(d) per start, STATED ONLY; N3 gap (text) FAITHFUL; N4 (row 18) open O(d) on noTerminalOrbit, OPEN_STATED, not bookable until a witness. All three models: k ≥ 1 and gathered starts admitted (harmless; MODEL_NOTES). `Formalization/Previews/GatheringObliviousGraphs.lean` G3/G4/N2 still in place (G4 identical, G3/N2 weaker than the emitted rows): to retire. Follow-up: a Lean witness of `noTerminalOrbit_non_vertex_transitive_rr`.
