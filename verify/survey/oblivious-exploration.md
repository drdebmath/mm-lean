# `oblivious-exploration` — the goal of the family, and the state of its obligations

Audit of 24 October: the Blin and Bérard refutation labels are withdrawn. Their Lean negations use myopic one-hop robots rather than the full-visibility survey protocols. The corrected detailed rows and `docs/refutation-audit-2026-10-24.md` supersede the earlier attribution of those theorems as survey refutations.

**Status (5 Nov 2026, full view):** the grid variant is now assembled with the **full view** of
[Devismes2012Grid] (`Assemble/ObliviousGridFull.lean`, routed in `scripts/generate_models.py`;
§1.6).  Row 22 has a **non-degenerate** non-vacuity witness (three robots explore the `(1,4)`-grid
by moves, `GridFull.grid_met_nondegenerate`).  Rows 21 and 23 are **NEGATION PROVED** over the
exact generated model: three robots cannot explore the `(2,2)`-grid (Theorem 2 of the paper,
`GridTwoByTwo.twoByTwo_fails`), so "three robots explore any grid" is false as recorded.

**Status (5 Nov 2026, later):** row 22 (the grid lower bound of [Devismes2012Grid]) is
**PROVED over the exact generated model** `Models.model_grid`, on every grid of at least three
nodes, by `GeneratedGrid.lean` (§1.5). The unguarded upper-bound `Claim`s over the generated
ring models are vacuous (a program with no robot admits no ring) and rows 6, 7, 14 are false
there for the same shape reason (diagnostics, not results; `GeneratedRingUpper.lean`); in the
guarded shape `ClaimOn` with the survey's precondition, rows 15 and 16 are proved over the exact
generated model (`berard_claimOn`). The generator fix is recorded in §1.5.

**Status (5 Nov 2026):** rows 3, 4, 5, 9, 10, 11 (the agent lower bounds of
[Devismes2013Probabilistic], [Lamani2010Ring], [Flocchini2013Ring]) and rows 18, 19 (the two
lower bounds of [Blin2010Exclusive]) are **PROVED over the exact generated models**
`Models.model_ring`, `Models.model_ring_ssync` and `Models.model_ring_exclusive_perpetual`,
every ring, with non-vacuity witnesses, by
`MobilityMatters/Survey/ObliviousExploration/GeneratedRing.lean` (§1.4). No assembler or
generator change was needed. The earlier sub-family and vacuous theorems are kept.

**Status (26 Oct 2026):** the exact generated periodic-ring impossibility is discharged by
`PeriodicBridge.obligation_periodic_exclusive` in `Models.model_ring_exclusive_perpetual`.
It retains every fixed `n≥3`, `k>0`, `k|n`, `2k<n`, and supplies actual initialized,
fair, safe failing executions. The separate source endpoint permits private memory.
This exports the same previously certified source result, not a second result.
The terminating divisibility obstruction is now also discharged, including spacing two,
by `DivisibilityExport.obligation_ring` and `obligation_ring_ssync`. These are two exact
source records for one mathematical theorem (Flocchini et al., Lemma 2.1): every fixed
`n≥3`, `0<k<n`, `k∣n` admits an initialized fair FSYNC counterexecution. The actual
weak-multiplicity source interface is covered by `RingSourceResults` as well.
The completed source/native core passed the 109-export permitted-axiom audit in
`verify/batches/ring-domain-core-2026-10-26.log`.
Earlier restricted paper-model proofs and their generated-model vacuous aliases retain their prior classifications.
No exact refutation of the full-visibility source protocols is established.

Family `oblivious-exploration` has 5 variants, 25 generated obligations and 8 open questions.
The immutable data is `../MobilityMatters/data/problems/oblivious-exploration.json`;
the statements are in `MobilityMatters/Formalization/Claims.lean`, namespace
`Claims.oblivious_exploration`. Generated assumption equality alone does not certify source fidelity.

## 1. What is in Lean

The **goal of the family** is stated once, for the whole family, in Lean, in
`MobilityMatters/Survey/ObliviousExploration/Goal.lean`, on top of
`MobilityMatters.Common.Goals` (the temporal vocabulary) and
`MobilityMatters.Common.Round` (the Look-Compute-Move engine).  It reads the
survey's own specification, `Problems.ExplorePerpetual` (tagged
`-- problem: oblivious-exploration`), and its strong sibling
`Problems.ExploreInfinitelyOften`, on the walk of a robot and on the team of the
robots.

| value of the goal axis | the goal | the Lean definition | the specification it reads | sanity |
| --- | --- | --- | --- | --- |
| `terminating` | explore, then stop for good | `Survey.ObliviousExploration.TerminatingGoal` | `Problems.ExplorePerpetual` (read on the team) and the stopping condition | satisfiable (`terminatingGoal_trivial`), not vacuous (`terminatingGoal_not_trivial`) |
| `exclusive-perpetual` | explore for ever, never colliding | `Survey.ObliviousExploration.ExclusivePerpetualGoal` | `Problems.ExploreInfinitelyOften` (read on each robot) and the model's exclusivity condition | satisfiable (`exclusivePerpetualGoal_trivial`), not vacuous (`exclusivePerpetualGoal_not_trivial`) |
| `both` | both of them | `Survey.ObliviousExploration.BothGoal` | `Problems.BothGoals` | satisfiable (`bothGoal_trivial`), not vacuous (`bothGoal_not_trivial`) |

The values `terminating` and `both` of the goal axis are shared with the family
`exploration-luminous` and are defined once, in
`MobilityMatters/Problems/Exploration.lean`; the value `exclusive-perpetual` belongs
to this family alone.

The **measures** of the family - the number of robots `k` and the total number of
**moves** - are `Survey.ObliviousExploration.numRobots`,
`Survey.ObliviousExploration.movesIn` and `Survey.ObliviousExploration.totalMoves`.

The **defaults** of the family - the values of the survey's *standard* variant `ring`
and the axes the family ignores - are `defaultAssumptions` (which is exactly the list
`Claims.oblivious_exploration.assumptions_ring`, by `defaultAssumptions_eq_claims`)
and `ignoredAxes`.

Four further facts are proved, all about the family as a whole:

* `RobotExplores_iff`, `teamExplores_iff` and `teamExplores_iff_robotExplores`: the
  survey's specification, read on one robot, on the team, and the two readings
  compared - with a single robot the team's condition *is* the specification.
* `TerminatingGoal.teamExplores`, `ExclusivePerpetualGoal.teamExplores` and
  `ExclusivePerpetualGoal.robotExplores`: each goal visits every node.
* `terminatingGoal_iff`: the terminating goal of the family **is** the general
  terminating goal of `Common/Goals.lean`, for a model that says which robots are
  stopped and that a stopped robot does not move.
* `not_both_goals`: on a graph with at least two nodes, no run of the robots meets
  both the terminating goal and the exclusive perpetual goal.  This is why the survey
  puts the two goals side by side, with the value `both` above them, and why the
  value `both` asks for two algorithms.

Two facts about the **measures**: `movesIn_pos` (a round in which a robot changes
node has at least one move) and `totalMoves_pos_of_new_node` (a node that no robot
stands on at the beginning and that some robot stands on later must be entered, and
entering a node costs a move) - the survey's `Ω(n)` lower bound on the moves.

The file compiles with no `sorry`, and the theorems use only `propext`,
`Classical.choice` and `Quot.sound`.

### 1.1 The obligations: `MobilityMatters/Survey/ObliviousExploration/Proofs.lean`

The new file settles the obligations of the family over **models of the library**,
that is, over the executions of `MobilityMatters/Theorems/RingOblivious.lean` and
`MobilityMatters/Theorems/RingExclusiveLowerBounds.lean`, and it does *not* depend on
the generated models of `Models.lean` (which are being redesigned).  It contains

* the **content** of the lower bounds, as impossibilities in their own right:
  `no_three_oblivious_explore` (three oblivious robots cannot explore a ring
  perpetually, the theorem of `RingOblivious`), `no_two_oblivious_explore_exclusive`
  (two oblivious robots cannot explore a ring exclusively and perpetually from the
  evenly spaced start of an even ring) and `no_three_oblivious_explore_exclusive`
  (three of them cannot, from the evenly spaced start of a ring whose size is a
  multiple of three);
* two **models of the variant "Rings, ASYNC, exclusive perpetual"**, over those
  executions, `exclusivePerpetualModel` (two robots) and
  `exclusivePerpetualThreeModel` (three robots), with their assumption theorems;
* two **obligations discharged in those models**, both **vacuously** (the model fixes
  the team, and no algorithm of the model meets the goal in any instance), and both
  named `_vacuous` for that reason:
  `lb_agents_ring_exclusive_perpetual_vacuous` (obligation 18) and
  `lb_agents_ring_exclusive_perpetual_small_vacuous` (obligation 19, in the `k ∣ n`
  sub-family only).

The legacy names `MobilityMatters.Formalization.ObligationsRing.blin_claim_refuted`
(obligation 15) and `MobilityMatters.Formalization.Proved.no_three_oblivious_explore_a_ring`
(obligation 16) are compatibility aliases for the explicitly scoped
`myopic_blin_claim_negated` and `myopic_berard_claim_negated`. They are local one-hop
model negations, **not refutations of the full-visibility source results**. Both exact
source rows remain `STATED ONLY` in §3; aliases receive no independent result credit.
The model-level fact now derives from the canonical seven-node hand proof, not a
second copy of the argument.

### 1.2 The papers [Flocchini2013Ring] and [Lamani2010Ring] (22 Oct 2026)

`Proofs.lean`, section `PaperRing`, reads the paper files
`MobilityMatters/Papers/Flocchini2013Ring.lean` (Lemma 2.1, Theorem 4.1 part 2) and
`MobilityMatters/Papers/Lamani2010Ring.lean` (Lemma 1) in a model of the variants `ring`
and `ring-ssync` built on the **paper's** model, `paperRingModel asm P`:

* instances: the rings of `n` nodes with `P n` -- the sub-family of the survey's
  precondition (`SixFamily`: `n ≥ 12`, `6 ∣ n`; `LcmFamily`: `n = lcm(1, …, m)`, `m ≥ 3`);
* algorithms: a team of `k` robots and a protocol for every `n` (`RingAlgo`); the team is
  the measure `agents`, and the model admits an algorithm on the rings with `k < n` (the
  paper's assumption; a larger team has no tower-free start and would succeed vacuously);
* goal: from **every** tower-free start (the adversary chooses it), against every
  synchronous adversary (which also picks the edge of a robot with a symmetric view), every
  node is visited and a configuration where every robot stays is reached -- the paper's
  `Explorable`, and `RingAlgo.explorable` is the bridge;
* view: the whole ring, with multiplicities `0`, `1`, `2` (tower), unoriented.

**Scheduler.**  The goal quantifies over synchronous executions only; they are among the
executions of the SSYNC and ASYNC adversaries (by the definition of those adversaries; the
inclusion is the paper file's own caveat and is not formalised).  So an impossibility in
this model is an impossibility in the variant; the model is used for lower bounds only.

**Not vacuous.**  `paperRingModel_sixFamily_nonvacuous` and
`paperRingModel_lcmFamily_nonvacuous`: algorithms with fewer robots than the bound are
admitted on every instance, and an admitted algorithm meets the goal on an instance of the
family -- the *hole algorithm* (`holeAlgo`, `holeAlgo_explores`, not in the papers: `n - 1`
robots, the two next to the hole move into it, then all stay), with 11 robots on the
12-node ring and 5 robots on the 6-node ring (`lcm(1,2,3) = 6`).

The status word **`PROVED (SUB-FAMILY: …)`** means: the generated obligation is discharged,
not vacuously, in a model whose instances are only the rings of the named sub-family.  It
is weaker than `PROVED`.

**Why not the generated model `Models.model_ring` / `model_ring_ssync`.**  The bridge from
the paper's model to the generated model is not possible as the models stand, for four
reasons:

1. **Start policy (repaired by S5, 22 Oct 2026).**  The generated models of this family
   now have the start policy `towerFree`: the *adversary* chooses a tower-free start
   (`GraphRobotInstance.start`, admitted only when injective), as in the papers.  The
   blocker is gone; the three below remain.
2. **View.**  The generated model has `visibility := .phi1` and `multiplicity := .strong`
   (a 1-hop view with exact counts); the papers of this family give each robot the whole
   ring with multiplicities `0`/`1`/`2` (global weak multiplicity).  The 1-hop strong view
   is not a function of the paper's view, so an impossibility does not transfer by
   simulation.  Needed: the generator should give the family the papers' view (full
   visibility, global weak multiplicity), or a lemma that in the executions of the two
   proofs no node holds more than two robots (true: none in Lemma 2.1, towers of exactly
   two in Lemma 1) re-proved over `Graphs.HopView`.
3. **Executions.**  The paper file's `FsyncExec` is not an execution of the engine of
   `Common/Round.lean`; needed: a lemma turning it into an engine execution satisfying
   `graphEnv` and `Scheduler.holds .async` / `.ssync`, with the frames of the adversary
   choosing the edge of a robot with a symmetric view.
4. **The shape of the obligation over every ring.**  `Needs` and `NeedsOmegaEach` are
   per-instance: every algorithm below the bound fails on **every** ring.  Over all rings
   this is stronger than the survey's claim, and false or open in the papers' own model:
   four robots explore every odd ring `n > 7` under SSYNC (row 8, Lemma 14 of
   [Lamani2010Ring]), and whether they do under ASYNC is open question 1; seventeen robots
   explore every prime ring `n > 17` (Theorem 3.4 of [Flocchini2013Ring]), while
   `8 · 17 < log₂ n` for large primes.  Needed: the precondition of the bound ("even `n`";
   "`n = lcm(1..m)`, infinitely many `n`") as a restriction of the instances (the
   generator's `admits`, or a sub-family), or an "infinitely often" Ω-shape.

### 1.3 The bridge to the generated model (23 Oct 2026)

`MobilityMatters/Survey/ObliviousExploration/Bridge.lean` (imports `Proofs`, `Models`; to be imported by
`MobilityMatters.lean`) proves `Bridge.explorable_of_task`: a program of `obliviousRingModel`
that solves the terminating task on a ring of `n ≥ 3` nodes, for axes with weak multiplicity,
`towerFree` start, chirality `none`, exclusivity `towers`, scheduler not `sequential`, yields the
paper's `Explorable n k`.  The paper's protocol is `paperAlgo p n` (the program's action on the
reading that comes first in a well order, so that `consistent` holds); a synchronous execution of
it is simulated by an engine execution (`simExec`) whose orientation `adv t i` is the paper's
adversary choice (`chooseOrient`: the preferred reading, or, on a symmetric view, the edge
the adversary picks); a fully synchronous schedule satisfies `async` and `ssync` by
`Scheduler.holdsRun_of_fsync`.  The agreement of the two models, point by point:

| aspect | paper's model | generated model (S10, weak) | agree? |
| --- | --- | --- | --- |
| view | whole ring, multiplicity 0/1/2, unoriented | `obliviousRingSystem`, reading `min c 2`, orientation by the adversary | yes (the two readings are the two orientations) |
| symmetric view | adversary picks the edge | adversary picks the orientation, so the edge | yes |
| start | adversary, tower-free | `towerFree`, quantified in the task | yes |
| goal | every node visited, then all robots stay | every node visited, then the configuration is constant | yes (a move always changes the node, `n ≥ 3`) |
| scheduler | synchronous only | `async` / `ssync` | one direction: FSYNC runs are runs of both, so only impossibilities transfer |
| faults, chirality, exclusivity | none | `faults none`, chirality `none`, `towers` | yes (hypotheses of the bridge) |
| team | measure of the algorithm | `ObliviousRingProgram.robots`, admitted when `0 < k < n` | yes |

The generated models of `Models.lean` still carry `multiplicity := .strong` (the generator has
not yet been re-run with the weak override); the bridge is proved for the same axes with
`multiplicity := .weak` (`axesRingW`, `axesRingSsyncW`: `{ Models.axes_ring with multiplicity := .weak }`,
the assumptions of the model unchanged, `modelRingW_assumptions`).  The restricted models are
`restrictModel (assemble axes goal) Q (fun _ _ => True)` (`modelRingW Q`, `modelRingSsyncW Q`) with `Q` the
sub-family of the survey's precondition.

**Non-vacuity.**  The bridged theorems carry the suffix `_vacuous` by the rule of the lane: in
the generated asynchronous and semi-synchronous model no program that meets the goal on any ring
is formalised (the hole algorithm works against the synchronous adversary only: under SSYNC the
adversary activates one robot at a time and the hole just travels; the five- and
seventeen-robot algorithms of the papers are not formalised), so "some algorithm meets the
goal" is not established there.  The theorems are true statements about the generated model;
the non-vacuous discharges remain the `paperRingModel` ones (§1.2), where the hole algorithm is
the witness.  Reason 2 and 3 of §1.2 are removed by the bridge; reason 4 is handled by the
sub-family restriction.

### 1.4 The lower bounds over the exact generated models (5 Nov 2026)

`MobilityMatters/Survey/ObliviousExploration/GeneratedRing.lean` discharges rows 3, 4, 5, 9,
10, 11, 18 and 19 over the generated models of `Models.lean`, without restricting the
instances. The corrected shapes of 24 Oct are uniform (`QuestionOn`, `NeedsOmegaOften`), so one
failing admitted ring per algorithm suffices, and the failure comes from the divisibility
lemmas already proved **in the generated models**:

* terminating (`ring`, `ring-ssync`): every team of 1 to 4 robots divides 12, so Lemma 2.1 of
  [Flocchini2013Ring] (`PeriodicObliviousTermination.native_terminating_task_fails`) defeats
  it on the ring of twelve nodes (rows 3, 4, 9, 10). Lemma 1 of [Lamani2010Ring] is not used.
  On the ring of `lcm(1..m)` nodes, `8k < log₂ n ≤ 8m` gives `k ≤ m`, so `k ∣ n` (rows 5, 11);
* exclusive perpetual: Ilcinkas' Lemma 1 (`k ∣ n`, `2k < n`,
  `PeriodicBridge.native_task_fails_fixed`) defeats one or two robots on six nodes (row 18)
  and three robots on nine nodes (row 19).

**Non-vacuity.** The smaller values exist (`small_teams_admitted`), and in each model an
admitted algorithm meets the goal:
* `ring_met`: five robots on six nodes (`FiveSixNode.every_fair_execution`, every fair round
  schedule, upgraded to exact counts by `MultiplicityBridge`);
* `ring_ssync_met`: the same, from `FiveSixNative.admitted_solved_instance`;
* `exclusive_met`: the corrected three-robot algorithm on every ring of `n ≥ 10`, `3 ∤ n`
  (`correctedThree_solves`, through `correctedThree_fair_round`: a fair round schedule is
  repeated into a fair batch schedule of `CorrectedThree.correctedThree_sourceTask`);
* `blin_small_inhabited`: the class of row 19 is inhabited (three robots, nine nodes).

All 13 exports use only `propext`, `Classical.choice`, `Quot.sound`.

**Qualifiers.**
1. The generated models carry `multiplicity := .strong`, so robots see exact counts. The
   papers' robots have weak multiplicity. An impossibility for the stronger robots implies
   the impossibility for the weaker ones (`MultiplicityBridge`).
2. The generated `async` value is a fair round schedule, a restriction of the papers'
   ASYNC. The counterexecutions are FSYNC, so the impossibilities hold in the papers' ASYNC
   too. The non-vacuity witnesses hold for the model's run class, not for stale-view ASYNC.
3. Rows 3 and 9 are deterministic. The survey's bound of [Devismes2013Probabilistic] also
   covers probabilistic robots; that is row 13, still STATED ONLY.
4. Row 19 needs one failing ring of the class (nine nodes). The rings of four, five, seven
   and eight nodes of Theorem 1 of [Blin2010Exclusive] are not formalised.

### 1.5 The grid lower bound, and what the generated ring models can state (5 Nov 2026)

`MobilityMatters/Survey/ObliviousExploration/GeneratedGrid.lean` proves **row 22** over the
exact generated model `Models.model_grid` (`lb_devismes_grid`): every algorithm with at most two
oblivious robots fails on every grid of at least three nodes (`grid_fails`), by Theorem 1 of
[Devismes2012Grid] made explicit: under the round-robin sequential schedule (a fair round
schedule, so a run of the generated `async`), after the last tower-free configuration `D` the
configuration is a tower of two that never moves and stands on a node of `D`, so the run from
`D` (a legal tower-free start) visits at most two nodes.  The engine lemma
`confined_after_last_towerFree` is stated for every `System` and does not read the view, so the
discharge does not depend on the generated `φ = 1` view.  Also: the lower half of row 23
(`optimal_grid_lower_half`); non-vacuity `grid_met` (the trivial case `k = n`) and
`grid_small_admitted`.  All exports use only `propext`, `Classical.choice`, `Quot.sound`.

`MobilityMatters/Survey/ObliviousExploration/GeneratedRingUpper.lean` records a **shape finding**
on the generated ring models: a program with no robot is admitted on no ring (`0 < k < n`), so
the unguarded `Claim` of rows 1, 2, 8, 12, 15, 16, 17 (and the `Devismes2010Small` row) was
**vacuously true** there (the diagnostics `zeroProgram_claim`, `lamani_five_vacuous`,
`berard_vacuous`, **withdrawn 5 Nov 2026**: the Framework's `Claim` now asks its witness to admit
an instance, so the program with no robot witnesses nothing, `zeroProgram_not_witness`), and the
shapes asking something of every solver are **false** there (rows 6, 7, 14:
`lamani_time_shape_diagnostic`, `optimal_time_shape_diagnostic`,
`devismes_optimal_shape_diagnostic`, removed on 12 Nov 2026 with the model of `ring-randomized-ssync`, defect queue item 38).  These are diagnostics, not results; the rows stay
`STATED ONLY`.  The faithful shape is `ClaimOn M P` (defined there; the dual of `QuestionOn`:
the survey's precondition `P` from the data's `assumes`, and the guard "admits an instance of
the class").  In it, **rows 15 and 16 are proved over the exact generated model**
(`berard_claimOn`, `blin_claimOn`: the corrected three-robot algorithm on every ring of
`n ≥ 10`, `3 ∤ n` nodes).  Generator fix (not applied; `scripts/formalize.py` rewrites
`Claims.lean`): emit `ClaimOn` with the recorded precondition for the upper-bound rows, move
`ClaimOn` to `Formalization/Framework.lean`, and give `AgentComplexityIs` / `NeedsOmegaTime` the
same guard (or admit `k = 0` in `obliviousRingModel`, where the empty team fails at once).

### 1.6 The grid variant with the full view (5 Nov 2026)

**Model.**  `Models.model_grid` is now `Assemble.ObliviousGridFull.assemble axes_grid goal_grid`
(generator: `OBLIVIOUS_GRID_FULL_VARIANTS`).  It is the graph-robots grid model with one change:
the view is the hop view of range `a + b` (more than the diameter), so a robot sees the number of
robots on **every** node of the grid (`fullView_visible`, `fullView_colours`), in a frame the
adversary chooses among **all** the symmetries of the grid (no chirality; the paper's
worst-case resolution of symmetric moves).  The other axes are the variant's: oblivious (one
state, one colour), strong multiplicity (the paper's lower bounds assume it; its algorithms need
only weak), towers allowed, `async` read as fair atomic rounds whose trace is a fair
asynchronous trace (an ATOM schedule: the paper's impossibilities are in ATOM, its algorithms in
CORDA), the adversary's tower-free start ("every execution starting from a towerless
configuration", §2), terminating exploration.  The visibility axis is not read
(`assemble_ignores_visibility`); the assumptions are unchanged (`model_grid_assumptions`).
**The `(2,2)`- and `(3,3)`-grids are not excluded**: the survey's record has no precondition that
excludes them (its prose summary mentions them, its result record does not).

**Results** (all axioms `propext`, `Classical.choice`, `Quot.sound`; no `native_decide`):

* `GeneratedGrid.lb_devismes_grid` (row 22) transfers unchanged (the engine lemma never reads
  the view; only the explicit `φ` in the proof was updated).
* `GridFull.chain_solves`, `grid_met_nondegenerate`: an oblivious three-robot algorithm explores
  the `(1,4)`-grid from the start `{0,1,3}` and stops, against every fair schedule and every
  choice of frames (`{0,1,3} → {1,1,3} → {1,1,2}`; at most one robot is enabled at a time).  This
  is the non-degenerate witness of row 22 (`k = 3 < n = 4`).  It is a small witness, **not** the
  algorithm of [Devismes2012Grid] §4.
* `GridTwoByTwo.twoByTwo_fails`: **every** algorithm with three robots fails on the `(2,2)`-grid
  from the start `{(0,0),(0,1),(1,1)}` (Theorem 2 of the paper).  Method: a robot's view is one
  of seven classes up to the symmetries; the adversary shows every robot the canonical view of
  its class, so an algorithm acts like one of `3^7` normalised behaviours; a case tree with 39
  leaves, each closed by a lasso (an explicit fair execution, prefix plus cycle, that never visits
  a node or never stops) checked by the kernel (`check`, `decide +kernel`), and a soundness lemma
  (`sound`) that turns a checked lasso into an execution of the model.  The tree and lassos were
  found by a Python search (about 30 CPU-seconds); the file holds them as data, so the proof does
  not depend on the search.
* `GridTwoByTwo.le_three_fails`, `solver_needs_four`: no algorithm with at most three robots
  solves every admitted grid; a solver has at least four robots.
* `GridTwoByTwo.result_grid_false` (row 21) and `optimal_grid_false` (row 23): the negations of
  the two obligations as recorded.

**Still open here:** the corrected upper half -- three robots on every grid except `(2,2)` and
`(3,3)`, from every tower-free start ([Devismes2012Grid] Theorems 5 and 6, a three-phase
algorithm with some twenty configuration types) -- is not formalised; nor is Theorem 4 (`(3,3)`
needs five, proved in the paper by model checking).  A faithful statement of the corrected claim
needs `ClaimOn` with the precondition "not `(2,2)`, `(3,3)`" (a generator change in
`scripts/formalize.py`, not made here).

## 2. The model of each variant

The **model** of a variant - the `Formalization.Model` that the obligations are
stated over - is in the library.  The file
`MobilityMatters/Survey/ObliviousExploration/Models.lean` (generated by
`scripts/generate_models.py`) writes, for every one of the 5 variants of the
family:

```lean
def axes_<variant> : GraphRobotAxes where ...   -- the axes the survey records
def goal_<variant> : GraphRobotGoal where ...   -- the goal axis of the variant
noncomputable def model_<variant> : Model :=
  assemble axes_<variant> goal_<variant>

theorem model_<variant>_assumptions :
    model_<variant>.assumptions = Claims.oblivious_exploration.assumptions_<variant> := by
  decide
```

The **theorem** is the check that the model is the variant's: the assumptions of the
assembled model are the ones the survey records for that variant.  The
assembler is `MobilityMatters/Assemble/GraphRobots.lean`, which builds the model
from the components the repository already has: the schedulers
(`Schedule.IsAsync`, `Schedule.IsSSync`, `Schedule.IsFSync`), the goal
(`Problems.ExplorePerpetual`, `Problems.ExploreInfinitelyOften`, `Problems.BothGoals`,
read by `Survey/ObliviousExploration/Goal.lean`), the memory axis
(`Common.IsObliviousModel`), the networks
(`Graphs.Static`, `Graphs.Undirected`, `Graphs.IsRing`, `Graphs.IsGrid`) and the
algorithm axis (`Graphs.DeterministicStep`, `Graphs.RandomizedStep`).

### 2.1 Two things the generated models cannot state, and why the rows stay STATED ONLY

*Note (22 Oct 2026).*  The two holes below were removed by the redesign: the team is now a
measure of the algorithm (`GraphRobotProgram.robots`) and the crash budget is a parameter
of the variant (`GraphRobotAxes.crashes`).  What still keeps the obligations of the
terminating ring variants out of the generated model is listed in §1.2: the view is the
1-hop strong one (the start is the adversary's tower-free one since S5), there is no bridge from the papers'
executions, and the per-instance shapes are stronger than the survey's claims.  The two
paragraphs below are kept as the record of the earlier models.

Both facts below were established over the models as they are now; they are the
reason why most of the rows of §3 are `STATED ONLY` and not `NEGATION PROVED`.  They
are **not** refutations of the survey's claims, and they are not recorded as such.

* **The instance carries the number of robots of the team.**  `graphTask` begins with
  `alg.program.robots = w.k`, and the instances of the family have every number of
  robots; so **no** algorithm meets the goal in **every** instance, and the shape of
  every "some algorithm suffices" bound of the survey - the `Claim` of the
  Framework - is false over these models whatever its bounds.  A `NEGATION PROVED` in
  these models would say nothing about the survey.
* **The instance carries a crash budget that the fault-free environment forbids.**
  The variants of this family have the faults axis `none`, and `graphEnv` then
  demands `w.crashes = 0` of the instance; an instance with `w.crashes > 0` therefore
  has an **empty** environment, and the goal of the family is met there *vacuously*,
  by every algorithm with the right number of robots.  The lower bounds of the
  survey - "no algorithm with fewer than `b` robots meets the goal" - are therefore
  **false** over these models: the instance with one crash is a counterexample to
  each of them.  Again, this says nothing about the survey.

Both are artefacts of the shape of the model, and the models are being redesigned to
remove them (the number of robots becomes a measure of the algorithm, and the crash
budget becomes a parameter of the variant).  The proofs of §1.1 do not use the
generated models and survive the redesign.

Two further things are missing beyond the model, and they are recorded here so that
they are not lost:

* the **success probability** of the variant `ring-randomized-ssync`: the variant
  asks the robots to stop correctly with probability 1, and there is no probability
  layer in the framework;
* the **exclusivity condition** of the variant `ring-exclusive-perpetual`: the
  components `Graphs.Robots.Exclusive` and `Graphs.Robots.EdgeExclusive` are PENDING
  in `MobilityMatters/Graphs/Robots.lean`, so the goal takes the condition as a
  parameter.

An obligation of the family is therefore **stated over a concrete model**, so its
status is **STATED ONLY** until it is settled.  The status words are the ones of
`verify/survey/STATUS.md`: `PROVED` (the obligation is discharged, non-vacuously),
`NEGATION PROVED` (a survey claim is refuted by a theorem of the library, and the
refutation does not come from the shape of the model), `PROVED (VACUOUS)` (a lower
bound discharged only because the model fixes the team at the bound, or because no
algorithm meets the goal; the theorem is then named `..._vacuous`),
`PROVED (WEAKENED)` (`MobilityMatters/Formalization/Claims.lean` says the bound
"could not be read off", so the generated statement is weaker than the survey's
claim), `STATED ONLY` (stated over a concrete model, not yet settled) and
`PENDING model` (there is no model for the variant).  No row of this family reads
`PROVED` or `NEGATION PROVED` on the strength of a fact about the *shape* of a model.

The **preconditions** of the results - "from every initial configuration without
towers", "`k` divides `n`", "even `n`", "`n > 8`" - are hypotheses of the
obligations, not part of the goal; they are recorded with the obligations in
`MobilityMatters/Formalization/Claims.lean`.

## 3. The obligations, one row each

| # | variant | the Lean obligation | the survey's claim | the goal of the variant | status |
| --- | --- | --- | --- | --- | --- |
| 1 | `ring` | `Claims.oblivious_exploration.obligation_Flocchini2013Ring_ring_0` | Survey result [Flocchini2013Ring] (role "introductory"): `O(log n)` agents; Theorem 4.1 gives the least `k ≥ 17` co-prime with `n` … | `TerminatingGoal` | PROVED (`RingRemaining.flocchini_row`) — hub task 905, accepted 8 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY. Restated by hub task 297 (ruling 22 Nov 2026, (2)): Thm 3.4 per (n, k) [`TeamSolvesAt`, 17 ≤ k < n, gcd(n, k) = 1] ∧ Thm 4.1 part 1 [∃ C N, n ≥ N → some k ≤ C·log₂ n + C solves]. **In a stronger model** than the source (robots know `n`, `RingWholeView/Base.lean` l.55; exact-count multiplicity, not weak; ASYNC = fair atomic rounds, not CORDA): a proof here would not be the source's result in the source's model. The uniform reading is refuted in the Lean model for a shape reason (one program has one team); the source is not contradicted (argued from abstract scratch lemmas, not library). |
| 2 | `ring` | `Claims.oblivious_exploration.obligation_Lamani2010Ring_ring_1` | Survey result [Lamani2010Ring] (role "best"): 5 agents, `O(n)` time, which is optimal … | `TerminatingGoal` | PROVED (`RingRemaining.lamani_row`) — hub task 905, accepted 8 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY. The agents part is stated on the source's class (`ClaimTOn`, n coprime with 5) **in a stronger model** (as row 1). The O(n) moves are NOT STATED (no move measure; #799). Uniform reading: as row 1. |
| 3 | `ring` | `Claims.oblivious_exploration.obligation_lb_Devismes2013Probabilistic_ring_0` | Survey lower bound [Devismes2013Probabilistic] on the measure `agents`: at least 4.  Bottleneck: memory. | `TerminatingGoal` | PROVED, **uniform reading, weaker than Cor 2 / Lemma 1**; per-n content in `obligation_optimal_agents_ring` (hub task 297, ruling (1)) (`GeneratedRing.lb_devismes_ring`, over the exact generated model `Models.model_ring`, every ring): every team of 1–3 robots divides 12, so Lemma 2.1 of [Flocchini2013Ring] (`PeriodicObliviousTermination.native_terminating_task_fails`, in the generated model) defeats it on the ring of twelve nodes. Non-vacuity: `GeneratedRing.ring_met` (five robots solve the six-node ring under every fair round schedule) and `small_teams_admitted`. Qualifiers: deterministic only (the survey's bound also covers probabilistic robots, row 13); exact-count multiplicity (stronger robots than the papers', so the bound is at least the survey's). Earlier: `lb_agents_ring_devismes_sixFamily` (paper model, `SixFamily`) and `Bridge.lb_agents_ring_devismes_sixFamily_generated_vacuous` — **statement corrected 24 Oct** (uniform `QuestionOn` with at most three agents; `verify/ranking-notes.md`, "Needs rows: audit 24 Oct") |
| 4 | `ring` | `Claims.oblivious_exploration.obligation_lb_Lamani2010Ring_ring_1` | Survey lower bound [Lamani2010Ring] on the measure `agents`: at least 5.  Bottleneck: symmetry breaking. | `TerminatingGoal` | PROVED, **uniform reading, weaker than Cor 2 / Lemma 1**; per-n content in `obligation_optimal_agents_ring` (hub task 297, ruling (1)) (`GeneratedRing.lb_lamani_ring`, over `Models.model_ring`, every ring): every team of 1–4 robots divides 12, so Lemma 2.1 defeats it on the ring of twelve nodes; Lemma 1 of [Lamani2010Ring] is not needed for the uniform shape (it remains the per-instance content on `SixFamily`, `lb_agents_ring_lamani_sixFamily`). Non-vacuity: `GeneratedRing.ring_met`, `small_teams_admitted`. Earlier generated-model alias: `Bridge.lb_agents_ring_lamani_sixFamily_generated_vacuous` — **statement corrected 24 Oct** (uniform `QuestionOn` with at most four agents; the per-instance `Needs` was false on the odd rings; `verify/ranking-notes.md`, "Needs rows: audit 24 Oct") |
| 5 | `ring` | `Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_3` | Survey lower bound [Flocchini2013Ring] on the measure `agents`: at least `Ω(log n)`.  Bottleneck: symmetry breaking. | `TerminatingGoal` | PROVED (`GeneratedRing.lb_flocchini_ring`, over `Models.model_ring`, constant `8`): on the ring of `lcm(1..N+512)` nodes the one-robot program is admitted and below the bound, and an admitted team with `8k < log₂ n ≤ 8m` has `k ≤ m`, so `k ∣ n` and Lemma 2.1 defeats it (Theorem 4.1 part 2 of [Flocchini2013Ring]). Non-vacuity: `GeneratedRing.ring_met`. Earlier: `lb_agents_ring_flocchini_lcmFamily` (paper model) and `Bridge.lb_agents_ring_flocchini_lcmFamily_generated_vacuous` — **statement corrected 24 Oct** (`NeedsOmegaOften`; the per-instance `NeedsOmegaEach` was false (seventeen robots explore the prime rings); `verify/ranking-notes.md`, "Needs rows: audit 24 Oct") |
| 6 | `ring` | `Claims.oblivious_exploration.obligation_lb_Lamani2010Ring_ring_4` | Survey lower bound [Lamani2010Ring] on the measure `time`: at least `Ω(n)`.  Bottleneck: every node visited. | `TerminatingGoal` | NOT STATED (hub task 297: no move measure, #799). The old shape `NeedsOmegaTime model_ring size`, written out, is false over `model_ring` (`GeneratedRingUpper.lamani_time_shape_diagnostic`, a diagnostic). |
| 7 | `ring` | `Claims.oblivious_exploration.obligation_optimal_time_ring` | Survey optimality: the measure `time` of the variant is tight (`Θ(n)` moves with five robots) … | `TerminatingGoal` | NOT STATED (hub task 297: no move measure). The old `ThetaBoundTimeT` shape, written out, is false (`GeneratedRingUpper.optimal_time_shape_diagnostic`). |
| 8 | `ring-ssync` | `Claims.oblivious_exploration.obligation_Lamani2010Ring_ring_ssync_0` | Survey result [Lamani2010Ring] (role "best"): 4 agents; algorithm Exploration-odd, for odd `n > 7` … | `TerminatingGoal` | PROVED (`RowsRingSsync.lamani_row`) — exact bound statement; caveat: by the library's own program; the paper's Algorithms 5-8 are not formalised — hub task 6094, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY: the appendix algorithm (Lemmas 6-14) is NOT STATED in the paper file; the claim needs odd `n > 7`, which the obligation does not carry |
| 9 | `ring-ssync` | `Claims.oblivious_exploration.obligation_lb_Devismes2013Probabilistic_ring_ssync_0` | Survey lower bound [Devismes2013Probabilistic] on the measure `agents`: at least 4.  Bottleneck: memory. | `TerminatingGoal` | PROVED (`GeneratedRing.lb_devismes_ring_ssync`, over `Models.model_ring_ssync`), as row 3. Non-vacuity: `GeneratedRing.ring_ssync_met` (`FiveSixNative.admitted_solved_instance`). Earlier: `lb_agents_ring_ssync_devismes_sixFamily`, `Bridge.lb_agents_ring_ssync_devismes_sixFamily_generated_vacuous` — **statement corrected 24 Oct** (as row 3) |
| 10 | `ring-ssync` | `Claims.oblivious_exploration.obligation_lb_Lamani2010Ring_ring_ssync_1` | Survey lower bound [Lamani2010Ring] on the measure `agents`: at least 5.  Bottleneck: symmetry breaking. | `TerminatingGoal` | PROVED (`GeneratedRing.lb_lamani_ring_ssync`, over `Models.model_ring_ssync`), as row 4 (the uniform shape is consistent with row 8: four robots fail on the ring of twelve nodes). Non-vacuity: `GeneratedRing.ring_ssync_met`. Earlier: `lb_agents_ring_ssync_lamani_sixFamily`, `Bridge.lb_agents_ring_ssync_lamani_sixFamily_generated_vacuous` — **statement corrected 24 Oct** (as row 4) |
| 11 | `ring-ssync` | `Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_ssync_3` | Survey lower bound [Flocchini2013Ring] on the measure `agents`: at least `Ω(log n)`.  Bottleneck: symmetry breaking. | `TerminatingGoal` | PROVED (`GeneratedRing.lb_flocchini_ring_ssync`, over `Models.model_ring_ssync`, constant `8`), as row 5. Non-vacuity: `GeneratedRing.ring_ssync_met`. Earlier: `lb_agents_ring_ssync_flocchini_lcmFamily`, `Bridge.lb_agents_ring_ssync_flocchini_lcmFamily_generated_vacuous` — **statement corrected 24 Oct** (as row 5) |
| 12 | `ring-randomized-ssync` | `Claims.oblivious_exploration.obligation_Devismes2013Probabilistic_ring_randomized_ssync_0` | Survey result [Devismes2013Probabilistic] (role "best"): 4 agents, for every `n > 8` … | `TerminatingGoal` | PROVED (`RingRandomizedSsyncUpper.obligation_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model`) — hub task 6390, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task #298): stated on the source's range, `ClaimOn M (fun w => 8 < M.size w) (atMost 4) finite finite finite` (RR-6838 Thm 3, p. 23); no generated model: a proof over a hand-chosen M does not count. Towerless starts and multiplicity detection unstated (no model). Flag: possible gap in the report's proof of Lemma 7, case 4(c), printed p. 21 (`Theorems.RingProbabilisticTime.trap`); caveats: only the 2009 report RR-6838 was read (the survey cites the TCS 2013 article); only rule 4(c) of Algorithm 2 is formalised; the trap scheduler is fair with probability 1, not on every path (`trap_not_pathwise_fair`), while the paper's fairness is a predicate on computations (p. 6). proof submitted 23 Dec 2026 (hub task 6390: `RingRandomizedSsyncUpper.obligation_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model`, `MobilityMatters/Survey/ObliviousExploration/Rows/RingRandomizedSsyncUpper.lean`; independent automated review ok; coordinator acceptance pending) |
| 13 | `ring-randomized-ssync` | `Claims.oblivious_exploration.obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0` | Survey lower bound [Devismes2013Probabilistic] on the measure `agents`: at least 4.  Bottleneck: memory. | `TerminatingGoal` | PROVED (`RingRandomizedSsyncLower.obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model`) — hub task 6386, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task #298): FAITHFUL in shape (uniform reading `QuestionOn M (fun _ => True) (atMost 3)`, weaker than the per-n Cor 2, RR-6838 p. 15; the per-instance reading is false for n <= k); no generated model: a proof over a hand-chosen M does not count. The variant has no generated model since 12 Nov 2026 (defect queue item 38: the graph-robots engine has no random source). Lemma 5 orbit count proved (`RingRandomizedSsync.distinguishable_tower_offsets_card_le_half`); the extraction of the n - 2 distinguishable tower configurations from a computation is not formalised. |
| 14 | `ring-randomized-ssync` | `Claims.oblivious_exploration.obligation_optimal_agents_ring_randomized_ssync` | Survey optimality: the measure `agents` of the variant is tight: four, for every `n > 4`. | `TerminatingGoal` | PROVED (`Part2.obligation_optimal_agents_ring_randomized_ssync_at_model`) — hub task 6391, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task #298): restated `AgentComplexityIsOn M (fun w => 4 < M.size w) 4` (the guard keeps out a program that admits no instance of the class, which falsifies the unguarded lower half, Framework/Complexity.lean); the upper half combines the two algorithms ([Devismes2013Probabilistic] n > 8, [Devismes2010Small] 4 < n <= 8) by case on n, which neither paper states, and carries the flag of row 12; no generated model: a proof over a hand-chosen M does not count. proof submitted 23 Dec 2026 (hub task 6391: `RowsRingRandomizedSsync.Part2.obligation_optimal_agents_ring_randomized_ssync_at_model`, `MobilityMatters/Survey/ObliviousExploration/Rows/RingRandomizedSsync/Part2.lean`; independent automated review ok; coordinator acceptance pending) |
| 15 | `ring-exclusive-perpetual` | `Claims.oblivious_exploration.obligation_Blin2010Exclusive_ring_exclusive_perpetual_0` | Survey result [Blin2010Exclusive] (role "introductory"): 3 agents; the published algorithm is not correct as it stands … | `ExclusivePerpetualGoal` | PROVED (`RingThreeAsync.blin_async`) — hub task 7306, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 3836c2f69), in full ASYNC with outdated views, at the reviewed model `model_ring_exclusive_perpetual_async`. Caveat: by the corrected program of [Berard2016Formal]; the published algorithm of [Blin2010Exclusive] is not correct in ASYNC; `n ≥ 10`, `3 ∤ n`. Earlier: proved (ATOMIC FAIR ROUNDS) — 6 Nov 2026: the former `Claim` was vacuously true over the generated model until the inhabitation guard of 5 Nov 2026 (the program with no robot admits no ring; the diagnostic `berard_vacuous` is withdrawn, `GeneratedRingUpper.zeroProgram_not_witness`) and the obligation omits the survey's precondition `n ≥ 10`, `3 ∤ n`. The faithful statement is proved (5 Nov): `GeneratedRingUpper.blin_claimOn` — `ClaimOn model_ring_exclusive_perpetual BerardRing (≤ 3)` over the exact generated model, with the guard, discharged by the corrected algorithm of [Berard2016Formal] (the published one is not correct under the papers' ASYNC). The generator now emits guarded `ClaimOn` with this precondition; `GeneratedRingUpper.blin_generated` passes targeted Lean checking. Its scheduler is fair atomic rounds, not full stale-view ASYNC. Refutation label withdrawn 24 Oct (myopic model). |
| 16 | `ring-exclusive-perpetual` | `Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1` | Survey result [Berard2016Formal] (role "best"): 3 agents, for every `n ≥ 10` with `3 ∤ n` … | `ExclusivePerpetualGoal` | PROVED (`RingThreeAsync.berard_async`) — hub task 7306, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 3836c2f69), in full ASYNC with outdated views, at the reviewed model `model_ring_exclusive_perpetual_async`. Caveat: `n ≥ 10`, `3 ∤ n`, as in the source. Earlier: proved (ATOMIC FAIR ROUNDS) — 6 Nov 2026: the generated statement now uses guarded `ClaimOn`; `GeneratedRingUpper.berard_generated` passes targeted Lean checking (formerly a vacuous `Claim`, as row 15; the guard of 5 Nov 2026 removes the vacuous witness). The faithful statement is proved (5 Nov): `GeneratedRingUpper.berard_claimOn` — three robots, every ring of `n ≥ 10`, `3 ∤ n` nodes, every tower-free start, every fair round schedule of the exact generated model (`CorrectedThree.program`, node and edge safety proved), with the guard (admitted on the ring of ten nodes). Qualifier: the generated `async` is atomic fair rounds (the corrected algorithm is also proved for simultaneous stale-view batches, `CorrectedThreeSource`). Refutation label withdrawn 24 Oct. |
| 17 | `ring-exclusive-perpetual` | `Claims.oblivious_exploration.obligation_DAngelo2015Unified_ring_exclusive_perpetual_2` | Survey result [DAngelo2015Unified] (role "other"): `5 ≤ k ≤ n - 3` agents, from rigid starts … | `ExclusivePerpetualGoal` | STATED ONLY — FALSE AT MODEL (`RingExclusivePerpetualRemaining.not_obligation_DAngelo2015Unified_ring_exclusive_perpetual_2_at_model`), hub task 906: the model admits evenly spaced starts; the source assumes rigid starts, so it is not contradicted. Earlier: STATED ONLY |
| 18 | `ring-exclusive-perpetual` | `Claims.oblivious_exploration.obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0` | Survey lower bound [Blin2010Exclusive] on the measure `agents`: at least 3.  Bottleneck: symmetry breaking. | `ExclusivePerpetualGoal` | PROVED (`GeneratedRing.lb_blin_exclusive`, over the exact generated model `Models.model_ring_exclusive_perpetual`, every ring): one or two robots fail on the ring of six nodes (Ilcinkas' Lemma 1, `k ∣ n`, `2k < n`; `PeriodicBridge.native_task_fails_fixed`, in the generated model). Non-vacuity: `GeneratedRing.exclusive_met` (the corrected three-robot algorithm of [Berard2016Formal] solves every ring of `n ≥ 10`, `3 ∤ n` nodes under every fair round schedule, `correctedThree_solves`; safety proved, not assumed) and `small_teams_admitted`. Earlier: `lb_agents_ring_exclusive_perpetual_vacuous` (team-fixing model) — **statement corrected 24 Oct** (uniform `QuestionOn` with at most two agents; `verify/ranking-notes.md`, "Needs rows: audit 24 Oct") |
| 19 | `ring-exclusive-perpetual` | `Claims.oblivious_exploration.obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1` | Survey lower bound [Blin2010Exclusive] on the measure `agents`: at least *impossible* (three robots and `n < 10`).  Bottleneck: symmetry breaking. | `ExclusivePerpetualGoal` | PROVED (`GeneratedRing.lb_blin_exclusive_small`, over `Models.model_ring_exclusive_perpetual`): a three-robot algorithm fails on the ring of nine nodes (`3 ∣ 9`, `6 < 9`), a ring of the class. Class inhabited: `GeneratedRing.blin_small_inhabited`; model not degenerate: `GeneratedRing.exclusive_met`. Qualifier: the uniform shape needs one failing ring of the class; the per-ring impossibilities of Theorem 1 of [Blin2010Exclusive] for `n = 4, 5, 7, 8` (from specific starts) are not formalised. Earlier: `lb_agents_ring_exclusive_perpetual_small_vacuous` — **statement corrected 24 Oct** (`QuestionOn (size < 10)` with three agents; `verify/ranking-notes.md`, "Needs rows: audit 24 Oct") |
| 20 | `ring-exclusive-perpetual` | `Claims.oblivious_exploration.obligation_lb_Ilcinkas2019Exploration_ring_exclusive_perpetual_2` | Ilcinkas Lemma 1: fixed positive k divides n, n≥3, 2k<n; evenly spaced hard start; private-memory strengthening. | `ExclusivePerpetualGoal` | PROVED — `PeriodicBridge.obligation_periodic_exclusive`, with arbitrary-memory source endpoint `source_periodic_exclusive_obstruction`; exact native count views, initialized fair FSYNC witness, node/edge safety and failed per-robot recurrence. |
| 21 | `grid` | `Claims.oblivious_exploration.obligation_Devismes2012Grid_grid_0` | Survey result [Devismes2012Grid] (role "best"): 3 agents. | `TerminatingGoal` | NEGATION PROVED — 5 Nov, over the exact generated model with the full view (`Assemble/ObliviousGridFull.lean`): `GridTwoByTwo.result_grid_false`. Three robots fail on the `(2,2)`-grid (`twoByTwo_fails`, Theorem 2 of [Devismes2012Grid]; two fail on every grid of at least three nodes, `GeneratedGrid.grid_fails`), so no algorithm with at most three robots solves every admitted grid (`le_three_fails`). The record is false as stated: it has no precondition excluding the `(2,2)`/`(3,3)`-grids (the survey's own summary says "four for 2×2, five for 3×3"). The corrected claim (three robots on every other grid, Theorems 5–6) is not formalised and needs `ClaimOn` with that precondition **Restated 19 Nov 2026 (audit #296):** `ClaimOn M instances (atMost 3) …` on the class `Models.threeRobotGrid_grid` (every grid but (2,2), (3,3)); STATED ONLY. `GridTwoByTwo.result_grid_false` now states the unrestricted proposition (the record as first generated). Upper row over fair SSYNC (GR-async) and strong multiplicity: weaker than the paper's CORDA / weak-multiplicity algorithm. |
| 22 | `grid` | `Claims.oblivious_exploration.obligation_lb_Devismes2012Grid_grid_0` | Survey lower bound [Devismes2012Grid] on the measure `agents`: at least 3.  Bottleneck: symmetry. | `TerminatingGoal` | PROVED — 5 Nov; non-degenerate witness (5 Nov, full view): `GridFull.grid_met_nondegenerate`, three oblivious robots explore the `(1,4)`-grid by moves and stop (`chain_solves`; `k = 3 < n = 4`). Proof: `GeneratedGrid.lb_devismes_grid`, over the exact generated model `Models.model_grid`: every algorithm with at most two robots fails on **every** grid of at least three nodes (`GeneratedGrid.grid_fails`; Theorem 1 of [Devismes2012Grid]: a sequential run, the last tower-free configuration, the tower that cannot move). The engine lemma `confined_after_last_towerFree` holds for every `System`, so the proof does not read the view; the generated model now has the paper's full view (`Assemble/ObliviousGridFull.lean`). Also: `GeneratedGrid.grid_met` (the trivial case `k = n`), `grid_small_admitted`. Earlier: **statement corrected 24 Oct** (uniform `QuestionOn`; the per-instance `Needs` was false on the grid of three nodes in a row, started at its ends) Audit #296: FAITHFUL over all grids (ruling item 3); deterministic algorithms only (the survey's "or probabilistic" is not covered). |
| 23 | `grid` | `Claims.oblivious_exploration.obligation_optimal_agents_grid` | Survey optimality: the measure `agents` of the variant is tight: three. | `TerminatingGoal` | NEGATION PROVED — 5 Nov, over the exact generated model with the full view: `GridTwoByTwo.optimal_grid_false` (the upper half fails at the `(2,2)`-grid; a solver of every admitted grid has at least four robots, `solver_needs_four`). Lower half PROVED (`GeneratedGrid.optimal_grid_lower_half`). As for row 21, the record omits the `(2,2)`/`(3,3)` exceptions; the corrected optimality (three on every other grid) is not formalised **Restated 19 Nov 2026 (audit #296):** `AgentComplexityIsOn M instances 3` on the class `Models.threeRobotGrid_grid`; STATED ONLY. `GridTwoByTwo.optimal_grid_false` now states the unrestricted `¬ AgentComplexityIs model_grid 3`. |
| 24 | `ring` | `Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_2` | Flocchini Lemma 2.1: for every fixed n≥3 and 0<k<n with k dividing n, an evenly spaced start prevents deterministic oblivious terminating exploration. | `TerminatingGoal` | PROVED — `DivisibilityExport.obligation_ring`; actual native initialized fair FSYNC counterexecution, including spacing two. Unconditional scoped impossibility; no numerical minimum or positive ASYNC certification is inferred. |
| 25 | `ring-ssync` | `Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_ssync_2` | The same Flocchini Lemma 2.1, under SSYNC. | `TerminatingGoal` | PROVED — `DivisibilityExport.obligation_ring_ssync`; same canonical source theorem as row 24, with every applicable fixed size and team retained. |

Rows 15 and 16 are **not refuted**. The historical negations use one-hop exact-count
views, arbitrary starts (including towers), SSYNC executions and node recurrence.
The source protocols use full visibility and exclusive perpetual exploration; the
Bérard record additionally specifies `n ≥ 10`, `3 ∤ n` and tower-free starts. A
weaker goal yields an impossibility implication only with matching capabilities and
executions. It does not turn a myopic result into a stronger full-visibility result.
The scoped names and compatibility aliases above preserve the old theorem types,
not a source-fidelity claim. See `docs/canonical-formalization-plan.md`.

*Superseded 5 Nov 2026 by §1.4: rows 18 and 19 are now PROVED over the generated model
(`GeneratedRing.lb_blin_exclusive`, `GeneratedRing.lb_blin_exclusive_small`). The paragraph
below records the earlier vacuous discharges, which are kept.*

The two vacuous discharges of rows 18 and 19 are in
`MobilityMatters/Survey/ObliviousExploration/Proofs.lean`, in the models
`exclusivePerpetualModel` and `exclusivePerpetualThreeModel`.  Their *content* is not
empty - it is the theorem of the library that **two** (resp. **three**) oblivious
robots cannot explore a ring exclusively and perpetually from the evenly spaced start
- but the discharge is vacuous: the model fixes the team, and no algorithm of the
model meets the goal in any instance.  Row 19 is discharged in the `k ∣ n`
sub-family only (the rings of six and nine nodes); the rings of four, five, seven
and eight nodes are not covered by the library.

## 4. The open questions of the family

| # | variant | the Lean obligation | the question of the survey | the goal of the variant | status |
| --- | --- | --- | --- | --- | --- |
| 1 | `ring` | `Claims.oblivious_exploration.open_ring_oblivious_exploration_0` | Can four robots explore and stop on every ring of odd size `n` under ASYNC? Four suffice under SSYNC for odd `n > 7` … | `TerminatingGoal` | OPEN, NOT STATED (hub task 297: engine ASYNC = fair atomic rounds, GR-async; the question is about CORDA). |
| 2 | `ring` | `Claims.oblivious_exploration.open_ring_oblivious_exploration_1` | For which pairs `(n, k)` can `k` robots explore an `n`-node ring? In particular, is exploration impossible whenever `gcd(n, k) > 1` and `k < n`, as conjectured in [Lamani2010Ring]? | `TerminatingGoal` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True` (`proof/placeholder-audit-2026-11-11.md`; skipped by the script of be2ec7ab); earlier: STATED ONLY |
| 3 | `ring` | `Claims.oblivious_exploration.open_ring_oblivious_exploration_2` | What is the minimum number of robots when `n` is a multiple of 5? | `TerminatingGoal` | OPEN, NOT STATED (hub task 297: one program has one team; the per-n `LeastTeamAt` reading is settled by the restated row 1 and was refused by the ruling). |
| 4 | `ring-ssync` | `Claims.oblivious_exploration.open_ring_ssync_oblivious_exploration_0` | What is the minimum number of robots under SSYNC when `n` is a multiple of 10 (four and five robots are impossible)? | `TerminatingGoal` | STATED ONLY (statement changed 12 Nov 2026: `∃ c, AgentComplexityIsOn M (fun w => 10 ∣ M.size w) c`, the least team on the rings of size a multiple of 10; it was over every ring) |
| 5 | `ring-randomized-ssync` | `Claims.oblivious_exploration.open_ring_randomized_ssync_oblivious_exploration_0` | How many moves (or rounds) do four probabilistic robots need to explore a ring of `n` nodes and stop, and how does the time decrease when more robots are used? | `TerminatingGoal` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS: the generated statement is the placeholder `True` (text only; the question, RR-6838 §5 item 2 p. 24, names no measure the model states; hub task #298). Earlier: 11 Nov 2026 placeholder audit (`proof/placeholder-audit-2026-11-11.md`). R5 time optimality (no declaration): 'unknown' FAITHFUL (RR-6838 §5 item 2, p. 24: 'the efficiency (in terms of exploring time) is only proved to be finite'); same flag as row 12. |
| 6 | `ring-exclusive-perpetual` | `Claims.oblivious_exploration.open_ring_exclusive_perpetual_oblivious_exploration_0` | What is the minimum number of robots for exclusive perpetual exploration of a ring whose size is a multiple of 3, from every configuration without towers? | `ExclusivePerpetualGoal` | STATED ONLY (statement changed 12 Nov 2026: `∃ c, AgentComplexityIsOn M (fun w => 3 ∣ M.size w) c`, the least team on the rings of size a multiple of 3; the tower-free starts are the variant's) |
| 7 | `ring-exclusive-perpetual` | `Claims.oblivious_exploration.open_ring_exclusive_perpetual_oblivious_exploration_1` | Would coin flips help in the cases where deterministic exclusive perpetual exploration is impossible? | `ExclusivePerpetualGoal` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True` (`proof/placeholder-audit-2026-11-11.md`; skipped by the script of be2ec7ab); earlier: STATED ONLY |
| 8 | `ring-exclusive-perpetual` | `Claims.oblivious_exploration.open_ring_exclusive_perpetual_oblivious_exploration_2` | What is the largest team that can explore exclusively and perpetually from every configuration without towers? | `ExclusivePerpetualGoal` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True` (`proof/placeholder-audit-2026-11-11.md`; skipped by the script of be2ec7ab); earlier: STATED ONLY |

The questions stay `STATED ONLY` for the same reason as the obligations: the library
has no algorithm for the goals of the family, so the upper halves of the questions
(the existence of an algorithm, the value of the complexity) cannot be stated, and
the lower halves are discharged in §1.1 only in the vacuous models of the library.
Two of our own results bear on the questions without settling them, and are recorded
here so that they are not lost:

* `proof/ring-odd-four-async.md` claims an algorithm-specific counterexample
  to *Exploration-odd* under ASYNC for every odd `n ≥ 13`: a run reaches a final
  configuration after visiting only nodes `1, …, 8`. Its referee reports a hand
  replay and independent simulations for `n = 13, …, 25`; these are not a Lean
  proof. `MobilityMatters/Theorems/RingOddFourAsync.lean` is **partial**: it does
  not prove the execution-state chain or the report's counterexample theorem.
  Its `counterFair` proves fairness of a separate event stream, not fairness or
  validity of `counterExec`. The report's source-program fidelity and full
  ASYNC correspondence are not certified here. The claim is algorithm-specific,
  not an impossibility for four robots; the question of row 1 stays open.
* `MobilityMatters/Theorems/RingProbabilisticTime.lean` formalizes a specific
  rule-4(c) trap from the RR-6838 report, on `n = 4L + 3` with `L ≥ 2`, from its
  prescribed tower-free start. The computation never reaches the modeled terminal
  configuration; the separate `ProbabilisticContract` and
  `ProbabilisticExpectedTime` modules establish almost-sure fairness and infinite
  expected first-terminal time for the specified adaptive sequential policy under
  independent fair coins. That policy is **not** fair on every raw coin stream.
  The full report-program/native-program bridge and journal-version fidelity are
  not established here. This is not an impossibility for every four-robot algorithm;
  the randomized upper-bound and time-question rows remain **STATED ONLY**.

## 5. Parameterized symmetry obstructions

The Ilcinkas exclusive-perpetual record is now emitted by the actual generator as
`obligation_lb_Ilcinkas2019Exploration_ring_exclusive_perpetual_2`. Its framework-only
`PeriodicRingQuestion` fixes size and team before solver quantification; the generated
assumption proof and native bridge discharge the exact obligation. The source's
private-memory strengthening is separately proved by `source_periodic_exclusive_obstruction`.
The statement is not a claim that every start fails: one allowed evenly spaced start
and failing run are constructed for each candidate program. This is unconditional
impossibility, so no successful solver inside that impossible class is asserted.

The separate Flocchini terminating divisibility record remains text-only in the generator.
`Papers.Flocchini2013Ring.lemma2_1`, re-exported as `no_explore_of_dvd`, is a paper-model
result; it is not replaced by this exclusive-perpetual export.

## 6. The variants, and how many obligations each has

| variant | obligations | open questions | status |
| --- | --- | --- | --- |
| `ring` (the standard variant) | 8 | 3 | 4 PROVED (rows 3, 4, 5 over the generated model by `GeneratedRing`, 5 Nov; row 24), 4 STATED ONLY |
| `ring-ssync` | 5 | 1 | 4 PROVED (rows 9, 10, 11 by `GeneratedRing`; row 25), 1 STATED ONLY |
| `ring-randomized-ssync` | 4 | 1 | 4 STATED ONLY (R1, R2, R3, R4; hub task #298), 1 open VACUOUS |
| `ring-exclusive-perpetual` | 6 | 3 | 3 PROVED (rows 18, 19 by `GeneratedRing`; row 20), 3 STATED ONLY |
| `grid` | 3 | 0 | 1 PROVED (row 22, `GeneratedGrid`, 5 Nov), 2 STATED ONLY |
| **total** | **25** | **8** | **12 PROVED, 13 STATED ONLY** |

## 7. What would settle the rest

* **The terminating variants.**  The agent lower bounds of [Flocchini2013Ring],
  [Lamani2010Ring] and [Devismes2013Probabilistic] are now proved over the generated models,
  in their corrected uniform shapes (§1.4, 5 Nov). What remains are the upper bounds (the
  five- and seventeen-robot algorithms for every ring, rows 1, 2, 8), the time rows 6 and 7,
  and the probabilistic rows 12 to 14.  Apart
  from the paper files, the library has no theorem about *terminating*
  exploration by **oblivious** robots: the theorems of `RingCrashTerminating.lean` are
  about robots *with lights*, and `RingOblivious.lean` is about *perpetual*
  exploration.  The symmetry argument that would settle the lower bounds is the one
  of [Flocchini2013Ring] and [Blin2010Exclusive] (a lone robot, or a tower of `k`
  robots, sees the same picture for ever, so it either never moves or never stops);
  it is not yet formalised for the model of the family.
* **The grid variant.**  Row 22 is proved (§1.5) with a non-degenerate witness; rows 21 and 23
  are refuted as recorded over the full-view model (§1.6).  The corrected upper half (three
  robots on every grid but `(2,2)`, `(3,3)`) is not formalised.  Before 5 Nov nothing in the library was about oblivious robots on a grid;
  the grid theorems of the library (`GridThreeRobotsTwoColours.lean`,
  `GridTwoRobots.lean`) are about robots *with lights*.
* **The randomized variant.**  The success probability (the goal of the variant is
  termination with probability `1`) has no layer in the generated framework. The
  RR-6838 rule-4(c) trap is specific to one modeled algorithm case and scheduler;
  its relation to the full source program and the journal version remains unverified.

## Native ring proofs added on 26 October

`RingSmallTeamsBridge`, `RingEvenTeams`, and `RingSourceResults` prove actual
one-, two-, and positive even-team obstructions, with node collisions and opposite
exchanges treated as goal failures rather than excluding the counterexecution.
The even-team theorem permits arbitrary common private memory. These endpoints do
not by themselves certify the older numerical-minimum wrappers.

`MoveLowerBound` proves that covering an n-node ring with k robots requires at
least n-k actual moves, including simultaneous arrivals and towers. The generated
time obligations still use the defective legacy zero measure and remain stated only.

`RingAsyncBatches` and `RingBatchWitness` provide simultaneous Look/Compute/Move
batches, saved Look frames, and a genuinely inhabited fair execution class. The
positive source-task proofs must still quantify over all such stale-view runs.

`FiveTerminating` proves the exact five-robot tower-chain phase, with n-5 moves,
termination under every fair round schedule, and coverage when preceded by its
explicit five-block history. `FiveSixNode.source_ssync` and `source_fsync` prove
complete terminating exploration from every tower-free start on the six-node ring.
`FiveSixNative.admitted_solved_instance` transports that source solver to an
actual admitted algorithm/world pair in the assembled SSYNC model; it does not
claim a uniform all-ring solver. `FiveAsyncPhase` now proves the tower-chain
phase for every fair genuine simultaneous phase-batch execution, with saved
Look frames, exactly n-5 physical moves and explicit preceding-block history.
The arbitrary-size initial Block Module, pending-command handoff and full
setup-to-phase ASYNC composition remain unfinished.

`ProbabilisticContract`, `ProbabilisticFairStreams`, and `ProbabilisticExpectedTime`
verify the existing four-robot rule-4(c) trap under an iid fair-coin law, restricted
to a probability-one class of fair computations, and prove infinite expected first
modeled-terminal time. Their 22 exports passed a historical permitted-axiom audit.
The policy is not fair on every raw coin stream. This concerns the read 2009 RR-6838
report; full source-program and journal-version correspondence remain unverified.
It does not discharge the general probabilistic existence claim or the three-robot
extraction argument.

`CorrectedThreeSafety.source_batch_safety` proves actual node and opposite-edge
safety from every tower-free start for the corrected source algorithm, for
all simultaneous stale-view phase batches. `CorrectedThreeConvergence` proves
that every fair such trace reaches a legitimate configuration when n≥10 and
3 does not divide n. Native gap representations, held-command preservation,
physical rank descent and fresh-cycle fairness are derived from actual
transitions. `CorrectedThreeSource.correctedThree_sourceTask` proves the formal
simultaneous-phase batch task, including fair recurrence in both orientations, and
its targeted build passed. The batch contract is not by itself a certified
correspondence to the paper's full ASYNC semantics or continuous edge occupancy.
The generated upper-bound row remains stated only: its unrestricted all-ring `Claim`
and legacy fresh-round ASYNC task still need source-scope/model migration. The
batch theorem does not certify those older wrappers.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Devismes2010Small_ring_randomized_ssync_1` | `ring-randomized-ssync` | The survey records oblivious exploration [Devismes2010Small] with 4 agents. | PROVED (`RowsRingRandomizedSsync.obligation_Devismes2010Small_ring_randomized_ssync_1_at_model`) — hub task 6093, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task #298): stated on the source's range, `ClaimOn M (fun w => 4 < M.size w ∧ M.size w ≤ 8) (atMost 4) …` ([Devismes2010Small] Thm 5, p. 5); no generated model: a proof over a hand-chosen M does not count. proof submitted 22 Dec 2026 (hub task 6093: `RowsRingRandomizedSsync.obligation_Devismes2010Small_ring_randomized_ssync_1_at_model`, `MobilityMatters/Survey/ObliviousExploration/Rows/RingRandomizedSsync.lean`; independent automated review ok; coordinator acceptance pending) |

### Read on the admitted instances (defect queue item 30) — 12 Nov 2026

The generator now emits these rows as `ClaimT` with the same four bounds (`scripts/formalize.py`, `CLAIM_ADMITTED_FAMILIES`): a `Claim` read its memory and time bounds, and any agent or colour bound that reads the instance, on **every** world of the model, the non-admitted ones included.  The proofs of the rows booked PROVED carry over unchanged by `Claim.claimT_of_admitted` (`Formalization/TeamFromInstance.lean`; on the admitted instances the team of the run is the algorithm's and the colours do not depend on the instance); no booking changed.  Rows: `obligation_Flocchini2013Ring_ring_0`, `obligation_Lamani2010Ring_ring_1`.

### The old optimality and class shapes, read on the admitted instances (item 30, second batch) — 12 Nov 2026

The generator now emits `ThetaBound` as `ThetaBoundT`, `ThetaBoundTime` as `ThetaBoundTimeT` and `ClaimOn` as `ClaimTOn` (`scripts/formalize.py`, `OLD_SHAPES`): the claim is read on the admitted instances, and the lower half grows the bound itself, not the size of the instance (`NeedsOmega.toT`, `NeedsOmegaTime.toT` carry an old proof when the bound tends to infinity with the size).  No booking changed. Rows 15 and 16 keep PROVED (ATOMIC FAIR ROUNDS) through `ClaimOn.claimTOn_of_admitted`; row 7 stays false over the generated model for the reason of row 6 (`optimal_time_shape_diagnostic`, restated). Rows: `obligation_optimal_time_ring`, `obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`, `obligation_Berard2016Formal_ring_exclusive_perpetual_1`.


## Variants with no model (12 Nov 2026, defect queue item 38)

Since 12 Nov 2026 the generator gives no model to a variant whose effective value of an axis is one the engine carries but never reads (`UNIMPLEMENTED_VALUES` in `scripts/generate_models.py`; assumption audit of 12 Nov 2026, item 11).  Every obligation of such a variant is stated only; the theorems that used its model were removed (a `True` placeholder or a congruence between models).  This table overrides the rows above.

| Obligation | Variant | Status |
|---|---|---|
| `obligation_Devismes2013Probabilistic_ring_randomized_ssync_0` | `ring-randomized-ssync` | PROVED (`RingRandomizedSsyncUpper.obligation_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model`) — hub task 6390, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine with coins, hub task 829; bound). proof submitted 23 Dec 2026 (hub task 6390: `RingRandomizedSsyncUpper.obligation_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model`, `MobilityMatters/Survey/ObliviousExploration/Rows/RingRandomizedSsyncUpper.lean`; independent automated review ok; coordinator acceptance pending) |
| `obligation_Devismes2010Small_ring_randomized_ssync_1` | `ring-randomized-ssync` | PROVED (`RowsRingRandomizedSsync.obligation_Devismes2010Small_ring_randomized_ssync_1_at_model`) — hub task 6093, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task #298): stated on the source's range, `ClaimOn M (fun w => 4 < M.size w ∧ M.size w ≤ 8) (atMost 4) …` ([Devismes2010Small] Thm 5, p. 5); no generated model: a proof over a hand-chosen M does not count. proof submitted 22 Dec 2026 (hub task 6093: `RowsRingRandomizedSsync.obligation_Devismes2010Small_ring_randomized_ssync_1_at_model`, `MobilityMatters/Survey/ObliviousExploration/Rows/RingRandomizedSsync.lean`; independent automated review ok; coordinator acceptance pending) |
| `obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0` | `ring-randomized-ssync` | PROVED (`RingRandomizedSsyncLower.obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model`) — hub task 6386, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine with coins, hub task 829; bound) |
| `obligation_optimal_agents_ring_randomized_ssync` | `ring-randomized-ssync` | PROVED (`Part2.obligation_optimal_agents_ring_randomized_ssync_at_model`) — hub task 6391, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine with coins, hub task 829; bound) proof submitted 23 Dec 2026 (hub task 6391: `RowsRingRandomizedSsync.Part2.obligation_optimal_agents_ring_randomized_ssync_at_model`, `MobilityMatters/Survey/ObliviousExploration/Rows/RingRandomizedSsync/Part2.lean`; independent automated review ok; coordinator acceptance pending) |
| `open_ring_randomized_ssync_oblivious_exploration_0` | `ring-randomized-ssync` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS: the generated statement is the placeholder `True` (text only; hub task #298). Before: STATED ONLY (12 Nov 2026, no model) |

### The three "how many robots" questions on a class of ring sizes (12 Nov 2026)

The rows 3, 4 and 6 of the open questions above were generated as `∃ c, AgentComplexityIs M c`,
over every ring.  The survey asks for the rings whose size is a multiple of 5 (ASYNC), of 10
(SSYNC) or of 3 (exclusive perpetual), where the known algorithms fail.  They are now
`∃ c, AgentComplexityIsOn M P c` (`Formalization/Framework.lean`; the reviewed table
`OPEN_INSTANCE_CLASS` of `scripts/formalize.py`, guarded by the survey's words).  The new shape
guards its lower half by `∃ w, P w ∧ M.admits alg w`: a program of zero robots admits no ring and
would otherwise meet the goal vacuously, which made the old statement false by its shape.  By the
rule of AGENTS.md (12 Nov 2026), these rows count only when proved with an explicit value
(`AgentComplexityIsOn M P c` for a numeral `c`, both halves); `site/build_progress.py` books a
bare proof as trivial.  No status changed.

## Audit #297 (22–25 Nov 2026)

Hub task 297 (audit of `ring`; ruling of 22 Nov 2026; independent review of 25 Nov 2026, ACCEPT WITH FOLLOW-UPS,
`lean-hub/builds/coordinator-review/indep-297.md`; coordinator 2b in Lean 2ca386fe).

- Declared model deviations: **M3** robots know `n` (`compute` receives it, `RingWholeView/Base.lean` l.55), the
  survey's robots do not; **M4** exact-count multiplicity, not weak; **M5** ASYNC is fair atomic rounds, not CORDA.
  The upper rows 1 and 2 are therefore stated **in a stronger model** than the sources; rows 3 and 4 are proved in the
  uniform reading, **weaker** than [Devismes2013Probabilistic] Cor. 2 / [Lamani2010Ring] Lemma 1.
- The move measure is missing (rows 2 (moves), 6, 7 NOT STATED): follow-up #799 (GraphRobots `ExecutionCost` for the
  source model; it unblocks R2 moves, R7, R9 on `M.onMoves` with the guard).
- The docstring of `goal_ring` was fixed through `MODEL_GOAL_TEXT` (Lean 2ca386fe). The R1/R2 refutations of the
  uniform reading are argued from abstract scratch lemmas, not library theorems.
