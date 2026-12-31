# `pattern-formation` — the goal layer, and the status of the family's obligations

**11 November 2026 (plane ASYNC runs are event runs; user decision, clean start).** The runs
of the `async` scheduler of the plane assembler (`Assemble/Plane.lean`) are now the **event
runs** of `Assemble/PlaneEventModel.lean`: separate *Look*, *Compute* (with the start of the
*Move*), progress and end-of-*Move* events, so that a robot may move on a **stale** snapshot and
is seen while it moves; every robot starts waiting; the adversary chooses the interleaving, the
frames at every *Look* and the stopping points; fairness is that every correct robot completes
infinitely many cycles; the goal is read at every event time and the epochs are those of the
event run (`PlaneAxes.EventAsync`, `PlaneEventSolves`, `PlaneEventTimeBound`). FSYNC, SSYNC and
the sequential scheduler are unchanged, and so are the generator and the obligation names.
Lower bounds witnessed by fair round runs transfer (`Assemble.Plane.assemble_solves_holds_round`:
a round run is an event run, and the goals are closed under reading the run at the times `3kt`).
The qualifier "(SSYNC SEMANTICS)" no longer applies to any plane row: a row proved over the event
runs is a real ASYNC result, and a row whose proof was a round proof is back to STATED ONLY, the
old theorem kept under a `…_ssync` name for the **atomic-round reading** of ASYNC
(`PlaneAxes.atomic`, the semantics before this date). Record: `proof/plane-async-migration.md`.
Open sub-decisions, recorded as notes (no status depends on them): (1) **`δ` known** — the
generated non-rigid models fix `δ = 1` and programs never read it, while some sources (Flocchini
et al. 2016, Algorithm 3) need `δ` known under non-rigid ASYNC; (2) **crash faults** — the event
model reads a crash as a robot with no event after its crash time (correct robots fair);
Byzantine ASYNC robots are not modelled (no generated variant has them).

Status changes of this date: rows **11, 12** `PROVED (TEAM 2) (SSYNC SEMANTICS)` → **PROVED (TEAM 2)**
(the idle program never moves in an event run); row **21** → **STATED ONLY** (round proof,
`…_team2_ssync` kept). The refutation of `randomized` at nodup patterns transfers (home run).

**Family:** `pattern-formation` — 12 variants, 25 tracked obligations and one open question (row 18)
(`data/problems/pattern-formation.json`; the obligations are the
`Claims.pattern_formation.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `pattern_formation`).
The survey records two further **lower bounds** — the symmetry ones of
`async-disoriented` and `one-axis` — which the generator states as *text only*,
because their preconditions restrict the claim to a sub-family; they are listed
after the table.
**Goal layer:** `MobilityMatters/Survey/PatternFormation/Goal.lean`
(module `MobilityMatters.Survey.PatternFormation.Goal`).

**Status (6 Nov 2026).** All twelve generated models use `Plane.assembleT`:
the team belongs to the instance and one program covers the team class. The generated
obligations use `ClaimT`, `ColourComplexityIsT` and `QuestionT`. The one-axis source
uses odd teams; fat-lights uses teams of at least three; the Dieudonne and Bramas rows
use teams at least four and five, and the opaque obstruction uses teams `3k + 2`,
`k > 1`. Other source preconditions, including restrictions on starts and patterns,
are not thereby formalised. ASYNC upper bounds use SSYNC execution semantics.

Four tracked rows remain restricted: rows 11–12, 21 and 26 have **exact-two** proofs in
`TeamShapes.lean` and `Proofs.lean`, not proofs of the regenerated uniform obligations.
For rows 9 and 10 the exact-two facts lie outside the odd-team source class, so those rows remain stated only. Row 26 is degenerate and says
nothing about randomization. Rows 22–24 remain stated only; the former fixed-team shape
refutations do not refute the new uniform questions and have been removed.

---

## 1. What the goal layer gives

The family has **one** goal, read in four ways, one per reading that the variants of
the family need.  The readings are in `MobilityMatters/Survey/PatternFormation/Goal.lean`:

| Lean declaration | signature | the reading |
|---|---|---|
| `Goal` | `{n : ℕ} → (ℕ → Plane.Config n) → Multiset Plane.P → Prop` | the pattern is formed and **kept**; this is `Specs.FormsPattern`, the specification tagged `-- problem: pattern-formation` |
| `GoalDirect` | `{n : ℕ} → (ℕ → Plane.Config n) → Multiset Plane.P → Prop` | the pattern is formed up to a **direct** similarity (no reflection) and kept — the reading of the variants with a common chirality or a common compass |
| `GoalTerminating` | `{n : ℕ} → (ℕ → Plane.Config n) → Multiset Plane.P → Prop` | the robots **stop** at the pattern — the strict reading of "and stay there" |
| `GoalMultiplicity` | `{n : ℕ} → (ℕ → Plane.Config n) → Multiset Plane.P → Prop` | a pattern with a **point of multiplicity** is formed and kept; gathering excluded — the reading of the randomized variant |
| `GoalFat` | `{n : ℕ} → (ℕ → Plane.Config n) → Multiset Plane.P → Prop` | the discs never overlap (`Plane.FatConfig` in every round) and the robots **stop** at the pattern — the reading of the fat variants (5 Nov 2026) |

with the supporting definitions `IsDirectSimilarity`, `SimilarToDirect`,
`signedArea`, `StoppedFrom`, `HasMultiplicityPoint`, `IsGathering`, `Instance`
(the start and the pattern of an instance) and `Instance.goal`.

The goal is also read on the runs that the Look–Compute–Move engine of
`Common/Round.lean` produces: `Execution.positions` is the run of an execution (the
positions of the entities, round by round), and

| Lean declaration | signature | the reading |
|---|---|---|
| `ExecGoal` | `{n : ℕ} → {sys : Common.System (Fin n)} → {S} → {alg : Common.Algorithm sys S} → Execution sys alg → Multiset Plane.P → (sys.Pos = Plane.P) → Prop` | the goal of the family, read on an **execution** of a Look–Compute–Move system whose positions are points of the plane |
| `ExecGoalDirect` | as `ExecGoal` | the goal with a common chirality, read on an execution |

The **measures** of the family:

| Lean declaration | signature | the measure |
|---|---|---|
| `FormationTime` | `{n : ℕ} → (c : ℕ → Plane.Config n) → F → (∃ t, SimilarTo (c t) F) → ℕ` | the survey's `time`: the first round at which the pattern is formed (rounds, for FSYNC and SSYNC) |
| `EpochTime` | `{n : ℕ} → (c : ℕ → Plane.Config n) → F → (∃ t, SimilarTo (c t) F) → (ℕ → ℕ) → ℕ` | the same measure in **epochs**, for the variants whose scheduler is ASYNC; the epoch index is read through `EpochIndex` |
| `Colours` | `Plane.LightModel → ℕ → ℕ` | the survey's `colours`: the number of colours of the light of each robot, `0` for oblivious robots |

### What is proved there

* `goal_iff_eventuallyForever` — the goal of the family is the temporal goal of
  `Common.Goals` "from some round on the configuration is similar to the pattern";
* `goalDirect_imp_goal`, `goalTerminating_imp_goal` — the readings are ordered;
* `not_isDirectSimilarity_reflectX` (with `signedArea_reflectX`, `signedArea_unit`)
  — the readings are **not** the same: the reflection in the `x`-axis is not a direct
  similarity, so the robots that agree on their chirality tell the mirror image of
  the pattern from the pattern itself;
* `formationTime_spec`, `formationTime_le` — the time measure is the first success
  and the least one;
* `colours_oblivious`, `colours_of_light` — the colour measure is `0` without a
  light, and the number of colours of the light with one;
* **non-vacuity, for every goal**: `goal_twoRobots`, `goalDirect_twoRobots`,
  `goalTerminating_twoRobots`, `goalMultiplicity_threeRobots` (each goal is met by
  a trivial instance), and `goal_not_trivial`, `goalDirect_not_trivial`,
  `goalTerminating_not_trivial`, `goalMultiplicity_not_trivial` (no goal is met by
  every run: two robots at one point do not form the pattern of two distinct
  points).

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms`, checked).

### What the goal layer does **not** give

* the **Look–Compute–Move system of the plane** — the `System` of
  `Common/Round.lean` whose positions are points of the plane — is written by the
  plane layer (`Plane/LCM.lean`, `Plane.planeSystem`).  The goal layer does **not**
  depend on it, so that it stays the goal layer alone: it reads the run of the
  generic engine (`Execution.positions`, `ExecGoal`) and the components of the
  plane (`Plane/Robots.lean`), and the model layer instantiates `ExecGoal` with the
  plane's own system;
* the **epoch index** of an ASYNC execution is **PENDING** (the domain layer: the
  engine of `Common/Round.lean` says that the relation between an asynchronous
  schedule and the rounds it induces is left to the domain layer);
* the **symmetry** of a configuration (Suzuki–Yamashita's *symmetricity*, the
  bottleneck of the lower bounds) and the **obstruction** (the bottleneck of the
  opaque lower bound) are **PENDING** (the plane layer; they are conditions on the
  *start*, i.e. on the instance);
* the **randomized** algorithms, with the probability with which the survey's
  guarantees hold, are **PENDING** (the model layer; the goal layer is
  deterministic).

---

## 2. The obligations over the generated models (5 Nov 2026, after the assembler fixes)

### 2.0 The two assembler fixes (applied 5 Nov 2026)

1. **Distinct starts** (all variants; patch `proof/patches/plane-injective-starts.patch`).
   In `PlaneWorld.WellFormed` (`Assemble/Plane.lean`), the branch `.patternFormation`
   also requires `Function.Injective w.2.start`.  The `.gathering` branch is unchanged.
   `assemble_instances_exist` and `assemble_starts_vary` still hold
   (`spreadConfig_injective`, `spreadConfigAt_injective`).
2. **Patterns that are sets, where the source says so.**  A new field
   `PlaneGoal.patternSet : Bool := false`.  When it is set, the branch also requires
   `w.2.pattern.Nodup`.  The generator sets it per variant (`PLANE_PATTERN_SETS` in
   `scripts/generate_models.py`) for `compass`, `one-axis`, the two fat variants and the three
   [Bose2021Opaque] variants (hub task 307: §3.2 p.7 assumes no multiplicities, "for
   simplicity we assume that P has no multiplicities"; the multiset remark is not formalised).
   [Flocchini2008Arbitrary] §2.3 says "a pattern P is a set of points" and "no position
   occupied by more than one robot".  The other variants have sources that admit multiset
   patterns: [Cicerone2019Asynchronous], [Cicerone2021Solving].  The randomized variants ask for a point of multiplicity.
   `spreadPattern` is now the spread configuration itself (`nodup_spreadPattern`), so the
   two witness theorems still hold.  `Models.lean` was edited by hand.
   `python3 scripts/generate_models.py --check` reports "every generated file is up to
   date", so the edit is exactly what the generator writes.

3. **The pattern is an input of the program** (5 Nov 2026, `Assemble/Plane.lean`).  The
   algorithm of the model is a `PlaneProgram`, whose *Compute* reads the pattern of the
   instance, unchanged, in the robot's own coordinates ([Flocchini2008Arbitrary] §2.3: "the
   pattern is known initially by all robots"; [Cicerone2021Solving] Fig. 2: the pattern "as
   perceived by a generic robot according to its LCS").  The adversary's frame is not
   applied to the pattern: that would give the robots a common landmark.  The engine runs
   `prog.at F`; gathering programs are `PlaneProgram.ofAlgo alg` and ignore it.
4. **The time is measured** (5 Nov 2026, `Assemble/Plane.lean`).  The declared
   `timeBound` is gone; the time of an algorithm on an instance is the least number of
   epochs of the round schedule (rounds under FSYNC) after which every admitted run meets
   the goal and keeps it (`PlaneTimeBound`, `planeTime`), and `timeBounded` says that such
   a bound exists.  All the rows of this family have the time `Bound.finite` (or are
   `Question`s), so no row changes because of it.

### 2.1 The diagnosis, proved in `Scope.lean`

1. **The co-located start is gone** (`colocatedWorld_not_wellFormed`).  The old
   `no_solver_colocated` is removed, because its hypothesis can no longer be met.  What
   stays true is a fact about the engine: from a co-located start, the FSYNC run with
   equal frames keeps all robots on one point (`step_uniform`, `homeConf_uniform`,
   `colocated_never_forms`), for every memory, visibility, multiplicity and movement.
2. **The pattern is an input of the program** (since 5 Nov 2026).  Before, the program saw
   only the view, so one program had to form every admitted pattern from one start, and
   no program of a multiset model solved every admitted instance (`no_solver_multiset`,
   `no_solver_<variant>`, `not_obligation_<row>_shape`, and the `..._vacuous` theorems of
   rows 22–24).  **These theorems are removed**: they are false for the repaired
   assembler.  The initial configuration still does not read the pattern
   (`initialConf_pattern_irrel`).
   * **set patterns** (`compass`, `one-axis`): the idle program of two robots solves every
     admitted instance of team 2 (`idle_two_solves_set`); rows 11–12 are **PROVED (TEAM 2)**, while rows 9–10 remain stated only because team 2 lies outside their generated class.
   * **set patterns with a common compass** (`opaque-lights-compass`,
     `opaque-oblivious-compass`; the transparent twin `model_compass_multiset` keeps multiset
     patterns, `patternSet := false`, hub task 307; the gathering branch below applies to the twin only): the
     program `CompassTwo.ctProgram` of two robots reads the pattern; it stays when the
     pattern is two distinct points and gathers the robots when it is one point taken
     twice (the robot at the lexicographically larger point, in the common compass, goes
     to the other; a fair schedule and a positive minimum step make it arrive:
     `CompassTwo.follower_arrives`, `CompassTwo.ct_solves`, in
     `MobilityMatters/Survey/PatternFormation/CompassTwo.lean`).  Row 21 is **PROVED (TEAM 2)**
     (`Proofs.proof_Bose2021Opaque_opaque_lights_compass_0_team2`, under the event semantics of
     ASYNC since 11 Nov 2026: `CompassTwo.ct_solves_event`, rigid moves); the twin (non-rigid
     moves) has a claim at team 2 under atomic rounds only (`Proofs.compass_multiset_claim_team2_ssync`); rows 22–24 remain stated only under the uniform team class.
   * **the other variants** (`async-disoriented`, `chirality`, `randomized`,
     `randomized-chirality`, `limited`; since hub tasks 308 and 306 `randomized-chirality`
     and `limited` are set-pattern models, and `randomized` reads `GoalTerminating` with
     multiset targets): at team 2 the only pattern that
     needs a move is the point taken twice, i.e. the gathering of two robots, which is
     impossible for oblivious robots without a common frame under SSYNC
     ([Suzuki1999Formation]); teams of three or more need the survey's algorithms.  No row
     of these variants is proved or refuted.
3. **Opacity is in the engine (5 Nov 2026, evening).**  `PlaneAlgo.system` reads the
   `opacity` axis: the *Look* of an opaque variant keeps only the robots in sight
   (`Assemble.Plane.sightLook`, `Plane.SeesOpaque`; `Scope.system_opaque_look`).  The former
   `system_opaque_eq`, `solves_toOpaque`, `solves_ofOpaque` and `opaque_oblivious_compass_iff`
   (the opaque compass model was the transparent twin) are **removed**: they are false now.
   With two robots nothing is hidden (`Assemble.Plane.sightRobots_two`), so the team-2
   proof of row 21 remains valid; `CompassTwo.ct_step_pos` splits on the opacity.
   The former fixed-team refutations of rows 22–24 no longer apply to the uniform questions.
   The co-located facts
   (`Scope.step_uniform`, `homeConf_uniform`, `colocated_never_forms`) are stated for
   transparent variants.
4. **The randomized goal carries an instance precondition** (unchanged).
   `GoalMultiplicity` asks the *pattern* to have a point of multiplicity, so no algorithm
   solves an admitted instance whose pattern has none (`randomized_nodup_unsolvable`).
   The randomized variants are oblivious, and their state is `Unit`
   (`planeState_oblivious`), so their programs read no random bits.
5. **Non-vacuity.**  `goal_met_<variant>`, for the nine non-randomized models (through
   `goal_met_of`): the goal is met in an admitted instance (two robots at `(0,0), (1,0)`,
   the same pattern, the idle program).

All declarations of `Scope.lean`, `CompassTwo.lean` and `Proofs.lean` depend only on
`propext`, `Classical.choice` and `Quot.sound` (`scripts/audit_axioms.lean`, 5 Nov 2026,
after the pattern-input change).  There is no `sorry`
and no `native_decide`.

### 2.2 The rows

`STATED ONLY` means that the uniform obligation is stated over its generated model and is
neither proved nor refuted as a survey result.  The column *as generated* says what is
proved about the generated statement, and by which theorem of
`MobilityMatters.Survey.PatternFormation.Scope` (or `.Proofs`).

| # | variant | obligation (`Claims.pattern_formation.…`) | shape | what the survey records | as generated | status |
|---|---|---|---|---|---|---|
| 1 | `async-disoriented` | `obligation_Flocchini2008Arbitrary_async_disoriented_0` | — | [Flocchini2008Arbitrary] introductory: an arbitrary pattern cannot be formed in general (Th. 7.1) | Hub task 305 (25 Nov 2026): no positive result in this variant ([Flocchini2008Arbitrary] Thm 7.1 p.440 is an impossibility; Thm 2.1 p.416); the survey's content is the new lower-bound row 1a (`RESULT_NOT_STATED`) | NOT STATED |
| 1a | `async-disoriented` | `obligation_lb_Flocchini2008Arbitrary_async_disoriented_0` | `QuestionT` | [Flocchini2008Arbitrary] Th. 7.1: an arbitrary pattern cannot be formed in general | `QuestionT` (= ¬ClaimT: no single algorithm for every admitted instance); **weaker than Thm 7.1**, which fixes a regular `n`-gon start and any set pattern other than an `n`-gon or a point (the `QuestionT` already follows from two robots and a point pattern); task 305 | PROVED (`AsyncDisorientedRemaining.obligation_lb_Flocchini2008Arbitrary_async_disoriented_0`) — hub task 927, accepted 28 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: PROVED (`AsyncDisorientedTwoRobots.lb_two_robots_point`) — hub task 1711, accepted 28 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY; proof submitted 26 Nov 2026 (hub task 1711: `lb_two_robots_point`, `MobilityMatters/Survey/PatternFormation/AsyncDisorientedTwoRobots.lean`; independent automated review ok; coordinator acceptance pending); proof submitted 27 Nov 2026 (hub task 927: `obligation_lb_Flocchini2008Arbitrary_async_disoriented_0`, `MobilityMatters/Survey/PatternFormation/Rows/AsyncDisorientedRemaining.lean`; independent automated review ok; coordinator acceptance pending) |
| 2 | `async-disoriented` | `obligation_Cicerone2019Asynchronous_async_disoriented_1` | `ClaimTOn` | [Cicerone2019Asynchronous]: APF solvable iff leader election is (a characterisation, a precondition on the start) | `ClaimTOn` on `IsLeaderConfig start` ([Cicerone2019Asynchronous] Thm 1 p.4, Def 6); **sufficiency half only** (if the start is in the class, one algorithm forms `F`; the necessity half is not stated); strong multiplicity detection (p.5); `GoalTerminating`; frames may change between cycles (p.4); task 305 | STATED ONLY |
| 3 | `async-disoriented` | `obligation_optimal_colours_async_disoriented` | `ClaimTOn … atMost 0` | tight, 0 | `ClaimTOn IsLeaderConfig`, at most 0 colours: the upper half on the class; the lower half is vacuous at 0 colours (oblivious model; `TightnessLedger.json`: `halves: upper`); task 305 | STATED ONLY |
| 4 | `chirality` | `obligation_Cicerone2021Solving_chirality_0` | `ClaimTOn` | [Cicerone2021Solving] Th. 6.12: `F` formable from `R` iff `ρ(R) ∣ ρ(F)`; strong multiplicity detection, terminating | `ClaimTOn` on `ChiralityFormable` (`n ≥ 3`, `ρ(R) ∣ ρ(F)`; [Cicerone2021Solving] Thm 6.12 p.88202, [Cicerone2020Methodology] Thm 3); **sufficiency half only** (the necessity half is not stated); strong multiplicity detection; `GoalTerminating` (reflections allowed, robots stop); frames may change between cycles (p.88179); task 305 | STATED ONLY |
| 5 | `chirality` | `obligation_Cicerone2020Methodology_chirality_1` | `ClaimTOn` | [Cicerone2020Methodology] Th. 3, the same characterisation | `ClaimTOn` on `ChiralityFormable` (`n ≥ 3`, `ρ(R) ∣ ρ(F)`; [Cicerone2021Solving] Thm 6.12 p.88202, [Cicerone2020Methodology] Thm 3); **sufficiency half only** (the necessity half is not stated); strong multiplicity detection; `GoalTerminating` (reflections allowed, robots stop); frames may change between cycles (p.88179); task 305 | STATED ONLY |
| 6 | `chirality` | `obligation_Dieudonne2010Leader_chirality_2` | `ClaimTOn` | [Dieudonne2010Leader]: APF ⇔ leader election, `n ≥ 4` | `ClaimTOn` on `DieudonneClass` (`n ≥ 4`, set pattern, `ρ(R) = 1`); read with **stronger robots than the source** (strong multiplicity detection, reflections allowed), so implied by Thm 2, not equal to it; frames may change at every activation, which the source does not state (CORDA, §2: "Each robot has its own local coordinate system and unit measure"; engine finding PE-frames-per-activation, D1), so the implication needs an algorithm whose destination depends only on the observed configuration up to direct similarity (Algorithm 1, SEC-based agreed frame); not bookable without a `DieudonneClass` witness (`_at_model_inhabited`); task 305 | STATED ONLY |
| 7 | `chirality` | `obligation_Fujinaga2015Pattern_chirality_3` | — | [Fujinaga2015Pattern], **disputed** | Hub task 305 (25 Nov 2026): fixed local frames in the source (§2.1), a disputed proof ([Cicerone2019Asynchronous] §1.1), content subsumed by row 4 (`RESULT_NOT_STATED`) | NOT STATED |
| 8 | `chirality` | `obligation_optimal_colours_chirality` | `ClaimTOn … atMost 0` | tight, 0 | `ClaimTOn ChiralityFormable`, at most 0 colours: the upper half on the class; the lower half is vacuous at 0 colours (`TightnessLedger.json`: `halves: upper`); task 305 | STATED ONLY |
| 9 | `one-axis` | `obligation_Flocchini2008Arbitrary_one_axis_0` | `ClaimT` | [Flocchini2008Arbitrary] Th. 5.1: any pattern, **odd** `n` | Exact-two sub-family: `Proofs.proof_Flocchini2008Arbitrary_one_axis_0_team2` (= `TeamShapes.obligation_Flocchini2008Arbitrary_one_axis_0_team2`, `ClaimT model_one_axis (Bound.exact 2) …`), the idle program of two robots (`Scope.idle_two_solves_set`). Team 2 is **outside** the generated obligation's odd-team class (`TeamShapes.one_axis_two_not_in_class`), so this is a separately proved degenerate fact, not evidence for Theorem 5.1. The uniform odd-team obligation was unproved until hub task 929 Hub task 307: FAITHFUL (Thm 5.1, odd n; set pattern, terminating). Frames are re-chosen at every activation, which the source does not state (PE-frames-per-activation). | PROVED (`OneAxisAPF.proof_Flocchini2008Arbitrary_one_axis_0`) — hub task 929, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). The algorithm is our own on non-vertical patterns (`PondDesign.lean`, hub #6924) and a serialised Algorithm Pod on vertical ones; the printed Algorithm Pond is not formalised. Earlier: STATED ONLY — 6 Nov 2026 |
| 10 | `one-axis` | `obligation_optimal_colours_one_axis` | `ColourComplexityIsT 0` | tight, 0 | Upper half = row 9 on the odd-team class; lower half vacuous at 0 colours (hub task 307, #305 F3). Exact-two sub-family: `Proofs.proof_optimal_colours_one_axis_team2` (`ColourComplexityIsT model_one_axis 0 (Bound.exact 2)`): upper half the witness of row 9, lower half `0 ≤ c`. Outside the odd-team class, as row 9; the uniform obligation was unproved until hub task 929 | PROVED (`OneAxisAPF.proof_optimal_colours_one_axis`) — hub task 929, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). The algorithm is our own on non-vertical patterns (`PondDesign.lean`, hub #6924) and a serialised Algorithm Pod on vertical ones; the printed Algorithm Pond is not formalised. Earlier: STATED ONLY — 6 Nov 2026 |
| 11 | `compass` | `obligation_Flocchini2008Arbitrary_compass_0` | `ClaimT` | [Flocchini2008Arbitrary] Th. 4.1: any pattern, any `n` | Exact-two sub-family: `Proofs.proof_Flocchini2008Arbitrary_compass_0_team2` (= `TeamShapes.obligation_Flocchini2008Arbitrary_compass_0_team2`), the idle program of two robots (`Scope.idle_two_solves_set`, `two_points_direct`). Degenerate (one pattern of distinct points up to similarity); the uniform every-`n` obligation (`Bound.finite`) is unproved Since hub task 306 (25 Nov 2026): the reading is `GoalTerminating` with set patterns ([Flocchini2008Arbitrary] §2.3, TCS 407 p.416: the robots stop, mirror images allowed); the row is FAITHFUL (implied by Th. 4.1) and weaker than the source only in collision-freedom. | PROVED (`CompassAPF.flocchini2008Arbitrary_compass_0`) — hub task 7289, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 673d224e0). Caveat: every team and every set pattern, ASYNC, but by our own program, not the source's. Earlier: proved (TEAM 2) — 11 Nov 2026 (plane ASYNC runs = event runs, `proof/plane-async-migration.md`): the idle program never moves in an event run (`Assemble.Plane.idle_event_pos`); `Scope.idle_two_solves` has an event case: the exact-two result is now true ASYNC; the SSYNC SEMANTICS qualifier is dropped (the TEAM 2 restriction stays). Earlier: PROVED (TEAM 2) (SSYNC SEMANTICS) |
| 12 | `compass` | `obligation_optimal_colours_compass` | `ColourComplexityIsT 0` | tight, 0 | Exact-two sub-family: `Proofs.proof_optimal_colours_compass_team2` (`ColourComplexityIsT model_compass 0 (Bound.exact 2)`), as row 10; the uniform obligation is unproved Since hub task 306 (25 Nov 2026): reading `GoalTerminating`; colour optimality FAITHFUL (the lower half at 0 colours is trivial). | PROVED (`CompassAPF.optimal_colours_compass`) — hub task 7289, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 673d224e0). Caveat: by our own program, as row 11; the lower half at 0 colours is trivial. Earlier: proved (TEAM 2) — 11 Nov 2026 (plane ASYNC runs = event runs, `proof/plane-async-migration.md`): row 11, now event-level; qualifier SSYNC SEMANTICS dropped (TEAM 2 stays). Earlier: PROVED (TEAM 2) (SSYNC SEMANTICS) |
| 13 | `randomized` | `obligation_Bramas2016Probabilistic_randomized_0` | `ClaimT` | [Bramas2016Probabilistic], **disputed**: patterns with a multiplicity point, `n ≥ 5`, probability 1 | no longer false by shape (the pattern is an input; `not_..._shape` removed). Still false at every admitted instance with a nodup pattern (`randomized_nodup_unsolvable`: the goal asks the pattern for a point of multiplicity); no random bits (`planeState_oblivious`); the source's `n ≥ 5` is the generated team class | **NOT STATED** (25 Nov 2026, hub task 308, `RESULT_NOT_STATED`): [Bramas2016Probabilistic] Th. 1 (n ≥ 5, distinct start, a multiset target other than gathering, terminating, reflections allowed) is a probability-1 result, and the plane model has no coins (oblivious state `Unit`, engine finding PE-random-tape): over it the row is the deterministic claim, which the regular-pentagon symmetry argument refutes (argued, not machine-checked); the source proof is disputed ([Cicerone2019] p.1). The model now reads `GoalTerminating` with multiset targets (G1); `randomized_nodup_unsolvable` applies only to the historical `.multiplicity` reading. Restated after the coin-run engine task #1415. Earlier: STATED ONLY (disputed; the model cannot state randomization) |
| 14 | `randomized` | `obligation_optimal_colours_randomized` | `ColourComplexityIsT 0` | tight, 0 | false as generated for the reason of row 13 at nodup instances; no solver known | **NOT STATED** (25 Nov 2026, hub task 308): its zero-colour upper half is row 13. Earlier: STATED ONLY |
| 15 | `randomized-chirality` | `obligation_Yamauchi2014Randomized_randomized_chirality_0` | `ClaimT` | [Yamauchi2014Randomized] Th. 5, probability 1; rests on the disputed [Fujinaga2015Pattern] | no longer false by shape (the pattern is an input; `not_..._shape` removed). No random bits (`planeState_oblivious`); at team 2 the point pattern needs gathering two oblivious robots, not attempted | **NOT STATED** (25 Nov 2026, hub task 308, `RESULT_NOT_STATED`): [Yamauchi2014Randomized] Th. 5 needs probability 1 (no coins in the model, PE-random-tape), n ≥ 5 (missing from the old team bound, T1), a set target (P1, now modelled: `randomized-chirality` is a set-pattern model) and strict progress (S1, p.140; the engine permits pauses); its second phase rests on the disputed [Fujinaga2015Pattern]. Restated after #1415. Earlier: STATED ONLY |
| 16 | `randomized-chirality` | `obligation_optimal_colours_randomized_chirality` | `ColourComplexityIsT 0` | tight, 0 | no longer false by shape (the pattern is an input; `not_..._shape` removed). No solver known (as row 15) | **NOT STATED** (25 Nov 2026, hub task 308): its zero-colour upper half is row 15. Earlier: STATED ONLY |
| 17 | `opaque-lights` | `obligation_Bose2021Opaque_opaque_lights_0` | `ClaimTOn` on `¬ MirrorPairedStart` (≤ 6 colours) | [Bose2021Opaque]: from starts not symmetric about a robot-free line parallel to the axis | Hub task 307: Thm 7's class bound (sufficiency half only); necessity half (Thm 2) and inhabitation witness are follow-ups. Weaker than the source in the goal (no collision-freedom, no uniform final colour), stronger in frames (per-activation against persistent, #1407). no longer false by shape (the pattern is an input; `not_..._shape` removed). Opacity is in the engine, but the symmetry precondition is not stated; at team 2 (one axis, lights) the point pattern needs a two-robot gathering with lights, not attempted | PROVED (`BoseOpaque.row`) — hub task 932, accepted 30 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'), Lean b61d2af1f. Caveat: sufficiency only (necessity, Thm 2, NOT STATED); own program adapted from Alg 1 (phase two not compared line by line with Alg 3; formation along a parabola replaces Alg 4), rules chosen by `Classical.choose` (existence only). Earlier: STATED ONLY — 6 Nov 2026 |
| 18 | `opaque-lights` | `open_opaque_lights_pattern_formation_0` | `∃ c, ColourComplexityIsT` (open question) | the minimum number of colours | no longer refuted by shape; open (no solver known in the model) | **NOT STATED** — 25 Nov 2026, hub task 307. The reading `∃ c, ColourComplexityIsT` was refutable (Thm 2); the chirality and no-agreement halves concern other frame models |
| 19 | `limited` | `obligation_Hahn2024Large_limited_0` | `ClaimTOn` (sufficiency class) | [Hahn2024Large]: start of diameter ≤ 1 | no longer false by shape (the pattern is an input; `not_..._shape` removed). The diameter precondition is not stated; at team 2 (limited visibility, no common frame) the point pattern needs a two-robot gathering, not attempted | PROVED (`LimitedRemaining.proof_Hahn2024Large_limited_0`) — hub task 933, accepted 19 Dec 2026 (User decision 19 Dec 2026 (decision 486): the pattern may be formed at any scale; scaling is part of pattern formation. Model-fidelity hold withdrawn; accept and commit.). Earlier: STATED ONLY (25 Nov 2026, hub task 306): restated as `ClaimTOn` on near-gathering ∧ `SymmetricityDivides` (ρ(I) | ρ(P)) ∧ `UnitDiscConnected` P, the SUFFICIENCY HALF ONLY of [Hahn2024Large] Th. 1.1, set patterns, unit known (the viewing range); faithful in the axes once the survey data of `limited` (fsync, rigid, chirality, oblivious) land (survey-data-batch-23nov.md, awaiting the user). The class witness `_at_model_inhabited` is unproved. Earlier: STATED ONLY |
| 20 | `limited` | `obligation_optimal_colours_limited` | `ClaimTOn` upper (class of row 19) | tight, 0 | no longer false by shape (the pattern is an input; `not_..._shape` removed). No solver known (as row 19) | PROVED (`LimitedRemaining.proof_optimal_colours_limited`) — hub task 933, accepted 19 Dec 2026 (User decision 19 Dec 2026 (decision 486): the pattern may be formed at any scale; scaling is part of pattern formation. Model-fidelity hold withdrawn; accept and commit.). Earlier: STATED ONLY (25 Nov 2026, hub task 306): the upper half on the class of row 19; the lower half at 0 colours is trivial. Earlier: STATED ONLY |
| 21 | `opaque-lights-compass` | `obligation_Bose2021Opaque_opaque_lights_compass_0` | `ClaimT` (≤ 3 colours) | [Bose2021Opaque] | Exact-two sub-family: `Proofs.proof_Bose2021Opaque_opaque_lights_compass_0_team2` (= `TeamShapes.obligation_Bose2021Opaque_opaque_lights_compass_0_team2`), the program `CompassTwo.ctProgram` with one colour, which **reads the pattern**: it stays on two distinct points and gathers on a point taken twice (`ct_solves`); with two robots opacity hides nothing (`Assemble.Plane.sightRobots_two`). Degenerate; the uniform every-`n` obligation is unproved Hub task 307: the goal is now `GoalTerminating` with set patterns (was `GoalDirect`, multiset). The team-2 proof still covers it (reading-generic). Its point-taken-twice branch is vacuous now. | PROVED (`OpaqueCompassAll.obligation_Bose2021Opaque_opaque_lights_compass_0`) — hub task 7290, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 673d224e0). Caveat: every team, 3 colours, by our own program, not Algorithm 4; the goal of the model asks neither collision-freedom nor one final colour. Earlier: proved (TEAM 2) — 11 Nov 2026 (session 2, `proof/plane-async-migration.md`): event-level proof `CompassTwo.ct_solves_event` (rigid moves): every target computed from any snapshot, stale or not, is the leader's point (`CompassTwo.LInv`, `linv_run`, `target_l`), so the leader never moves and the follower's first completed *Move* ends on it (`ct_event_doubled`); on two distinct points every target is the robot's own point in any frame (`ct_target_nd`, `ERun.pos_const`). Earlier the same day: STATED ONLY (the round proof `CompassTwo.ct_solves` needs `axes.atomicAsync = true`; kept as `Proofs.proof_Bose2021Opaque_opaque_lights_compass_0_team2_ssync`). Before: PROVED (TEAM 2) (SSYNC SEMANTICS) |
| 22 | `opaque-oblivious-compass` | `obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0` | `QuestionT` | [Bose2021Opaque] Th. 1: impossible (obstruction), teams `n = 3k+2`, `k > 1` | `QuestionT` on the obstruction teams `3k + 2`, `k > 1` (`TeamShapes.opaque_obstruction_team_class`). The former team-2 refutations (`not_obligation_…_team2`) were shape refutations of the fixed-team model; no team of two is in the class, so they are removed. Proving the row needs the obstruction of Theorem 1 and a proof for the generated `terminating` goal (the former `direct` goal did not require the robots to stop) `QuestionT` is weaker than Thm 1 (which gives an unsolvable instance for each n = 3k+2, k > 1). Set patterns (hub task 307). The model uses non-rigid movement (`.nonRigid 1`), and the proof uses only full moves. The survey-data correction to rigid movement awaits the user’s decision. | PROVED (`OpaqueObliviousCompassRemaining.obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0`) — hub task 934, accepted 26 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; independent review builds/coordinator-review/indep-934.md ACCEPT WITH FOLLOW-UPS). Earlier: STATED ONLY; proof submitted 26 Nov 2026 (hub task 934: `OpaqueObliviousCompassRemaining.obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0`, MobilityMatters/Survey/PatternFormation/Rows/OpaqueObliviousCompassRemaining.lean; independent automated review ok; coordinator acceptance pending) |
| 23 | `opaque-oblivious-compass` | `obligation_optimal_colours_opaque_oblivious_compass` | `QuestionT` | impossible (needs lights) | As row 22 (same `QuestionT`, same team class) `QuestionT` is weaker than Thm 1 (which gives an unsolvable instance for each n = 3k+2, k > 1). Set patterns (hub task 307). The model uses non-rigid movement (`.nonRigid 1`), and the proof uses only full moves. The survey-data correction to rigid movement awaits the user’s decision. | PROVED (`OpaqueObliviousCompassRemaining.obligation_optimal_colours_opaque_oblivious_compass`) — hub task 934, accepted 26 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; independent review builds/coordinator-review/indep-934.md ACCEPT WITH FOLLOW-UPS). Earlier: STATED ONLY; proof submitted 26 Nov 2026 (hub task 934: `OpaqueObliviousCompassRemaining.obligation_optimal_colours_opaque_oblivious_compass`, MobilityMatters/Survey/PatternFormation/Rows/OpaqueObliviousCompassRemaining.lean; independent automated review ok; coordinator acceptance pending) |
| 24 | `opaque-oblivious-compass` | `obligation_optimal_time_opaque_oblivious_compass` | `QuestionT` | impossible | As row 22 (same `QuestionT`, same team class) `QuestionT` is weaker than Thm 1 (which gives an unsolvable instance for each n = 3k+2, k > 1). Set patterns (hub task 307). The model uses non-rigid movement (`.nonRigid 1`), and the proof uses only full moves. The survey-data correction to rigid movement awaits the user’s decision. | PROVED (`OpaqueObliviousCompassRemaining.obligation_optimal_time_opaque_oblivious_compass`) — hub task 934, accepted 26 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; independent review builds/coordinator-review/indep-934.md ACCEPT WITH FOLLOW-UPS). Earlier: STATED ONLY; proof submitted 26 Nov 2026 (hub task 934: `OpaqueObliviousCompassRemaining.obligation_optimal_time_opaque_oblivious_compass`, MobilityMatters/Survey/PatternFormation/Rows/OpaqueObliviousCompassRemaining.lean; independent automated review ok; coordinator acceptance pending) |
| 25 | `fat-lights` | `obligation_Bose2020Fat_fat_lights_0` | `ClaimTOn` (≤ 10 colours, ¬ `MirrorPairedStart`) | [Bose2020Fat] Th. 1: solvable **iff** the start is not symmetric about a robot-free line parallel to the agreed axis; `n ≥ 3`, ASYNC, non-rigid, opaque fat robots with lights | model generated 5 Nov 2026 (`GoalFat`, set patterns, team `threePlus`; the generated `ClaimT` has the class `n ≥ 3`). No team-2 witness (`fat_lights_no_team_two`). Not provable as generated: the model admits **every** fat start, including the symmetric ones on which the source's "only if" (from [Bose2020Arbitrary]) says no algorithm forms an asymmetric pattern; the start condition is not expressible in the assembler (the `start` axis is missing, as for `gathering/crash-async-restricted`). The every-`n` algorithm is not formalised | PROVED (`BoseFat.row`) — hub task 935, accepted 29 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: the sufficiency half only, by our own repaired 10-colour program, not the printed Algorithm 1; the robots know a common unit of length, and the non-rigid bound is fixed at `δ = 1` in radius units, where the source leaves `δ` unknown. Earlier: STATED ONLY (25 Nov 2026, hub task 306): restated as `ClaimTOn` on `¬ MirrorPairedStart` (no robot-free line of symmetry parallel to the agreed North axis), the SUFFICIENCY HALF ONLY of [Bose2020Fat] Th. 1; the necessity half (from [Bose2021Opaque] Th. 2) is a follow-up; the unit, body and sight wait for #718's engine integration. The class witness `_at_model_inhabited` is unproved. Earlier: STATED ONLY |
| 26 | `fat-randomized-fsync` | `obligation_Alsaedi2025Pattern_fat_randomized_fsync_0` | `ClaimT` (≤ 7 colours) | [Alsaedi2025Pattern], `n ≥ 1`, FSYNC, probability `1 - n^{-κ}` | Exact-two sub-family: `Proofs.proof_Alsaedi2025Pattern_fat_randomized_fsync_0_team2` (= `TeamShapes.obligation_Alsaedi2025Pattern_fat_randomized_fsync_0_team2`), the idle program of two robots with one colour (`idle_two_solves_set`, fat case: the start's discs never move). **Degenerate**; nothing about randomization (the random bits are an adversarial tape, `planeState`). The uniform obligation (`Bound.finite`) is unproved | **NOT STATED** (25 Nov 2026, hub task 306, `RESULT_NOT_STATED`): [Alsaedi2025Pattern] is a w.h.p. result (probability `1 - n^{-κ}`), and the engine is deterministic with an adversarial tape; the team-2 theorem `Proofs.proof_Alsaedi2025Pattern_fat_randomized_fsync_0_team2` stays as a degenerate fact and is not evidence for any row. Restated with the coin-run engine task #1415. Earlier: PROVED (TEAM 2) (degenerate) |
| 27 | `async-disoriented` | `open_async_disoriented_pattern_formation_0` | open question (placeholder `True`) | Bound the number of epochs needed by an arbitrary pattern formation algorithm in ASYNC; no time analysis is recorded | the question names no measure the model can state; recorded as text only (row added 11 Nov 2026, `proof/placeholder-audit-2026-11-11.md`) | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True` |
| 28 | `randomized-chirality` | `open_randomized_chirality_pattern_formation_0` | open question (placeholder `True`) | A proof that does not rely on the disputed algorithm of [Fujinaga2015Pattern], e.g. combining the symmetry-breaking phase of [Yamauchi2014Randomized] with [Cicerone2019Asynchronous] | as row 27 (row added 11 Nov 2026) | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True` |
| 29 | `limited` | `open_limited_pattern_formation_0` | open question (placeholder `True`) | Arbitrary pattern formation by oblivious robots with limited visibility from a general (connected) initial configuration [Hahn2024Large] | as row 27 (row added 11 Nov 2026) Text record, source [Hahn2024Large] abstract and p.2 (hub task 306, 25 Nov 2026). | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True` |

The two symmetry lower bounds of `async-disoriented` and `one-axis` are still text only
in `Claims.lean` (no proposition is generated).  The open questions
`open_async_disoriented_pattern_formation_0`, `open_randomized_chirality_pattern_formation_0`
and `open_limited_pattern_formation_0` are `True` as generated (text only). Since 11 Nov 2026 they have table rows (27–29), booked VACUOUS.

### 2.3 What the assembler still needs (described, not done)

1. ~~**The pattern as an input of the program**~~ — **done** (5 Nov 2026; Section 2.0,
   fix 3).  It moved row 21 to PROVED (TEAM 2) and turned rows 22–24 into a team-2 fixed-model fact. The uniform questions are stated only.
2. **Uniform team shape — done 6 Nov 2026.** `ClaimT` quantifies one program over
   admitted teams, including the explicit odd-team source class. The characterisations
   (rows 2, 4–7) still need symmetricity as an instance restriction.
3. **Opacity in the engine** (rows 17, 21, 22–24): DONE 5 Nov 2026 (`Assemble.Plane.sightLook`,
   without a change of `Plane/LCM.lean`).  The generated uniform questions use the team class
   `∃ k > 1, team = 3k + 2`; their proofs remain open.  The argument of [Bose2021Opaque] Theorem 1 needs the reading
   `terminating`, and the generated goal of `opaque-oblivious-compass` is `terminating` (it was before hub task 307; the line was stale).
4. **Randomization**: the randomized variants need a state with random bits and a
   probabilistic goal.  The precondition of [Bramas2016Probabilistic] on the pattern
   belongs in `WellFormed`, not in `GoalMultiplicity` (`randomized_nodup_unsolvable`).
5. ~~**Strong multiplicity detection** for the rows of [Cicerone2021Solving] and
   [Cicerone2019Asynchronous] (the generated `multiplicity` axis is `none`).~~ Done by hub task 305
   (25 Nov 2026): the models of `async-disoriented` and `chirality` read multiplicity detection as
   **strong** (fixed from the sources, not recorded by the survey).

### 2.4 Ranking (value per effort)

1. ~~Fix 1 of 2.3 (the pattern as an input)~~ — done 5 Nov 2026.
2. Row 11 for every `n` ([Flocchini2008Arbitrary] Th. 4.1, compass): needs 2.3 items 1
   and 2 and a real ASYNC algorithm proof in the engine (large).
3. Row 22 ([Bose2021Opaque] Th. 1): a short per-team argument once 2.3 items 1 and 3
   exist (medium, shared files).
4. The characterisations (rows 2, 4–7) and rows 17, 19, 21: need the symmetricity, the
   symmetry and diameter preconditions, and large algorithm proofs (large).
5. Rows 13–16, and row 26 beyond team 2: need randomization in the model (large).
6. Row 25: needs a start condition in the assembler (the symmetry of [Bose2020Fat] Th. 1)
   and the every-`n` algorithm (large).

## 3. The assumptions of each variant, and where they are realised

The full table is in the docstring of
`MobilityMatters/Survey/PatternFormation/Goal.lean`: for each of the eleven
variants it gives the assumptions the JSON records and the Lean component of each
— `Plane.PointConfig` / `Plane.FatConfig` (body), `Plane.SeesLimited` /
`Plane.SeesUnlimited` (visibility), `Plane.SeesTransparent` / `Plane.SeesOpaque`
(opacity), `Plane.PlaneNoFaults` (faults), `Plane.NoAgreement` /
`Plane.CommonChirality` / `Plane.OneAxis` / `Plane.Compass` (frames),
`Plane.OBLOT` / `Plane.LUMI` (memory), `Plane.RigidMove` (movement),
`Plane.DeterministicCompute` / `Plane.RandomizedCompute` (algorithm),
`Plane.AnonymousRobots` (identifiers), `Schedule.IsAsync` / `Schedule.IsFSync`
(scheduler).  The axes that **no** variant of the family records — the scheduler of
`limited`, the multiplicity detection (strong for `async-disoriented` and `chirality` since hub task 305), the movement of the variants that do not fix
it, the algorithm of the variants that do not fix it, the identifiers, and the
opacity of `fat-randomized-fsync` — are listed there as well, together with the
three items that are still **PENDING** and the layer that has to write them.

---

## 4. Notes for the main session

* **Count (25 Nov 2026, hub task 307).** Row 18 (`open_opaque_lights_pattern_formation_0`) is removed from the stated obligations (NOT STATED).

* **Count (5 Nov 2026).** `Claims.pattern_formation` now has the variant
  `randomized-chirality` (rows 15, 16) and the open question of `opaque-lights` (row 18) in
  addition to the 21 obligations counted before; the table of Section 2.2 follows
  `Claims.lean` as it stands.
* **Imports.** `Proofs.lean` imports `TeamShapes.lean`, which imports `CompassTwo.lean` (and through it `Scope.lean`); `MobilityMatters.lean` imports `Models`, `Scope`, `Proofs` and `TeamShapes` (unchanged).
* **Disputed results.** Rows 7, 13 and 15 rest on results the survey marks as disputed
  ([Cicerone2019Asynchronous] reports that the proofs of [Fujinaga2015Pattern] and
  [Bramas2016Probabilistic] are not correct).
* **Bookings.** Rows 11–12, 21 and 26 remain restricted exact-two results. Rows 9–10 are stated only: their exact-two facts lie outside the odd-team source class. None proves its regenerated uniform obligation.


## 5. Implementation review — 6 Nov 2026

The generated `opaque-oblivious-compass` goal now requires the robots to stop at
the pattern. `GoalTerminating` permits either orientation of a similarity; a
combined stationary direct-similarity goal has not been added, so whether that
distinction matters to the source remains to be checked. Rows 22–24 stay stated only.

No new row theorem or uniform upgrade was established in this review. The targeted
`MobilityMatters.Survey.PatternFormation.Proofs` build passed. In particular:

- Rows 9–10: the existing exact-two theorems are outside the generated odd-team
  class; they do not establish any part of the generated odd-team obligations.
  `TeamOk .any` requires at least two robots, so a singleton witness cannot repair
  this mismatch. An odd-team algorithm, starting at three robots, is needed.
- Rows 11–12, 21 and 26: their existing exact-two witnesses do not prove the
  uniform claims. For three or more robots, arbitrary distinct-point patterns
  need not be similar to the initial configuration, so the idle argument does
  not extend directly.
- Rows 1–8 and 13–20: the corresponding uniform algorithm, or a valid
  non-vacuous impossibility argument for the generated model, is not formalised.
  Rows 13–16 additionally lack probabilistic semantics; row 13 places the
  multiplicity condition in the goal rather than the instance precondition.
- Rows 22–24: the local copy of Bose et al., Theorem 1, uses a *final*
  configuration to infer that each observed robot remains stationary. The
  generated `direct` goal only requires eventual persistent pattern similarity;
  it does not directly supply this premise. A proof must bridge that gap and
  exhibit a goal-meeting algorithm on an admitted obstruction team before the
  lower bound is booked.
- Row 25: the generated model does not restrict symmetric starts as required by
  the source, and its full algorithm is not formalised.

Assembler findings requiring work outside this lane: admit source-specific start
and pattern conditions, use an actual asynchronous execution model for ASYNC
claims, and represent randomized computation and probabilistic success. For rows
22–24, decide whether the generated goal should require termination, or separately
prove an obstruction for the current persistent-similarity goal. Do not convert
model-shape mismatches into refutations.

## Audit against the sources — 25 Nov 2026 (hub task 305)

Audit #305 (contract ruling of 23 Nov 2026; independent review of 25 Nov 2026, ACCEPT WITH FOLLOW-UPS,
`lean-hub/builds/coordinator-review/indep-305.md`). The sources of `async-disoriented` and `chirality` state
characterisations over the pair (start `R`, pattern `F`), so their rows are stated on a class of instances
(`ClaimTOn`): `IsLeaderConfig` ([Cicerone2019Asynchronous] Def 6), `ChiralityFormable` ([Cicerone2021Solving]
Thm 6.12, [Cicerone2020Methodology] Thm 3) and `DieudonneClass` ([Dieudonne2010Leader] Thm 2), defined in
`Survey/PatternFormation/Goal.lean`. **Only the sufficiency half** of each characterisation is stated; the
necessity declarations are a follow-up. Both models read multiplicity detection as strong (sources: Cicerone2019
p.5, Cicerone2021 p.88179); `chirality` reads `GoalTerminating` (reflections allowed, robots stop: Cicerone2021
p.88180). NOT STATED: [Flocchini2008Arbitrary] result row (an impossibility; content = row 1a, a `QuestionT`
weaker than Thm 7.1) and [Fujinaga2015Pattern] (fixed frames, disputed proof). The two colour optimalities are
the upper half on the class (lower half vacuous at 0 colours; `TightnessLedger.json` records `halves: upper`).
The `DieudonneClass` row needs a witness (`_at_model_inhabited`: SEC existence and a proved `ρ = 1` example)
before it can be booked. Frames re-chosen at every activation are faithful for the Cicerone rows (their sources
allow it) and stronger than the source for [Dieudonne2010Leader] (CORDA; D1, engine finding
PE-frames-per-activation).
