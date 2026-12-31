# `universal-pattern-formation` — the goal layer, and the status of the family's obligations

**Family:** `universal-pattern-formation` — 1 variant (`sequential`, the **standard**
one), 3 obligations (`data/problems/universal-pattern-formation.json`; the
obligations are the `Claims.universal_pattern_formation.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `universal_pattern_formation`).
**Goal layer:** `MobilityMatters/Survey/UniversalPatternFormation/Goal.lean`
(module `MobilityMatters.Survey.UniversalPatternFormation.Goal`).

**Status of this file:** the *goal* of the family and its *measures* are now fixed in
Lean, once, with the readings the paper distinguishes; the *model* of the variant
does not exist yet, so **every obligation of the family is PENDING model**.

---

## 1. What the goal layer gives

The family is the **strengthening** of `pattern-formation`: from **every** initial
configuration of `n` robots, the robots must form **every** pattern of `n` points
and stop there ([Flocchini2026Universal], §2.3).  The specification of the family
in the repository is `MobilityMatters.Specs.FormsEveryPattern`
(`MobilityMatters/Specs/Plane.lean`, tagged
`-- problem: universal-pattern-formation`), which the goal layer **reuses** rather
than restates; what the goal layer adds is the quantifier over the initial
configurations, the readings of the goal, the measures and the defaults.

The goal has three readings, plus the goal of one **instance** (a start and a
pattern):

| Lean declaration | signature | the reading |
|---|---|---|
| `Goal` | `{n : ℕ} → Runs n → Prop` | **universal pattern formation**: from every initial configuration, the robots form every pattern of `n` points and keep it — `Specs.FormsEveryPattern` (the specification tagged `-- problem: universal-pattern-formation`), quantified over the starts |
| `GoalSequential` | `{n : ℕ} → Runs n → Prop` | the goal of the **variant `sequential`** (the standard one): the goal of the family; the scheduler is an assumption, not a goal |
| `GoalTerminating` | `{n : ℕ} → Runs n → Prop` | the goal read as **termination**: the robots form the pattern and **stop** there — the paper's "and no longer move" |
| `GoalNonGathering` | `{n : ℕ} → Runs n → Prop` | the goal of the case **`UPF*`**: every pattern with **more than one** point; the single point (the **gathering** pattern) is excluded, because gathering needs **weak multiplicity detection** under a sequential scheduler ([Flocchini2026Universal], Theorems 4 and 5) |

with the supporting definitions:

| Lean declaration | signature | what it is |
|---|---|---|
| `Runs` | `ℕ → Type` | a **family of runs**: one run for every initial configuration and every pattern (`Config n → Multiset P → ℕ → Config n`) |
| `InstanceGoal` | `{n : ℕ} → Config n → Multiset P → (ℕ → Config n) → Prop` | the goal of **one instance**: the run that starts at `s` forms the pattern `F` and keeps it; the condition `c 0 = s` is the *hypothesis* of the paper's predicate |
| `InstanceGoalTerminating` | `{n : ℕ} → Config n → Multiset P → (ℕ → Config n) → Prop` | the same, read as termination |
| `InstanceGoalNonGathering` | `{n : ℕ} → Config n → Multiset P → (ℕ → Config n) → Prop` | the same, in the case `UPF*` |
| `StartsAt` | `{n : ℕ} → Runs n → Prop` | the family of runs **starts where it is said to**: the run for the start `s` and the pattern `F` begins in the configuration `s` |

The goal is also read on the runs that the Look–Compute–Move engine of
`Common/Round.lean` produces:

| Lean declaration | signature | the reading |
|---|---|---|
| `ExecGoal` | `{n : ℕ} → {sys : Common.System (Fin n)} → {S} → {alg : Common.Algorithm sys S} → (Config n → Multiset P → Execution sys alg) → (sys.Pos = Plane.P) → Prop` | the goal of the family, read on an **execution** of a Look–Compute–Move system whose positions are points of the plane |

The **measures** of the family (`universal-pattern-formation.json`, `measures`):

| Lean declaration | signature | the measure |
|---|---|---|
| `FormationTime` | `{n : ℕ} → Runs n → Config n → Multiset P → (∃ t, SimilarTo (runs start F t) F) → ℕ` | the survey's `time`: the first **round** at which the configuration is similar to the pattern (under the sequential scheduler a round is the activation of one robot) |
| `StopTime` | `{n : ℕ} → (c : ℕ → Config n) → Config n → (∃ t, ∀ i, c t i = final i) → ℕ` | the round at which every robot is at its final position: the round at which the task is *done*, since the goal asks the robots to form the pattern and no longer move |
| `EpochTime` | `{n : ℕ} → Runs n → Config n → Multiset P → (∃ t, SimilarTo (runs start F t) F) → (ℕ → ℕ) → ℕ` | the same measure in **epochs** — the unit the paper uses ([Flocchini2026Universal], §2.2); under a sequential scheduler an epoch lasts `n` rounds |
| `Colours` | `Plane.LightModel → ℕ → ℕ` | the survey's `colours`: the number of colours of the light of each robot, `0` for the oblivious robots of the family (it is the measure of the sibling family `pattern-formation`, `MobilityMatters.Survey.PatternFormation.Colours`, reused rather than restated) |

The **defaults** of the family — the survey's `standard` values (those of the
variant `sequential`) together with the value of every axis the JSON does not fix —
are `defaultAssumptions`; `defaultAssumptions_agrees` checks the five recorded
assumptions against `Claims.universal_pattern_formation.assumptions_sequential`, and
`defaultAssumptions_contains` checks that the defaults fix all eleven axes.  The
**ignored axes** of the family are `ignoredAxes`, which is empty
(`ignoredAxes_empty`): the JSON records an empty `ignore_axes`, so every axis of the
model *mobile robots in the plane* is read by the model of the variant.

### What is proved there

* `goalSequential_iff` — the goal of the variant `sequential` is the goal of the
  family;
* `formsPattern_iff_eventuallyForever` — the goal of the family is the temporal goal
  of `Common/Goals.lean` "from some round on the configuration is similar to the
  pattern";
* `goal_imp_instanceGoal`, `goalTerminating_imp_instanceGoalTerminating` — the goal
  of the family gives the goal of **every** instance;
* the readings are **ordered**: `goalTerminating_imp_goal` (a run that stops at the
  pattern keeps the pattern), `goal_imp_goalNonGathering`, `goalNonGathering_imp_goal`
  (as soon as there are two robots or more, every pattern of `n` points has more
  than one point) and `goalTerminating_imp_goalNonGathering`;
* the measures are the first success (`formationTime_spec`, `formationTime_le`) and
  the first round at which every robot is at its final position (`stopTime_spec`,
  `stopTime_eq_zero`); the colour measure is `0` for the oblivious robots of the
  family (`colours_oblivious`);
* **non-vacuity**: the goal of every instance is met by a trivial instance — the
  `n` robots that stand at one point form the pattern of the `n` copies of that
  point (`instanceGoal_satisfiable`, `instanceGoalTerminating_satisfiable`,
  `instanceGoalNonGathering_satisfiable`), and the two robots at `p` and `q` form
  the pattern `{p, q}` (`instanceGoal_twoRobots`);
* **non-triviality**: the goal of the family is not met by every family of runs
  (`goal_not_trivial`, `goalTerminating_not_trivial`,
  `goalNonGathering_not_trivial`) — the runs in which every robot stands at one and
  the same point never form the pattern of two distinct points — and the same holds
  for the goal of one instance (`instanceGoal_not_trivial`,
  `instanceGoalTerminating_not_trivial`, `instanceGoalNonGathering_not_trivial`).

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms`, checked).

The **inclusions between the values of the axes** are the ones of the shared layers,
and the goal layer does not repeat them: `Schedule.IsFSync.isSSync` and
`Schedule.IsSequential.isSSync` (scheduler), `Plane.seesLimited_of_unlimited`
(visibility), `Plane.PlaneNoFaults.crash` (faults), `Plane.Frames.monotone`
(frames), `Common.Multiplicity.strongDeterminesWeak`,
`Common.Multiplicity.weakDeterminesNone` and
`Common.Multiplicity.strongDeterminesNone` (multiplicity),
`Common.LightAccess.toPlane_ofPlane` and `Common.LUMI_subsumes` (memory),
`Plane.RigidMove.nonRigid` (movement).

### What the goal layer does **not** give

* the **model** of the variant `sequential`: a `Formalization.Model` whose
  `assumptions` are `Claims.universal_pattern_formation.assumptions_sequential`,
  whose `goal` and `Solves` are `Goal` (resp. `GoalTerminating` for the strict
  reading of the paper's predicate) and whose `time` and `colours` are
  `FormationTime` and `Colours`: **PENDING**,
  `MobilityMatters/Survey/UniversalPatternFormation/Sequential.lean`;
* the **assembler** of the plane model — the `assemble` of `DESIGN.md`, §"Layer 2",
  which turns the values of the axes into a `Formalization.Model` — is **PENDING**
  (`MobilityMatters/Assemble/Plane.lean`; the assembler of the *search* model is the
  only one that exists, `MobilityMatters/Assemble/Search.lean`);
* the **epoch index** of a sequential execution — the round at which each epoch ends,
  an epoch being one activation of every robot — is **PENDING** (the model layer:
  the engine of `Common/Round.lean` leaves the relation between a schedule and the
  rounds it induces to the domain layer);
* the **smallest enclosing circle** of a configuration, which the paper's algorithm
  scales the pattern by ([Flocchini2026Universal], §3.3), is **PENDING** (the model
  layer; the goal layer does not need it);
* the **pattern with fewer points than robots**: the paper's statement allows
  `n ≥ |P̂|` ([Flocchini2026Universal], §2.3), while the repository's specification
  `Specs.FormsEveryPattern` quantifies over the patterns of **exactly** `n` points.
  The two readings differ only in the case of a pattern with fewer points than
  robots; the model layer has to say which one the variant uses.

---

## 2. The obligations, one row each

`PENDING model` means: the obligation cannot even be stated over a model of the
family, because the model of the variant does not exist yet.  (It does **not** mean
that the goal and the measures are missing: those are fixed, in section 1.)

| # | variant | obligation (`Claims.universal_pattern_formation.…`) | what the survey records | goal in Lean | status |
|---|---|---|---|---|---|
| 1 | `sequential` | `obligation_Flocchini2026Universal_sequential_0` | result (introductory and best) [Flocchini2026Universal]: under any **sequential** scheduler, oblivious robots form **every** pattern from **every** initial configuration; agents `-`, **0 colours**, memory `-`, time `finite` ("no additional assumptions except for point formation") | `Goal` (resp. `GoalTerminating` for the paper's "and no longer move"), `Colours OBLOT c = 0` | PROVED (`RowsSequential.obligation_Flocchini2026Universal_sequential_0_at_model`) — exact bound statement; caveat: by an own algorithm, frames re-chosen at every activation; the epoch bounds of Theorems 2-3 are not stated — hub task 6152, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY (25 Nov 2026, hub task 716: generated model `model_sequential`, plane, goal UPF* read by `Assemble/Plane/Assumptions/Family/UniversalPatternFormation/Goal.lean`; bound statement `Claims.universal_pattern_formation.obligation_Flocchini2026Universal_sequential_0_at_model`; no proof, model-level non-vacuity owed); earlier: PENDING model **23 Nov 2026 (hub task 326):** STATED ONLY: no generated model; the family `Goal` is weighted pattern formation (WPF, §7 p.22), not UPF*; restate over `GoalUPFStar` once a model exists. |
| 2 | `sequential` | `obligation_lb_Flocchini2026Universal_sequential_0` | lower bound on `time`: **impossible**; bottleneck *symmetry* (Theorem 1 of [Flocchini2026Universal]: universal pattern formation is unsolvable under **FSYNC** for `n ≥ 3`, even with strong multiplicity detection, a common coordinate system, rigid moves and a unique leader) | `Goal` | PENDING model (the precondition restricts the claim to the **fully synchronous** scheduler — a setting the family's single variant, which is sequential, does not have) **23 Nov 2026 (hub task 326): NOT STATED for `sequential`** (`RESULT_NOT_STATED`): [Flocchini2026Universal] Theorem 1 (p.6) is an FSYNC impossibility; under a sequential scheduler the same paper solves UPF* (Theorems 2-3, pp.17, 20), so the generated `Question` stated the negation of the paper's result. The declaration is withdrawn from the generated claims; moving the record to an `fsync` variant is a survey-data correction. |
| 3 | `sequential` | `obligation_optimal_colours_sequential` | optimality of `colours`: **tight**, `0` ("No colours") | `Colours OBLOT c = 0` | PROVED (`RowsSequential.obligation_optimal_colours_sequential_at_model`) — exact bound statement; caveat: by an own algorithm, frames re-chosen at every activation; the epoch bounds of Theorems 2-3 are not stated — hub task 6152, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY (25 Nov 2026, hub task 716: over `model_sequential`, bound statement `Claims.universal_pattern_formation.obligation_optimal_colours_sequential_at_model`; no proof); earlier: PENDING model **23 Nov 2026 (hub task 326):** STATED ONLY: same reason as row 1. |

### The optimality of the time (text only in the generated claims)

The survey records the optimality of the measure `time` as **unknown** ("Time not
analysed"), so the generator states no proposition for it; the survey's own words
are in a comment of `Claims.lean`.  The paper does give bounds for its two
algorithms — Theorem 2: `2(n+1)⌈ρ/δ⌉ + 2` epochs for a pattern with at least five
points, Theorem 3: `2(n−2)⌈|q₁q₂|/δ⌉ + 2` epochs for a pattern with at most four —
but they are bounds for *algorithms*, not a tightness, and the model layer will have
to say how they are read.

---

## 3. The assumptions of the variant, and where they are realised

| variant | assumptions (JSON) | Lean components |
|---|---|---|
| `sequential` (the **standard** variant) | body = point; visibility = unlimited; opacity = transparent; faults = none; scheduler = sequential | goal `Goal` (= `GoalSequential`); body = point → `Plane.PointConfig`; visibility = unlimited → `Plane.SeesUnlimited`; opacity = transparent → `Plane.SeesTransparent`; faults = none → `Plane.PlaneNoFaults`; scheduler = sequential → `Schedule.IsSequential`; memory = oblivious → `Plane.OBLOT`; frames = none → `Plane.NoAgreement`; movement = non-rigid → `Plane.NonRigidMove` (δ); multiplicity = none → `Common.Multiplicity.none`; algorithm = deterministic → `Plane.DeterministicCompute`; ids = anonymous → `Plane.AnonymousRobots`; measures `FormationTime`, `EpochTime`, `Colours`; defaults `defaultAssumptions` |

The family **ignores no axis**: the `ignore_axes` of
`universal-pattern-formation.json` is the empty list, so every axis of the model
*mobile robots in the plane* is read by the model of the variant.  The six axes the
JSON does not fix (memory, frames, movement, multiplicity, algorithm, ids) take the
level-`0` value of the axis, and those are the `defaults` of the family
(`defaultAssumptions`); the empty list of ignored axes is `ignoredAxes`
(`ignoredAxes_empty`).

Note that the multiplicity axis is **not** fixed by the JSON: the paper's robots
have **no** multiplicity detection, and the level-`0` value `none` is the right
one, because the single exception of the paper -- **gathering**, the pattern of one
point -- is the case that needs **weak** multiplicity detection
([Flocchini2026Universal], Theorems 4 and 5).  The goal layer records that
exception in the reading `GoalNonGathering`.

---

## 4. What the model of the variant still needs

| variant | the missing component | it will come from |
|---|---|---|
| `sequential` | the **model** of the variant: a `Formalization.Model` whose `assumptions` are `Claims.universal_pattern_formation.assumptions_sequential`, whose `goal` and `Solves` are `Goal` (resp. `GoalTerminating`), and whose `time` and `colours` are `FormationTime` (resp. `EpochTime`) and `Colours` | `MobilityMatters/Survey/UniversalPatternFormation/Sequential.lean` (PENDING) |
| `sequential` | the **assembler** of the plane model, so that the model is generated from the values of the axes rather than written by hand (`DESIGN.md`, §"Layer 2") | `MobilityMatters/Assemble/Plane.lean` (PENDING) |
| `sequential` | the **epoch index** of a sequential execution (an epoch is one activation of every robot) and the **smallest enclosing circle** of a configuration, which the paper's algorithm scales the pattern by | the model layer (PENDING) |

The obligations need, on top of the model:

* for the **lower bound** (row 2): a model of the **fully synchronous** scheduler in
  which the two robots of a **multiplicity** cannot be separated, because they have
  the same snapshot, the same activation and the same deterministic behaviour
  ([Flocchini2026Universal], Theorem 1).  The family's only variant is *sequential*,
  so the model layer has to decide whether this is a second variant of the family or
  a hypothesis of the obligation;
* for the **result** (row 1): the algorithm of the paper (Algorithms `SqPF` and
  `SqPF'`), whose stages are *Initialization*, *Leader Configuration*, *Partial
  Pattern Formation* and *Finalization* ([Flocchini2026Universal], §3.2, §4, §5), and
  the **pattern** the robots are given: the paper's pattern is a set of distinct
  points, the survey's a multiset with multiplicities allowed.

---

## 5. Notes for the main session

* **Count.** `Claims.universal_pattern_formation` contains **3** obligations: one
  result, one lower bound (the impossibility, whose precondition restricts it to
  FSYNC) and one optimality claim (the tightness of the number of colours).  The
  row of `verify/survey/STATUS.md` for this family says `3` as well; the two agree.
  The **optimality of the time** is *not* one of them: the survey records it as
  *unknown* ("Time not analysed"), so the generator keeps it as text.
* **The module is not imported by `MobilityMatters.lean`** (that file is not this
  worker's to edit), so the progress page will show the goal file as *written* but
  not yet *in the library*.  The module builds:
  `lake build MobilityMatters.Survey.UniversalPatternFormation.Goal`.
* **Shared with the sibling family.** The goal layer reuses, and does not
  redefine, the pieces that the family `pattern-formation` already has:
  `MobilityMatters.Survey.PatternFormation.FormationTime` (the time measure of a
  run), `MobilityMatters.Survey.PatternFormation.Colours` (the colour measure) and
  `MobilityMatters.Survey.PatternFormation.Execution.positions` (the run of an
  execution).  The specification `Specs.FormsEveryPattern` is in
  `MobilityMatters/Specs/Plane.lean` and is used as it is.
* **The next step for this family** is the model layer: one
  `MobilityMatters/Survey/UniversalPatternFormation/<Variant>.lean` per variant,
  with `model_<variant> : Formalization.Model`,
  `assumptions := Claims.universal_pattern_formation.assumptions_<variant>`, and the
  `Solves` predicate reading the goal of this file.

---

## 6. References

* [Flocchini2026Universal] Paola Flocchini, Alfredo Navarra, Debasish Pattanayak,
  Francesco Piselli, Nicola Santoro.  *Universal pattern formation by oblivious
  robots under sequential schedulers.*  Distributed Computing (2026) (SIROCCO 2025);
  arXiv:2412.10733; doi:10.1007/s00446-026-00504-3.
  §2 (the model: the OBLOT robots, the schedulers, the UPF predicate), §3.1
  (Theorem 1: the impossibility under FSYNC), §3.2–§5 (Theorems 2 and 3: the
  algorithms `SqPF` and `SqPF'` and their bounds in epochs), §6 (Theorems 4 and 5:
  gathering under a sequential scheduler needs weak multiplicity detection).

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Flocchini2026Universal_sequential_0` | `sequential` | The survey records universal pattern formation [Flocchini2026Universal] with 0 colours, finite time. | PROVED (`RowsSequential.obligation_Flocchini2026Universal_sequential_0_at_model`) — exact bound statement; caveat: by an own algorithm, frames re-chosen at every activation; the epoch bounds of Theorems 2-3 are not stated — hub task 6152, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_lb_Flocchini2026Universal_sequential_0` | `sequential` | Survey lower bound [Flocchini2026Universal] on the measure `time`: at least \text{impossible}. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_colours_sequential` | `sequential` | the measure `colours` of the variant "Sequential schedulers" is tight. No colours. | PROVED (`RowsSequential.obligation_optimal_colours_sequential_at_model`) — exact bound statement; caveat: by an own algorithm, frames re-chosen at every activation; the epoch bounds of Theorems 2-3 are not stated — hub task 6152, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — no proof found for the generated obligation. |

## Audit #326 (23 Nov 2026, source contract, ruling of 23 Nov 2026)

- Goal: the paper's pattern is a **set** of at most n points, formed when the occupied set Q(t) is similar to it, and the
  robots must stop ([Flocchini2026Universal] §2.3 p.5). `Goal` / `GoalSequential` (multisets of exactly n points,
  eventually kept) is weighted pattern formation (§7 p.22), not UPF*. `GoalNonGathering` / `InstanceGoalNonGathering`
  keep their statements (two proved theorems depend on them); their docstrings say that `1 < F.card` excludes nothing for
  n ≥ 2 and does not exclude gathering. The paper's goals are `GoalUPF` and `GoalUPFStar` (instance forms
  `InstanceGoalUPF`, `InstanceGoalUPFStar`), with `goalUPF_imp_goalUPFStar` and the sanity lemmas
  `instanceGoalUPFStar_satisfiable`, `instanceGoalUPF_gathering`, `instanceGoalUPFStar_not_trivial`,
  `goalUPFStar_not_trivial`, `goalUPF_not_trivial` (PROVED; standard axioms).
- Row 2 (Theorem 1, an FSYNC impossibility) is NOT STATED for `sequential`; rows 1 and 3 stay STATED ONLY (no model).
- The time optimality is FAITHFUL ("unknown"); the survey note "Time not analysed" is inaccurate: Theorems 2-3 give epoch
  upper bounds (survey-data batch, C3).
- Follow-ups (coordinator): the G0 model (PlaneGoal UPF* reading, family entry in `generate_models.py`, assembler goal
  file; filed as a planned task), C1 (family statement: set patterns), C2 (fsync variant), C3 (time note). Docstring nits
  at acceptance: four lemmas still call `GoalNonGathering` "the case UPF*", and `Goal`'s docstring quotes the UPF formula.
- G0 (hub task 716, accepted 25 Nov 2026): the plane reading of UPF* is
  `Assemble/Plane/Assumptions/Family/UniversalPatternFormation/Goal.lean` (`meaning`; bridge `holdsRun_iff` /
  `holdsRun_finset` to `InstanceGoalUPFStar`; sanity `idle_meets_twoRobots`, `idle_fails_allAt`, both non-vacuous by
  `exists_run_twoRobots` / `exists_run_allAt`). The plane family constructor `PlaneFamily.universalPatternFormation`
  (Core.lean, PartsOf.lean, ComposeFacts.lean) and the generator entry give the generated model
  `Survey/UniversalPatternFormation/Models/Sequential.lean` (`model_sequential`: sequential, oblivious, no frames,
  non-rigid, no multiplicity detection, team `.any`). `formalize.py` binds records 1 and 3 to it
  (`Formalization/Bound/UniversalPatternFormation/Sequential.lean`); both stay STATED ONLY. Still open: model-level
  non-vacuity (a fair sequential schedule admitted by `model_sequential`, with the proof task of records 1 and 3) and the
  retargeting of `GoalSequential` (coordinator decision from #326). Time is counted in epochs in the paper and in rounds
  in the model (MODEL_NOTES).
