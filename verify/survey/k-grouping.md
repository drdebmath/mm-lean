# k-grouping: the obligations of the family

**Family:** `k-grouping` — 3 variants, 7 obligations
(`data/problems/k-grouping.json`; the obligations are the
`Claims.k_grouping.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `k_grouping`), plus one
open question of the survey.
**Goal layer:** `MobilityMatters/Survey/KGrouping/Goal.lean`
(module `MobilityMatters.Survey.KGrouping.Goal`).

**Status of this file:** the *goal* of the family and its *measures* are now
fixed in Lean, once, with the readings the variants need; the *models* of the
variants, and therefore every obligation, are still missing.  **No obligation is
discharged**, and none is even *stated* over a model: the family has no concrete
model yet — `MobilityMatters/Survey/KGrouping/<Variant>.lean` is PENDING.  An
obligation can only be written down over the model of its variant, so every row
below has the status **PENDING model**; there is no other status in this file.

The goal the obligations are about is the family's own: the `n` robots must
**form exactly `k` groups**, each group at (or converging towards) its own point,
the points distinct and kept apart.  The spec predicate of the family is
`Specs.FormsGroups` (tagged `-- problem: k-grouping`), and the goal of the
family is that predicate; the reading the survey's `statement` gives to the
three variants — the *size-balanced* groups of `Partition(n, k)` of
[Efrima2009Partition], §1, with the robots of a group **converging** and the
groups more than `2η` apart — is `GoalPartition`.  All three variants ask for
the same goal (`goals_agree`): what the robots may do changes from one variant
to the next (a compass, a scheduler, randomness), but what they must achieve does
not.

**Statuses.**

* **PENDING model** — the obligation is recorded in `Claims.lean` over the
  survey's generic interface, and it cannot be discharged until the **model of
  its variant** exists (`MobilityMatters/Survey/KGrouping/<Variant>.lean`).
  The survey's own words are in the docstring of the obligation.

| # | variant | obligation (`Claims.k_grouping.…`) | what the survey records | goal in Lean | status |
|---|---|---|---|---|---|
| 1 | `equal-groups` | `obligation_Efrima2009Partition_equal_groups_0` | result (best) [Efrima2009Partition]: deterministic, crash-fault tolerant, in every timing model with a full compass (Proposition 2.7); also crash-tolerant in FSYNC and SSYNC with a half compass, and not crash-tolerant in ASYNC with a half compass; time `finite`, colours `0`; assumes **strong** multiplicity detection | `GoalEqualGroups` (= `GoalPartition`), `Common.colours` | PROVED (`EqualGroupsPart.Efrima2009Partition_equal_groups_0_at_model`), at the hand-written `model_equal_groups` (bound 24 Dec 2026) — hub task 6837, accepted 24 Dec 2026, commit 6a0f43474 |
| 2 | `equal-groups` | `obligation_optimal_colours_equal_groups` | optimality of `colours`: **tight**, `0` ("No colours") — the robots are oblivious | `Common.colours`, `colours_oblivious` | PROVED (`EqualGroupsPart.optimal_colours_equal_groups_at_model`), at the hand-written `model_equal_groups` (bound 24 Dec 2026) — hub task 6837, accepted 24 Dec 2026, commit 6a0f43474; the lower half is trivial at 0 colours |
| 3 | `no-compass` | `obligation_lb_Efrima2009Partition_no_compass_0` | lower bound [Efrima2009Partition] on `time`: at least `impossible`; bottleneck **symmetry breaking**; preconditions: Proposition 3.3 — deterministic, `k > 1`, the robots start at the vertices of a regular `n`-gon and always make the same move; it holds even in FSYNC, hence in SSYNC and ASYNC; with common axes but no orientation it is still unsolvable for some `n, k` (Proposition 3.4) | `GoalNoCompass` (= `GoalPartition`) | PENDING model — **statement corrected 24 Oct** (`QuestionOn` on every instance (the adversary chooses the start, a regular `n`-gon); the generated `1 < M.agents alg` read the number of groups `k` as the number of robots, and the per-instance reading was false; the model of the family must carry `k` and admit only `1 < k` groups of at least two robots; `verify/ranking-notes.md`, "Needs rows: audit 24 Oct") **6 Nov 2026, instance class** (`INSTANCE_CLASS` of `scripts/formalize.py`, `proof/generator-preconditions-2026-11-06.md` §5): the precondition "`k > 1`" is now in the statement, `QuestionOn M instances …`, over a parameter `instances : M.World → Prop` that the binding supplies (the generic `Model` has no field for the number of groups); the class is `KGrouping.Instance.ManyGroups` (`1 < k < n`, `k ∣ n`: more than one group, each of at least two robots; with `k = n` the start is already a partition). Proposition 3.3 is proved for exactly this class outside the generated models (`Variants.KGrouping.NoCompass.no_compass_unsolvable`); the variant still has no model. |
| 4 | `no-compass` | `obligation_optimal_colours_no_compass` | optimality of `colours`: **tight**, `0` ("No colours") | `Common.colours`, `colours_oblivious` | NOT STATED (hub task 270, `RESULT_NOT_STATED`; ruling of 20 Nov 2026). **23 Nov 2026:** the upper half of `ColourComplexityIs M 0` asks for a solver on every admitted world, and Prop. 3.3 of [Efrima2009Partition] (PROVED here as row 3, hub task 135) says none exists for `k > 1`: false over `model_no_compass` (argued from row 3, not machine-checked). 0 colours is the OBLOT assumption, not an optimality result. |
| 5 | `no-compass` | `obligation_optimal_time_no_compass` | optimality of `time`: **impossible** ("Deterministically unsolvable for `k > 1`") | `GoalNoCompass` (= `GoalPartition`) | PENDING model — **statement corrected 24 Oct** (as row 3; `verify/ranking-notes.md`, "Needs rows: audit 24 Oct") **6 Nov 2026, instance class:** as row 3 (parameter `instances`, bound to `KGrouping.Instance.ManyGroups`). |
| 6 | `randomized-ssync` | `obligation_Efrima2009Partition_randomized_ssync_0` | result (best) [Efrima2009Partition]: randomized, crash-fault tolerant, in FSYNC and SSYNC; time `finite`, colours `0`; assumes **strong** multiplicity detection and an **adaptive adversary** | `GoalPartitionFaulty` (coin runs), `Common.colours` | PROVED (`RandomizedSsyncModel.Efrima2009Partition_randomized_ssync_0_at_model`), at the hand-written `model_randomized_ssync` (bound 24 Dec 2026) — hub task 6830, accepted 24 Dec 2026, commit a744cbe63; by a declared variant of Part_Expand, against the adversary that learns the choices made (`SolvesASc`); no time bound |
| 7 | `randomized-ssync` | `obligation_optimal_colours_randomized_ssync` | optimality of `colours`: **tight**, `0` ("No colours") | `Common.colours`, `colours_oblivious` | PROVED (`RandomizedSsyncModel.optimal_colours_randomized_ssync_at_model`), at the hand-written `model_randomized_ssync` (bound 24 Dec 2026) — hub task 6830, accepted 24 Dec 2026, commit a744cbe63; same statement as the result row, not a separate lower-bound result |
| — | `randomized-ssync` | `open_randomized_ssync_k_grouping_0` (an **open question**, not an obligation) | open question [Efrima2009Partition]: "Partitioning in ASYNC without a common orientation, by a randomized algorithm with no extra memory" | `GoalRandomizedSSync` | PENDING model |

The survey records **no** optimality claim on the measure `time` for the
variants `equal-groups` and `randomized-ssync` ("Only solvability"), so the
generator states no proposition for them: there is nothing to prove there beyond
the existence of a finite-time solution, which is obligation 1 and obligation 6.

---

## 1. What the goal layer gives

| Lean declaration | signature | the reading |
|---|---|---|
| `Goal` | `{n : ℕ} → (k : ℕ) → (ℕ → Plane.Config n) → Prop` | the robots occupy exactly `k` distinct points and stay there — this is `Specs.FormsGroups`, the specification tagged `-- problem: k-grouping` |
| `GoalBalanced` | `{n : ℕ} → (k m : ℕ) → (ℕ → Plane.Config n) → Prop` | the same, with the groups **balanced**: every one of the `k` points carries exactly `m` robots — the survey's `statement` ("every group has exactly `n/k` robots") |
| `GoalConverging` | `{n : ℕ} → (k m : ℕ) → (η : ℝ) → (ℕ → Plane.Config n) → Prop` | the robots are split into `k` groups of `m` robots; the robots of one group get arbitrarily close, and the groups stay more than `2η` apart |
| `GoalPartition` | `{n : ℕ} → (k m : ℕ) → (ℕ → Plane.Config n) → Prop` | the goal of `Partition(n, k)` of [Efrima2009Partition], §1: the converging reading, with the separation constant `η > 0` existentially quantified — **the goal of the three variants** |
| `GoalEqualGroups`, `GoalNoCompass`, `GoalRandomizedSSync` | `{n : ℕ} → (k m : ℕ) → (ℕ → Plane.Config n) → Prop` | one definition per goal variant; they all coincide with `GoalPartition` (`goalEqualGroups_iff`, `goalNoCompass_iff`, `goalRandomizedSSync_iff`, `goals_agree`) |

with the supporting definitions `occupied` (the points at which some robot
stands), `robotsAt` (the number of robots at a point), `BalancedGroups` (a
configuration balanced into `k` groups of `m` robots), `group` and `Balanced`
(the groups of a split of the robots), and `Instance` (the start, the number of
groups, and the paper's *non-overlap* assumption that the robots start at
distinct points).

The goal is also read on the runs that the Look–Compute–Move engine of
`Common/Round.lean` produces:

| Lean declaration | signature | the reading |
|---|---|---|
| `ExecGoal` | `{n : ℕ} → {sys : Common.System (Fin n)} → {S} → {alg : Common.Algorithm sys S} → Execution sys alg → (k m : ℕ) → (sys.Pos = Plane.P) → Prop` | the goal of the family, read on an **execution** of a Look–Compute–Move system whose positions are points of the plane |

The **measures** of the family:

| Lean declaration | signature | the measure |
|---|---|---|
| `GroupingTime` | `{n : ℕ} → (k : ℕ) → (c : ℕ → Plane.Config n) → (∃ t, (occupied (c t)).card = k) → ℕ` | the survey's `time`: the first round in which the robots occupy exactly `k` distinct points (rounds, for FSYNC and SSYNC) — the *strict* reading of the goal |
| `ConvergingTime` | `{n : ℕ} → {k : ℕ} → (g : Fin n → Fin k) → (ε : ℝ) → (c : ℕ → Plane.Config n) → (∃ t, ∀ i i', g i = g i' → dist (c t i) (c t i') < ε) → ℕ` | the same measure read on the *converging* reading: the first round in which the robots of one group are within `ε` of one another. The robots of [Efrima2009Partition] converge and need not arrive, so the time is indexed by the tolerance |
| `Common.colours` (with `colours_oblivious`, `colours_of_light`) | `Common.colours (L : Type*) [Fintype L] : ℕ` | the survey's `colours`: the number of colours of the light of each robot; the survey counts *no* colour for an oblivious robot, whose light is the unit type, so the two counts differ by one in that case |

The **defaults** of the family:

| Lean declaration | signature | the default |
|---|---|---|
| `planeAxes` | `List String` | the names of the axes of the model `mobile-robots-in-the-plane` |
| `planeDefaults` | `Formalization.Assumptions` | the level-0 value of every axis of the model: the value that assumes nothing |
| `equalGroupsAssumptions`, `noCompassAssumptions`, `randomizedSSyncAssumptions` | `Formalization.Assumptions` | the assumptions of the three variants: the ones the survey records, completed by the level-0 value of every axis the variant does not record |
| `defaultAssumptions` | `Formalization.Assumptions` | the assumptions of the **standard** variant `equal-groups` — the survey's `standard` values together with the values of the axes it does not record; checked against `Claims.k_grouping.assumptions_equal_groups` (`defaultAssumptions_agree`, `defaultAssumptions_of_claims`) |
| `unrecordedAxes` | `Formalization.Assumptions` | the axes the standard variant does not record, with the value each of them takes in a k-grouping: `scheduler = async`, `memory = oblivious`, `movement = non-rigid`, `multiplicity = strong`, `algorithm = deterministic`, `ids = anonymous` |
| `ignoredAxes` | `List String` | the axes the family ignores: **none** (the survey's `ignore_axes` for `k-grouping` is the empty list) |
| `fixedAssumptions` | `Formalization.Assumptions` | the assumptions the **statement** of the family fixes: the strong multiplicity detection ("a robot can tell the number of robots residing in the same point", [Efrima2009Partition], §1), which the survey's results list among their assumptions and which no variant records |
| `recordedAxes` | `Formalization.Assumptions → List String` | the axes a list of assumptions records |

The survey's data records **no** ignored axis for this family (`ignore_axes` is
empty): every axis of the model means something for a k-grouping.  The values
above are the ones the *standard* variant does not record; they are the level-0
values of the axis, except for the multiplicity detection, which the paper's
model fixes at *strong* ("a robot can tell the number of robots residing in the
same point", [Efrima2009Partition], §1) and which the survey's results list among
their assumptions.

### What is proved there

* the **inclusions** between the readings: `goalBalanced_imp_goal` (the balance
  of the groups is extra), `goalBalanced_imp_goalPartition` (the robots are
  already at the `k` distinct points, so they are within `ε` of the other
  robots of their group, and the points are more than `2η` apart for a suitable
  `η > 0` — the separation lemma `exists_separation`),
  `goalPartition_iff_goalConverging`, and the monotonicity of the converging
  reading in the separation constant `goalConverging_mono`;
* the three goals of the three variants **coincide** (`goals_agree`, and
  `goalEqualGroups_iff`, `goalNoCompass_iff`, `goalRandomizedSSync_iff`);
* `Goal` with `k = 1` is **gathering** (`goal_one_imp_gathers`), which is how
  the survey derives the family `gathering` from this one;
* the **time** measure is the first success and the least one
  (`groupingTime_spec`, `groupingTime_le`), and the same for the converging
  reading (`convergingTime_spec`, `convergingTime_le`), which the converging
  goal gives for every tolerance (`goalConverging_has_convergingTime`);
* the **defaults**: they agree with the assumptions the survey records
  (`defaultAssumptions_agree`, `defaultAssumptions_of_claims`,
  `noCompassAssumptions_of_claims`, `randomizedSSyncAssumptions_of_claims`),
  every axis of the model has a value in them
  (`defaultAssumptions_has_every_axis` and its two siblings), they record
  nothing on an ignored axis (`defaultAssumptions_no_ignored_axis`,
  `ignoredAxes_no_axis`), and the assumption the statement of the family fixes —
  the strong multiplicity detection — is on an axis that no variant records
  (`multiplicity_not_recorded`, `fixedAssumptions_axis_not_recorded`);
* **non-vacuity, for every goal**: `goal_twoRobots`, `goalBalanced_twoRobots`,
  `goalConverging_twoRobots`, `goalPartition_twoRobots` and the three variant
  goals (`goalEqualGroups_twoRobots`, `goalNoCompass_twoRobots`,
  `goalRandomizedSSync_twoRobots`) each meet a trivial instance — two robots,
  two groups of one robot each, two units apart — and `not_goal_of_togetherRun`,
  `not_goalBalanced_of_togetherRun`, `not_goalConverging_of_togetherRun`,
  `not_goalPartition_of_togetherRun` and the three variant goals show that no
  goal is met by every run;
* the two readings are **different**: `goalPartition_of_swappingRun` (the two
  robots exchange their places in every round: two separated groups of one robot
  each) and `not_goal_of_swappingRun` (they never occupy two fixed points);
* the balance is extra: `goal_of_threeRobots` (three robots, two of which share
  a point, do occupy two points) and `not_goalBalanced_of_threeRobots` (the
  groups are not balanced).

All the declarations depend only on `propext`, `Classical.choice` and
`Quot.sound`
(`#print axioms`, checked: 63 declarations, no other axiom).

---

## 2. What the goal layer does **not** give

* the **model of each of the three variants** — the assumptions of the variant,
  its Look–Compute–Move system, the frames, the schedule, the crashes and the
  randomised algorithms — is **PENDING**
  (`MobilityMatters/Survey/KGrouping/EqualGroups.lean`,
  `MobilityMatters/Survey/KGrouping/NoCompass.lean`,
  `MobilityMatters/Survey/KGrouping/RandomizedSSync.lean`).  Every obligation of
  the table above is stated over such a model, so none of them can be written
  down, let alone proved, before it exists;
* the **epoch** measure of the asynchronous scheduler ("rounds (FSYNC, SSYNC) or
  epochs (ASYNC) until the task is done") is **PENDING**,
  `MobilityMatters/Common/Goals.lean`: the engine of `Common/Round.lean` leaves
  the relation between an asynchronous schedule (`Schedule.IsEpoch`,
  `MobilityMatters/Common/Schedule.lean`) and the rounds it induces to the
  domain layer;
* the **regular `n`-gon start** of the lower bound of the variant `no-compass`
  (the *symmetry* of the start of [Efrima2009Partition], Proposition 3.3) is a
  condition on the *instance*, and it is **PENDING** with the models: the model
  layer has to say what a symmetric start is, and how a robot's snapshot looks
  in it;
* the **randomised** algorithms of the variant `randomized-ssync`, with the
  probability with which the guarantee holds and the **adaptive adversary**
  the paper assumes, are **PENDING** with the models;
* the **strong multiplicity detection** the results assume is not an axis value
  of the family: it is the snapshot of the plane, `Plane.strongSnapshot`
  (`MobilityMatters/Plane/Robots.lean`), and it is used by the model layer.  The
  goal layer records it as the assumption the statement of the family fixes
  (`fixedAssumptions`), and proves that no variant of the family records it
  (`multiplicity_not_recorded`).

---

## 3. Notes for the main session

* **Count.** `Claims.k_grouping` contains **7** obligations — 2 results, 1
  lower bound and 4 optimality claims — and **1** open question; the row of
  `verify/survey/STATUS.md` for this family says `7` obligations and `3`
  variants, which agrees.
* **The module is imported by `MobilityMatters.lean`** (line 42), so the goal
  layer is in the library; it builds on its own
  (`lake build MobilityMatters.Survey.KGrouping.Goal`).  The root module itself
  does not build at the moment, for a reason that is not this family's: the
  untracked `MobilityMatters/Graphs/Topology.lean` of another worker defines
  `MobilityMatters.Graphs.ringDist`, which the committed
  `MobilityMatters/Graphs/Robots.lean` already defines, and the root module
  imports both.  Every other import of the root module builds.
* **The next step for this family** is the model layer: one
  `MobilityMatters/Survey/KGrouping/<Variant>.lean` per variant, with
  `model_<variant> : Formalization.Model`,
  `assumptions := Claims.k_grouping.assumptions_<variant>`, and the `Solves`
  predicate reading the goal of this file.  The impossibility of the variant
  `no-compass` (obligations 3 and 5) will then have to be proved over the
  model's own snapshot and frame notions, not over the goal layer.

[Efrima2009Partition]: https://doi.org/10.1016/j.tcs.2008.04.042

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Efrima2009Partition_equal_groups_0` | `equal-groups` | The survey records k grouping [Efrima2009Partition] with 0 colours, finite time. | PROVED (`EqualGroupsPart.Efrima2009Partition_equal_groups_0_at_model`), at the hand-written `model_equal_groups` (bound 24 Dec 2026) — hub task 6837, accepted 24 Dec 2026, commit 6a0f43474 |
| `obligation_Efrima2009Partition_randomized_ssync_0` | `randomized-ssync` | The survey records k grouping [Efrima2009Partition] with 0 colours, finite time. | PROVED (`RandomizedSsyncModel.Efrima2009Partition_randomized_ssync_0_at_model`), at the hand-written `model_randomized_ssync` (bound 24 Dec 2026) — hub task 6830, accepted 24 Dec 2026, commit a744cbe63; by a declared variant of Part_Expand, against the adversary that learns the choices made (`SolvesASc`); no time bound |
| `obligation_lb_Efrima2009Partition_no_compass_0` | `no-compass` | Survey lower bound [Efrima2009Partition] on the measure `time`: at least \text{impossible}. | PROVED (`NoCompassRows.obligation_lb_Efrima2009Partition_no_compass_0_proved`) — hub task 135, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. 6 Nov 2026: stated over the instance class `instances` (`k > 1` groups, `KGrouping.Instance.ManyGroups`; `INSTANCE_CLASS`); no model. |
| `obligation_optimal_colours_equal_groups` | `equal-groups` | the measure `colours` of the variant "$k$ groups of equal size" is tight. No colours. | PROVED (`EqualGroupsPart.optimal_colours_equal_groups_at_model`), at the hand-written `model_equal_groups` (bound 24 Dec 2026) — hub task 6837, accepted 24 Dec 2026, commit 6a0f43474; the lower half is trivial at 0 colours |
| `obligation_optimal_colours_no_compass` | `no-compass` | the measure `colours` of the variant "$k$ equal groups, no common orientation, deterministic" is tight. No colours. | NOT STATED (hub task 270, `RESULT_NOT_STATED`, 23 Nov 2026). Earlier: STATED ONLY. |
| `obligation_optimal_colours_randomized_ssync` | `randomized-ssync` | the measure `colours` of the variant "$k$ equal groups, randomized, SSYNC" is tight. No colours. | PROVED (`RandomizedSsyncModel.optimal_colours_randomized_ssync_at_model`), at the hand-written `model_randomized_ssync` (bound 24 Dec 2026) — hub task 6830, accepted 24 Dec 2026, commit a744cbe63; same statement as the result row, not a separate lower-bound result |
| `obligation_optimal_time_no_compass` | `no-compass` | the measure `time` of the variant "$k$ equal groups, no common orientation, deterministic" is impossible. Deterministically unsolvable for $k > 1$. | PROVED (`NoCompassRows.obligation_optimal_time_no_compass_proved`) — hub task 135, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. 6 Nov 2026: stated over the instance class `instances` (`k > 1` groups, `KGrouping.Instance.ManyGroups`; `INSTANCE_CLASS`); no model. |
| `open_randomized_ssync_k_grouping_0` | `randomized-ssync` | Partitioning in ASYNC without a common orientation, by a randomized algorithm with no extra memory. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Audit against the sources — 23 Nov 2026 (hub task 270)

Source: [Efrima2009Partition] (§1 pp.1356-1357, §2, §3). R1 (no-compass lower bound, Prop. 3.3) FAITHFUL and PROVED
(hub task 135). R2: the no-compass colour optimality is NOT STATED (row 4). R3/R4 (equal-groups): statement shape faithful;
no model, deferred to a follow-up model task (crash goal, `k | n` start, strong multiplicity, crash budget `n - 1`). R5/R6:
the randomized-ssync result and colour optimality are NOT STATED (rows 6, 7); since 8 Dec 2026 STATED ONLY on the coin runs (hub task #392 2b). R7: the open question is text (source:
[Efrima2007Models] §6 p.78; survey-data correction). `Survey/KGrouping/Goal.lean` adds the crash-tolerant goals
`GoalConvergingFaulty` and `GoalPartitionFaulty` (reading `m - f <= |S_i ∩ correct| <= m`, the paper's "greater than"
contradicting its own empty-subset remark) with four lemmas (PROVED); no model uses them yet.
