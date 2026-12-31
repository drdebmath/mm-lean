# Leader election in the plane (`leader-election-plane`): the status of the family's obligations

**Family:** `leader-election-plane` — 2 variants, 5 obligations
(`data/problems/leader-election-plane.json`; the obligations are the
`Claims.leader_election_plane.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `leader_election_plane`).
The survey records one further **lower bound** — the symmetry one of
`fat-transparent` — which the generator states as *text only*, because its
preconditions restrict the claim to a sub-family; it is listed after the table.
**Goal layer:** `MobilityMatters/Survey/LeaderElectionPlane/Goal.lean`
(module `MobilityMatters.Survey.LeaderElectionPlane.Goal`).

**Status of this file:** the *goal* of the family and its *measures* are now fixed in
Lean, once, with one reading per variant; the *models* of the variants, and
therefore every obligation, are still missing.

---

## 1. What the goal layer gives

The family has **one** goal — *exactly one robot declares itself the leader, and
every other robot declares that it is not* — read in one name per **variant**:

| goal variant | Lean | the variant that uses it |
|---|---|---|
| leader election in the plane | `Goal` (the spec predicate `Specs.ElectsPlaneLeader`) | the family goal, on which the two variant goals are built |
| leader election of **disoriented point** robots | `GoalDisoriented` | `disoriented` (the **standard** variant) |
| leader election of **transparent fat** robots | `GoalFatTransparent` | `fat-transparent` |

`goal_iff_spec`, `goalDisoriented_iff_spec` and `goalFatTransparent_iff_spec` prove
that each of the three *is* the spec predicate of the family
(`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: leader-election-plane`),
which is reused and not restated.

The **readings** of the goal, and the **bridges** between them:

| Lean declaration | signature | the reading |
|---|---|---|
| `LeaderDecision` | `(n : ℕ) → Type` (`Fin n → Prop`) | the decision of every robot: "I am the leader" |
| `LeaderRun` | `(n : ℕ) → Type` (`ℕ → Fin n → Prop`) | a run of the election |
| `ElectsFrom` | `{n : ℕ} → LeaderRun n → ℕ → Fin n → Prop` | the election holds from the round `T` on, with the leader `a` |
| `GoalForever` | `{n : ℕ} → LeaderRun n → Prop` | the election holds for ever, with the **same** leader — the goal of `Common.Goals` (`EventuallyForever`) |
| `DecisionRun` | `{n : ℕ} → LeaderDecision n → LeaderRun n` | the run of a **static decision** |
| `ExecutionDecision` | `{n : ℕ} → {sys : Common.System (Fin n)} → {S} → {alg : Common.Algorithm sys S} → Execution sys alg → ℕ → (S → Prop) → LeaderDecision n` | the decision of the robots of an **execution**, read in a round |
| `ExecutionGoal` | as `ExecutionDecision` | the goal of the family, read on an **execution** of the Look–Compute–Move engine of `Common/Round.lean` |

`goal_iff_goalForever_of_decisionRun` is the bridge: a static decision elects a
leader exactly when it elects one for ever.  `goalForever_iff_electsFrom` relates the
temporal reading to `ElectsFrom`.

The **measures** of the family (the survey records `time` and `colours`):

| Lean declaration | signature | the measure |
|---|---|---|
| `ElectionTime` | `{n : ℕ} → LeaderRun n → GoalForever leader → ℕ` | the survey's `time`: the first round from which the election holds with a fixed leader (`FirstTime` of `Common/Goals.lean`) |
| `Colours` | `Plane.LightModel → ℕ → ℕ` | the survey's `colours`: the number of colours of the light of each robot, `0` for oblivious robots |

The **defaults** of the family:

| Lean declaration | value | what it is |
|---|---|---|
| `standardAssumptions` | the variant `disoriented` | the survey's **standard** values: `body = point`, `faults = none`, `opacity = transparent`, `visibility = unlimited`, and the level-0 value of every axis the variant does not record |
| `defaultAssumptions` | the level-0 value of every axis | the value an axis takes for a variant that the survey does not record it for |
| `fixedAssumptions` | `ids = anonymous`, `algorithm = deterministic` | the axes the family's own statement fixes |
| `ignoredAxes` | `[]` | the survey's `ignore_axes` for the family: **empty** |
| `variantAssumptions` | the two recorded lists | the assumptions of the two variants, as `Claims.leader_election_plane` records them |

`standardAssumptions_agrees`, `variantAssumptions_agree`,
`fixed_axes_are_not_recorded` and the three `…_no_ignored_axis` lemmas check these
against the generated file.

---

## 2. The obligations, one row each

`PENDING model` means: the obligation is a statement over a
`MobilityMatters.Formalization.Model` of one variant, and **no such model exists
yet**.  The goal and the measures that the obligation is about are stated and
machine-checked in `Goal.lean`, but the model that would make the obligation a
proposition about algorithms is not written.  (No other status is used in this
file: no model of this family exists yet.)

| # | variant | obligation (`Claims.leader_election_plane.…`) | kind | what the survey records | goal in Lean | status |
|---|---|---|---|---|---|---|
| 1 | `disoriented` | `obligation_Dieudonne2013Geoleader_disoriented_0` | `Claim` | result (best) [Dieudonne2013Geoleader]: a complete characterisation for every `n > 1`, with and without chirality; time `finite`, colours `0` | `GoalDisoriented`, with the time measure `ElectionTime` and the colour measure `Colours Plane.OBLOT` | PENDING model |
| 2 | `disoriented` | `obligation_lb_Dieudonne2013Geoleader_disoriented_0` | lower bound (`impossible`) | lower bound on `time` [Dieudonne2013Geoleader]: **impossible**; bottleneck *symmetry*; preconditions `n = 2` and "symmetric configurations" | `GoalDisoriented` | PROVED (`DisorientedModel.obligation_lb_Dieudonne2013Geoleader_disoriented_0_at_model`, class inhabited) — hub task 6825, accepted 23 Dec 2026, Lean ea5cac12c (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: PENDING model (the model, and the *symmetry* of a configuration, which the plane layer does not define yet) — **statement corrected 24 Oct** (`QuestionOn (team = 2)`: the generated `M.size w = 2` counted the distinct points of the start, and three robots on two points include starts that are not symmetric; `verify/ranking-notes.md`, "Needs rows: audit 24 Oct"); proof submitted 23 Dec 2026 (hub task 6825: `DisorientedModel.obligation_lb_Dieudonne2013Geoleader_disoriented_0_at_model`, MobilityMatters/Survey/LeaderElectionPlane/DisorientedModel.lean; independent automated review ok; coordinator acceptance pending) |
| 3 | `disoriented` | `obligation_optimal_colours_disoriented` | `ColourComplexityIs` | optimality of `colours`: **tight**, `0` (no colours) | `Colours Plane.OBLOT c = 0` | PENDING model |
| 4 | `fat-transparent` | `obligation_GanChaudhuri2015Leader_fat_transparent_0` | `Claim` | result (best) [GanChaudhuri2015Leader]: solvable exactly on asymmetric configurations (Theorems 1–6, algorithm `MakeAsym`); time `finite`, colours `0` | `GoalFatTransparent`, with the time measure `ElectionTime` and the colour measure `Colours Plane.OBLOT` | PENDING model |
| 5 | `fat-transparent` | `obligation_optimal_colours_fat_transparent` | `ColourComplexityIs` | optimality of `colours`: **tight**, `0` (no colours) | `Colours Plane.OBLOT c = 0` | PENDING model |

### The symmetry lower bound of `fat-transparent` (text only in the generated claims)

The survey records, for `fat-transparent` as well, a lower bound on the measure
`time` that is **impossible**, with the bottleneck *symmetry breaking*: on a
**symmetric** configuration, and for **deterministic** robots, no leader can be
elected ([GanChaudhuri2015Leader], Theorem 6).  The generator states no proposition
for it, because its preconditions restrict the claim to a sub-family of the
instances.  The **model layer** has to say what the symmetry of a configuration of
the plane is before the bound can be stated at all; it is therefore **PENDING
model**, like row 2.

The two *optimality* claims on the measure `time` ("Leader election here is a static
decision"; "Solvable exactly on asymmetric configurations") are recorded by the
survey as **unknown**, so the generator states no proposition for them; they are
not rows of the table above.  The measure they speak about is formalised
nonetheless, as `ElectionTime` — which is `0` for the static decision of this family
(`electionTime_of_decisionRun`).

---

## 3. The assumptions of each variant, and where they are realised

The full table is in the docstring of
`MobilityMatters/Survey/LeaderElectionPlane/Goal.lean`: for each of the two variants
it gives the assumptions the JSON records and the Lean component of each —
`Plane.PointConfig` / `Plane.FatConfig` (body), `Plane.SeesLimited` /
`Plane.SeesUnlimited` (visibility), `Plane.SeesTransparent` / `Plane.SeesOpaque`
(opacity), `Plane.PlaneNoFaults` / `Plane.PlaneCrash` / `Plane.PlaneByzantine`
(faults), `Plane.OBLOT` / `Plane.FSTA` / `Plane.FCOM` / `Plane.LUMI` (memory),
`Plane.NoAgreement` / `Plane.CommonChirality` / `Plane.OneAxis` / `Plane.Compass`
(frames), `Plane.RigidMove` / `Plane.NonRigidMove` (movement),
`Common.Multiplicity.none` / `.weak` / `.strong` (multiplicity),
`Plane.DeterministicCompute` / `Plane.RandomizedCompute` (algorithm),
`Plane.AnonymousRobots` / `Plane.HomonymousRobots` / `Plane.UniqueRobotIds`
(identifiers), `Schedule.IsAsync` / `Schedule.IsSSync` / `Schedule.IsFSync` /
`Schedule.IsSequential` (scheduler).  The three items that are still **PENDING**
(the models of the two variants, the *symmetry* of a configuration, and the *epoch*
measure) are listed there as well, together with the layer that has to write them.

Note that the two variants differ **only** in the `body` axis (`point` against
`fat`) and in the `faults` axis, which `fat-transparent` does not record and which
therefore takes the level-0 value of the axis, `byzantine`.

---

## 4. What is proved in the goal layer

* the goal of each variant **is** the spec predicate of the family
  (`goal_iff_spec`, `goalDisoriented_iff_spec`, `goalFatTransparent_iff_spec`);
* the goal **is** the election holding for ever with the same leader
  (`goal_iff_goalForever_of_decisionRun`, `goalForever_iff_electsFrom`,
  `goalForever_of_decisionRun`, `goal_of_decisionRun`);
* the goal holds on an execution of the engine whose robots carry the leader flag
  (`executionGoal_of_flag`);
* the **measures**: the election time is the first round from which the election
  holds with a fixed leader (`electionTime_spec`, `electionTime_min`,
  `electionTime_le_iff`), and it is `0` for the static decision of the family
  (`electionTime_of_decisionRun`); the colour measure is `0` without a light
  (`colours_oblivious`) and the number of colours of the light with one
  (`colours_of_light`);
* the **defaults** agree with the survey (`standardAssumptions_agrees`,
  `variantAssumptions_agree`, `fixed_axes_are_not_recorded`, and the three
  `…_no_ignored_axis` lemmas);
* **sanity**: each goal of each variant is met on a **trivial instance**
  (`trivial_electsLeader`, `trivial_goalDisoriented`,
  `trivial_goalFatTransparent`, `trivial_goalForever`) and **none** of them is met
  by every decision (`allLeader_not_electsLeader`, `noLeader_not_electsLeader`,
  `goal_not_trivial`, `goalDisoriented_not_trivial`,
  `goalFatTransparent_not_trivial`);
* the **symmetry obstruction** of the survey's second idea
  (`not_goal_of_agreeing`): if all the robots make the same claim — which is what
  happens when they all see the same thing and run the same program — then the goal
  cannot hold;
* a **toy model** of the family — the Look–Compute–Move system `toySystem` of two
  robots of the plane, the algorithm `toyLeaderAlg` and the fully synchronous
  execution `toyLeaderExec` — on which the goal is met (`toyLeaderExec_electsLeader`)
  and stays met (`toyLeaderExec_goalForever`).

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms`, checked).

**No result of the survey is proved for this family yet.**  In particular the
characterisation of [Dieudonne2013Geoleader] — the **smallest enclosing circle**, the
**word** read around it and its **Lyndon** property — and the characterisation of
[GanChaudhuri2015Leader] — the **asymmetry** of a configuration — are *not* in Lean
yet; they are the **PENDING** items of the plane layer listed above.

---

## 5. Notes for the main session

* **Count.** `Claims.leader_election_plane` contains **5** obligations: 2 results,
  1 lower bound and 2 optimality claims; the symmetry lower bound of
  `fat-transparent` is recorded as text only (see above).
* **The module is not imported by `MobilityMatters.lean`** (that file is not this
  worker's to edit), so the progress page will show the goal file as *written* but
  not yet *in the library*.
* **The next step for this family** is the model layer: one
  `MobilityMatters/Survey/LeaderElectionPlane/<Variant>.lean` per variant, with
  `model_<variant> : Formalization.Model`,
  `assumptions := Claims.leader_election_plane.assumptions_<variant>`, and the
  `Solves` predicate reading the goal of this file.  The *world* of such a model is
  a configuration of the plane together with the local coordinate systems (the
  **frames**) of the robots, and the *algorithm* is a program that maps the snapshot
  of a robot to its decision; the *symmetry* of a configuration is the next piece
  the plane layer has to provide.

[Dieudonne2013Geoleader]: https://arxiv.org/abs/1202.4486
[GanChaudhuri2015Leader]: https://arxiv.org/abs/1208.4484
[Dieudonne2010Leader]: https://arxiv.org/abs/0902.2851
[Cicerone2019Asynchronous]: https://arxiv.org/abs/1706.02474

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Dieudonne2013Geoleader_disoriented_0` | `disoriented` | The survey records leader election plane [Dieudonne2013Geoleader] with 0 colours, finite time. | NOT STATED (20 Nov 2026, audit #277: withdrawn, `RESULT_NOT_STATED`/`OPTIMALITY_NOT_STATED`; before: STATED ONLY) |
| `obligation_GanChaudhuri2015Leader_fat_transparent_0` | `fat-transparent` | The survey records leader election plane [GanChaudhuri2015Leader] with 0 colours, finite time. | NOT STATED (20 Nov 2026, audit #277: withdrawn, `RESULT_NOT_STATED`/`OPTIMALITY_NOT_STATED`; before: STATED ONLY) |
| `obligation_lb_Dieudonne2013Geoleader_disoriented_0` | `disoriented` | Survey lower bound [Dieudonne2013Geoleader] on the measure `time`: at least \text{impossible}. | PROVED (`DisorientedModel.obligation_lb_Dieudonne2013Geoleader_disoriented_0_at_model`) — hub task 6825, accepted 23 Dec 2026, Lean ea5cac12c (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit') |
| `obligation_optimal_colours_disoriented` | `disoriented` | the measure `colours` of the variant "Disoriented robots, with or without chirality" is tight. No colours. | NOT STATED (20 Nov 2026, audit #277: withdrawn, `RESULT_NOT_STATED`/`OPTIMALITY_NOT_STATED`; before: STATED ONLY) |
| `obligation_optimal_colours_fat_transparent` | `fat-transparent` | the measure `colours` of the variant "Transparent fat robots, no chirality" is tight. No colours. | NOT STATED (20 Nov 2026, audit #277: withdrawn, `RESULT_NOT_STATED`/`OPTIMALITY_NOT_STATED`; before: STATED ONLY) |

## Audit #277 (20 Nov 2026)

- disoriented: Dieudonne2013 result NOT STATED (a characterisation: Thm 4.15 p.14 without chirality,
  the variant frames = none; Lemmas 3.11/3.12 pp.8-9, Thm 3.13 p.10 with chirality, Thm 4.17 unifies;
  the all-instance claim contradicts the n = 2 bound). lb n = 2: STATED ONLY, FAITHFUL (remark after
  Thm 3.13, arXiv p.10). Colours: NOT STATED (0 = OBLOT, colours_oblivious; upper half needs election
  on every instance). Time: unknown (static decision).
- fat-transparent: GanChaudhuri2015 result NOT STATED (Thm 6 p.27 characterises orderability, P
  orderable iff in Ø_A; §5 elects on Ø_A and on some symmetric configurations, Obs 14-15, and moves
  robots; safe future restatement one-sided, solvable on Ø_A). lb: no declaration; NOT FAITHFUL in
  survey data (Lemma 1/Thm 6 prove non-orderability, not impossibility of election). Colours: NOT
  STATED. Time: unknown. Models: PENDING (E1).
- The status rows above that still read STATED ONLY for these four obligations are superseded: the
  obligations are withdrawn (`RESULT_NOT_STATED`, `OPTIMALITY_NOT_STATED`, coordinator 2b of #277).
