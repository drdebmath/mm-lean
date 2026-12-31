# W6: Terai Algorithm 7 — source/model audit

## 1. Model

Target: `gathering.obligation_Terai2023Gathering_fcom_sequential_0` in
`Claims.lean`, instantiated with `model_fcom_sequential`. Its body is
`ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite`.
The assembled model has one index-free program, admitted teams of at least
three, point robots, unlimited transparent visibility, external lights,
no faults, no common frame, and non-rigid movement with fixed minimum 1.
Its goal is eventual permanent gathering. Positions, including towers, are
instance inputs. The intended witness is Terai's two-colour Algorithm 7;
no witness or theorem has been constructed here.

## 2. Literature

| Source | Model and result | Relation to target |
|---|---|---|
| Terai et al., *Gathering Problems for Autonomous Mobile Robots with Lights*, local `Terai2023Gathering.pdf` (arXiv:1811.12068v1, 2018; survey key Terai2023Gathering), §2 and §5.1, Algorithm 7 and Theorem 9 | Fair CENT, non-rigid moves with δ > 0, external lights, set-view, local-unaware, no chirality; arbitrary initial positions and colours. Algorithm 7 is self-stabilizing and gathers with two colours. | The intended source. The target's scheduler corresponds to CENT, but its world does not represent arbitrary initial colours. |

This is a source audit for a formalisation of a cited result, not a claim of
novelty or a complete forward-citation literature review. No source other than
the local paper was needed for the identified model mismatch; later versions
and corrections have not been checked.

## 3. Method

Read the paper via `pdftotext -layout`, and compare its §2 and §5.1 to the
actual generated obligation, axes, world, initial configuration, scheduler,
transition, view, movement and goal definitions. W6 explicitly requires
stopping after this audit if the source input formation cannot be represented.

## 4. Result and precise status

**Stop condition met: mixed initial colours are not representable.**
`PlaneInstance` in `MobilityMatters/Assemble/Plane.lean` contains `start :
Config k` and a pattern, but no initial light assignment.
`PlaneInstance.initialConf` gives every robot `alg.initLight`, a single colour
chosen by the program. Thus, for a two-colour team of three or more, an input
with one T and another M at time zero has no corresponding instance/run start.
Terai's Algorithm 7 explicitly accepts any initial configuration and any colour
of each robot's light and Theorem 9 asserts self-stabilisation. This is a
representation gap, not a proof that the generated, weaker fixed-colour row is
false. The positional part of the formation does admit arbitrary positions and
co-location. The W6 stop rule precludes proceeding to prove the weaker row.

The scheduler itself passes the requested audit: Terai §2 defines CENT as a
fair SSYNC scheduler activating exactly one robot each round, with each
Look–Compute–Move cycle instantaneous in the round. `IsSequential` requires
one singleton per round and fairness; fault-free `RelaxedExecution` follows
`Common.step` at every robot, which computes the active robot's entire cycle
in that round and leaves inactive robots unchanged. There is no pending action
across sequential rounds. The model uses non-rigid minimum 1 rather than an
arbitrary positive δ; transfer by scale invariance would need to be justified
if claiming the full source result, but this is not the stop-trigger here.

The source's local-unaware set-view excludes co-located robots. The current
external-light look excludes the observing index but can include other robots
at the same position, deduplicating position-colour pairs. Filtering entries
whose local position equals `own` is the proposed simulation; the required
arbitrary-team view lemma has not been formalised or verified. Algorithm 7
then chooses T when no T position is visible, otherwise M and, only for a
unique T position, moves there. Its convergence and closure have not been
formalised here.

**Repair needed:** the shared assembler's owner should provide an initial-light
assignment in the instance or a suitable execution interface quantifying over
arbitrary initial lights, with the source's self-stabilising semantics preserved
and regression checks for existing variants. The precise interface and its
impact on generated statements require review. After that, W6 needs the
filtered-view simulation, an index-free Algorithm 7, a proof that fair
sequential execution reaches and retains a single target position, non-rigid
progress to that position, and the generated `ClaimT` term for every admitted
team. A fixed-initial-colour result would be a separately qualified result and
would not establish the paper's arbitrary-colour input.

## 5. Computer checks

Read-only source inspection and `pdftotext` were performed. No Lean module was
created, no build or axiom audit was run, and no full build is claimed. No
search or experiment was run.

## 6. Caveats

The audit is based on the current source tree, not a compiled snapshot. No
formal impossibility theorem for representing mixed initial lights was written;
the conclusion follows directly from the cited structure and initialisation
definitions. The δ normalization and view simulation are identified but not
proved. Concurrent changes to shared files may alter this diagnosis.

## 7. What remains open

The exact generated row remains unproved by this package. The model repair,
view simulation, algorithm and all-team convergence proof remain outstanding;
rows 70–71 belong to the separate lower-bound package. No tracker status was
changed.

## 8. Proof design after the model repair (coordinator, 10 November 2026)

The model now carries an arbitrary initial colour for every robot (`PlaneArbitraryLights`,
fix-queue item 9), so the obstacle of §4 is gone. The proof of Algorithm 7 to port is short.

Rules, for the activated robot `r` (external lights; co-located robots are not seen):
(1) no `T` seen: become `T`, stay; (2) `T` seen at exactly one position `q`: become `M`, move
towards `q`; (3) `T` seen at two or more positions: become `M`, stay.

Let `P_T` be the set of positions that host a robot of colour `T`.

* **L1 (T robots do not move).** A robot that ends its activation with colour `T` used rule 1
  and stayed. A robot that moves ends with colour `M`. So `P_T` changes only by the activated
  robot's own colour change at its own position, before any move.
* **L2 (no new `T` position while `|P_T| ≥ 2`).** If `|P_T| ≥ 2`, the activated robot sees a
  `T` at some position other than its own, so it uses rule 2 or 3 and becomes `M`. Hence the
  number of `T` robots does not increase, and it decreases whenever a `T` robot is activated.
* **L3 (`|P_T| ≤ 1` is reached and kept).** By fairness every `T` robot is activated, so from
  `|P_T| ≥ 2` the number of `T` robots decreases until `|P_T| ≤ 1`. If `P_T ⊆ {q}`, an
  activated robot at `q` sees no `T` and becomes `T` at `q`; a robot elsewhere becomes `M`
  (if `P_T = {q}`) or becomes `T` at its own position (if `P_T = ∅`). In each case
  `|P_T| ≤ 1` afterwards.
* **L4 (`P_T = {q}` is permanent).** If `P_T = {q}`, a robot at `q` stays `T` or becomes `T`
  and stays; a robot elsewhere becomes `M` and moves towards `q`. So `P_T = {q}` for ever
  and no robot leaves `q`. If `P_T = ∅`, the first activation gives `P_T = {p}` for the
  activated robot's position `p`.
* **L5 (gathering).** With `P_T = {q}` fixed, each activation of a robot not at `q` reduces
  its distance to `q` by at least `δ` or brings it to `q` (non-rigid movement), and nothing
  increases it. By fairness all robots reach `q` and stay there.

Measure for the Lean induction: lexicographic (`[|P_T| ≥ 2]`·number of `T` robots,
`[P_T = ∅]`, Σ ⌈dist to q / δ⌉), each step of a fair sequential schedule not increasing it
and each robot's activation in the relevant phase decreasing it.

Points for the port: the generated view is local-aware; obtain the source's view by
discarding robots at zero displacement, and prove that the rule depends only on that
filtered view. The claim is for every admitted team (at least three robots) with one
index-free program; a proof for a fixed team does not count.

## Port (10 November 2026)

**Status: the row term is proved.**
`MobilityMatters.Survey.Gathering.FcomSequentialTwo.obligation_Terai2023Gathering_fcom_sequential_0_discharged
: Claims.gathering.obligation_Terai2023Gathering_fcom_sequential_0 model_fcom_sequential
model_fcom_sequential_assumptions`, in the new file
`MobilityMatters/Survey/Gathering/FcomSequentialTwo.lean` (575 lines, no `sorry`, `admit`,
new `axiom` or `native_decide`). The file's header comment states the proposition after one
unfolding and the admitted worlds.

### What is proved, and where

| item | Lean name | status |
|---|---|---|
| program: one index-free rule, two colours (`T = 0`, `M = 1`), every team | `program : PlaneUniformProgram axes_fcom_sequential`, `rule`, `seenT` | defined; `program_c : program.c = 2` |
| source's view from the generated (local-aware) one: drop the coloured positions at zero displacement | `unawareView` | defined |
| the program reads only that view | `program_local_unaware` | proved |
| the transition in global coordinates | `StepSpec` (structure: inactive robots unchanged; rules (1)–(3) with `D = P_T \ {pos r}`) | defined |
| the engine's step satisfies it | `seenT_actual` (the `T` positions seen are `P_T \ {own position}`, in local coordinates), `rule_cases`, `step_active`, `native_stepSpec` | proved |
| L1 (a robot that ends `T` did not move) | `pos_eq_of_colT` | proved |
| L2 (while `|P_T| ≥ 2` the activated robot ends `M`; the `T` robots only shrink) | `colM_of_two_le`, `tIdx_succ_subset` | proved |
| L3 (`|P_T| ≤ 1` is reached) | `exists_card_tPos_le_one` | proved |
| L4 (`P_T = {q}` kept; `P_T = ∅` becomes `{pos r}`; hence `P_T = {q}` for ever) | `tPos_singleton_succ`, `tPos_empty_succ`, `exists_tPos_singleton_forever` | proved |
| L5 (robots at `q` stay; distance to `q` non-increasing; each activation away from `q` reaches `q` or gains `≥ 1`; every robot reaches `q` and stays; gathering) | `stays_at_target`, `moves_to_target`, `dist_target_succ_le`, `dist_target_progress`, `reach_target`, `gathers_of_spec` | proved |
| every fault-free sequential run of the program gathers, from any configuration | `program_gathers` | proved |
| every admitted world is solved | `algorithmU_solves` (with `algorithmU := ⟨program, PlaneUniformProgram.admissible _ _ _⟩`) | proved |
| a covered world (three robots, spread start, colour code 0) | `w₀` | defined |
| the generated row | `obligation_Terai2023Gathering_fcom_sequential_0_discharged`, via `PlaneArbitraryLights.claimT_of_solves` | **proved** |

### Deviations from the design of §8, and why

* **Measure.** The design's single lexicographic measure is replaced by three phases, which
  are easier to state over a fair schedule in Lean. Phase L3: while `|P_T| ≥ 2` the *set* of
  `T` robots is antitone, and it strictly shrinks once a `T` robot is activated (fairness);
  descent on its cardinality. Phase L4: `P_T = ∅` becomes a singleton in the next round, and a
  singleton is invariant. Phase L5: for each robot, induction on `⌈dist(pos, q)/1⌉`, using
  fairness and monotonicity of the distance; then the round is the supremum over the robots.
  The mathematical content is the design's.
* **The destination of rule (2)** is the sum of the one-point set `seenT`, which equals its
  point (no choice function). Rules (1) and (3) return the robot's own local position, which
  the engine maps back to its global position, and a non-rigid move to one's own position
  stays there (`stopPoint_self`).
* **The program's state** is ignored and returned constant (`fun _ => false`); the generic
  `PlaneUniformProgram.admissible` gives admissibility (deterministic, FCOM light
  constraint).
* **What the view filter removes.** In the generated FCOM view `ownLight = none` and
  `othersLights` lists the other robots, including those at the observer's position.
  `unawareView` drops every pair whose local position equals `own`; since frames are
  injective, the `T` positions seen are exactly `P_T \ {own global position}`
  (`seenT_actual`), which is the source's local-unaware set-view (Terai §2, footnote 4). The
  field `seen` (positions, without colours) is not used, as in the source.
* **Stronger than needed.** `program_gathers` reads no initial configuration and no team
  bound: it holds for every team size, every start (towers allowed) and every initial colour,
  so the arbitrary initial colours of `PlaneArbitraryLights` and the condition `k ≥ 3` are
  not used.

No step of the design was false in the model. No model mismatch was found: the scheduler is
`IsSequential` (exactly one robot per round, fair) with atomic Look–Compute–Move in the
round (`Common.step`), so there is no pending move; the goal is `GathersPlane` (eventual,
permanent gathering), which is what the source proves; the non-rigid movement has the fixed
positive minimum `δ = 1` (`stopPoint_nonRigid`).

### Build and audit

* `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.Gathering.FcomSequentialTwo`: exit
  status 0, "Build completed successfully", no warnings from the new file. This is a
  targeted build, not a full build of the library.
* Axiom audit, from a scratch file outside the repository (`#check` of the row term against
  the generated statement, then `#print axioms`):
  `obligation_Terai2023Gathering_fcom_sequential_0_discharged`, `algorithmU_solves`,
  `program_local_unaware` and `gathers_of_spec` depend on `[propext, Classical.choice,
  Quot.sound]` only.

### Caveats and what remains

* The model fixes `δ = 1`; Terai's Theorem 9 is for every `δ > 0`. The row is about the
  model, so this is not a gap in the row. The proof carries over to any `δ > 0` (replace
  `⌈dist⌉` by `⌈dist/δ⌉`), but that is not formalised.
* The new module is not yet imported by `MobilityMatters.lean`, and tracker row 69 of
  `verify/survey/gathering.md`, the generated site and `Proved.lean` were not changed (the
  brief forbids editing them). The coordinator needs to do the wiring.
* Rows 70–71 (the one-colour lower bound and the optimality of two colours) are not
  addressed here.
