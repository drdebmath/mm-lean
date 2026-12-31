module

public import MobilityMatters.Survey.Scattering.NoSolver
public import MobilityMatters.Survey.Scattering.AssumptionProofs
public import MobilityMatters.Assemble.Plane.Assumptions.PartsOf
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.Scattering.ExecutionFacts
public import MobilityMatters.Survey.PatternFormation.Scope
public import MobilityMatters.Survey.Scattering.Models.Async
public import MobilityMatters.Survey.Scattering.Models.AsyncRigidBlind
public import MobilityMatters.Survey.Scattering.Models.AsyncWeak
public import MobilityMatters.Survey.Scattering.Models.Limited
public import MobilityMatters.Survey.Scattering.Models.SsyncRandomized
public import MobilityMatters.Survey.Scattering.Models.WeakMultiplicity
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.Limited
public import MobilityMatters.Survey.Scattering.Models.Assumptions.AsyncRigidBlind
public import MobilityMatters.Survey.Scattering.Models.Assumptions.WeakMultiplicity
public import MobilityMatters.Survey.Scattering.Models.Assumptions.AsyncWeak
public import MobilityMatters.Survey.Scattering.Models.Assumptions.SsyncRandomized
public import MobilityMatters.Survey.Scattering.Models.Assumptions.Limited
public import MobilityMatters.Assemble.Plane.Compose

@[expose] public section

/-!
# Scattering: what is proved over the generated models

The family `scattering` has generated models since 5 Nov 2026
(`Survey/Scattering/Models.lean`: the plane assembler with the family
`PlaneFamily.scattering`, the goal of `Survey/Scattering/Goal.lean`, and starts that may put
several robots on one point).  The tracker is `verify/survey/scattering.md`.

**The engine has no coins.**  Every variant of the family is *randomized*, but the robots of
every variant are oblivious, and the state an oblivious robot carries is `Unit`
(`planeState .oblivious`): the program of the model is a function of the snapshot alone, the
same for every robot.  So the generated models are, in effect, the **deterministic** models of
the variants.  What this file proves:

1. **The survey's deterministic impossibility, with the paper's adversary**
   ([Dieudonne2009Scatter] §3.1, Lemma 1: "There exists no deterministic algorithm that solves
   the Scatter Problem in SSM, even if the robots ... are able to detect the multiplicity").
   For every program of every team `k ≥ 2` of every fault-free, transparent scattering model
   whose scheduler is not the sequential one (FSYNC, SSYNC and ASYNC), the start with all the
   robots on one point -- an **instance** of the model -- has an **admitted** run in which the
   robots never stand on distinct points: the FSYNC run (a legal SSYNC schedule, and the trace
   of a fair asynchronous execution) in which the adversary gives every robot the same frame
   (`colocated_unsolvable`, `no_solver`).  The adversary is honest: the frames are allowed by
   every value of the `frames` axis, the schedule is fair, and no robot is faulty.  It is
   stated over the **deterministic twin** of the variant `ssync-randomized`
   (`deterministic_impossible`, with the non-vacuity witness `deterministic_goal_met`) and over
   each generated model.
2. **Non-vacuity**: in every fault-free scattering model the goal is met -- the idle program of
   two robots solves every admitted instance whose robots start on distinct points
   (`idle_solves_injective`, `goal_met`).
3. **What it does to the rows** (flags, see the tracker).  Since 6 Nov 2026 the generated
   models are uniform (one program, uniform across teams; the team from the instance), and
   the fixed-team facts above transfer to them (`questionT`, `no_solverT`).  Every upper-bound
   row of the family (`ClaimT`, `ColourComplexityIsT`, `ThetaBoundTimeT`, on every team) is
   **false in the generated model by the shape** -- the model has no random bits -- (`not_obligation_…_shape`): a refutation from the
   model's shape, **not a result**; every `NeedsOmegaTimeT` row holds **vacuously**, since no
   algorithm solves every instance (`obligation_…_vacuous`); and the generated `QuestionT` row
   of [Dieudonne2009Scatter] (row 3) holds (`obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_holds`),
   but only because the engine has no coins: the row has dropped the precondition
   "deterministic algorithms".

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

**Restated over the parts (16 Nov 2026, task 90, round 4).**  The file no longer imports the
legacy plane engine (`Assemble/Plane.lean`, reached before through `Assemble/Plane/SplitCheck`).
The generic statements read the composed model of the parts of the axes,
`compose axes goal (partsOf axes goal)` and `composeT axes goal (partsOf axes goal) _`, instead of
the legacy fixed-team and uniform assemblers; their legacy forms are proved equivalent in
`Assemble/Plane/RestateCheck.lean` (section *Round 4*, `ScatteringProofs.*_restate`).  The rows
are stated over the generated models, unchanged.

[Dieudonne2009Scatter]: https://arxiv.org/abs/cs/0701179
-/

namespace MobilityMatters.Survey.Scattering.Proofs

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane MobilityMatters.Specs
  MobilityMatters.Schedule
open MobilityMatters.Survey.Scattering
open MobilityMatters.Survey.Scattering.Models
open MobilityMatters.Assemble.Plane.Compose (compose composeT Parts Admitted composeT_admits
  composeT_questionT_of_question composeT_met_exact_of_old compose_instances_exist)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf bodyOf goalOf framesOf memoryOf_access
  faultsOf_none)

/-! The co-located start, the adversary's home run, the impossibility `no_solver` and the
generic shapes (`not_claim`, `question`, ..., `questionT`, `no_solverT`, `not_claimT`, ...) are in
`Survey/Scattering/NoSolver.lean` (moved 3 Dec 2026, hub task 1807), in this namespace. -/

/-! ## Non-vacuity: the goal is met where the robots start apart -/

/-- The idle program of two robots, as an algorithm of the composed model of the parts of the
axes (restated 16 Nov 2026, task 90, round 4, from the legacy fixed-team assembler). -/
noncomputable def idleTwo (axes : PlaneAxes) (goal : PlaneGoal) (hT : TeamOk goal.team 2) :
    (compose axes goal (partsOf axes goal)).Algo :=
  ⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes 2),
    (partsOf axes goal).admitsIdle axes goal (memoryOf_access _) 2 hT⟩

/-- Robots that start on distinct points and never move are scattered, in either reading. -/
theorem scatteringHolds_const (r : Option ℝ) {m : ℕ} {c : Config m}
    (hinj : Function.Injective c) : scatteringHolds r (fun _ => c) := by
  apply scatteringHolds_of_from (T := 0)
  cases r with
  | none => exact ⟨hinj, fun _ _ => rfl⟩
  | some V => exact fun h0 => ⟨⟨hinj, fun _ _ => rfl⟩, fun _ => h0⟩

/-- **The idle program of two robots solves every admitted instance whose robots start on
distinct points**, in every fault-free scattering model. -/
theorem idle_solves_injective (axes : PlaneAxes) (goal : PlaneGoal) (hfl : axes.faults = .none)
    (hfam : goal.family = .scattering) (hT : TeamOk goal.team 2)
    (w : (compose axes goal (partsOf axes goal)).World)
    (hw : (compose axes goal (partsOf axes goal)).admits (idleTwo axes goal hT) w)
    (hinj : Function.Injective w.1.2.start) :
    (compose axes goal (partsOf axes goal)).Solves (idleTwo axes goal hT) w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  change 2 = k at hw
  subst hw
  exact AssumptionProofs.idle_solves_parts _ axes goal (memoryOf_access _) (faultsOf_none hfl)
    (goalOf_scattering hfam) hT inst hwf hinj

/-- The two-robot instance with distinct starts is an instance of every scattering model of
point robots whose team admits two robots. -/
theorem twoInst_wellFormed (axes : PlaneAxes) (goal : PlaneGoal)
    (hfam : goal.family = .scattering) (hb : axes.body = .point) (hT : TeamOk goal.team 2) :
    (partsOf axes goal).WellFormed axes goal ⟨2, Survey.PatternFormation.Scope.twoInst⟩ := by
  refine ⟨hT, ?_, ?_⟩
  · show (bodyOf axes.body).holds _
    rw [hb]; exact trivial
  · show (goalOf goal).start axes _ _
    rw [goalOf_scattering hfam]; exact trivial

/-- **The goal is met** in every fault-free scattering model of point robots that admits two
robots: some algorithm solves some admitted instance (`QuestionOn.Met` with the trivial
class).  So the impossibility above is not an artefact of an unsatisfiable goal or of an
empty model. -/
theorem goal_met (axes : PlaneAxes) (goal : PlaneGoal) (hfl : axes.faults = .none)
    (hfam : goal.family = .scattering) (hb : axes.body = .point) (hT : TeamOk goal.team 2) :
    QuestionOn.Met (compose axes goal (partsOf axes goal)) (fun _ => True) := by
  obtain ⟨alg, w, ha, hs, _⟩ :=
    AssumptionProofs.scattering_two_witness_parts (partsOf axes goal) axes goal
      (memoryOf_access _) (faultsOf_none hfl) (goalOf_scattering hfam)
      (by
        simp only [partsOf, PlaneAxes.sight, hb, PlaneBody.sightWith, bodyOf, ite_self]
        rfl) hT
  exact ⟨alg, w, ha, trivial, hs⟩

/-- A team of two robots meets the team condition `TeamOk Team.any 2`: for `Team.any` this unfolds to `GatherAny 2`. No hypotheses; used as the `hT` witness for goals whose team is `Team.any`. -/
theorem teamOk_any_two : TeamOk Team.any 2 := by
  simp [TeamOk, MobilityMatters.Problems.GatherAny]

/-! ## The team-from-instance models (6 Nov 2026)

The generated models have the team in the instance since 6 Nov 2026: one program, uniform
across teams, with the team supplied by the instance (`Models.model_<variant>_teamAt`); read here
as `composeT axes goal (partsOf axes goal) _` (16 Nov 2026, task 90, round 4).  The uniform
shapes (`questionT`, `no_solverT`, `not_claimT`, ...) are in `NoSolver.lean`. -/

/-- **The goal is met in the uniform model**, on the exact team two: the idle program of two
robots, made uniform (`PlaneUniformProgram.ofProgram`), runs as itself on the two-robot
instance with distinct starts (`composeT_met_exact_of_old`). -/
theorem goal_met_T_two (axes : PlaneAxes) (goal : PlaneGoal) (hfl : axes.faults = .none)
    (hfam : goal.family = .scattering) (hb : axes.body = .point) (hT : TeamOk goal.team 2) :
    QuestionOnT.Met (composeT axes goal (partsOf axes goal) (memoryOf_access _)) (fun _ => True) (Bound.exact 2) :=
  composeT_met_exact_of_old (partsOf axes goal) (memoryOf_access _) (idleTwo axes goal hT)
    ⟨⟨2, Survey.PatternFormation.Scope.twoInst⟩, twoInst_wellFormed axes goal hfam hb hT⟩ rfl
    (idle_solves_injective axes goal hfl hfam hT _ rfl
      Survey.PatternFormation.Scope.twoInst_injective)

/-- **The goal is met in the uniform model**, on the class of all admitted teams. -/
theorem goal_met_T (axes : PlaneAxes) (goal : PlaneGoal) (hfl : axes.faults = .none)
    (hfam : goal.family = .scattering) (hb : axes.body = .point) (hT : TeamOk goal.team 2) :
    QuestionOnT.Met (composeT axes goal (partsOf axes goal) (memoryOf_access _)) (fun _ => True) .finite := by
  obtain ⟨u, C, w, hw, hp, hs⟩ := goal_met_T_two axes goal hfl hfam hb hT
  exact ⟨u, C, w, ⟨hw.1, trivial⟩, hp, hs⟩

/-! ## The deterministic twin of the variant `ssync-randomized` -/

/-- The axes of `ssync-randomized` with a **deterministic** algorithm: the precondition of
[Dieudonne2009Scatter] §3.1, Lemma 1. -/
def axes_ssync_deterministic : PlaneAxes :=
  { axes_ssync_randomized with algorithm := .deterministic }

/-- The **deterministic twin** of the model of `ssync-randomized`, on the uniform assembler of
the generated model: the composed model of the parts of its axes, with the team in the instance
(16 Nov 2026, task 90, round 4; equal by `rfl` to its legacy value,
`Assemble/Plane/RestateCheck.lean`, `ScatteringProofs.model_ssync_deterministic_eq`). -/
noncomputable def model_ssync_deterministic : Model :=
  composeT axes_ssync_deterministic goal_ssync_randomized
    (partsOf axes_ssync_deterministic goal_ssync_randomized) (memoryOf_access _)

/-- **[Dieudonne2009Scatter] §3.1, Lemma 1**: no deterministic algorithm scatters in SSYNC,
even with strong multiplicity detection, for any number `n ≥ 2` of robots.  Over the
deterministic twin of the generated model, with the honest adversary of
`colocated_unsolvable`. -/
theorem deterministic_impossible :
    QuestionT model_ssync_deterministic Bound.finite Bound.finite Bound.finite Bound.finite :=
  questionT axes_ssync_deterministic goal_ssync_randomized ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_ssync_randomized] at h) _ _ _

/-- The deterministic twin is not degenerate: its goal is met. -/
theorem deterministic_goal_met :
    QuestionOnT.Met model_ssync_deterministic (fun _ => True) .finite :=
  goal_met_T axes_ssync_deterministic goal_ssync_randomized rfl rfl rfl teamOk_any_two

/-! ## The generated rows -/

/-- Row 3: the generated `QuestionT` of [Dieudonne2009Scatter] holds in the generated model.
**Restricted**: the row has dropped the precondition "deterministic algorithms", and it holds
here only because the engine has no coins. -/
theorem obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_holds :
    Claims.scattering.obligation_lb_Dieudonne2009Scatter_ssync_randomized_0
      model_ssync_randomized model_ssync_randomized_assumptions :=
  questionT axes_ssync_randomized goal_ssync_randomized ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_ssync_randomized] at h) _ _ _

/-- The goal of the generated model of `ssync-randomized` is met. -/
theorem ssync_randomized_goal_met : QuestionOnT.Met model_ssync_randomized (fun _ => True) .finite :=
  goal_met_T axes_ssync_randomized goal_ssync_randomized rfl rfl rfl teamOk_any_two

/-! ### False by the shape (no coins): flags, not results

Since hub task #392's generator 2b (8 Dec 2026) the rows `obligation_Dieudonne2009Scatter_ssync_randomized_0`
and `obligation_optimal_colours_ssync_randomized` are stated on the coin runs
(`Assemble/Plane/ProbabilisticGoal.lean`, `CoinRuns.SolvesAS`).  Their two refutations below keep the
**historical reading** of those rows, written out: the `ClaimT` and the `ColourComplexityIsT` over the
generated model, which has no coins. -/

/-- The historical reading of `obligation_Dieudonne2009Scatter_ssync_randomized_0` (before #392) is
false at the generated model (no coins). -/
theorem not_obligation_Dieudonne2009Scatter_ssync_randomized_0_shape :
    ¬ ClaimT model_ssync_randomized Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite)
      (Bound.finite) :=
  not_claimT axes_ssync_randomized goal_ssync_randomized ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_ssync_randomized] at h) _ _ _

/-- The survey row `obligation_Clement2010Cost_ssync_randomized_1` — a `ClaimT` for `model_ssync_randomized` under `model_ssync_randomized_assumptions`, with time bound `Bound.bigO (fun _ => 1)` and at most 0 colours — is false at the generated model. The theorem has no hypotheses and is a refutation by the model shape: the generated model has no coins, so `not_claimT` applies; it is not a result about [Clement2010Cost]. -/
theorem not_obligation_Clement2010Cost_ssync_randomized_1_shape :
    ¬ Claims.scattering.obligation_Clement2010Cost_ssync_randomized_1
      model_ssync_randomized model_ssync_randomized_assumptions :=
  not_claimT axes_ssync_randomized goal_ssync_randomized ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_ssync_randomized] at h) _ _ _

/-- The historical reading of `obligation_optimal_colours_ssync_randomized` (before #392) is false
at the generated model (no coins). -/
theorem not_obligation_optimal_colours_ssync_randomized_shape :
    ¬ ColourComplexityIsT model_ssync_randomized 0 Bound.finite :=
  not_colourComplexityT axes_ssync_randomized goal_ssync_randomized ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_ssync_randomized] at h) _

/-- The upper half of the time-tightness row `obligation_optimal_time_ssync_randomized_upper` — the same `ClaimT` shape as `obligation_Clement2010Cost_ssync_randomized_1`, at `model_ssync_randomized` under `model_ssync_randomized_assumptions` — is false at the generated model. No hypotheses; refuted by shape through `not_claimT` (the model has no coins), not a result about the survey bound. -/
theorem not_obligation_optimal_time_ssync_randomized_shape :
    ¬ Claims.scattering.obligation_optimal_time_ssync_randomized_upper
      model_ssync_randomized model_ssync_randomized_assumptions :=
  not_claimT axes_ssync_randomized goal_ssync_randomized ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_ssync_randomized] at h) _ _ _

/-- The survey row `obligation_Bramas2017RandomBit_weak_multiplicity_0` — a `ClaimT` for `model_weak_multiplicity` under `model_weak_multiplicity_assumptions`, with time bound `Bound.bigO (fun w => Nat.log2 (Nat.log2 (M.team w)))` and at most 0 colours — is false at the generated model. No hypotheses; refuted by shape through `not_claimT` (no coins in the generated model). -/
theorem not_obligation_Bramas2017RandomBit_weak_multiplicity_0_shape :
    ¬ Claims.scattering.obligation_Bramas2017RandomBit_weak_multiplicity_0
      model_weak_multiplicity model_weak_multiplicity_assumptions :=
  not_claimT axes_weak_multiplicity goal_weak_multiplicity ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_weak_multiplicity] at h) _ _ _

/-- The colours-tightness row `obligation_optimal_colours_weak_multiplicity` — `ColourComplexityIsT` at 0 colours for `model_weak_multiplicity` under `model_weak_multiplicity_assumptions` — is false at the generated model. No hypotheses; refuted by shape through `not_colourComplexityT` (no coins in the generated model), not a result about the survey bound. -/
theorem not_obligation_optimal_colours_weak_multiplicity_shape :
    ¬ Claims.scattering.obligation_optimal_colours_weak_multiplicity
      model_weak_multiplicity model_weak_multiplicity_assumptions :=
  not_colourComplexityT axes_weak_multiplicity goal_weak_multiplicity ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_weak_multiplicity] at h) _

/-- False by the shape for **every** class of programs (the row is stated over the bit-optimal
programs since 6 Nov 2026): a claim in the class is a claim (`ClaimT.of_onPrograms`). -/
theorem not_obligation_optimal_time_weak_multiplicity_shape
    (programs : model_weak_multiplicity.Algo → Prop) :
    ¬ Claims.scattering.obligation_optimal_time_weak_multiplicity
      model_weak_multiplicity model_weak_multiplicity_assumptions programs :=
  fun h => not_thetaBoundTimeT axes_weak_multiplicity goal_weak_multiplicity ⟨rfl, rfl⟩ rfl rfl rfl (by decide)
    rfl (fun V h => by simp [goal_weak_multiplicity] at h) _ _ _
    (fun w => Nat.log2 (Nat.log2 (model_weak_multiplicity.team w)))
    ⟨ClaimT.of_onPrograms h.1,
      needsOmegaTimeT_vacuous axes_weak_multiplicity goal_weak_multiplicity ⟨rfl, rfl⟩ rfl rfl rfl (by decide)
        rfl (fun V h => by simp [goal_weak_multiplicity] at h) _⟩

/-- The survey row `obligation_Lechine2019Asynchronous_async_weak_0` — a `ClaimT` for `model_async_weak` under `model_async_weak_assumptions`, with finite time and at most 0 colours — is false at the generated model. No hypotheses; refuted by shape through `not_claimT` (no coins in the generated model). -/
theorem not_obligation_Lechine2019Asynchronous_async_weak_0_shape :
    ¬ Claims.scattering.obligation_Lechine2019Asynchronous_async_weak_0
      model_async_weak model_async_weak_assumptions :=
  not_claimT axes_async_weak goal_async_weak ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_async_weak] at h) _ _ _

/-- The colours-tightness row `obligation_optimal_colours_async_weak` — `ColourComplexityIsT` at 0 colours for `model_async_weak` under `model_async_weak_assumptions` — is false at the generated model. No hypotheses; refuted by shape through `not_colourComplexityT` (no coins in the generated model). -/
theorem not_obligation_optimal_colours_async_weak_shape :
    ¬ Claims.scattering.obligation_optimal_colours_async_weak
      model_async_weak model_async_weak_assumptions :=
  not_colourComplexityT axes_async_weak goal_async_weak ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_async_weak] at h) _

/-- The survey row `obligation_Lechine2019Asynchronous_async_rigid_blind_0` — a `ClaimT` for `model_async_rigid_blind` under `model_async_rigid_blind_assumptions`, with time bound `Bound.bigO (fun w => 2 ^ (2 * M.size w ^ 2))` and at most 0 colours — is false at the generated model. No hypotheses; refuted by shape through `not_claimT` (no coins in the generated model). -/
theorem not_obligation_Lechine2019Asynchronous_async_rigid_blind_0_shape :
    ¬ Claims.scattering.obligation_Lechine2019Asynchronous_async_rigid_blind_0
      model_async_rigid_blind model_async_rigid_blind_assumptions :=
  not_claimT axes_async_rigid_blind goal_async_rigid_blind ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_async_rigid_blind] at h) _ _ _

/-- The colours-tightness row `obligation_optimal_colours_async_rigid_blind` — `ColourComplexityIsT` at 0 colours for `model_async_rigid_blind` under `model_async_rigid_blind_assumptions` — is false at the generated model. No hypotheses; refuted by shape through `not_colourComplexityT` (no coins in the generated model). -/
theorem not_obligation_optimal_colours_async_rigid_blind_shape :
    ¬ Claims.scattering.obligation_optimal_colours_async_rigid_blind
      model_async_rigid_blind model_async_rigid_blind_assumptions :=
  not_colourComplexityT axes_async_rigid_blind goal_async_rigid_blind ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_async_rigid_blind] at h) _

/-- The radius of the variant `limited` is nonnegative. -/
theorem limited_radius_nonneg : ∀ V, goal_limited.scatterRadius = some V → 0 ≤ V := by
  intro V h
  simp only [goal_limited, Option.some.injEq] at h
  rw [← h]; norm_num

/-- The survey row `obligation_Izumi2018Connectivity_limited_0` — a `ClaimT` for `model_limited` under `model_limited_assumptions`, with finite time and at most 0 colours — is false at the generated model. No hypotheses; refuted by shape through `not_claimT` (the `limited` goal's scatter radius is nonnegative, via `limited_radius_nonneg`). -/
theorem not_obligation_Izumi2018Connectivity_limited_0_shape :
    ¬ Claims.scattering.obligation_Izumi2018Connectivity_limited_0
      model_limited model_limited_assumptions :=
  not_claimT axes_limited goal_limited ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl limited_radius_nonneg _ _ _

/-- The colours-tightness row `obligation_optimal_colours_limited` — `ColourComplexityIsT` at 0 colours for `model_limited` under `model_limited_assumptions` — is false at the generated model. No hypotheses; refuted by shape through `not_colourComplexityT` (via `limited_radius_nonneg`). -/
theorem not_obligation_optimal_colours_limited_shape :
    ¬ Claims.scattering.obligation_optimal_colours_limited
      model_limited model_limited_assumptions :=
  not_colourComplexityT axes_limited goal_limited ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    limited_radius_nonneg _

/-! ### True vacuously: no solver -/

/-- The unrestricted bound, vacuous: no program of the model solves every admitted instance. -/
theorem obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_vacuous_all :
    NeedsOmegaTimeT model_weak_multiplicity
      (fun w => Nat.log2 (Nat.log2 (model_weak_multiplicity.size w))) :=
  needsOmegaTimeT_vacuous axes_weak_multiplicity goal_weak_multiplicity ⟨rfl, rfl⟩ rfl rfl rfl (by decide)
    rfl (fun V h => by simp [goal_weak_multiplicity] at h) _

/-- The row, stated over the bit-optimal programs (6 Nov 2026), vacuous for every class
(`NeedsOmegaTimeT.onPrograms`). -/
theorem obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_vacuous
    (programs : model_weak_multiplicity.Algo → Prop) :
    Claims.scattering.obligation_lb_Bramas2017RandomBit_weak_multiplicity_1
      model_weak_multiplicity model_weak_multiplicity_assumptions programs :=
  (needsOmegaTimeT_vacuous axes_weak_multiplicity goal_weak_multiplicity ⟨rfl, rfl⟩ rfl rfl rfl (by decide)
    rfl (fun V h => by simp [goal_weak_multiplicity] at h) _).onPrograms programs

/-- The lower-bound row `obligation_lb_Izumi2018Connectivity_limited_0` — `NeedsOmegaTimeT` for `model_limited` under `model_limited_assumptions` with bound `fun w => M.size w` (Omega(n)) — holds vacuously. No hypotheses; the proof is `needsOmegaTimeT_vacuous`: no program of the generated model solves every admitted instance, so the lower bound is satisfied for every program. This is not a proof of the paper lower bound; the name records the vacuity. -/
theorem obligation_lb_Izumi2018Connectivity_limited_0_vacuous :
    Claims.scattering.obligation_lb_Izumi2018Connectivity_limited_0
      model_limited model_limited_assumptions :=
  needsOmegaTimeT_vacuous axes_limited goal_limited ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    limited_radius_nonneg _

theorem obligation_optimal_time_limited_vacuous :
    Claims.scattering.obligation_optimal_time_limited_lower model_limited model_limited_assumptions :=
  needsOmegaTimeT_vacuous axes_limited goal_limited ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    limited_radius_nonneg _

/-- The goal of every generated model of the family is met (non-vacuity of the models), on
the class of all admitted teams. -/
theorem models_goal_met :
    QuestionOnT.Met model_ssync_randomized (fun _ => True) .finite ∧
    QuestionOnT.Met model_weak_multiplicity (fun _ => True) .finite ∧
    QuestionOnT.Met model_async (fun _ => True) .finite ∧
    QuestionOnT.Met model_async_weak (fun _ => True) .finite ∧
    QuestionOnT.Met model_async_rigid_blind (fun _ => True) .finite ∧
    QuestionOnT.Met model_limited (fun _ => True) .finite :=
  ⟨goal_met_T _ _ rfl rfl rfl teamOk_any_two, goal_met_T _ _ rfl rfl rfl teamOk_any_two,
    goal_met_T _ _ rfl rfl rfl teamOk_any_two, goal_met_T _ _ rfl rfl rfl teamOk_any_two,
    goal_met_T _ _ rfl rfl rfl teamOk_any_two, goal_met_T _ _ rfl rfl rfl teamOk_any_two⟩

/-- **No program of the variant `async` scatters every instance** (the variant has no row
besides its open question; recorded for the tracker). -/
theorem async_no_solver (alg : model_async.Algo) :
    ∃ w : model_async.World, model_async.admits alg w ∧ ¬ model_async.Solves alg w :=
  no_solverT axes_async goal_async ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_async] at h) alg

end MobilityMatters.Survey.Scattering.Proofs
