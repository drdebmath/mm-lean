module

public import MobilityMatters.Survey.Gathering.Proofs
public import MobilityMatters.Survey.Gathering.FsyncTwoMidpoint
public import MobilityMatters.Survey.Gathering.OneAxisCrashTwo
public import MobilityMatters.Survey.Gathering.TwoRobotNormalised
public import MobilityMatters.Survey.Gathering.LightsAsyncOneColour
public import MobilityMatters.Survey.Gathering.HeribanTwoLightsSolves
public import MobilityMatters.Formalization.Claims.Gathering.FatFew
public import MobilityMatters.Survey.Gathering.Models.Assumptions.Fsync

@[expose] public section

/-! # Gathering: the generated rows over the uniform models

Since 6 Nov 2026 the generated models of the family (`Models.lean`) are
`Assemble.Plane.assembleT`: one program, uniform across teams, the team being supplied by the
instance; the generated obligations are `ClaimT`, `QuestionT`, `QuestionOnT` and
`ColourComplexityIsT` on the team classes of their sources (`gathering_team_shape` of
`scripts/formalize.py`).  The booked rows are discharged where their fixed-team proofs live
(`Proofs.lean`, `TwoRobotNormalised.lean`, `TwoFcomSolves.lean`, `HeribanTwoLightsSolves.lean`,
`LightsAsyncOneColour.lean`), by the transfers of `Assemble/Plane.lean` and `TeamClass.lean`.

This file collects:
* the restatements of the generated shapes (`example`s, by `rfl`);
* the exact-two sub-family results of rows 79–80 and 88–89 (not the all-team rows);
* the non-vacuity witnesses of the booked lower bounds, over the uniform models: some uniform
  program meets the goal on an instance of the class (`QuestionOnT.Met`), and, for the colour
  lower bounds, a uniform program with the smaller palette covers an instance. -/

namespace MobilityMatters.Survey.Gathering.TeamShapes

open MobilityMatters.Formalization MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Assemble.Plane.Compose (compose composeT composeT_met_exact_of_old)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf memoryOf_access)

/-! ## The generated shapes -/

example : Claims.gathering.obligation_lb_Prencipe2007Impossibility_no_multiplicity_0
    model_no_multiplicity model_no_multiplicity_assumptions =
    QuestionT model_no_multiplicity .finite .finite .finite .finite := rfl

example : Claims.gathering.obligation_lb_Agmon2006Fault_byzantine_ssync_0
    model_byzantine_ssync model_byzantine_ssync_assumptions =
    QuestionOnT model_byzantine_ssync (fun _ => True) (Bound.exact 3) .finite .finite .finite :=
  rfl

example : Claims.gathering.obligation_lb_Prencipe2007Impossibility_lights_ssync_0
    model_lights_ssync model_lights_ssync_assumptions =
    QuestionOnT model_lights_ssync (fun _ => True) .finite (Bound.atMost (fun _ => 1))
      .finite .finite := rfl

example : Claims.gathering.obligation_Balabonski2018Synchronous_fsync_0
    model_fsync model_fsync_assumptions =
    ClaimT model_fsync .finite (Bound.atMost (fun _ => 0)) .finite .finite := rfl

example : Claims.gathering.obligation_optimal_colours_two_fcom_ssync
    model_two_fcom_ssync model_two_fcom_ssync_assumptions =
    ColourComplexityIsT model_two_fcom_ssync 3 .finite := rfl

/-! ## Rows 79–80 and 88–89: the exact-two sub-family

The generated rows ask for one program for **every** team; the two-robot programs meet the
goal on the instances of team two only.  These are restricted sub-family results. -/

/-- Row 79 for two robots only: some program with no colour meets the goal of `model_fsync` in finite
time on every admitted instance of the exact team `2`. Restates the theorem of the same name in
`FsyncTwoMidpoint`; the generated row, one program for every team, is not proved here. -/
theorem obligation_Balabonski2018Synchronous_fsync_0_teamTwo :
    ClaimT model_fsync (Bound.exact 2) (Bound.atMost (fun _ => 0)) .finite .finite :=
  FsyncTwoMidpoint.obligation_Balabonski2018Synchronous_fsync_0_teamTwo

/-- Row 80 for two robots only: the colour complexity of `model_fsync` on the exact team `2` is `0`.
The upper half is the row 79 result above; the lower half is trivial, since no program uses fewer
than `0` colours. Restates the theorem of the same name in `FsyncTwoMidpoint`. -/
theorem obligation_optimal_colours_fsync_teamTwo :
    ColourComplexityIsT model_fsync 0 (Bound.exact 2) :=
  FsyncTwoMidpoint.obligation_optimal_colours_fsync_teamTwo

/-- Rows 88, 89 under the **atomic-round** reading of ASYNC (superseded 11 Nov 2026: the rows
are STATED ONLY under the event semantics). -/
theorem obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0_teamTwo_ssync :
    ClaimT (composeT { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque (partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque) (memoryOf_access _))
      (Bound.exact 2) (Bound.atMost (fun _ => 0)) .finite .finite :=
  OneAxisCrashTwo.proof_Bhagat2016Faulttolerant_crash_one_axis_opaque_0_team2_ssync

/-- Row 89 for two robots only, under the same superseded **atomic-round** reading of ASYNC
(`atomicAsync := true`): the colour complexity of the variant `crash_one_axis_opaque` on the exact
team `2` is `0`, with a trivial lower half. Restates
`OneAxisCrashTwo.proof_optimal_colours_crash_one_axis_opaque_team2_ssync`; the generated row is not
proved here. -/
theorem obligation_optimal_colours_crash_one_axis_opaque_teamTwo_ssync :
    ColourComplexityIsT (composeT { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque (partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque) (memoryOf_access _))
      0 (Bound.exact 2) :=
  OneAxisCrashTwo.proof_optimal_colours_crash_one_axis_opaque_team2_ssync

/-! ## Non-vacuity of the booked lower bounds, over the uniform models -/

/-- A fixed-team program meeting the goal on an admitted instance gives a uniform program
meeting the goal on an instance of the class of all admitted teams. -/
theorem met_finite_of_old (axes : PlaneAxes) (goal : PlaneGoal)
    (alg : (compose axes goal (partsOf axes goal)).Algo) (w : (compose axes goal (partsOf
        axes goal)).World)
    (hw : (compose axes goal (partsOf axes goal)).admits alg w) (hs : (compose axes goal (partsOf
        axes goal)).Solves alg w) :
    QuestionOnT.Met (composeT axes goal (partsOf axes goal) (memoryOf_access _)) (fun _ =>
        True) .finite := by
  obtain ⟨u, C, w', hc, hp, hs'⟩ :=
    composeT_met_exact_of_old (partsOf axes goal) (memoryOf_access _) alg w hw hs
  exact ⟨u, C, w', ⟨hc.1, trivial⟩, hp, hs'⟩

/-- Rows 3–5: the goal of `model_no_multiplicity` is met (the idle program on a gathered
start: a DEGENERATE witness, as before the switch). -/
theorem no_multiplicity_met :
    QuestionOnT.Met model_no_multiplicity (fun _ => True) .finite := by
  obtain ⟨alg, w, hw, hs⟩ := Proofs.no_multiplicity_goal_met
  exact met_finite_of_old _ _ alg w hw hs

/-- Rows 6–8: the goal of `model_two_ssync` is met (DEGENERATE witness, as before). -/
theorem two_ssync_met : QuestionOnT.Met model_two_ssync (fun _ => True) .finite := by
  obtain ⟨alg, w, hw, hs⟩ := Proofs.two_ssync_goal_met
  exact met_finite_of_old _ _ alg w hw hs

/-- Row 10: the goal of `model_homonymous` is met (DEGENERATE witness, as before). -/
theorem homonymous_met : QuestionOnT.Met model_homonymous (fun _ => True) .finite := by
  obtain ⟨alg, w, hw, hs⟩ := Proofs.homonymous_goal_met
  exact met_finite_of_old _ _ alg w hw hs

/-- Rows 18–20: a uniform program meets the goal on an instance of team three, against every
admitted run (the Byzantine robot included). -/
theorem byzantine_ssync_three_met :
    QuestionOnT.Met model_byzantine_ssync (fun _ => True) (Bound.exact 3) := by
  obtain ⟨alg, w, hw, h3, hs⟩ := FaultNonvacuity.byzantine_class_met
  exact TeamClass.assembleT_met_of_old_team _ _ 3 alg w hw h3 hs

/-- Rows 54–56: a uniform program meets the goal on an instance of team two. -/
theorem two_lights_crash_two_met :
    QuestionOnT.Met model_two_lights_crash (fun _ => True) (Bound.exact 2) := by
  obtain ⟨alg, w, hw, _, hs⟩ := FaultNonvacuity.indulgent_class_met
  exact TeamClass.assembleT_met_of_old_team _ _ 2 alg w hw w.2.1 hs

/-- Row 58: a uniform program meets the goal on an instance (the three-colour witness of
`OneColourLower.nonvacuous`), and a uniform one-colour program covers a start of three
distinct points. -/
theorem lights_ssync_nonvacuous :
    QuestionOnT.Met model_lights_ssync (fun _ => True) .finite ∧
    ∃ (u : model_lights_ssync.Algo) (w : model_lights_ssync.World),
      Covers model_lights_ssync .finite 0 u w ∧ model_lights_ssync.coloursAt u w = 1 ∧
        Function.Injective w.1.2.start := by
  obtain ⟨⟨alg, hall⟩, ⟨alg₁, w₁, hw₁, hc₁, hinj⟩⟩ := OneColourLower.nonvacuous
  obtain ⟨w, hw⟩ : ∃ w : (Compose.compose axes_lights_ssync goal_lights_ssync
      parts_lights_ssync).World, (Compose.compose axes_lights_ssync goal_lights_ssync
        parts_lights_ssync).admits alg w :=
    ⟨⟨⟨alg.1, Compose.spreadInstance alg.1⟩, alg.2.2.2.2, trivial, trivial⟩, rfl⟩
  refine ⟨met_finite_of_old _ _ alg w hw (hall w hw), ?_⟩
  obtain ⟨u, hu, hcu⟩ := TeamClass.assembleT_coloursAt_of_old _ _ alg₁ w₁ hw₁
  exact ⟨u, w₁, hu, hcu.trans hc₁, hinj⟩

/-- Rows 37–39: see `TwoRobotNormalised.two_fcom_ssync_nonvacuousT`. -/
theorem two_fcom_ssync_nonvacuous :
    ClaimT model_two_fcom_ssync .finite (Bound.atMost (fun _ => 3)) .finite .finite ∧
    ∃ (u : model_two_fcom_ssync.Algo) (w : model_two_fcom_ssync.World),
      Covers model_two_fcom_ssync .finite 0 u w ∧ model_two_fcom_ssync.coloursAt u w = 1 ∧
        Function.Injective w.1.base.2.start :=
  TwoRobotNormalised.two_fcom_ssync_nonvacuousT

/-- Row 34: see `HeribanTwoLights.nonvacuousT`. -/
theorem two_lights_nonvacuous :
    ClaimT model_two_lights .finite (Bound.atMost (fun _ => 2)) .finite .finite ∧
    ∃ (u : model_two_lights.Algo) (w : model_two_lights.World),
      Covers model_two_lights .finite 0 u w ∧ model_two_lights.coloursAt u w = 1 ∧
        Function.Injective w.1.base.2.start :=
  HeribanTwoLights.nonvacuousT

end MobilityMatters.Survey.Gathering.TeamShapes
