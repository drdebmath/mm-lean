module

public import MobilityMatters.Survey.Scattering.Proofs
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-! # Scattering: team-from-instance models

Since 6 Nov 2026 the generated models (`Models.lean`) have the team in the instance: one
program, uniform across teams, with the team supplied by the instance.  The aliases below are
those models, composed from the parts of each variant (`composeT`, since 16 Nov 2026, task 90,
round 4; each is equal by `rfl` to its legacy value, `Assemble/Plane/RestateCheck.lean`,
`ScatteringTeamShapes.*_eq`; the `example`s check it definitionally), and the booked rows are
proved in `Proofs.lean` on the generated models themselves:

* row 3 (`QuestionT`, restricted: the engine has no coins) —
  `Proofs.obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_holds`;
* rows 7, 18, 20 (`NeedsOmegaTimeT`, vacuous: no uniform program solves every instance) —
  `Proofs.obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_vacuous` (over every class of
  programs; the row is stated over the bit-optimal ones since 6 Nov 2026),
  `Proofs.obligation_lb_Izumi2018Connectivity_limited_0_vacuous`,
  `Proofs.obligation_optimal_time_limited_vacuous`. -/

namespace MobilityMatters.Survey.Scattering.TeamShapes

open MobilityMatters.Formalization MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Scattering.Models
open MobilityMatters.Assemble.Plane.Compose (compose composeT composeT_admits
  composeT_questionT_of_question compose_instances_exist)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf memoryOf_access)

noncomputable def model_ssync_randomized_T : Model := composeT axes_ssync_randomized goal_ssync_randomized parts_ssync_randomized rfl
noncomputable def model_weak_multiplicity_T : Model := composeT axes_weak_multiplicity goal_weak_multiplicity parts_weak_multiplicity rfl
noncomputable def model_async_T : Model := composeT axes_async goal_async parts_async rfl
noncomputable def model_async_weak_T : Model := composeT axes_async_weak goal_async_weak parts_async_weak rfl
noncomputable def model_async_rigid_blind_T : Model := composeT axes_async_rigid_blind goal_async_rigid_blind parts_async_rigid_blind rfl
noncomputable def model_limited_T : Model := composeT axes_limited goal_limited parts_limited rfl

example : model_ssync_randomized_T = model_ssync_randomized := rfl
example : model_weak_multiplicity_T = model_weak_multiplicity := rfl
example : model_async_T = model_async := rfl
example : model_async_weak_T = model_async_weak := rfl
example : model_async_rigid_blind_T = model_async_rigid_blind := rfl
example : model_limited_T = model_limited := rfl

/-! The randomized SSYNC row remains restricted: this engine supplies no coins.
The three time lower bounds remain vacuous because the model has no solver. -/

/-- The randomized SSYNC row, restricted: `QuestionT model_ssync_randomized_T` holds for all four
bounds `.finite`, i.e. no algorithm of the model meets the goal under the finite bounds.  The
proof is `Proofs.obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_holds`; the restriction is
that this engine supplies no coins.  It is the target of the abbreviation
`obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_restricted` below. -/
theorem randomized_question : QuestionT model_ssync_randomized_T .finite .finite .finite .finite :=
  Proofs.obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_holds

abbrev obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_restricted := randomized_question

/-- A fixed-team impossibility gives a vacuous time lower bound of the uniform model (restated
16 Nov 2026, task 90, round 4, over the parts of the axes; old ↔ new in
`Assemble/Plane/RestateCheck.lean`, `ScatteringTeamShapes.no_solver_omega_restate`). -/
theorem no_solver_omega (axes : PlaneAxes) (goal : PlaneGoal)
    (hq : Question (compose axes goal (partsOf axes goal)) .finite .finite .finite .finite)
    (f : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).World → ℕ) :
    NeedsOmegaTimeT (composeT axes goal (partsOf axes goal) (memoryOf_access _)) f := by
  intro u hs
  have hn := composeT_questionT_of_question (partsOf axes goal) (memoryOf_access _)
    .finite .finite .finite hq
  exfalso
  apply hn
  obtain ⟨k, hk⟩ := TeamOk.exists goal.team
  obtain ⟨w, -, -⟩ := compose_instances_exist axes goal k hk
  exact ⟨u, 0, ⟨⟨w, composeT_admits (partsOf axes goal) (memoryOf_access _) u w, trivial⟩,
    trivial, trivial, trivial, fun w hw => hs w hw.1 trivial⟩⟩

/-- Vacuous time lower bound for `model_weak_multiplicity_T`: `NeedsOmegaTimeT` for
`fun w => Nat.log2 (Nat.log2 (model_weak_multiplicity_T.size w))`.  It is vacuous because no
uniform program solves every instance of the model.  The proof is
`Proofs.obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_vacuous_all`. -/
theorem obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_vacuous :
    NeedsOmegaTimeT model_weak_multiplicity_T
      (fun w => Nat.log2 (Nat.log2 (model_weak_multiplicity_T.size w))) :=
  Proofs.obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_vacuous_all

/-- Vacuous time lower bound for `model_limited_T`: `NeedsOmegaTimeT` for
`fun w => model_limited_T.size w`.  It is vacuous because no uniform program solves every
instance of the model.  The proof is
`Proofs.obligation_lb_Izumi2018Connectivity_limited_0_vacuous`. -/
theorem obligation_lb_Izumi2018Connectivity_limited_0_vacuous :
    NeedsOmegaTimeT model_limited_T (fun w => model_limited_T.size w) :=
  Proofs.obligation_lb_Izumi2018Connectivity_limited_0_vacuous

/-- Vacuous optimal-time statement for `model_limited_T`: `NeedsOmegaTimeT` for
`fun w => model_limited_T.size w`, the same statement as
`obligation_lb_Izumi2018Connectivity_limited_0_vacuous`.  It is vacuous because no uniform
program solves every instance of the model.  The proof is
`Proofs.obligation_optimal_time_limited_vacuous`. -/
theorem obligation_optimal_time_limited_vacuous :
    NeedsOmegaTimeT model_limited_T (fun w => model_limited_T.size w) :=
  Proofs.obligation_optimal_time_limited_vacuous

end MobilityMatters.Survey.Scattering.TeamShapes
