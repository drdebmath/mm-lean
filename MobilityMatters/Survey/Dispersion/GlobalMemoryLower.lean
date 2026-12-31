module

public import MobilityMatters.Survey.Dispersion.Models.Global
public import MobilityMatters.Formalization.Claims.Dispersion.Global
public import MobilityMatters.Survey.Dispersion.GlobalLabelSymmetry

@[expose] public section

/-!
# Global dispersion: counted identifier memory
Kshemkalyani2022GlobalJ, Theorem 2.3, PDF p.5 →
obligation_lb_Kshemkalyani2022GlobalJ_global_1.
Status: PROVED (hub targeted build and standard-axiom audit passed). Exact generated row on the generated global model.
The independent all-instance solver is UniformRotorSolver.solver_global (read in source,
not imported here). Smaller memory is admitted: label-blind constant programs pay zero
identifier charge; they cannot solve dispersion from a co-located start.
The admitted rooted rings have team 2^N and 2^N+3 nodes, hence unbounded log team.

The Ω(log k) bound comes from the counted model's identifier charge
`labelCharge`: any program that reads labels pays `Nat.clog 2 team` bits.
This is the paper's identifier counting convention, not a counting argument
over arbitrary encodings of identifiers.
-/

namespace MobilityMatters.Survey.Dispersion.NextGlobal

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.GlobalLabelSymmetry

/-- The exact counted-memory lower-bound row, with no additional assumptions. -/
theorem obligation_lb_Kshemkalyani2022GlobalJ_global_1 :
    Claims.dispersion.obligation_lb_Kshemkalyani2022GlobalJ_global_1 model_global rfl := by
  intro u hsol
  have hnb := not_labelBlind u (fun w hw => hsol w hw trivial)
  refine ⟨1, by norm_num, fun N => ?_⟩
  have hk : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  let w := ringInst (2 ^ N) (2 ^ N) hk
  have hadm : model_global.admits u w := by
    refine ⟨?_, ring_ok _ _ hk (by omega)⟩
    change 2 ^ N = max 1 (2 ^ N)
    exact (max_eq_right hk).symm
  refine ⟨w, hadm, trivial, ?_, ?_⟩
  · change N ≤ Nat.log2 (2 ^ N)
    rw [Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]
  · have hcharge : labelCharge u.1 w = Nat.clog 2 w.team := by
      unfold labelCharge
      exact ite_eq_right hnb
    have hlog : Nat.log2 w.team ≤ Nat.clog 2 w.team := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_le_clog 2 w.team
    change Nat.log2 w.team ≤ 1 *
      ((composeU axes_global familyGoal false parts_global).bits u w + labelCharge u.1 w) + 1
    omega


end MobilityMatters.Survey.Dispersion.NextGlobal
