module

public import MobilityMatters.Survey.EnergyDelivery.Models.General
public import MobilityMatters.Survey.EnergyDelivery.Models.Path
public import MobilityMatters.Survey.EnergyDelivery.Models.Uniform
public import MobilityMatters.Survey.EnergyDelivery.Models.Assumptions.Uniform
public import MobilityMatters.Survey.EnergyDelivery.Models.Assumptions.Path
public import MobilityMatters.Survey.EnergyDelivery.Models.Assumptions.General

@[expose] public section

/-!
# Proofs of obligations of the family `energy-delivery`

The models are the generated `Models.model_<variant> := assemble axes_<variant> familyGoal`
(`Survey/EnergyDelivery/Models.lean`, `Assemble/EnergyDelivery.lean`).

**Every row proved here is degenerate**, and the tracker says so. The generated rows
`Claim M finite finite finite finite` say only that *some* planner is correct on every
instance; the survey's content -- a polynomial-time planner ([Bartschi2020Collaborative]), a
budget factor `min{3, 1 + max B_i/B_j}` ([Chalopin2013Data]), a factor-2 approximation of the
smallest equal budget, a quasi-pseudo-polynomial algorithm on a path ([Chalopin2014Line]) -- is
lost: the generator could not read `poly(n, m)` or the factors, and the model has no running
time (`time` is not modelled; `timeBounded` is `False`, so the rows with `O(k)` are not
provable this way). The witness is the brute-force exact planner `exactPlanner` (factor `1`),
which picks a feasible schedule by choice when one exists.
-/

namespace MobilityMatters.Survey.EnergyDelivery.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.EnergyDelivery
open MobilityMatters.Survey.EnergyDelivery.Models

/-- The brute-force **exact planner**: a feasible schedule within the budgets, chosen, when one
exists; `none` otherwise. Not an algorithm of bounded running time. -/
noncomputable def exactPlanner : EPlanner where
  factor := 1
  one_le := le_rfl
  plan w := by
    classical
    exact if h : ∃ S, Feasible w 1 S then some (Classical.choose h) else none

theorem exactPlanner_solves (ax : EDAxes) (w : EInstance) (hw : InstanceOk ax w) :
    ESolves ax exactPlanner w := by
  classical
  refine ⟨hw, fun hnone hex => ?_, fun S hS => ?_⟩
  · simp only [exactPlanner, dif_pos hex, reduceCtorEq] at hnone
  · by_cases hex : ∃ S, Feasible w 1 S
    · simp only [exactPlanner, dif_pos hex, Option.some.injEq] at hS
      rw [← hS]; exact Classical.choose_spec hex
    · simp only [exactPlanner, dif_neg hex, reduceCtorEq] at hS

/-- The one-node instance: one agent, budget `1`, source = target. -/
abbrev oneNode : EInstance where
  n := 1
  G := ⊥
  wt := fun _ => 1
  k := 1
  start := fun _ => 0
  budget := fun _ => 1
  src := 0
  tgt := 0

theorem oneNode_ok (ax : EDAxes) : InstanceOk ax oneNode := by
  refine ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, fun e he => by simp at he,
    fun _ => by simp [oneNode], le_rfl, fun _ _ _ => rfl, ?_⟩
  cases hg : ax.graph
  · trivial
  · exact ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, fun u v _ _ h => absurd h (by simp)⟩
  · refine ⟨Equiv.refl _, fun u v => ?_⟩
    fin_cases u; fin_cases v; simp

/-- **Degenerate**: some planner is correct on every instance of the variant. -/
theorem claim_finite_assembled (ax : EDAxes) (g : EDGoal) :
    Claim (assemble ax g) .finite .finite .finite .finite :=
  ⟨exactPlanner, trivial, trivial, trivial, trivial, ⟨oneNode, oneNode_ok ax⟩,
    fun w hw => exactPlanner_solves ax w hw⟩

theorem obligation_Chalopin2013Data_general_0 :
    Claims.energy_delivery.obligation_Chalopin2013Data_general_0 model_general
      model_general_assumptions :=
  Claim.claimT_finite (fun _ _ => rfl) (claim_finite_assembled axes_general _)

/-- **Weakened** row `general_1` ([Bartschi2020Collaborative]): every slot `Bound.finite`.
Since 6 Nov 2026 the generator reads the source's time `poly(n, m)`
(`proof/generator-dropped-bounds-2026-11-06.md`), so the generated obligation
`Claims.energy_delivery.obligation_Bartschi2020Collaborative_general_1` carries a polynomial
time bound, which this model cannot meet (the planner's time is not modelled, `no_time_claim`):
this is the statement the row had before, written out, and it is not the generated obligation. -/
theorem obligation_Bartschi2020Collaborative_general_1_weakened :
    ClaimT model_general Bound.finite Bound.finite Bound.finite Bound.finite :=
  Claim.claimT_finite (fun _ _ => rfl) (claim_finite_assembled axes_general _)

theorem obligation_Chalopin2013Data_uniform_0 :
    Claims.energy_delivery.obligation_Chalopin2013Data_uniform_0 model_uniform
      model_uniform_assumptions :=
  Claim.claimT_finite (fun _ _ => rfl) (claim_finite_assembled axes_uniform _)

theorem obligation_Chalopin2014Line_path_0 :
    Claims.energy_delivery.obligation_Chalopin2014Line_path_0 model_path
      model_path_assumptions :=
  Claim.claimT_finite (fun _ _ => rfl) (claim_finite_assembled axes_path _)

/-- **Audit**: the planner's time is not modelled, so no claim with a time bound other than
`finite` holds in these models -- the rows with `O(k)` time stay open rather than being proved
by a junk value. -/
theorem no_time_claim (ax : EDAxes) (g : EDGoal) (f : EInstance → ℕ) :
    ¬ Claim (assemble ax g) .finite .finite .finite (.bigO f) := by
  rintro ⟨alg, -, -, -, ⟨-, hb⟩, ⟨w, hw⟩, -⟩
  exact hb w hw

end MobilityMatters.Survey.EnergyDelivery.Proofs
