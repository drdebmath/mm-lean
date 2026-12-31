module

public import MobilityMatters.Survey.UniformCircleFormation.Models.OpaqueLights
public import MobilityMatters.Survey.UniformCircleFormation.Models.OpaqueLightsFsync
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.OpaqueLightsFsync
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.OpaqueLights

@[expose] public section

/-! Logical dependencies between generated obligations. These implications do not
supply a uniform-circle algorithm and therefore do not discharge any row. -/

namespace MobilityMatters.Survey.UniformCircleFormation.Reductions

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformCircleFormation.Models
open Claims.uniform_circle_formation

/-- Under the generated additive big-O convention, a constant time bound
implies the generated bound for any nonnegative size expression. -/
theorem constant_time_implies_bigO (M : Model) (a c b : Bound M.World)
    (f : M.World → ℕ)
    (h : ClaimT M a c b (Bound.bigO (fun _ => 1))) :
    ClaimT M a c b (Bound.bigO f) := by
  obtain ⟨alg, C, inhabited, colours, bits, ⟨⟨K, hK⟩, bounded⟩, solves⟩ := h
  refine ⟨alg, C, inhabited, colours, bits, ⟨⟨2*K, ?_⟩, bounded⟩, solves⟩
  intro w hw
  have hk := hK w hw
  simp only [Nat.mul_one] at hk
  have : 2 * K ≤ 2 * K * f w + 2 * K := Nat.le_add_left _ _
  change M.time alg w ≤ 2 * K * f w + 2 * K
  exact le_trans (by omega) this

/-- The constant-time result would also discharge the generated trade-off row (11 Nov 2026: the
trade-off restored, for every fixed `x ≥ 1`): constant colours and time meet `O(n^(1/2^x))`
colours and `O(x)` epochs.  Since hub task 322 (ruling of 23 Nov 2026) the row also states the
endpoint `x = O(log log n)` ([Pattanayak2024TimeColor] Corollary 2, p. 11: `O(log log n)` epochs,
`O(1)` colours), which constant time meets by `constant_time_implies_bigO`. -/
theorem opaque_constant_implies_tradeoff_row
    (h : obligation_Feletti2024Optimal_opaque_lights_3 model_opaque_lights
      model_opaque_lights_assumptions) :
    obligation_Pattanayak2024TimeColor_opaque_lights_2 model_opaque_lights
      model_opaque_lights_assumptions := by
  refine ⟨fun x hx => ?_, constant_time_implies_bigO _ _ _ _ _ h⟩
  obtain ⟨alg, C, inhabited, ⟨Kc, hKc⟩, bits, ⟨⟨K, hK⟩, bounded⟩, solves⟩ := h
  refine ⟨alg, C, inhabited, ⟨2 * Kc, fun w hw => ?_⟩, bits, ⟨⟨K, fun w hw => ?_⟩, bounded⟩, solves⟩
  · have := hKc w hw
    simp only [Nat.mul_one] at this
    beta_reduce at this ⊢
    have h2 : 2 * Kc ≤ 2 * Kc * Nat.ceil (((model_opaque_lights.team w : ℕ) : ℝ) ^ ((1 : ℝ) / 2 ^ x))
        + 2 * Kc := Nat.le_add_left _ _
    omega
  · have := hK w hw
    simp only [Nat.mul_one] at this
    have hx' : K ≤ K * x := Nat.le_mul_of_pos_right K hx
    change model_opaque_lights.time alg w ≤ K * x + K
    omega

/-- The constant-time result `obligation_Feletti2024Optimal_opaque_lights_3` implies the generated
O(n) epochs row `obligation_Feletti2023Schedulers_opaque_lights_0` for `model_opaque_lights`,
by `constant_time_implies_bigO`.  Only a logical implication: it supplies no algorithm.  Per
grep, it is cited in the docstring table of `Rows/OpaqueLightsRemaining.lean` (row withheld). -/
theorem opaque_constant_implies_linear
    (h : obligation_Feletti2024Optimal_opaque_lights_3 model_opaque_lights
      model_opaque_lights_assumptions) :
    obligation_Feletti2023Schedulers_opaque_lights_0 model_opaque_lights
      model_opaque_lights_assumptions :=
  constant_time_implies_bigO _ _ _ _ _ h

/-- The constant-time result `obligation_Feletti2024Optimal_opaque_lights_3` implies the generated
O(log n) epochs row `obligation_Feletti2023Log_opaque_lights_1` for `model_opaque_lights`, by
`constant_time_implies_bigO`.  Only a logical implication: it supplies no algorithm.  Per grep,
it is cited in the docstring table of `Rows/OpaqueLightsRemaining.lean` (row withheld). -/
theorem opaque_constant_implies_logarithmic
    (h : obligation_Feletti2024Optimal_opaque_lights_3 model_opaque_lights
      model_opaque_lights_assumptions) :
    obligation_Feletti2023Log_opaque_lights_1 model_opaque_lights
      model_opaque_lights_assumptions :=
  constant_time_implies_bigO _ _ _ _ _ h

/-- The FSYNC result gives the upper half of the FSYNC time optimality (constant time); the
lower half is a separate claim.  Since 15 Nov 2026 (hub task 76, defect queue item 41) the
generated row states the time as `O(1)`: the "three cycles" of [Feletti2023Schedulers] count the
paper's own part only (p. 23), after a Complete Visibility phase and two preliminary rounds.  The
row is therefore the upper half itself, and this theorem, kept under its name, is the identity. -/
theorem opaque_fsync_three_implies_optimal
    (h : obligation_Feletti2023Schedulers_opaque_lights_fsync_1 model_opaque_lights_fsync
      model_opaque_lights_fsync_assumptions) :
    ClaimT model_opaque_lights_fsync (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1))
      Bound.finite (Bound.bigO (fun w => 1)) :=
  h

end MobilityMatters.Survey.UniformCircleFormation.Reductions
