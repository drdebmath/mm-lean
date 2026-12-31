module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemma 5.1): every robot lies on a ray beyond a robot in sight

Stub of hub task #1790 (split), proved in hub task #1794.  Status: PROVED.

| source | Lean name | status |
|---|---|---|
| opaque points: the nearest robot on the segment to another robot is in sight | `seen_ray` | PROVED |

For an injective configuration and two robots `i ≠ l`, the robot `m` of the half-open segment
`(c i, c l]` nearest to `c i` is in sight of `i` (`SeesOpaque`), and `c l` lies on the ray from
`c i` through `c m` at parameter `α ≥ 1` (the hypothesis shape of `GeometryNC.destNCσ_sees_all`).
Pure plane geometry; no engine.

**Proof.**  Among the robots `j ≠ i` with `c j = c i + t • (c l - c i)`, `0 < t ≤ 1` (a nonempty
finite set: `l`), take `m` minimising `‖c j - c i‖`; a robot on the open segment `(c i, c m)`
would be in the set and strictly nearer.  `α = t⁻¹`.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SeenRayNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC

/-- **The nearest robot towards `l` is in sight, and `l` lies on the ray beyond it.** -/
theorem seen_ray {k : ℕ} (c : Config k) (hinj : Function.Injective c) (i l : Fin k)
    (hli : l ≠ i) :
    ∃ m, m ≠ i ∧ SeesOpaque c i m ∧ (m = l ∨ c m ∈ openSegment ℝ (c i) (c l)) ∧
      ∃ α : ℝ, 1 ≤ α ∧ c l = c i + α • (c m - c i) := by
  classical
  set S : Finset (Fin k) := Finset.univ.filter
    (fun j => j ≠ i ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ c j = c i + t • (c l - c i)) with hS
  have hlS : l ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hli, 1, one_pos, le_rfl, by simp⟩
  obtain ⟨m, hmS, hmin⟩ := S.exists_min_image (fun j => ‖c j - c i‖) ⟨l, hlS⟩
  rw [hS, Finset.mem_filter] at hmS
  obtain ⟨-, hmi, tm, htm0, htm1, hm⟩ := hmS
  have hv : 0 < ‖c l - c i‖ := norm_pos_iff.2 (sub_ne_zero.2 (fun h => hli (hinj h)))
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖(c i + t • (c l - c i)) - c i‖ = t * ‖c l - c i‖ := by
    intro t ht
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]
  refine ⟨m, hmi, ?_, ?_, tm⁻¹, ?_, ?_⟩
  · intro j hji hjm hj
    rw [openSegment_eq_image'] at hj
    obtain ⟨s, ⟨hs0, hs1⟩, hjs⟩ := hj
    simp only at hjs
    have hjeq : c j = c i + (s * tm) • (c l - c i) := by
      rw [← hjs, hm, add_sub_cancel_left, smul_smul]
    have hjS : j ∈ S := by
      rw [hS, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hji, s * tm, mul_pos hs0 htm0, by nlinarith, hjeq⟩
    have h1 := hmin j hjS
    rw [hjeq, hm, hnorm _ (mul_pos hs0 htm0).le, hnorm _ htm0.le] at h1
    have h2 : s * tm * ‖c l - c i‖ < tm * ‖c l - c i‖ :=
      mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left htm0 hs1) hv
    linarith
  · rcases eq_or_lt_of_le htm1 with h | h
    · left; apply hinj; rw [hm, h, one_smul, add_sub_cancel]
    · right; rw [openSegment_eq_image']; exact ⟨tm, ⟨htm0, h⟩, hm.symm⟩
  · exact (one_le_inv₀ htm0).2 htm1
  · rw [hm, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ htm0.ne', one_smul, add_sub_cancel]

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SeenRayNC
