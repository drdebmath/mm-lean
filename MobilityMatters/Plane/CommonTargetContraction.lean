module

public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# Contraction of non-rigid moves to a common target

For the actual `Plane.stopPoint`, arbitrary stopping parameters are allowed.
If two robots and their common destination belong to a convex set of pairwise
distances at most `D`, a simultaneous non-rigid move reduces their distance to
at most `max (D - δ) 0`. No contraction assumption is imposed on the moves.

Shared geometric lemma → `stopPoint_common_target_contraction` → PROVED.
-/

namespace MobilityMatters.Plane

/-- A non-rigid move reaches a target within the minimum travel distance. -/
theorem stopPoint_eq_target_of_dist_le {p g : P} {τ δ : ℝ}
    (hδ : 0 < δ) (hd : dist p g ≤ δ) : stopPoint p g τ δ = g := by
  unfold stopPoint
  split_ifs with h1 h2 h3
  · rfl
  · have ht : τ < 1 := lt_of_not_ge h1
    have hprod : τ * dist p g < δ := by
      calc
        τ * dist p g ≤ τ * δ := mul_le_mul_of_nonneg_left hd h2.1
        _ < δ := by nlinarith
    exact (not_lt_of_ge h2.2 hprod).elim
  · have heq : dist p g = δ := le_antisymm hd h3.2
    simp [heq, div_self hδ.ne']
  · rfl

/-- The remaining fraction of a move is at most `1 - δ / D` when the
initial distance to the common target is at most `D` and `δ < D`. -/
theorem stopPoint_remaining_fraction {p g : P} (τ : ℝ) {δ D : ℝ}
    (hδ : 0 < δ) (hD : δ < D) (hd : dist p g ≤ D) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 - δ / D ∧
      stopPoint p g τ δ = g + r • (p - g) := by
  have hDp : 0 < D := hδ.trans hD
  have hrho : 0 ≤ 1 - δ / D := by
    have := (div_lt_one hDp).2 hD
    linarith
  unfold stopPoint
  split_ifs with h1 h2 h3
  · exact ⟨0, le_rfl, hrho, by simp⟩
  · have ht : τ < 1 := lt_of_not_ge h1
    have hdiv : δ / D ≤ τ := by
      apply (div_le_iff₀ hDp).2
      nlinarith [mul_le_mul_of_nonneg_left hd h2.1]
    refine ⟨1 - τ, by linarith, by linarith, ?_⟩
    simp only [sub_smul, one_smul, smul_sub]
    abel
  · have hdp : 0 < dist p g := hδ.trans_le h3.2
    have hfrac : δ / dist p g ≤ 1 := (div_le_one hdp).2 h3.2
    have hdiv : δ / D ≤ δ / dist p g :=
      div_le_div_of_nonneg_left hδ.le hdp hd
    refine ⟨1 - δ / dist p g, by linarith, by linarith, ?_⟩
    simp only [sub_smul, one_smul, smul_sub]
    abel
  · exact ⟨0, le_rfl, hrho, by simp⟩

/-- Simultaneous non-rigid moves towards a common point contract any convex
pairwise distance bound by the minimum travel distance, down to zero. -/
theorem stopPoint_common_target_contraction {C : Set P} (hC : Convex ℝ C)
    {p q g : P} (hp : p ∈ C) (hq : q ∈ C) (hg : g ∈ C)
    {D δ : ℝ} (_hD : 0 ≤ D) (hδ : 0 < δ)
    (hbound : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) (τ σ : ℝ) :
    dist (stopPoint p g τ δ) (stopPoint q g σ δ) ≤ max (D - δ) 0 := by
  by_cases hsmall : D ≤ δ
  · rw [stopPoint_eq_target_of_dist_le hδ ((hbound p hp g hg).trans hsmall),
      stopPoint_eq_target_of_dist_le hδ ((hbound q hq g hg).trans hsmall), dist_self]
    exact le_max_right _ _
  have hlarge : δ < D := lt_of_not_ge hsmall
  have hDp : 0 < D := hδ.trans hlarge
  let rho : ℝ := 1 - δ / D
  have hrho : 0 < rho := sub_pos.mpr ((div_lt_one hDp).2 hlarge)
  obtain ⟨r, hr0, hrrho, hr⟩ :=
    stopPoint_remaining_fraction τ hδ hlarge (hbound p hp g hg)
  obtain ⟨s, hs0, hsrho, hs⟩ :=
    stopPoint_remaining_fraction σ hδ hlarge (hbound q hq g hg)
  let u : P := g + (r / rho) • (p - g)
  let v : P := g + (s / rho) • (q - g)
  have hu : u ∈ C := by
    apply hC.add_smul_mem hg (by simpa using hp)
    exact ⟨div_nonneg hr0 hrho.le, (div_le_one hrho).2 hrrho⟩
  have hv : v ∈ C := by
    apply hC.add_smul_mem hg (by simpa using hq)
    exact ⟨div_nonneg hs0 hrho.le, (div_le_one hrho).2 hsrho⟩
  have heq : (g + r • (p - g)) - (g + s • (q - g)) = rho • (u - v) := by
    dsimp only [u, v]
    simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hrho.ne']
    abel
  have hmul : rho * D = D - δ := by
    dsimp only [rho]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hDp.ne']
  rw [hr, hs, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos hrho]
  calc
    rho * ‖u - v‖ ≤ rho * D :=
      mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hbound u hu v hv) hrho.le
    _ = D - δ := hmul
    _ ≤ max (D - δ) 0 := le_max_left _ _


end MobilityMatters.Plane
