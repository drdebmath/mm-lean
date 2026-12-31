module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared helper: the points on `SEC(S)` fix the smallest enclosing disk

Cleanup #6607: the same proof appeared as `sed_of_ext` in
`AsyncCirclePhaseFinish` and as `coRadial_sed_of_ext` in
`AsyncCircleCoRadialInvariant` (identical statement and proof). Neither file
imports the other, so the proof lives here once; both names remain as thin
applications with their statements unchanged.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1, smallest enclosing disk | `dupCoradial_sed_of_ext` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The points of `S` on `SEC(S)` fix the smallest enclosing disk: a set inside
`SED(S)` that contains them has the same smallest enclosing disk. -/
theorem dupCoradial_sed_of_ext {S T : Finset P} (hS : S.Nonempty) (hT : T.Nonempty)
    (hcov : ∀ x ∈ T, dist x (center S) ≤ radius S) (hE : extPts S ⊆ T) :
    center T = center S ∧ radius T = radius S := by
  classical
  have hSED := isSED_center hS
  have key : IsSED T (center S) (radius S) := by
    refine ⟨hcov, fun c' ρ' hc' => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ z ∈ S, ¬ OnSEC S z → dist z (center S) + δ ≤ radius S := by
      by_cases hI : (intPts S).Nonempty
      · obtain ⟨z0, hz0, hmax⟩ := Finset.exists_max_image (intPts S)
          (fun z => dist z (center S)) hI
        have hz0S : z0 ∈ S := (Finset.mem_filter.1 hz0).1
        have hz0n : ¬ OnSEC S z0 := (Finset.mem_filter.1 hz0).2
        have h1 : dist z0 (center S) ≤ radius S := hSED.1 z0 hz0S
        have h2 : dist z0 (center S) ≠ radius S := hz0n
        have h3 := lt_of_le_of_ne h1 h2
        refine ⟨radius S - dist z0 (center S), by linarith, fun z hz hzn => ?_⟩
        have := hmax z (Finset.mem_filter.2 ⟨hz, hzn⟩)
        linarith
      · exact ⟨1, one_pos, fun z hz hzn => absurd ⟨z, Finset.mem_filter.2 ⟨hz, hzn⟩⟩ hI⟩
    have hd : 0 ≤ dist (center S) c' := dist_nonneg
    set d := dist (center S) c' with hddef
    set ε := δ / (2 * (d + δ)) with hεdef
    have hε : 0 < ε := by positivity
    have hεd : ε * d < δ := by
      rw [hεdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have hε1 : ε ≤ 1 := by
      rw [hεdef, div_le_one (by positivity)]; linarith
    set m : P := center S + ε • (c' - center S) with hm
    have hz : ∀ z : P, dist z m ≤ (1 - ε) * dist z (center S) + ε * dist z c' := by
      intro z
      have e : z - m = (1 - ε) • (z - center S) + ε • (z - c') := by
        rw [hm, sub_smul, one_smul, smul_sub, smul_sub, smul_sub]; abel
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, e]
      calc _ ≤ ‖(1 - ε) • (z - center S)‖ + ‖ε • (z - c')‖ := norm_add_le _ _
        _ = _ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hε.le]
    have hcov' : ∀ z ∈ S, dist z m ≤
        max (radius S - δ + ε * d) ((1 - ε) * radius S + ε * ρ') := by
      intro z hzS
      refine (hz z).trans ?_
      by_cases hon : OnSEC S z
      · have h1 : dist z (center S) = radius S := hon
        have h2 : dist z c' ≤ ρ' := hc' z (hE (Finset.mem_filter.2 ⟨hzS, hon⟩))
        rw [h1]
        refine le_max_of_le_right ?_
        nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]
      · have h1 := hδS z hzS hon
        have h2 : dist z c' ≤ dist z (center S) + d := dist_triangle z (center S) c'
        refine le_max_of_le_left ?_
        nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]
    have hle := hSED.2 m _ hcov'
    have hA : radius S - δ + ε * d < radius S := by linarith
    have hB : (1 - ε) * radius S + ε * ρ' < radius S := by
      nlinarith [mul_pos hε (sub_pos.2 hlt)]
    exact absurd hle (not_le.2 (max_lt hA hB))
  exact isSED_unique (isSED_center hT) key

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
