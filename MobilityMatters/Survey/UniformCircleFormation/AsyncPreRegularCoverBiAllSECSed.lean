module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the smallest enclosing disk (Obs. 4.1.1)

Source: [Flocchini2017Uniform] (arXiv version), §4.1 p. 19 and Obs. 4.1.1. Subtask of #1353.

| Source | Lean name | Status |
| --- | --- | --- |
| Obs. 4.1.1 | `bas_sed` | PROVED |

Proof: `isSED_center` gives the containment. If every point on `SEC` had `⟨p - c, v⟩ < 0`, move
the centre to `c - εv`: points on `SEC` get strictly closer (`2ε⟨p - c, v⟩ + ε²‖v‖² < 0` for
`ε(‖v‖² + 1) ≤ -δ`), and the points strictly inside keep a margin `g` (`ε ≤ g / (2(2R‖v‖ + ‖v‖² + 1))`).
The farthest point from the new centre is then closer than `R`, contradicting minimality.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Obs. 4.1.1: every point of a nonempty finite set lies in `SED`, and the points on `SEC` lie in
no open half-plane bounded by a line through the centre. -/
theorem bas_sed {T : Finset P} (hT : T.Nonempty) :
    (∀ p ∈ T, dist p (center T) ≤ radius T) ∧
    ∀ v : P, ∃ p ∈ T, OnSEC T p ∧ 0 ≤ inner ℝ (p - center T) v := by
  have hSED := isSED_center hT
  refine ⟨hSED.1, fun v => ?_⟩
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  obtain ⟨x0, hx0⟩ := hT
  have hR0 : 0 ≤ radius T := le_trans dist_nonneg (hSED.1 x0 hx0)
  -- the largest value of `⟨p - c, v⟩` on `SEC` is negative
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ : ℝ, δ < 0 ∧
      ∀ x ∈ T, OnSEC T x → inner ℝ (x - center T) v ≤ δ := by
    by_cases hne : (T.filter (OnSEC T)).Nonempty
    · obtain ⟨y, hy, hmax⟩ :=
        Finset.exists_max_image _ (fun x => inner ℝ (x - center T) v) hne
      have hy' := Finset.mem_filter.1 hy
      exact ⟨_, hcon y hy'.1 hy'.2, fun x hx hxs => hmax x (Finset.mem_filter.2 ⟨hx, hxs⟩)⟩
    · exact ⟨-1, by norm_num, fun x hx hxs => absurd ⟨x, Finset.mem_filter.2 ⟨hx, hxs⟩⟩ hne⟩
  -- the points strictly inside keep a margin
  obtain ⟨g, hg, hgb⟩ : ∃ g : ℝ, 0 < g ∧
      ∀ x ∈ T, ¬ OnSEC T x → ‖x - center T‖ ^ 2 ≤ radius T ^ 2 - g := by
    by_cases hne : (T.filter (fun x => ¬ OnSEC T x)).Nonempty
    · obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ (fun x => ‖x - center T‖ ^ 2) hne
      have hy' := Finset.mem_filter.1 hy
      have hylt : ‖y - center T‖ < radius T := by
        rw [← dist_eq_norm]
        exact lt_of_le_of_ne (hSED.1 y hy'.1) hy'.2
      refine ⟨radius T ^ 2 - ‖y - center T‖ ^ 2, by nlinarith [norm_nonneg (y - center T)],
        fun x hx hxs => ?_⟩
      have := hmax x (Finset.mem_filter.2 ⟨hx, hxs⟩)
      linarith
    · exact ⟨1, one_pos, fun x hx hxs => absurd ⟨x, Finset.mem_filter.2 ⟨hx, hxs⟩⟩ hne⟩
  -- the shift
  have hRv : 0 ≤ radius T * ‖v‖ := mul_nonneg hR0 (norm_nonneg v)
  obtain ⟨ε, hεpos, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (‖v‖ ^ 2 + 1) ≤ -δ ∧
      ε * (2 * (2 * radius T * ‖v‖ + ‖v‖ ^ 2 + 1)) ≤ g := by
    have hK1 : 0 < ‖v‖ ^ 2 + 1 := by positivity
    have hL : 0 < 2 * (2 * radius T * ‖v‖ + ‖v‖ ^ 2 + 1) := by
      nlinarith [sq_nonneg ‖v‖]
    refine ⟨min 1 (min (-δ / (‖v‖ ^ 2 + 1)) (g / (2 * (2 * radius T * ‖v‖ + ‖v‖ ^ 2 + 1)))),
      ?_, min_le_left _ _, ?_, ?_⟩
    · exact lt_min one_pos (lt_min (div_pos (by linarith) hK1) (div_pos hg hL))
    · rw [← le_div_iff₀ hK1]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ hL]
      exact (min_le_right _ _).trans (min_le_right _ _)
  have hbound : ∀ x ∈ T, ‖x - (center T - ε • v)‖ ^ 2 < radius T ^ 2 := by
    intro x hx
    have e : x - (center T - ε • v) = (x - center T) + ε • v := by abel
    rw [e, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    by_cases hs : OnSEC T x
    · have hxR : ‖x - center T‖ = radius T := by rw [← dist_eq_norm]; exact hs
      have hi := hδb x hx hs
      have h3 : ε * (ε * (‖v‖ ^ 2 + 1)) ≤ ε * (-δ) := mul_le_mul_of_nonneg_left hε2 hεpos.le
      have h4 : ε * inner ℝ (x - center T) v ≤ ε * δ := mul_le_mul_of_nonneg_left hi hεpos.le
      have h5 : ε * δ < 0 := mul_neg_of_pos_of_neg hεpos hδ
      rw [hxR]
      nlinarith [h3, h4, h5, sq_nonneg ε]
    · have hxg := hgb x hx hs
      have h2 : ‖x - center T‖ ≤ radius T := by rw [← dist_eq_norm]; exact hSED.1 x hx
      have hi : inner ℝ (x - center T) v ≤ radius T * ‖v‖ := by
        have h1 := real_inner_le_norm (x - center T) v
        nlinarith [norm_nonneg v, norm_nonneg (x - center T)]
      have h4 : ε * inner ℝ (x - center T) v ≤ ε * (radius T * ‖v‖) :=
        mul_le_mul_of_nonneg_left hi hεpos.le
      have hεK : ε ^ 2 * ‖v‖ ^ 2 ≤ ε * ‖v‖ ^ 2 := by
        have : ε ^ 2 ≤ ε := by nlinarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      nlinarith [h4, hεK, hε3, hεpos]
  obtain ⟨y, hy, hmax⟩ :=
    Finset.exists_max_image T (fun x => ‖x - (center T - ε • v)‖ ^ 2) ⟨x0, hx0⟩
  have hM := hbound y hy
  have hcov : ∀ x ∈ T, dist x (center T - ε • v) ≤ ‖y - (center T - ε • v)‖ := by
    intro x hx
    rw [dist_eq_norm]
    have := hmax x hx
    nlinarith [norm_nonneg (x - (center T - ε • v)), norm_nonneg (y - (center T - ε • v))]
  have hle := hSED.2 _ _ hcov
  nlinarith [norm_nonneg (y - (center T - ε • v))]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
