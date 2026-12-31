module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialInvariant
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

/-!
# preservation under path shrink

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, arXiv Lemma 5.3.5, pp. 59–61, non-rigid progress | `coRadial_shrink_invariant` | PROVED (geometric preservation) |

The old path invariant is preserved when each path becomes a singleton or a residual
segment with the same destination. This result concerns only path geometry.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Residual paths preserve the frozen Co-radial start invariant without a new Look. -/
theorem coRadial_shrink_invariant {n : ℕ} {S : Finset P}
    {x₀ x x' : Fin n → P} {p p' : Fin n → Set P}
    (h : CoRadialPathInvariant S x₀ x p)
    (h₀ : Function.Injective x₀) (hm₀ : ∀ i, x i ∈ p i)
    (hm : ∀ i, x' i ∈ p' i) (hs : ∀ i, p' i ⊆ p i)
    (hr : ∀ i, p' i = {x' i} ∨
      ∃ d, p i = segment ℝ (x i) d ∧ p' i = segment ℝ (x' i) d) :
    CoRadialPathInvariant S x₀ x' p' := by
  have new_mem (i : Fin n) : x' i ∈ p i := hs i (hm i)
  have new_away (i : Fin n) : x' i ≠ center S := h.away i _ (new_mem i)
  have gap_le_pi : minGap S ≤ Real.pi := by
    unfold minGap
    dsimp only
    split
    · rename_i hgap
      have hmem := (Finset.mem_filter.1 (Finset.min'_mem _ hgap)).1
      obtain ⟨⟨a, b⟩, -, hab⟩ := Finset.mem_image.1 hmem
      rw [← hab]
      exact EuclideanGeometry.angle_le_pi a (center S) b
    · exact Real.pi_pos.le
  have original_away (i : Fin n) : x₀ i ≠ center S := by
    intro he
    have ha := h.angle_bound i (x i) (hm₀ i)
    rw [he, theta, EuclideanGeometry.angle_self_left] at ha
    linarith [Real.pi_pos]
  have ray_trans {a b c : P} (hb : b ≠ center S) (hab : CoRadialRay S a b)
      (hbc : CoRadialRay S b c) : CoRadialRay S a c :=
    hab.trans hbc fun hz => (hb (sub_eq_zero.mp hz)).elim
  refine
    { away := fun i q hq => h.away i q (hs i hq)
      bounds := fun i q hq => h.bounds i q (hs i hq)
      exterior := ?_
      anchors := fun i hi q hq => h.anchors i hi q (hs i hq)
      angle_bound := fun i q hq => h.angle_bound i q (hs i hq)
      overlap := fun i j hij q hq z hz => h.overlap i j hij q (hs i hq) z (hs j hz)
      order := fun i j hij hlt q hq hqr z hz hzr =>
        h.order i j hij hlt q (hs i hq) hqr z (hs j hz) hzr
      root_endpoint := ?_
      turn_closest := ?_
      active := ?_ }
  · intro i hi
    have hp := h.exterior i hi
    have he : x' i = x₀ i := by
      simpa only [hp, Set.mem_singleton_iff] using new_mem i
    apply Set.Subset.antisymm
    · simpa only [hp] using hs i
    · exact Set.singleton_subset_iff.mpr (he ▸ hm i)
  · intro i q hq hqr z hz hzr
    have he := h.root_endpoint i q (hs i hq) hqr z (hs i hz) hzr
    rcases hr i with hp' | ⟨d, hp, hp'⟩
    · simpa only [hp', Set.mem_singleton_iff] using hz
    · have hx' : x' i ∈ segment ℝ (x i) d := hp ▸ new_mem i
      have hx : x i ∈ segment ℝ (x' i) d := by
        simpa only [he, hp'] using hz
      -- Both starts lie between the other start and the common destination.
      have h₁ := dist_add_dist_of_mem_segment hx'
      have h₂ := dist_add_dist_of_mem_segment hx
      rw [dist_comm (x' i) (x i)] at h₂
      have hz' : dist (x i) (x' i) = 0 := by linarith
      exact he.trans (dist_eq_zero.mp hz')
  · intro i q hq hqr hir j hij hsame
    have hei : x' i = x i := h.root_endpoint i q (hs i hq) hqr _ (new_mem i) hir
    have hjr := (h.overlap i j hij.symm _ (new_mem i) _ (new_mem j) hsame).2
    have hjold : CoRadialRay S (x₀ j) (x j) := by
      by_contra hn
      have he := h.root_endpoint j _ (hm₀ j) hn _ (new_mem j) hjr
      exact hn (he ▸ hjr)
    have hiold : CoRadialRay S (x₀ i) (x i) := hei ▸ hir
    have hsame' : CoRadialRay S (x' i) (x j) :=
      ray_trans (new_away j) hsame (ray_trans (original_away j) hjr.symm hjold)
    have hold := h.turn_closest i q (hs i hq) hqr hiold j hij (hei ▸ hsame')
    have horig : CoRadialRay S (x₀ i) (x₀ j) :=
      ray_trans (new_away j) (ray_trans (new_away i) hir hsame) hjr.symm
    -- The opposite original order would reverse the old closest comparison.
    have hlt : dist (x₀ i) (center S) < dist (x₀ j) (center S) := by
      rcases lt_trichotomy (dist (x₀ i) (center S)) (dist (x₀ j) (center S)) with hlt | he | hgt
      · exact hlt
      · have he' := horig.eq_of_norm_eq (by simpa only [dist_eq_norm] using he)
        exact (hij (h₀ (sub_left_inj.mp he')).symm).elim
      · have hrev := h.order j i horig.symm hgt _ (hm₀ j) hjold _ (hm₀ i) hiold
        exact (lt_asymm hold hrev).elim
    exact h.order i j horig hlt _ (new_mem i) hir _ (new_mem j) hjr
  · intro i
    rcases h.active i with hold | ⟨ha, hdisk⟩ | ⟨hna, hrad⟩
    · have he : x' i = x i := by
        simpa only [hold, Set.mem_singleton_iff] using new_mem i
      left
      rw [he]
      exact Set.Subset.antisymm (hold ▸ hs i) (Set.singleton_subset_iff.mpr (he ▸ hm i))
    · have hdisk' := (hs i).trans hdisk
      by_cases hin : InInt3 S (x' i)
      · exact Or.inr (Or.inl ⟨Or.inl hin, hdisk'⟩)
      by_cases he : x' i = x i
      · exact Or.inr (Or.inl ⟨he.symm ▸ ha, hdisk'⟩)
      rcases hr i with hp' | ⟨d, hp, hp'⟩
      · exact Or.inl hp'
      have hseg : x' i ∈ segment ℝ (x i) d := hp ▸ new_mem i
      by_cases hd : x' i = d
      · exact Or.inl (by simpa only [← hd, segment_same] using hp')
      have hxd : x i ∈ Metric.closedBall (center S) (radius S / 3) := hdisk (hm₀ i)
      have hdd : d ∈ Metric.closedBall (center S) (radius S / 3) :=
        hdisk (hp.symm ▸ right_mem_segment ℝ (x i) d)
      have hends : x i ≠ d := by
        intro heq
        apply he
        simpa only [← heq, segment_same, Set.mem_singleton_iff] using hseg
      -- A point strictly between distinct endpoints in the disk is interior.
      have hopen := mem_openSegment_of_ne_left_right (Ne.symm he) (Ne.symm hd) hseg
      exact (hin (openSegment_subset_ball_of_ne hxd hdd hends hopen)).elim
    · exact Or.inr (Or.inr ⟨hna, fun q hq => hrad q (hs i hq)⟩)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
