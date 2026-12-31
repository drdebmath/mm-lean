module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the clockwise angle sum at a mirrored point

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.11 (pp. 66–67) and Theorem 5.4.3
(pp. 74–75): the reflection in an axis reverses clockwise angles, so the angle sum at a point is
fixed by the angle to its mirror image and the number of points past that image.

Cleanup #4970. The identical proof was copied three times (`fst_sum_reflect` in
`AsyncFiveSymTransport`, `sftt_sum_reflect` in `AsyncManyLinkSymFixedTargetTransport`,
`symTransport_sum_reflect` in `AsyncManyLinkSymTransport`); each old name is now the thin
application of `ucf_cw_sum_reflect`. No survey row is stated here.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of Lemma 5.3.11 / Thm 5.4.3 (angle sum at a mirrored point) | `ucf_cw_sum_reflect` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The clockwise angle sum at a mirrored point. If an injective map `f` permutes `S` and reverses
the clockwise angles, `cw c x (f z) = cw c z y` for `z ∈ S`, then twice the sum of the clockwise
angles from `x` to the points of `S` is `|S| · cw c x y` plus `2π` times the number of points `z`
of `S` with `cw c x y < cw c x z`. -/
theorem ucf_cw_sum_reflect (S : Finset P) (c x y : P) (f : P → P)
    (hf : Function.Injective f) (hfS : S.image f = S)
    (hrev : ∀ z ∈ S, cw c x (f z) = cw c z y) :
    2 * (∑ z ∈ S, cw c x z) =
      (S.card : ℝ) * cw c x y +
        ((S.filter fun z => cw c x y < cw c x z).card : ℝ) * (2 * Real.pi) := by
  classical
  have hsum : (∑ z ∈ S, cw c x (f z)) = ∑ z ∈ S, cw c x z := by
    rw [← Finset.sum_image (fun _ _ _ _ h => hf h), hfS]
  calc
    _ = (∑ z ∈ S, cw c x z) + ∑ z ∈ S, cw c x (f z) := by rw [hsum]; ring
    _ = ∑ z ∈ S, (cw c x z + cw c x (f z)) := Finset.sum_add_distrib.symm
    _ = ∑ z ∈ S, (cw c x y + if cw c x y < cw c x z then 2 * Real.pi else 0) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [hrev z hz, ucf_cw_trans c x z y]
      by_cases hlt : cw c x y < cw c x z
      · rw [ite_eq_left hlt, ucf_tm_neg (by linarith [(ucf_cw_mem c x y).1, (ucf_cw_mem c x z).2])
          (sub_neg.mpr hlt)]
        ring
      · rw [ite_eq_right hlt, ucf_tm_nonneg (sub_nonneg.mpr (le_of_not_gt hlt))
          (by linarith [(ucf_cw_mem c x y).2, (ucf_cw_mem c x z).1])]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
