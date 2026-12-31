module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMeanCases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FstSumReflect

@[expose] public section

/-!
# Symmetric target transport across a fixed reflection pair

Source: Flocchini2017Uniform.arxiv.pdf, Target cases 3–4 pp. 25–26 and Lemma 5.3.11 pp. 66–68. Subtask of #1075.

`A` and `T` lie on one circle and share the axis `v`; the order isomorphism `f` fixes `e` and its
mirror image `e'`. Twice the clockwise angle sum at `e` is `n·cw(e,e') + 2π·#{z past e'}`
(the reflection reverses angles), and the count is preserved by `mlg_count_eq`. So the
mean-angle polygons (`symMeanTarget`) of `A` and `T` coincide at `e`, `f` transports them, and
both are the target maps (`symMeanTarget_isTargetMap`, `target_eq_of_isTargetMap_axis`).

| Source | Lean name | Status |
| --- | --- | --- |
| Target cases 3–4 pp. 25–26 and Lemma 5.3.11 pp. 66–68 | `symmetric_target_transport_of_fixed_reflection_pair` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Angle-sum identity: if the injective map `f` permutes the finite set `S` and satisfies `cw c x (f z) = cw c z y` for all `z ∈ S` (a reversal of clockwise angles), then twice the sum of `cw c x z` over `S` equals `|S|·cw c x y` plus `2π` times the number of `z ∈ S` with `cw c x y < cw c x z`. Thin application of the shared `ucf_cw_sum_reflect` (`Shared/FstSumReflect.lean`). -/
private theorem sftt_sum_reflect (S : Finset P) (c x y : P) (f : P → P)
    (hf : Function.Injective f) (hfS : S.image f = S)
    (hrev : ∀ z ∈ S, cw c x (f z) = cw c z y) :
    2 * (∑ z ∈ S, cw c x z) =
      (S.card : ℝ) * cw c x y +
        ((S.filter fun z => cw c x y < cw c x z).card : ℝ) * (2 * Real.pi) :=
  ucf_cw_sum_reflect S c x y f hf hfS hrev

/-- Symmetric target transport: let `A` and `T` be valid sets on their smallest enclosing circles, with the same centre and radius, sharing the axis `v`, and let `f` be an order isomorphism from `A` to `T` fixing `e ∈ A` and its mirror image across `v`. Then `target T (f x) = target A x` for every `x ∈ A`. -/
theorem symmetric_target_transport_of_fixed_reflection_pair {A T : Finset P} {f : P → P}
    (hAv : IsValid A) (hTv : IsValid T)
    (honA : ∀ x ∈ A, OnSEC A x) (honT : ∀ x ∈ T, OnSEC T x)
    (hc : center T = center A) (hr : radius T = radius A) (hf : IsOrderIso A T f)
    {v e : P} (ha : IsAxis A v) (ht : IsAxis T v)
    (he : e ∈ A) (hefix : f e = e)
    (hmirror : f (reflect (center A) v e) = reflect (center A) v e) :
    ∀ x ∈ A, target T (f x) = target A x := by
  classical
  have hs : dot v v ≠ 0 := by rw [← inner_eq_dot]; exact inner_self_ne_zero.2 ha.1
  let c := center A
  let F := mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl)
  have hF : F.toLocal = reflect c v := funext (mlgRef_reflect hs)
  have hFA : A.image F.toLocal = A := by rw [hF]; exact ha.2
  have hFT : T.image F.toLocal = T := by
    rw [hF]
    have h2 := ht.2
    rw [hc] at h2
    exact h2
  let y := F.toLocal e
  have hyA : y ∈ A := by rw [← hFA]; exact Finset.mem_image_of_mem _ he
  have hfy : f y = y := by
    change f (F.toLocal e) = F.toLocal e
    rw [hF]; exact hmirror
  have hcard : T.card = A.card :=
    (Finset.card_nbij f hf.1.mapsTo hf.1.injOn hf.1.surjOn).symm
  have heT : e ∈ T := by
    have h := hf.1.mapsTo he
    rw [Finset.mem_coe, hefix] at h
    exact h
  have hyT : y ∈ T := by
    have h := hf.1.mapsTo hyA
    rw [Finset.mem_coe, hfy] at h
    exact h
  have hcounts := mlg_count_eq hf hAv.2.1 hTv.2.1 hcard he hyA hefix hfy
  rw [hc] at hcounts
  have hfilter :
      (T.filter fun z => cw c e y < cw c e z).card =
        (A.filter fun z => cw c e y < cw c e z).card := by
    have hA := Finset.card_filter_add_card_filter_not (s := A) (fun z => cw c e z ≤ cw c e y)
    have hB := Finset.card_filter_add_card_filter_not (s := T) (fun z => cw c e z ≤ cw c e y)
    simp only [not_le] at hA hB
    change (T.filter fun z => cw c e z ≤ cw c e y).card =
      (A.filter fun z => cw c e z ≤ cw c e y).card at hcounts
    omega
  have hFc : F.toLocal c = c := mlgFrame_center _ _ _
  have hFy : F.toLocal y = e := by
    change F.toLocal (F.toLocal e) = e
    rw [hF, ucf_reflect_reflect _ _ _ hs]
  have hsum (S : Finset P) (hS : IsValid S) (hSon : ∀ z ∈ S, OnSEC S z)
      (hcS : center S = c) (hFS : S.image F.toLocal = S) (hyS : y ∈ S) :
      2 * (∑ z ∈ S, cw c e z) =
        (S.card : ℝ) * cw c e y +
          ((S.filter fun z => cw c e y < cw c e z).card : ℝ) * (2 * Real.pi) := by
    have hne : ∀ z ∈ S, z ≠ c := by
      intro z hz h0
      have h := hSon z hz
      unfold OnSEC at h
      rw [hcS, h0, dist_self] at h
      exact (ft_radius_pos hS).ne' h.symm
    apply sftt_sum_reflect S c e y F.toLocal (frame_injective F) hFS
    intro z hz
    have h := frame_cw F c y z (hne y hyS) (hne z hz)
    have hFd : ¬ 0 < F.R.det := mlgRef_det hs rfl
    rw [hFc, hFy, ite_eq_right hFd] at h
    exact h
  have hsA := hsum A hAv honA rfl hFA hyA
  have hsT := hsum T hTv honT hc hFT hyT
  rw [hcard, hfilter] at hsT
  have hsumEq : (∑ z ∈ T, cw (center T) e z) = ∑ z ∈ A, cw (center A) e z := by
    rw [hc]; linarith
  have hphase : symMeanPhase T e = symMeanPhase A e := by
    unfold symMeanPhase
    rw [hsumEq, hc, hcard]
  have hAord := symMeanTarget_order hAv honA he
  have hTord := symMeanTarget_order hTv honT heT
  rw [hphase, hc, hr, hcard] at hTord
  have hAnchor : symMeanTarget T e = symMeanTarget A e := by
    unfold symMeanTarget
    rw [hphase, hc, hr, hcard]
  have hAgree : ∀ z ∈ A, symMeanTarget T (f z) = symMeanTarget A z := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := mlg_seq_surj hAv.2.1 he hz
    rw [mlg_seq_iso hf he, hefix, mlg_seq_iso hTord heT, mlg_seq_iso hAord he, hAnchor]
  have hAx : HasAxis A := ⟨v, ha⟩
  have hTx : HasAxis T := ⟨v, ht⟩
  have hchA : ∀ z ∈ A, target A z = symMeanTarget A z :=
    target_eq_of_isTargetMap_axis hAv (by rw [primeSet_eq_of_onSEC hAv honA]; exact hAx)
      (symMeanTarget_isTargetMap hAv honA hAx)
  have hchT : ∀ z ∈ T, target T z = symMeanTarget T z :=
    target_eq_of_isTargetMap_axis hTv (by rw [primeSet_eq_of_onSEC hTv honT]; exact hTx)
      (symMeanTarget_isTargetMap hTv honT hTx)
  intro x hx
  rw [hchT (f x) (hf.1.mapsTo hx), hAgree x hx, hchA x hx]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
