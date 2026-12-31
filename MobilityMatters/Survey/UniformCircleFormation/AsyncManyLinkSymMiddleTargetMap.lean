module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMiddleAxis
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkMiddleSigma
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMiddleCases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuomtIsoComp

@[expose] public section

/-!
# Symmetric unlocked link: a target map of the intermediate set

Source: Flocchini2017Uniform.arxiv.pdf, Lemma 5.3.11 (pp. 66-67), target cases 3-4 (pp. 25-26). Subtask of #1058.

The target map of `A` (on `SEC`, so `primeSet A = A`) is an order isomorphism `τA` onto a regular
polygon. With `σ : M → primeSet M` fixing `E(M)` (#1092) and `g = σ ∘ mlgRad A : A → primeSet M`,
`τ' = τA ∘ g⁻¹` is an order isomorphism onto the same polygon, and `τ = τ' ∘ σ` sends each
anti-footprint to the walker's target. Target cases 3/4 for `τ'` are #1093.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 p. 66 (targets preserved from S to S') | `many_link_symmetric_middle_targetMap` | PROVED (from #1092 `many_link_middle_sigma` and #1093 `many_link_symmetric_middle_cases`, both proved; standard axioms only) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Composition of order isomorphisms: if `f` is an order isomorphism from `A` onto `M` and `σ` one from `M` onto `T`, then `x ↦ σ (f x)` is an order isomorphism from `A` onto `T`. -/
private theorem mlmt_iso_comp {A M T : Finset P} {f σ : P → P} (hf : IsOrderIso A M f)
    (hσ : IsOrderIso M T σ) : IsOrderIso A T (fun x => σ (f x)) :=
  orderIso_comp hf hσ

/-- Inverse of an order isomorphism: if `g` is an order isomorphism from `A` onto `T`, then `Function.invFunOn g A` is an order isomorphism from `T` back onto `A`. -/
private theorem mlmt_iso_inv {A T : Finset P} {g : P → P} (hg : IsOrderIso A T g) :
    IsOrderIso T A (Function.invFunOn g (A : Set P)) :=
  orderIso_inv hg

/-- Lemma 5.3.11 (targets preserved from `S` to `S'`) for a symmetric unlocked link with an axis: for a valid chain link `A → B` with the radial and relocation facts and a principal relocation of the intermediate set `manyLinkMiddle A`, there is a target map `τ` of `manyLinkMiddle A` that sends the anti-footprint of each walker `w` in `stdWalker A` to `target A w`. It is built as `τA ∘ g⁻¹ ∘ σ`, with `σ` from `many_link_middle_sigma` and target cases 3/4 from `many_link_symmetric_middle_cases`. -/
theorem many_link_symmetric_middle_targetMap {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) (hu : ¬ IsLocked A) :
    ∃ τ, IsTargetMap (manyLinkMiddle A) τ ∧
      ∀ w ∈ stdWalker A, τ (antiFoot A w) = target A w := by
  classical
  have hA : IsValid A := h.2.1
  have hon : ∀ x ∈ A, OnSEC A x := h.2.2.1
  have hrad := ft_radius_pos hA
  have hWSub (x : P) (hx : x ∈ stdWalker A) : x ∈ A := (Finset.mem_filter.mp hx).1
  have htarget : ∃ τ, IsTargetMap A τ := by
    by_contra hnone
    obtain ⟨w, hw, hn⟩ := hm.some_unsatisfied
    apply hn
    exact (mlg_foot_self hrad (hon w (hWSub w hw))).trans
      (show target A w = w from dite_eq_right hnone).symm
  have ht : target A = Classical.choose htarget := by
    funext x
    exact dite_eq_left htarget
  obtain ⟨σA, φ, τA, -, hσAE, hτA, hcompA, -⟩ := Classical.choose_spec htarget
  have hext : extPts A = A := Finset.filter_true_of_mem hon
  have hprime : primeSet A = A := by
    have hnr : ¬ IsReady A := by
      rintro ⟨-, R, ⟨f, -, rfl⟩, x, hx, hC⟩
      have hI : intPts A = ∅ :=
        Finset.filter_false_of_mem (fun y hy => not_not.mpr (hon y hy))
      rw [hI, Finset.image_empty] at hC hx
      have hmem : x ∈ analogyClass (extPts A ∪ ∅) x := Finset.mem_filter.mpr ⟨hx, rfl⟩
      rw [← hC] at hmem
      simp at hmem
    unfold primeSet footSet
    rw [ite_eq_right hnr]
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr (fun x hx => mlg_foot_self hrad (hon x hx))
  have hτA' : IsOrderIso A ((Finset.range (manyLinkMiddle A).card).image
      (polyVertex (center (manyLinkMiddle A)) (radius (manyLinkMiddle A)) φ
        (manyLinkMiddle A).card)) τA := by
    rw [hm.center_eq, hm.radius_eq, hm.card_eq]
    have := hτA
    rw [hprime] at this
    exact this
  have htA : ∀ x ∈ A, target A x = τA x := by
    intro x hx
    rw [ht, hcompA x hx, hσAE x (by rw [hext]; exact hx)]
  obtain ⟨σ, hσ, hσE⟩ := many_link_middle_sigma hn h hm hp
  have hrad_iso := mlg_rad_facts hA hon hm
  have hgo := mlmt_iso_comp hrad_iso hσ
  have hgf : ∀ x ∈ A \ stdWalker A, σ (mlgRad A x) = x := by
    intro x hx
    have hxW := (Finset.mem_sdiff.1 hx).2
    have hm' : mlgRad A x = x := by unfold mlgRad; rw [ite_eq_right hxW]
    rw [hm']
    exact hσE x (by rw [hm.external]; exact hx)
  have hinv := mlmt_iso_inv hgo
  have hτ' := mlmt_iso_comp hinv hτA'
  have hleft : ∀ x ∈ A, Function.invFunOn (fun x => σ (mlgRad A x)) (A : Set P)
      (σ (mlgRad A x)) = x := fun x hx => hgo.1.invOn_invFunOn.1 hx
  have hcomp : ∀ x ∈ A, τA (Function.invFunOn (fun x => σ (mlgRad A x)) (A : Set P)
      (σ (mlgRad A x))) = target A x := by
    intro x hx
    rw [hleft x hx, htA x hx]
  have hcases := many_link_symmetric_middle_cases hn h hm hg hp ha hu hgo hgf hτ' hcomp
  refine ⟨fun x => τA (Function.invFunOn (fun x => σ (mlgRad A x)) (A : Set P) (σ x)),
    ⟨σ, φ, fun t => τA (Function.invFunOn (fun x => σ (mlgRad A x)) (A : Set P) t),
      hσ, hσE, hτ', fun x _ => rfl, Or.inr (Or.inr hcases)⟩, ?_⟩
  intro w hw
  have hmw : mlgRad A w = antiFoot A w := by unfold mlgRad; rw [ite_eq_left hw]
  have := hcomp w (hWSub w hw)
  rw [hmw] at this
  exact this

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
