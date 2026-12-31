module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkMiddleSigma
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMiddleCase3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMiddleCase4
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuomtIsoComp

@[expose] public section

/-!
# Symmetric link: the targets of the intermediate set are those of `A`

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 p. 68 ("S* has the same axis of
symmetry, and the same target set as S ... cf. the proof of Lemma 5.3.11"), Lemma 5.3.11 pp. 66–67,
targets (cases 3–4) pp. 25–26. Subtask of #1034.

Proof (no lock hypothesis). As in `many_link_symmetric_middle_targetMap` (#1058): from the target
map `τA` of `A` and `σ : M → primeSet M` fixing `E(M)` (#1092), `τ' = τA ∘ (σ ∘ mlgRad A)⁻¹` is an
order isomorphism of `primeSet M` onto a regular polygon, and `τ = τ' ∘ σ` sends each
anti-footprint to its walker's target. Target cases 3/4 for `τ'` come from the lock-free versions
`many_link_symmetric_middle_case3_lf` / `_case4_lf` (#1102/#1103), the axis of `primeSet M` from
`many_link_symmetric_middle_axis_of_lf` (#1101). So `τ` is a target map of `M`, and since
`primeSet M` has an axis, `target M = τ` on `M` (`target_eq_of_isTargetMap_axis`, #997).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 68 / Lemma 5.3.11 pp. 66–67 | `many_link_sym_middle_walker_target` | PROVED (standard axioms only) |
| target cases 3/4 of `primeSet M`, lock-free (helper) | `many_link_sym_middle_cases_lf` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Composition of order isomorphisms: if `f` is an order isomorphism `A → M` and `σ` one `M → T`, then `fun x => σ (f x)` is an order isomorphism `A → T`. -/
private theorem mswt_iso_comp {A M T : Finset P} {f σ : P → P} (hf : IsOrderIso A M f)
    (hσ : IsOrderIso M T σ) : IsOrderIso A T (fun x => σ (f x)) :=
  orderIso_comp hf hσ

/-- Inverse of an order isomorphism: if `g` is an order isomorphism `A → T`, then `Function.invFunOn g A` is an order isomorphism `T → A`. -/
private theorem mswt_iso_inv {A T : Finset P} {g : P → P} (hg : IsOrderIso A T g) :
    IsOrderIso T A (Function.invFunOn g (A : Set P)) :=
  orderIso_inv hg

/-- `many_link_symmetric_middle_cases` (#1093) without the lock hypothesis. -/
theorem many_link_sym_middle_cases_lf {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) {g τ' : P → P} {φ : ℝ}
    (hgo : IsOrderIso A (primeSet (manyLinkMiddle A)) g)
    (hgf : ∀ x ∈ A \ stdWalker A, g x = x)
    (hτ' : IsOrderIso (primeSet (manyLinkMiddle A))
      ((Finset.range (manyLinkMiddle A).card).image
        (polyVertex (center (manyLinkMiddle A)) (radius (manyLinkMiddle A)) φ
          (manyLinkMiddle A).card)) τ')
    (hcomp : ∀ x ∈ A, τ' (g x) = target A x) :
    let c := center (manyLinkMiddle A)
    let T := primeSet (manyLinkMiddle A)
    let Tg := (Finset.range (manyLinkMiddle A).card).image
      (polyVertex c (radius (manyLinkMiddle A)) φ (manyLinkMiddle A).card)
    (HasAxis T ∧ (∃ x ∈ T, OnSomeAxis T x) ∧ ∀ x ∈ T, OnSomeAxis T x → τ' x = x) ∨
    (HasAxis T ∧ (¬ ∃ x ∈ T, OnSomeAxis T x) ∧ ∃ v, IsAxis T v ∧
      Tg.image (reflect c v) = Tg ∧ (∀ t ∈ Tg, ¬ OnLine c v t) ∧
      ∀ x ∈ T, (∀ y ∈ T, lineDist c v x ≤ lineDist c v y) →
        τ' x ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u) ∧
        ∀ t ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u),
          dist x (τ' x) ≤ dist x t) := by
  intro c T Tg
  have hT : HasAxis T := by
    obtain ⟨v, hv⟩ := ha
    exact ⟨v, (many_link_symmetric_middle_axis_of_lf hn h hm hg hp ⟨v, hv⟩ hv).2⟩
  by_cases hx : ∃ x ∈ T, OnSomeAxis T x
  · exact Or.inl ⟨hT, hx, many_link_symmetric_middle_case3_lf hn h hm hg hp ha hgo hgf hτ' hcomp hx⟩
  · exact Or.inr ⟨hT, hx, many_link_symmetric_middle_case4_lf hn h hm hg hp ha hgo hgf hτ' hcomp hx⟩

/-- Lemma 5.3.12 (p. 68): for a valid chain link `A → B` with `5 < n`, radial and relocation facts, a principal relocation of `manyLinkMiddle A` and an axis of `A`, each standard walker `w` of `A` has the same target in the intermediate set `manyLinkMiddle A` (at its anti-footprint `antiFoot A w`) as in `A`: `target (manyLinkMiddle A) (antiFoot A w) = target A w`. -/
theorem many_link_sym_middle_walker_target {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) :
    ∀ w ∈ stdWalker A, target (manyLinkMiddle A) (antiFoot A w) = target A w := by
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
  have hgo := mswt_iso_comp hrad_iso hσ
  have hgf : ∀ x ∈ A \ stdWalker A, σ (mlgRad A x) = x := by
    intro x hx
    have hxW := (Finset.mem_sdiff.1 hx).2
    have hm' : mlgRad A x = x := by unfold mlgRad; rw [ite_eq_right hxW]
    rw [hm']
    exact hσE x (by rw [hm.external]; exact hx)
  have hinv := mswt_iso_inv hgo
  have hτ' := mswt_iso_comp hinv hτA'
  have hleft : ∀ x ∈ A, Function.invFunOn (fun x => σ (mlgRad A x)) (A : Set P)
      (σ (mlgRad A x)) = x := fun x hx => hgo.1.invOn_invFunOn.1 hx
  have hcomp : ∀ x ∈ A, τA (Function.invFunOn (fun x => σ (mlgRad A x)) (A : Set P)
      (σ (mlgRad A x))) = target A x := by
    intro x hx
    rw [hleft x hx, htA x hx]
  have hcases := many_link_sym_middle_cases_lf hn h hm hg hp ha hgo hgf hτ' hcomp
  have hτ : IsTargetMap (manyLinkMiddle A)
      (fun x => τA (Function.invFunOn (fun x => σ (mlgRad A x)) (A : Set P) (σ x))) :=
    ⟨σ, φ, fun t => τA (Function.invFunOn (fun x => σ (mlgRad A x)) (A : Set P) t),
      hσ, hσE, hτ', fun x _ => rfl, Or.inr (Or.inr hcases)⟩
  have hTax : HasAxis (primeSet (manyLinkMiddle A)) := by
    obtain ⟨v, hv⟩ := ha
    exact ⟨v, (many_link_symmetric_middle_axis_of_lf hn h hm hg hp ⟨v, hv⟩ hv).2⟩
  have heq := target_eq_of_isTargetMap_axis hm.valid hTax hτ
  intro w hw
  have hmem : antiFoot A w ∈ manyLinkMiddle A :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  rw [heq _ hmem]
  have hmw : mlgRad A w = antiFoot A w := by unfold mlgRad; rw [ite_eq_left hw]
  have := hcomp w (hWSub w hw)
  rw [hmw] at this
  exact this

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
