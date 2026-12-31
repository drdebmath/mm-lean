module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-!
# Five robots: even cardinality of the antipodal points

Source: Flocchini2017Uniform, arXiv Theorem 5.4.3 (p. 75), asymmetric case.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3 (p. 75): zero, one or two antipodal pairs among five points on SEC | `five_asym_antipodal_cases` | PROVED |
| helper: a fixed-point-free involution on a finset has even cardinality | `fac_two_dvd` | PROVED |
| helper: the partner of an antipodal point is its antipode | `fac_partner` | PROVED |

Proof. On `antipodalPts A`, `antipode A` is an involution (the partner of `x` is `antipode A x`,
itself antipodal to `x`); it has no fixed point, since a fixed point is the centre, and the centre
is on SEC only if the radius is `0`, which forces `A ⊆ {center A}`, against `A.card = 5`. Hence the
cardinality is even (`Equiv.Perm.two_dvd_card_support`) and at most five.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A fixed-point-free involution of a finset forces an even cardinality. -/
private theorem fac_two_dvd {α : Type*} (B : Finset α) (g : α → α)
    (hmem : ∀ x ∈ B, g x ∈ B) (hinv : ∀ x ∈ B, g (g x) = x) (hfix : ∀ x ∈ B, g x ≠ x) :
    2 ∣ B.card := by
  let f : B → B := fun x => ⟨g x, hmem x x.2⟩
  have hf : Function.Involutive f := fun x => Subtype.ext (hinv x x.2)
  let σ : Equiv.Perm B := Function.Involutive.toPerm f hf
  have hσ : σ ^ 2 = 1 := by
    rw [sq]
    exact Equiv.ext fun x => hf x
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun x => Equiv.Perm.mem_support.2 fun h =>
      hfix x.1 x.2 (congrArg Subtype.val h)
  have := Equiv.Perm.two_dvd_card_support hσ
  rwa [hsupp, Finset.card_univ, Fintype.card_coe] at this

/-- The partner of an antipodal point is its antipode. -/
private theorem fac_partner {A : Finset P} {x y : P} (h : Antipodal A x y) :
    y = antipode A x := by
  have h1 := h.2.2
  unfold antipode
  rw [h1]
  abel

/-- Antipodality is symmetric: if `y` is antipodal to `x` with respect to `A`, then `x` is antipodal to `y`. -/
private theorem fac_symm {A : Finset P} {x y : P} (h : Antipodal A x y) : Antipodal A y x :=
  ⟨h.2.1, h.1, by rw [h.2.2, neg_neg]⟩

/-- The antipode map of `A` is an involution: reflecting `x` through the centre of `A` twice returns `x`. -/
private theorem fac_anti_anti (A : Finset P) (x : P) : antipode A (antipode A x) = x := by
  unfold antipode
  abel

/-- If `A` has five points, all on its SEC, then the SEC radius is nonzero (otherwise `A` would lie in `{center A}`). -/
private theorem fac_rad_ne {A : Finset P} (hcard : A.card = 5)
    (hsec : ∀ x ∈ A, OnSEC A x) : radius A ≠ 0 := by
  intro h0
  have hsub : A ⊆ {center A} := by
    intro x hx
    have h := hsec x hx
    unfold OnSEC at h
    rw [h0, dist_eq_zero] at h
    rw [Finset.mem_singleton]
    exact h
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at this
  omega

/-- Five points on a positive SEC have zero, one, or two antipodal pairs. -/
theorem five_asym_antipodal_cases {A : Finset P} (hcard : A.card = 5) (hA : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) :
    antipodalPts A = ∅ ∨ (antipodalPts A).card = 2 ∨ (antipodalPts A).card = 4 := by
  have hmem : ∀ x ∈ antipodalPts A, antipode A x ∈ antipodalPts A := by
    intro x hx
    obtain ⟨hxA, y, hyA, hxy⟩ := Finset.mem_filter.1 hx
    rw [← fac_partner hxy]
    exact Finset.mem_filter.2 ⟨hyA, x, hxA, fac_symm hxy⟩
  have hfix : ∀ x ∈ antipodalPts A, antipode A x ≠ x := by
    intro x hx hax
    obtain ⟨hxA, -⟩ := Finset.mem_filter.1 hx
    have h1 : x - center A = -(x - center A) := by
      calc x - center A = (center A - (x - center A)) - center A := by
            rw [show center A - (x - center A) = x from hax]
        _ = -(x - center A) := by abel
    have h2 : (2 : ℝ) • (x - center A) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h1]
      exact add_neg_cancel _
    have hv : x - center A = 0 := by
      rcases smul_eq_zero.1 h2 with h | h
      · norm_num at h
      · exact h
    have hxc : x = center A := sub_eq_zero.1 hv
    have hon := hsec x hxA
    unfold OnSEC at hon
    rw [hxc, dist_self] at hon
    exact fac_rad_ne hcard hsec hon.symm
  have h2 := fac_two_dvd (antipodalPts A) (antipode A) hmem
    (fun x _ => fac_anti_anti A x) hfix
  have hle : (antipodalPts A).card ≤ 5 := hcard ▸ Finset.card_filter_le _ _
  obtain ⟨k, hk⟩ := h2
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · left
    exact Finset.card_eq_zero.1 hk
  · right; left; omega
  · right; right; omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
