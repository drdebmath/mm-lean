module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Counting for [Miller2015Tradeoffs] Thm 4.2 (p.15) (hub task #2978 piece)

Stars and bars (vectors `Fin D → ℕ` of sum at most `M` are at most `C(M + D, D)`), and the
pigeonhole over binary advice strings of length at most `L` (fewer than `2^(L+1)`).
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceLower

/-- The multiset of `Fin (D + 1)` encoding a vector `v` with sum at most `M`: `v i` copies of
`i` and the remaining `M - ∑ v` copies of the extra symbol `last D` (stars and bars). -/
def starsBars {D : ℕ} (M : ℕ) (v : Fin D → ℕ) : Multiset (Fin (D + 1)) :=
  (∑ i, Multiset.replicate (v i) (Fin.castSucc i)) +
    Multiset.replicate (M - ∑ i, v i) (Fin.last D)

/-- The stars-and-bars multiset has `M` elements. -/
theorem starsBars_card {D M : ℕ} (v : Fin D → ℕ) (h : ∑ i, v i ≤ M) :
    Multiset.card (starsBars M v) = M := by
  simp only [starsBars, Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
  omega

/-- The multiplicity of `castSucc i` recovers `v i`. -/
theorem starsBars_count {D M : ℕ} (v : Fin D → ℕ) (i : Fin D) :
    Multiset.count (Fin.castSucc i) (starsBars M v) = v i := by
  simp only [starsBars, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate,
    Fin.castSucc_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [(Fin.castSucc_ne_last i).symm]

/-- Stars and bars: a set on which `g` is injective with sums at most `M` has at most
`C(M + D, D)` elements. -/
theorem fibre_card_le {D k M : ℕ} (S : Set (Fin D → Fin k)) (g : (Fin D → Fin k) → Fin D → ℕ)
    (hg : ∀ x ∈ S, ∑ i, g x i ≤ M) (hinj : Set.InjOn g S) :
    S.ncard ≤ Nat.choose (M + D) D := by
  let ψ : S → Sym (Fin (D + 1)) M := fun x =>
    ⟨starsBars M (g x.1), starsBars_card _ (hg x.1 x.2)⟩
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have h1 : starsBars M (g x.1) = starsBars M (g y.1) := congrArg Subtype.val hxy
    have h2 : g x.1 = g y.1 := by
      funext i
      rw [← starsBars_count (M := M) (g x.1) i, ← starsBars_count (M := M) (g y.1) i, h1]
    exact Subtype.ext (hinj x.2 y.2 h2)
  have hc := Nat.card_le_card_of_injective ψ hψ
  rw [Nat.card_eq_fintype_card (α := Sym (Fin (D + 1)) M), Sym.card_sym_eq_choose,
    Fintype.card_fin] at hc
  rw [Nat.card_coe_set_eq] at hc
  have h3 : D + 1 + M - 1 = M + D := by omega
  rw [h3, Nat.choose_symm_add] at hc
  exact hc

/-- Bool lists of length at most `L`. -/
def boolListsUpTo : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 => insert [] ((Finset.univ ×ˢ boolListsUpTo L).image fun p => p.1 :: p.2)

/-- Every list of length at most `L` is in `boolListsUpTo L`. -/
theorem mem_boolListsUpTo : ∀ (L : ℕ) (l : List Bool), l.length ≤ L → l ∈ boolListsUpTo L
  | 0, l, h => by simp_all [boolListsUpTo]
  | L + 1, [], _ => by simp [boolListsUpTo]
  | L + 1, b :: l, h => by
    simp only [boolListsUpTo, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and]
    right
    exact ⟨(b, l), mem_boolListsUpTo L l (by simp at h; omega), rfl⟩

/-- There are fewer than `2^(L+1)` Bool lists of length at most `L`. -/
theorem card_boolListsUpTo : ∀ L : ℕ, (boolListsUpTo L).card + 1 ≤ 2 ^ (L + 1)
  | 0 => by simp [boolListsUpTo]
  | L + 1 => by
    have ih := card_boolListsUpTo L
    have h1 := Finset.card_insert_le ([] : List Bool)
      ((Finset.univ ×ˢ boolListsUpTo L).image fun p : Bool × List Bool => p.1 :: p.2)
    have h2 := Finset.card_image_le (s := Finset.univ ×ˢ boolListsUpTo L)
      (f := fun p : Bool × List Bool => p.1 :: p.2)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h2
    simp only [boolListsUpTo]
    rw [pow_succ]
    omega

/-- Pigeonhole over advice strings: strings of length at most `L` with fibres of at most `N`
elements cover at most `2^(L+1) * N` elements. -/
theorem card_le_of_fibres {α : Type*} [Fintype α] (f : α → List Bool) (L N : ℕ)
    (hlen : ∀ x, (f x).length ≤ L) (hfib : ∀ s, {x | f x = s}.ncard ≤ N) :
    Fintype.card α ≤ 2 ^ (L + 1) * N := by
  classical
  have h1 := Finset.card_le_mul_card_image (f := f) Finset.univ N (by
    intro b _
    have hs : ({x | f x = b} : Set α) = ↑(Finset.univ.filter fun a => f a = b) := by
      ext x; simp
    have := hfib b
    rw [hs, Set.ncard_coe_finset] at this
    exact this)
  have h2 : (Finset.univ.image f) ⊆ boolListsUpTo L := by
    intro s hs
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs
    exact mem_boolListsUpTo L _ (hlen x)
  have h3 := Finset.card_le_card h2
  have h4 := card_boolListsUpTo L
  rw [Finset.card_univ] at h1
  calc Fintype.card α ≤ N * (Finset.univ.image f).card := h1
    _ ≤ N * 2 ^ (L + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ (L + 1) * N := Nat.mul_comm _ _

end MobilityMatters.Survey.TreasureHunt.AdviceLower
