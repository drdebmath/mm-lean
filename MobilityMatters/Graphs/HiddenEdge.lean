module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-!
# The clique with cyclic ports and the hidden edge: graph facts (hub task #6344)

Moved from `Survey/Rendezvous/Lemmas/HiddenEdge.lean` (#6418; before that from
`Survey/Rendezvous/Rows/HiddenEdgeCover.lean`, #6247), same names and namespace, so that rows of
several families share them. Graph facts only: no model, goal or family import. No survey row
is stated here.

| Source | Lean name | Status |
|---|---|---|
| clique on `d + 1` nodes with cyclic ports | `kn`, `bk`, `kn_bk`, `kn_ne`, `kn_inj`, `exists_port` | PROVED |
| [Pattanayak2026Rendezvous] Lemma 3.1 (PDF p.10): the hidden edge, over `F₂` | `edges`, `tr`, `cnt`, `sum_cnt_le`, `card_edges`, `off`, `card_off`, `exists_signing` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.HiddenEdge

section clique

variable {d : ℕ}

/-- The node `x + p + 1` of the clique on `d + 1` nodes: the neighbour through port `p`. -/
def kn (x : Fin (d + 1)) (p : Fin d) : Fin (d + 1) :=
  ⟨if x.val + p.val + 1 ≤ d then x.val + p.val + 1 else x.val + p.val - d, by
    have := x.isLt; have := p.isLt; split_ifs <;> omega⟩

/-- The port through which an agent enters after taking port `p`. -/
def bk (p : Fin d) : Fin d := ⟨d - 1 - p.val, by have := p.isLt; omega⟩

/-- The reverse port leads back. -/
theorem kn_bk (x : Fin (d + 1)) (p : Fin d) : kn (kn x p) (bk p) = x := by
  have := x.isLt; have := p.isLt
  apply Fin.ext
  simp only [kn, bk]
  split_ifs <;> omega

/-- A port leads to another node. -/
theorem kn_ne (x : Fin (d + 1)) (p : Fin d) : kn x p ≠ x := by
  have := x.isLt; have := p.isLt
  intro h
  have h := congrArg Fin.val h
  simp only [kn] at h
  split_ifs at h <;> omega

/-- Distinct ports lead to distinct nodes. -/
theorem kn_inj (x : Fin (d + 1)) {p q : Fin d} (h : kn x p = kn x q) : p = q := by
  have := x.isLt; have := p.isLt; have := q.isLt
  have h := congrArg Fin.val h
  simp only [kn] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- Every other node is reached by a port. -/
theorem exists_port {x y : Fin (d + 1)} (h : x ≠ y) : ∃ p : Fin d, kn x p = y := by
  have := x.isLt; have := y.isLt
  have hne : x.val ≠ y.val := fun he => h (Fin.ext he)
  by_cases hxy : x.val < y.val
  · refine ⟨⟨y.val - x.val - 1, by omega⟩, Fin.ext ?_⟩
    simp only [kn]; split_ifs <;> omega
  · refine ⟨⟨y.val + d - x.val, by omega⟩, Fin.ext ?_⟩
    simp only [kn]; split_ifs <;> omega

end clique

section hide

variable {q : ℕ}

/-- The edges of the clique. -/
abbrev edges (q : ℕ) : Finset (Sym2 (Fin q)) := (⊤ : SimpleGraph (Fin q)).edgeFinset

/-- The edge that `x` traverses in round `t` (a loop when it stays). -/
def tr (x : ℕ → Fin q) (t : ℕ) : Sym2 (Fin q) := s(x t, x (t + 1))

/-- How often `x` traverses `a` in the first `T` rounds. -/
def cnt (x : ℕ → Fin q) (T : ℕ) (a : Sym2 (Fin q)) : ℕ :=
  ((Finset.range T).filter fun t => tr x t = a).card

/-- In `T` rounds at most `T` edges are traversed, with multiplicity. -/
theorem sum_cnt_le (x : ℕ → Fin q) (T : ℕ) : ∑ a ∈ edges q, cnt x T a ≤ T := by
  unfold cnt
  rw [← Finset.card_biUnion]
  · refine (Finset.card_le_card (t := Finset.range T) ?_).trans (Finset.card_range T).le
    intro t ht
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.1 ht
    exact (Finset.mem_filter.1 ha).1
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro t h1 h2
    exact hab ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)

/-- The clique on `q` nodes has `q (q - 1) / 2` edges. -/
theorem card_edges (q : ℕ) : 2 * (edges q).card = q * (q - 1) := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd

/-- The edges that avoid `u`. -/
def off (u : Fin q) : Finset (Sym2 (Fin q)) := (edges q).filter fun a => u ∉ a

/-- All but `q - 1` edges avoid `u`. -/
theorem card_off (u : Fin q) : (off u).card + (q - 1) = (edges q).card := by
  have h1 : ((edges q).filter fun a => u ∈ a).card = q - 1 := by
    have : ((edges q).filter fun a => u ∈ a) =
        (Finset.univ.erase u).image fun v => s(u, v) := by
      ext a
      induction a with
      | _ a b =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.top_adj, Sym2.mem_iff, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
          and_true, Sym2.eq_iff]
        constructor
        · rintro ⟨hab, rfl | rfl⟩
          · exact ⟨b, hab.symm, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨a, hab, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨hv.symm, Or.inl rfl⟩
          · exact ⟨hv, Or.inr rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b hab => by
      rcases Sym2.eq_iff.1 hab with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  have := Finset.card_filter_add_card_filter_not (s := edges q) (fun a => u ∈ a)
  unfold off; omega

/-- **The hidden edge**: a sequence that traverses `a ∋ u` fewer than `|off u|` times has a
signing, zero on the edges at `u` and not identically zero, for which the sequence is in sheet
`0` whenever it traverses `a`. -/
theorem exists_signing (x : ℕ → Fin q) (T : ℕ) (u : Fin q) (a : Sym2 (Fin q))
    (hcnt : cnt x T a < (off u).card) :
    ∃ σ : Sym2 (Fin q) → ZMod 2, (∀ b, b ∉ off u → σ b = 0) ∧ (∃ b ∈ off u, σ b = 1) ∧
      ∀ t < T, tr x t = a → ∑ r ∈ Finset.range t, σ (tr x r) = 0 := by
  classical
  let Tr := (Finset.range T).filter fun t => tr x t = a
  let L : (off u → ZMod 2) →ₗ[ZMod 2] (Tr → ZMod 2) := LinearMap.pi fun t =>
    ∑ r ∈ Finset.range t.1, if h : tr x r ∈ off u then LinearMap.proj ⟨tr x r, h⟩ else 0
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe]
    exact hcnt
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨fun b => if h : b ∈ off u then s ⟨b, h⟩ else 0, fun b hb => dite_eq_right hb, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 hs0
    refine ⟨b.1, b.2, ?_⟩
    have two : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    show (if h : b.1 ∈ off u then s ⟨b.1, h⟩ else 0) = 1
    rw [dite_eq_left b.2]; exact two _ hb
  · intro t ht hta
    have h1 := congrFun (LinearMap.mem_ker.1 hs)
      ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hta⟩⟩
    simp only [L, LinearMap.pi_apply, LinearMap.sum_apply, Pi.zero_apply] at h1
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h1
    by_cases hr : tr x r ∈ off u <;> simp [hr]

end hide

end MobilityMatters.Survey.Rendezvous.Rows.HiddenEdge
