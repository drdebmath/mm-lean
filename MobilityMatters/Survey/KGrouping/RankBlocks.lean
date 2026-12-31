module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ranks and blocks of robots with real coordinates (`k-grouping`)

Shared by `RandomizedSsyncRows.lean` (hub task #6826) and `EqualGroupsPart.lean` (hub task #6837).
Moved from the section `Rank` of `RandomizedSsyncRows.lean` without change; names and namespace are
kept.

The robots have real coordinates `x`; their order is cut into blocks of `m`.  A class of equal
coordinates either lies in one block (`Blk`) or straddles a cut (`Tied`).

| source | Lean name | status |
|---|---|---|
| [Efrima2009Partition] p. 1359, the order-based partition, with ties | `lo`, `up`, `Blk`, `Tied` | DEFINITION |
| a robot is tied or in exactly one block | `tied_or_blk`, `blk_unique` | PROVED |
| p. 1357, the sizes of the subsets, counted on untied robots | `blk_card` | PROVED |
-/

namespace MobilityMatters.Survey.KGrouping.RandomizedSsyncRows

open Finset

noncomputable section

section Rank
open Classical

variable {n : ℕ}

/-- The number of robots strictly before robot `i` (coordinates `x`). -/
def lo (x : Fin n → ℝ) (i : Fin n) : ℕ := (univ.filter fun l => x l < x i).card

/-- The number of robots not after robot `i`. -/
def up (x : Fin n → ℝ) (i : Fin n) : ℕ := (univ.filter fun l => x l ≤ x i).card

/-- Robot `i` is **untied, in block `j`**: whatever the order inside its class of equal coordinates,
its rank lies in `[j m, (j + 1) m)`. -/
def Blk (m : ℕ) (x : Fin n → ℝ) (j : ℕ) (i : Fin n) : Prop :=
  j * m ≤ lo x i ∧ up x i ≤ (j + 1) * m

/-- Robot `i` is **tied**: its class of equal coordinates straddles a multiple of `m`. -/
def Tied (m : ℕ) (x : Fin n → ℝ) (i : Fin n) : Prop := ∃ j, lo x i < j * m ∧ j * m < up x i

theorem lo_lt_up (x : Fin n → ℝ) (i : Fin n) : lo x i < up x i := by
  refine card_lt_card ⟨fun l hl => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hl ⊢; exact hl.le
  · have := h (show i ∈ univ.filter fun l => x l ≤ x i by simp)
    simp at this

theorem lo_mono {x : Fin n → ℝ} {i l : Fin n} (h : x i ≤ x l) : lo x i ≤ lo x l :=
  card_le_card fun r hr => by
    simp only [mem_filter, mem_univ, true_and] at hr ⊢; exact hr.trans_le h

theorem up_mono {x : Fin n → ℝ} {i l : Fin n} (h : x i ≤ x l) : up x i ≤ up x l :=
  card_le_card fun r hr => by
    simp only [mem_filter, mem_univ, true_and] at hr ⊢; exact hr.trans h

theorem up_le (x : Fin n → ℝ) (i : Fin n) : up x i ≤ n := by
  exact (card_le_univ (univ.filter fun l => x l ≤ x i)).trans (Fintype.card_fin n).le

theorem blk_unique {m : ℕ} {x : Fin n → ℝ} {j j' : ℕ} {i : Fin n} (h : Blk m x j i)
    (h' : Blk m x j' i) : j = j' := by
  have h0 := lo_lt_up x i
  have h1 : j * m < (j' + 1) * m := h.1.trans_lt (h0.trans_le h'.2)
  have h2 : j' * m < (j + 1) * m := h'.1.trans_lt (h0.trans_le h.2)
  have := lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
  have := lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
  omega

theorem tied_or_blk {m : ℕ} (hm : 0 < m) (x : Fin n → ℝ) (i : Fin n) :
    Tied m x i ∨ ∃ j, Blk m x j i := by
  by_cases h : up x i ≤ (lo x i / m + 1) * m
  · exact Or.inr ⟨lo x i / m, Nat.div_mul_le_self _ _, h⟩
  · refine Or.inl ⟨lo x i / m + 1, ?_, not_le.1 h⟩
    have := Nat.lt_div_mul_add (a := lo x i) hm
    rw [add_mul, one_mul]; exact this

/-- **Sizes of the blocks**: a set `C` of untied robots has at most `m` robots in a block, and at
least `m` less the number of robots outside `C`. -/
theorem blk_card {K m : ℕ} (hm : 0 < m) (hn : n = K * m) (x : Fin n → ℝ) {j : ℕ} (hj : j < K)
    (C : Finset (Fin n)) (hC : ∀ i ∈ C, ∃ j, Blk m x j i) :
    m - (n - C.card) ≤ (univ.filter (fun i => Blk m x j i) ∩ C).card ∧
      (univ.filter (fun i => Blk m x j i) ∩ C).card ≤ m := by
  constructor
  · set A := univ.filter fun l => up x l ≤ j * m with hA
    set B := univ.filter fun l => lo x l < (j + 1) * m with hB
    have hAc : A.card ≤ j * m := by
      rcases A.eq_empty_or_nonempty with h | h
      · simp [h]
      · obtain ⟨a, ha, hmax⟩ := exists_max_image _ x h
        refine le_trans (card_le_card fun l hl => ?_) (mem_filter.1 ha).2
        simp only [mem_filter, mem_univ, true_and]
        exact hmax l hl
    have hBc : (j + 1) * m ≤ B.card := by
      rcases (univ.filter fun l => ¬ lo x l < (j + 1) * m).eq_empty_or_nonempty with h | h
      · have : B = univ := by
          rw [filter_eq_empty_iff] at h
          rw [hB, filter_eq_self]
          intro l hl; exact not_not.1 (h hl)
        rw [this, card_univ, Fintype.card_fin]
        conv_rhs => rw [hn]
        exact Nat.mul_le_mul_right m hj
      · obtain ⟨a, ha, hmin⟩ := exists_min_image _ x h
        refine (not_lt.1 (mem_filter.1 ha).2).trans (card_le_card fun l hl => ?_)
        simp only [mem_filter, mem_univ, true_and, hB] at hl ⊢
        by_contra hc
        exact absurd hl (not_lt.2 (hmin l (by simpa using hc)))
    have hsub : B \ A ⊆ (univ.filter (fun i => Blk m x j i) ∩ C) ∪ (univ \ C) := by
      intro l hl
      simp only [mem_sdiff, hA, hB, mem_filter, mem_univ, true_and, not_le, mem_union,
        mem_inter] at hl ⊢
      by_cases hlC : l ∈ C
      · left
        refine ⟨?_, hlC⟩
        obtain ⟨j', h'⟩ := hC l hlC
        have h1 := lt_of_mul_lt_mul_right (h'.1.trans_lt hl.1) (Nat.zero_le _)
        have h2 := lt_of_mul_lt_mul_right (hl.2.trans_le h'.2) (Nat.zero_le _)
        obtain rfl : j' = j := by omega
        exact h'
      · exact Or.inr hlC
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := le_card_sdiff A B
    have h3 : (univ \ C).card = n - C.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have h4 : (j + 1) * m = j * m + m := by ring
    omega
  · refine (card_le_card inter_subset_left).trans ?_
    rcases (univ.filter fun i => Blk m x j i).eq_empty_or_nonempty with h | h
    · simp [h]
    · obtain ⟨a, ha, hmin⟩ := exists_min_image _ x h
      obtain ⟨b, hb, hmax⟩ := exists_max_image _ x h
      simp only [mem_filter, mem_univ, true_and] at ha hb hmin hmax
      have h1 : univ.filter (fun i => Blk m x j i) ⊆
          (univ.filter fun l => x l ≤ x b) \ (univ.filter fun l => x l < x a) := by
        intro l hl
        simp only [mem_sdiff, mem_filter, mem_univ, true_and, not_lt] at hl ⊢
        exact ⟨hmax l hl, hmin l hl⟩
      have h2 : (univ.filter fun l => x l < x a) ⊆ (univ.filter fun l => x l ≤ x b) := by
        intro l hl
        simp only [mem_filter, mem_univ, true_and] at hl ⊢
        exact hl.le.trans (hmin b hb)
      refine (card_le_card h1).trans ?_
      rw [card_sdiff_of_subset h2]
      have h3 : (univ.filter fun l => x l ≤ x b).card ≤ (j + 1) * m := hb.2
      have h4 : j * m ≤ (univ.filter fun l => x l < x a).card := ha.1
      have h5 : (j + 1) * m = j * m + m := by ring
      omega

end Rank

end

end MobilityMatters.Survey.KGrouping.RandomizedSsyncRows
