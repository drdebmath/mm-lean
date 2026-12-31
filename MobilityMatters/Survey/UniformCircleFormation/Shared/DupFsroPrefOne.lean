module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Shared sorting helpers of `AsyncCircleRelocationOrder` and `AsyncCircleFinishSectors`

| Source | Lean name | Status |
| --- | --- | --- |
| helper of the sorting argument in Prop. 4.1.20 | `dup_fsro_pref_one`, `dup_fsro_sector_of_pref_dir`, `dup_fsro_rank_lt`, `dup_fsro_seq_surj` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem dup_fsro_pref_one {c a w z : P} (hz : argAt c a ≠ argAt c z) (hzw : cw c z w < cw c z a) :
    cw c a z ≤ cw c a w := by
  have h0 : cw c a z ≠ 0 := fun h => hz (fc_cw_eq_zero h)
  have hpos : 0 < cw c a z := lt_of_le_of_ne (fc_cw_mem c a z).1 (Ne.symm h0)
  by_contra hlt
  rw [not_le] at hlt
  have h1 := (fr_cw_split c a z w).2 hlt
  have h2 := (fr_cw_split c a z a).2 (by rw [fc_cw_self]; exact hpos)
  rw [fc_cw_self] at h2
  have := (fc_cw_mem c a w).1
  linarith

theorem dup_fsro_sector_of_pref_dir {c a : P} {E : Finset P} {p q : P}
    (hp : ∀ e ∈ E, argAt c e ≠ argAt c p) (hpq : cw c a p ≤ cw c a q)
    (hiff : ∀ e ∈ E, (cw c a p < cw c a e ↔ cw c a q < cw c a e)) :
    ∀ e ∈ E, cw c p q < cw c p e := by
  intro e he
  have h1 := (fr_cw_split c a p q).1 hpq
  have hq2 := (fc_cw_mem c a q).2
  have he0 := (fc_cw_mem c a e).1
  rcases lt_trichotomy (cw c a p) (cw c a e) with hlt | hq | hgt
  · have h2 := (fr_cw_split c a p e).1 hlt.le
    have h3 := (hiff e he).1 hlt
    linarith
  · exact absurd (fr_cw_right hq).symm (hp e he)
  · have h2 := (fr_cw_split c a p e).2 hgt
    linarith

theorem dup_fsro_rank_lt {A : Finset P} {c a x y : P} (hx : x ∈ A) (h : cw c a x < cw c a y) :
    (A.filter fun z => cw c a z < cw c a x).card <
      (A.filter fun z => cw c a z < cw c a y).card := by
  have hsub : (A.filter fun z => cw c a z < cw c a x) ⊆
      (A.filter fun z => cw c a z < cw c a y) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  exact ⟨x, Finset.mem_filter.2 ⟨hx, h⟩, fun hm => lt_irrefl _ (Finset.mem_filter.1 hm).2⟩

theorem dup_fsro_seq_surj {A : Finset P} (hC : ¬ IsCoRadial A) {a : P} (ha : a ∈ A) {x : P}
    (hx : x ∈ A) : ∃ i < A.card, cwSeq A a i = x := by
  have hinj : Set.InjOn (cwSeq A a) (Finset.range A.card : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 := fc_seq_rank hC ha i hi
    have h2 := fc_seq_rank hC ha j hj
    rw [hij] at h1
    exact h1.symm.trans h2
  have hsub : (Finset.range A.card).image (cwSeq A a) ⊆ A := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact fc_seq_mem ha i
  have hcard : A.card ≤ ((Finset.range A.card).image (cwSeq A a)).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hx' : x ∈ (Finset.range A.card).image (cwSeq A a) := by
    rw [heq]
    exact hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx'
  exact ⟨i, Finset.mem_range.1 hi, rfl⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
