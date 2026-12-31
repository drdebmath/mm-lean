module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcThetaInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcSeqMem
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcNextSpec

@[expose] public section

/-!
# Clockwise successor above a point, and the rank of the clockwise sequence

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 (Flocchini2017Uniform): clockwise order on a non-co-radial set | `ucf_next_above`, `ucf_seq_rank` | PROVED |

Shared proofs of `fc_next_above`, `su_next_above` and `fc_seq_rank`, `su_seq_rank`
(the old names are thin applications).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- On a non-co-radial set, above `y` in the clockwise order from `x`, the successor of `y` comes first. -/
theorem ucf_next_above {S : Finset P} (hC : ¬ IsCoRadial S) {x y z : P} (hy : y ∈ S)
    (hz : z ∈ S) (hyz : cw (center S) x y < cw (center S) x z) :
    cw (center S) x y < cw (center S) x (cwNext S y) ∧
      cw (center S) x (cwNext S y) ≤ cw (center S) x z := by
  have hzy : z ≠ y := by rintro rfl; exact lt_irrefl _ hyz
  have he : (S.erase y).Nonempty := ⟨z, Finset.mem_erase.2 ⟨hzy, hz⟩⟩
  obtain ⟨hm, hmin⟩ := ucf_next_spec he
  have hmS := Finset.mem_of_mem_erase hm
  have hmy := Finset.ne_of_mem_erase hm
  have h1 := hmin z (Finset.mem_erase.2 ⟨hzy, hz⟩)
  rw [ucf_cw_trans (center S) x y (cwNext S y), ucf_cw_trans (center S) x y z] at h1
  obtain ⟨a1, a2⟩ := ucf_cw_mem (center S) x y
  obtain ⟨b1, b2⟩ := ucf_cw_mem (center S) x z
  obtain ⟨c1, c2⟩ := ucf_cw_mem (center S) x (cwNext S y)
  rw [ucf_tm_nonneg (d := cw (center S) x z - cw (center S) x y) (by linarith) (by linarith)] at h1
  have hlt : cw (center S) x y < cw (center S) x (cwNext S y) := by
    by_contra hh
    push Not at hh
    have hne : cw (center S) x (cwNext S y) ≠ cw (center S) x y := fun h =>
      hmy (ucf_theta_inj hC hmS hy h)
    have hlt' := lt_of_le_of_ne hh hne
    rw [ucf_tm_neg (by linarith) (by linarith)] at h1
    linarith
  refine ⟨hlt, ?_⟩
  rw [ucf_tm_nonneg (by linarith) (by linarith)] at h1
  linarith

/-- The `i`-th clockwise point from `x` has exactly `i` points before it. -/
theorem ucf_seq_rank {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    ∀ i, i < S.card →
      (S.filter fun z => cw (center S) x z < cw (center S) x (cwSeq S x i)).card = i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _
    show ¬ cw (center S) x z < cw (center S) x x
    have : cw (center S) x x = 0 := by unfold cw; rw [sub_self]; exact ucf_tm_zero
    rw [this]; exact not_lt.2 (ucf_cw_mem _ _ _).1
  | succ i ih =>
    intro hi
    have hr := ih (by omega)
    set y := cwSeq S x i with hydef
    have hy : y ∈ S := ucf_seq_mem hx i
    have e : cwSeq S x (i + 1) = cwNext S y := Function.iterate_succ_apply' _ _ _
    rw [e]
    have hex : ∃ z ∈ S, cw (center S) x y < cw (center S) x z := by
      by_contra hno
      push Not at hno
      have hsub : S.erase y ⊆ S.filter fun z => cw (center S) x z < cw (center S) x y := by
        intro z hz
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_of_mem_erase hz, lt_of_le_of_ne (hno z (Finset.mem_of_mem_erase hz)) ?_⟩
        intro h
        exact Finset.ne_of_mem_erase hz (ucf_theta_inj hC (Finset.mem_of_mem_erase hz) hy h)
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hy, hr] at this
      omega
    obtain ⟨z0, hz0, hyz0⟩ := hex
    have hlt := (ucf_next_above hC hy hz0 hyz0).1
    have heq : (S.filter fun z => cw (center S) x z < cw (center S) x (cwNext S y)) =
        insert y (S.filter fun z => cw (center S) x z < cw (center S) x y) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hz, h⟩
        rcases lt_trichotomy (cw (center S) x z) (cw (center S) x y) with h' | h' | h'
        · exact Or.inr ⟨hz, h'⟩
        · exact Or.inl (ucf_theta_inj hC hz hy h')
        · have := (ucf_next_above hC hy hz h').2
          linarith
      · rintro (rfl | ⟨hz, h⟩)
        · exact ⟨hy, hlt⟩
        · exact ⟨hz, lt_trans h hlt⟩
    rw [heq, Finset.card_insert_of_notMem, hr]
    simp

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
