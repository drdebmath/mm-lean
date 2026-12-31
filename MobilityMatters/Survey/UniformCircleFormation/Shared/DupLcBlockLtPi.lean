module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLockedGeom
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Shared helper: a block in an open half-plane spans less than `π`

Helper for [Flocchini2017Uniform] §4.1 (Obs. 4.1.15, Prop. 4.1.18); no paper statement of its own.
Hub task #6685: one proof for `AsyncCircleLockedCore` and `AsyncManyLinkLockedBi`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lc_block_lt_pi` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The points `a, …, cwSeq S a m` all in an open half-plane through the centre, with the rest of
`S` beyond them: their clockwise span is less than `π`. -/
theorem ucf_lc_block_lt_pi {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {a : P} (ha : a ∈ S) {m : ℕ} (hm : m < S.card) {d : P}
    (hd : ∀ i ≤ m, 0 < dot d (cwSeq S a i - center S)) :
    cw (center S) a (cwSeq S a m) < Real.pi := by
  have hr := ft_radius_pos hS
  have hC := hS.2.1
  have ha0 : 0 < dot d (a - center S) := hd 0 (Nat.zero_le _)
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp [dot] at ha0
  obtain ⟨x, hx, hxd⟩ := lcl_not_all_pos hS.2.2.1 ⟨a, ha⟩ d
  obtain ⟨j, hj, rfl⟩ := ucf_seq_surj hC ha hx
  have hjm : m < j := by
    by_contra h
    exact absurd (hd j (by omega)) (not_lt.2 hxd)
  have hlt : cw (center S) a (cwSeq S a m) < cw (center S) a (cwSeq S a j) := by
    rw [lct_rank_lt (fc_seq_mem ha m), fc_seq_rank hC ha m hm, fc_seq_rank hC ha j hj]
    exact hjm
  obtain ⟨α, hα0, hα2, harc⟩ := lcl_arc (argAt (center S) a - argAt 0 d)
  have sa := (lcl_sign hr hsec hd0 a ha).1 ha0
  rw [fc_cw_self, harc 0 le_rfl Real.two_pi_pos] at sa
  have mb := fc_cw_mem (center S) a (cwSeq S a m)
  have sb := (lcl_sign hr hsec hd0 a (fc_seq_mem ha m)).1 (hd m le_rfl)
  rw [harc _ mb.1 mb.2] at sb
  have mx := fc_cw_mem (center S) a (cwSeq S a j)
  have sx : ¬ ((α < cw (center S) a (cwSeq S a j) ∧
      cw (center S) a (cwSeq S a j) < α + Real.pi) ∨
      cw (center S) a (cwSeq S a j) < α - Real.pi) := by
    intro h
    exact not_lt.2 hxd ((lcl_sign hr hsec hd0 a (fc_seq_mem ha j)).2 ((harc _ mx.1 mx.2).2 h))
  have hpi := Real.pi_pos
  rcases sa with ⟨h1, -⟩ | h1
  · linarith
  rcases sb with ⟨h2, -⟩ | h2
  · exact absurd (Or.inl ⟨by linarith, by linarith⟩) sx
  · linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
