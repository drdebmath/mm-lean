module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupMlbwSeqNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LcPrev

@[expose] public section

/-!
# Shared helper of the locked Bi- and Uni-aperiodic many-link cases (cleanup #6684)

Source: elementary (clockwise enumeration of a Valid set). The statement was proved separately in
`AsyncManyLinkLockedBiWalkerPair` (`mlbw_other_neighbour`) and `AsyncManyLinkLockedUni`
(`lu_other_neighbour`); those names remain as thin applications.

| Source | Lean name | Status |
| --- | --- | --- |
| elementary (a consecutive point has a unique other neighbour) | `dupmlbw_other_neighbour` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- In a Valid set `S`, if `q` and `p` are consecutive, then `p` has exactly one other neighbour `r`: it is consecutive to `p`, differs from `q`, is not consecutive to `q`, and every point of `S` consecutive to `p` other than `q` equals `r`. -/
theorem dupmlbw_other_neighbour {S : Finset P} (hS : IsValid S) {q p : P}
    (hq : q ∈ S) (hp : p ∈ S) (hqp : Consecutive S q p) :
    ∃ r ∈ S, Consecutive S p r ∧ r ≠ q ∧ ¬ Consecutive S q r ∧
      ∀ z ∈ S, Consecutive S p z → z ≠ q → z = r := by
  have hn := hS.1
  have hs (x : P) (hx : x ∈ S) : cwNext S x ≠ x :=
    dupmlbw_seq_ne hS.2.1 hx (i := 1) (by omega) (by omega)
  have h2 (x : P) (hx : x ∈ S) : cwNext S (cwNext S x) ≠ x :=
    dupmlbw_seq_ne hS.2.1 hx (i := 2) (by omega) (by omega)
  have h3 (x : P) (hx : x ∈ S) : cwNext S (cwNext S (cwNext S x)) ≠ x :=
    dupmlbw_seq_ne hS.2.1 hx (i := 3) (by omega) (by omega)
  rcases hqp.2 with h | h
  · let r := cwNext S p
    have hr : r ∈ S := fc_next_mem hp
    have hrq : r ≠ q := by
      intro he
      apply h2 q hq
      rwa [h]
    refine ⟨r, hr, ⟨(hs p hp).symm, Or.inl rfl⟩, hrq, ?_, ?_⟩
    · rintro ⟨-, he | he⟩
      · rw [h] at he
        exact hs p hp he.symm
      · apply h3 q hq
        rwa [h]
    · intro z hz hzadj hzq
      rcases hzadj.2 with he | he
      · exact he.symm
      · exact (hzq (dupmlbw_next_inj hS.2.1 hz hq (he.trans h.symm))).elim
  · let r := cwSeq S p (S.card - 1)
    have hr : r ∈ S := fc_seq_mem hp _
    have hpr : cwNext S r = p := ucf_lc_prev hS.2.1 hp
    have hrp : r ≠ p := fun he => hs p hp (he ▸ hpr)
    have hrq : r ≠ q := by
      intro he
      apply h2 p hp
      rw [h, ← he, hpr]
    refine ⟨r, hr, ⟨hrp.symm, Or.inr hpr⟩, hrq, ?_, ?_⟩
    · rintro ⟨-, he | he⟩
      · apply h3 p hp
        rw [h, he, hpr]
      · exact hqp.1 (he.symm.trans hpr)
    · intro z hz hzadj hzq
      rcases hzadj.2 with he | he
      · exact (hzq (he.symm.trans h)).elim
      · exact dupmlbw_next_inj hS.2.1 hz hr (he.trans hpr.symm)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
