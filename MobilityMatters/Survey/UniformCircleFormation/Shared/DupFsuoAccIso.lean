module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Shared: the rank-matching order isomorphism between two non-co-radial sets

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.11 pp. 66–67, Thm 5.4.3 pp. 73–75 (helper) | `ucf_acc_iso` | PROVED |

Replaces the identical proofs `acc_iso` (AsyncManyLinkConcordance), `fsuo_acc_iso`
(AsyncFiveSymUnlockedOrdLanding) and `mslc_acc_iso` (AsyncManyLinkSymLandingCorr), which are now thin
applications.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- For sets `A`, `B` without co-radial points, of equal cardinality, and points `x ∈ A`, `y ∈ B`, the map sending `z` to the `k`-th point of `B` clockwise from `y`, where `k` counts the points of `A` strictly before `z` clockwise from `x`, is a clockwise order isomorphism `A → B`. -/
theorem ucf_acc_iso {A B : Finset P} (hCA : ¬ IsCoRadial A) (hCB : ¬ IsCoRadial B)
    (hcard : B.card = A.card) {x y : P} (hx : x ∈ A) (hy : y ∈ B) :
    IsOrderIso A B (fun z =>
      cwSeq B y ((A.filter fun w => cw (center A) x w < cw (center A) x z).card)) := by
  have hrk : ∀ i < A.card,
      (A.filter fun w => cw (center A) x w < cw (center A) x (cwSeq A x i)).card = i :=
    fun i hi => fc_seq_rank hCA hx i hi
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro z _
    exact fc_seq_mem hy _
  · intro z1 hz1 z2 hz2 h
    obtain ⟨i, hi, rfl⟩ := mlg_seq_surj hCA hx hz1
    obtain ⟨j, hj, rfl⟩ := mlg_seq_surj hCA hx hz2
    have h' : cwSeq B y i = cwSeq B y j := by
      have := h
      simp only [hrk i hi, hrk j hj] at this
      exact this
    have h1 := fc_seq_rank hCB hy i (by omega)
    rw [h', fc_seq_rank hCB hy j (by omega)] at h1
    rw [h1]
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := mlg_seq_surj hCB hy ht
    exact ⟨cwSeq A x i, fc_seq_mem hx i, by simp only [hrk i (by omega)]⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mlg_seq_surj hCA hx hz
    show cwSeq B y ((A.filter fun w => cw (center A) x w <
        cw (center A) x (cwNext A (cwSeq A x i))).card) =
      cwNext B (cwSeq B y ((A.filter fun w => cw (center A) x w <
        cw (center A) x (cwSeq A x i)).card))
    rw [← fc_seq_succ A x i, hrk i hi, ← fc_seq_succ B y i]
    by_cases hlt : i + 1 < A.card
    · rw [hrk (i + 1) hlt]
    · rw [show i + 1 = A.card by omega, fc_seq_card hCA hx]
      have h0 := hrk 0 (by omega)
      change (A.filter fun w => cw (center A) x w < cw (center A) x x).card = 0 at h0
      rw [h0, ← hcard, fc_seq_card hCB hy]
      rfl

/-! ## Targets of a Valid set on its SEC without axes -/

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
