module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses

@[expose] public section

/-!
# Shared helper: a reflecting frame reverses the clockwise successor

A support lemma for the similarity-invariance proofs of the walker and finish rules of
`Survey/UniformCircleFormation` ([Flocchini2017Uniform] (arXiv version), §4.1 pp. 21-25 and
Remark 4.1.13 p. 26). On a set without co-radial points the clockwise successor `cwNext` is
injective on the set, so a reflecting frame (`det R ≤ 0`) sends the edge `x → y` of the
clockwise order to the edge `F y → F x`, and conversely. It replaces the identical copies
`std_next_refl_iff` (`AsyncCircleStdEquivariant.lean`), `ffe_next_refl_iff`
(`AsyncFiveFinishEquivariant.lean`) and `fiveq_next_refl_iff` (`AsyncFiveWalkerEquivariant.lean`),
together with their auxiliary copies `*_next_iter` and `*_next_inj`. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1, engine support | `ucf_cwSeq_cwNext` | PROVED |
| §4.1, engine support | `ucf_cwNext_injOn` | PROVED |
| §4.1 / Remark 4.1.13, engine support | `ucf_cwNext_refl_iff` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Starting the clockwise sequence one step later shifts its index by one. -/
theorem ucf_cwSeq_cwNext {S : Finset P} (x : P) (n : ℕ) :
    cwSeq S (cwNext S x) n = cwSeq S x (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fc_seq_succ S (cwNext S x) n, ih, ← fc_seq_succ S x (n + 1)]

/-- On a set without co-radial points the clockwise successor is injective on the set. -/
theorem ucf_cwNext_injOn {S : Finset P} (hC : ¬ IsCoRadial S) :
    Set.InjOn (cwNext S) (S : Set P) := by
  intro x hx y hy e
  have hk : S.card - 1 + 1 = S.card := by
    have := Finset.card_pos.2 ⟨x, (Finset.mem_coe.1 hx)⟩
    omega
  have he := congrArg (fun z => cwSeq S z (S.card - 1)) e
  rw [ucf_cwSeq_cwNext, ucf_cwSeq_cwNext, hk, fc_seq_card hC hx, fc_seq_card hC hy] at he
  exact he

/-- A reflecting frame reverses each clockwise successor edge of a set without co-radial points:
`F y` is followed by `F x` in the image exactly when `x` is followed by `y` in `S`. -/
theorem ucf_cwNext_refl_iff (F : Frame) {S : Finset P} (hC : ¬ IsCoRadial S)
    (hd : ¬ 0 < F.R.det) {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    cwNext (S.image F.toLocal) (F.toLocal y) = F.toLocal x ↔ cwNext S x = y := by
  have hS : S.Nonempty := ⟨x, hx⟩
  have h := fc_next_refl F hS hC hd hx
  constructor
  · intro he
    have hnc : ¬ IsCoRadial (S.image F.toLocal) := by rwa [isCoRadial_frame F hS]
    exact frame_injective F (ucf_cwNext_injOn hnc
      (Finset.mem_image_of_mem _ (fc_next_mem hx)) (Finset.mem_image_of_mem _ hy) (h.trans he.symm))
  · intro e
    rwa [e] at h

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
