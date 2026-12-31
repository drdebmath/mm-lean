module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses

@[expose] public section

/-!
# Shared fact: the last point of the clockwise sequence precedes the start

Source: elementary (the clockwise sequence `cwSeq S x` closes up after `|S|` steps). The statement
was proved separately in `AsyncCircleLockedCore` (`lc_prev`), `AsyncManyLinkLockedBi` (`mlbo_prev`),
`AsyncManyLinkLockedBiWalkerPair` (`mlbw_prev_spec`) and `AsyncManyLinkLockedUni`
(`lu_prev_spec`); those names remain as one-line applications (cleanup task #6546).

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_lc_prev` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- If `S` is not co-radial and `x ∈ S`, the clockwise successor of `cwSeq S x (S.card - 1)` is
`x`: that point is the clockwise predecessor of `x`. -/
theorem ucf_lc_prev {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    cwNext S (cwSeq S x (S.card - 1)) = x := by
  have h1 : 1 ≤ S.card := Finset.card_pos.2 ⟨x, hx⟩
  rw [← fc_seq_succ, Nat.sub_add_cancel h1, fc_seq_card hC hx]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
