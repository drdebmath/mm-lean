module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.LcPrev

@[expose] public section

/-!
# Shared helpers of the locked Bi- and Uni-aperiodic many-link cases (cleanup #6652)

Source: elementary (clockwise enumeration of a non-co-radial set). The two statements were proved
separately in `AsyncManyLinkLockedBiWalkerPair` (`mlbw_seq_ne`, `mlbw_next_inj`) and
`AsyncManyLinkLockedUni` (`lu_seq_ne`, `lu_next_inj`); those names remain as thin applications.

| Source | Lean name | Status |
| --- | --- | --- |
| elementary (iterates of `cwNext` are distinct below `|S|`) | `dupmlbw_seq_ne` | PROVED |
| elementary (`cwNext S` is injective on `S`) | `dupmlbw_next_inj` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- For a set `S` that is not co-radial, a point `x ∈ S` and `0 < i < |S|`, the `i`-th clockwise successor of `x` is different from `x`. -/
theorem dupmlbw_seq_ne {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S)
    {i : ℕ} (hi : 0 < i) (hcard : i < S.card) : cwSeq S x i ≠ x := by
  intro he
  have hr := fc_seq_rank hC hx i hcard
  rw [he, fc_cw_self, Finset.filter_false_of_mem (fun z _ => not_lt_of_ge (fc_cw_mem _ _ _).1),
    Finset.card_empty] at hr
  omega

/-- For a set `S` that is not co-radial, the clockwise successor map `cwNext S` is injective on `S`. -/
theorem dupmlbw_next_inj {S : Finset P} (hC : ¬ IsCoRadial S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) (he : cwNext S x = cwNext S y) : x = y := by
  have hn : S.card - 1 + 1 = S.card := by have := Finset.card_pos.2 ⟨x, hx⟩; omega
  have H := congrArg ((cwNext S)^[S.card - 1]) he
  simp only [← Function.iterate_succ_apply] at H
  change (cwNext S)^[S.card - 1 + 1] x = (cwNext S)^[S.card - 1 + 1] y at H
  rw [hn] at H
  change cwSeq S x S.card = cwSeq S y S.card at H
  simpa only [fc_seq_card hC hx, fc_seq_card hC hy] using H

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
