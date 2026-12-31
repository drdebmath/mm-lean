module

public import MobilityMatters.Assemble.ObliviousGraphGathering

@[expose] public section

/-!
# Shared: the view without multiplicity detection is the occupancy indicator

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): `view .none c p o` is the 0/1 occupancy indicator seen from `p` in orientation `o` | `view_none_eq_ite` | PROVED |

Reusable helper for the `FiveFourEsmo*` files of `RingRRUC`. The per-file private copies
`ebto_view`, `efam_view`, `eftf_view` and `efto_view` (stated for `ZMod 5`) are kept as thin
applications of `view_none_eq_ite`, preserving their names and statements. No new survey claim.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoView

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- Without multiplicity detection, the view of a robot on `p` in orientation `o` is `1` at `z`
exactly when some robot stands on `p + sign o * z`. -/
theorem view_none_eq_ite {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (o : Bool) :
    view .none c p o = fun z => if (∃ j, c j = p + sign o * z) then 1 else 0 := by
  funext z
  simp only [view, cap]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have : 0 < count c (p + sign o * z) := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    omega
  · have : count c (p + sign o * z) = 0 := by
      simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_implies]
      intro j hj
      exact h ⟨j, hj⟩
    omega

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoView
