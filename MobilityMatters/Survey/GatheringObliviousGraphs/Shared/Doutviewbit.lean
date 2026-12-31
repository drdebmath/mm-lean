module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Hypercubes, round robin: the view without multiplicity detection is an occupancy bit

| Source | Lean name | Status |
| --- | --- | --- |
| Shared helper of [Cicerone2025Gathering] Corollary 1 p.8 (three-node path files) | `hview_none_bit` | PROVED |

Without multiplicity detection (`.none`) the view at the frame word `z` is `1` if some robot
stands at `hframe p π z` and `0` otherwise.  This one proof replaces the three identical copies
`dOutViewBit`, `vOut_view_bit` and `hview_none'` of `HypercubeUPath3EndOutHighCOntoDOut`,
`HypercubeUPath3EndOutHighCOntoDOutVOut` and `HypercubeUPath3EndOutHighCOutTNTriple`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Doutviewbit

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- Without multiplicity detection the view at the frame word `z` of a robot at `p` is `1` if a
robot stands at `hframe p π z` and `0` otherwise. -/
theorem hview_none_bit {d k : ℕ} (c : Fin k → (Fin d → Bool)) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [this]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Doutviewbit
