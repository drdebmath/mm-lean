module

public import MobilityMatters.Assemble.ObliviousHypercubeGathering
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# A move along a coordinate lands on the flipped word

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] §5.2 p.9 (a robot moving along the frame coordinate `i` reaches the neighbour along `π i`) | `qnDestSome` | PROVED |

Shared by the `HypercubeUPath3EndOutHighCOutTAQNbrR…` runs (`…RNear`, `…ROutFInBack`, `…RStay`),
which each used a private copy of this proof under the name `qnDestSome`; they now apply this lemma.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qndestsome

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A robot at `p` with frame `π` that answers the coordinate `i` moves to `p` with the
coordinate `π i` flipped. -/
theorem qnDestSome {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext l
  simp [hdest, hframe, unitW, flipR, Equiv.symm_apply_eq]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qndestsome
