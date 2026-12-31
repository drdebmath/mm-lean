module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers09

@[expose] public section

/-!
# Hypercubes, round robin: the move of a cube automorphism's image

Shared helper for the three-node-path files `HypercubeUPath3EndOutQ3`,
`HypercubeUPath3EndOutHighCOutTNCycle` and `HypercubeUPath3EndOutHighCOutTFQOutRCentreBX`
(source: [Cicerone2025Gathering] Corollary 1 p.8).

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper) | `hdest_map` | PROVED |

Import closure: `Models.HypercubeRr` and `Shared/Helpers09.lean` (which imports only the former).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcHdestMap

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **The move of the image is the image of the move**: under the cube automorphism
`z ↦ y ⊕ σ z` the destination in the frame `σ * π` of the image of `p` is the image of the
destination in the frame `π` of `p`. -/
theorem hdest_map {d : ℕ} (y p : Fin d → Bool) (σ π : Equiv.Perm (Fin d))
    (a : Option (Fin d)) : hdest (hframe y σ p) (σ * π) a = hframe y σ (hdest p π a) := by
  cases a with
  | none => rfl
  | some j => exact Helpers09.hframe_comp y p σ π (unitW j)

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcHdestMap
