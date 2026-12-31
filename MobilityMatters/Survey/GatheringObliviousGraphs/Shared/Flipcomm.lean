module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.QfFlipComm

@[expose] public section

/-!
# Flipping two coordinates of a hypercube word commutes

Documented shared entry point for the repeated private helper `flipComm` of the
`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn` and `...WOut` branches
(task #4996). The proof is the existing shared proof `QfFlipComm.flip_comm`; this
module exposes it as `flipComm` without adding another proof copy.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Flipcomm.flipComm` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Flipcomm

open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Flipping the coordinates `i` then `j` of a word `p` equals flipping `j` then `i`:
a thin application of `Shared.QfFlipComm.flip_comm`. -/
theorem flipComm {d : ℕ} (p : Fin d → Bool) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i :=
  Shared.QfFlipComm.flip_comm p i j

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Flipcomm
