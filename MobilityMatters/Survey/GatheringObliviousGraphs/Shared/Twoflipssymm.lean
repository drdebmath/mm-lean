module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Flipcomm

@[expose] public section

/-!
# Two coordinate flips are a symmetric relation on hypercube words

Documented shared entry point for the repeated private helper `twoFlipsSymm` of the
`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn` and `...WOut` branches (task #5030).
If `p` is obtained from `q` by flipping two distinct coordinates, then `q` is obtained from `p`
by flipping the same two coordinates.  The relation is stated unfolded, so each file's private
`twoFlips` is definitionally this relation.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Twoflipssymm.twoFlipsSymm` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Twoflipssymm

open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Two flips of distinct coordinates are symmetric. -/
theorem twoFlipsSymm {d : ℕ} {p q : Fin d → Bool}
    (h : ∃ i j, i ≠ j ∧ p = flipR (flipR q i) j) :
    ∃ i j, i ≠ j ∧ q = flipR (flipR p i) j := by
  rcases h with ⟨i, j, hij, hp⟩
  refine ⟨i, j, hij, ?_⟩
  rw [hp, Shared.Flipcomm.flipComm (flipR q i) j i, flipR_flipR, flipR_flipR]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Twoflipssymm
