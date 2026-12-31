module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Flips of two coordinates of a hypercube word commute

Shared helper of the `HypercubeUPath3…` files (deduplicated from `qf_flip_comm`,
`wStay_flip_comm`, `out_flip_comm`).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.QfFlipComm.flip_comm` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.QfFlipComm

open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Flips of two coordinates commute. -/
theorem flip_comm {d : ℕ} (p : Fin d → Bool) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  simp only [flipR]
  cases p l <;> cases decide (l = i) <;> cases decide (l = j) <;> rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.QfFlipComm
