module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Flipping two coordinates commutes

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] §5.2 p.9 (moves along two coordinates commute) | `qnFlipComm` | PROVED |

Shared by the `HypercubeUPath3EndOutHighCOutTAQNbrR…` runs, which each used a private copy of
this proof under the name `qnFlipComm`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnflipcomm

open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Flipping the coordinates `i` then `j` of a word `p` equals flipping `j` then `i`. -/
theorem qnFlipComm {d : ℕ} (p : Fin d → Bool) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  cases hp : p l <;> by_cases hi : l = i <;> by_cases hj : l = j <;>
    simp [flipR, hp, hi, hj]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnflipcomm
