module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Flipping two distinct coordinates does not return to the start

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] §5.2 p.9 (a move along a coordinate changes the node) | `qnFarNe` | PROVED |

Shared by the `HypercubeUPath3EndOutHighCOutTAQNbrR…` runs (`…RNear`, `…ROutFInBack`, `…RStay`),
which each used a private copy of this proof under the name `qnFarNe`; they now apply this lemma.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnfarne

open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Flipping the coordinates `i` then `j ≠ i` of a word `p` gives a word different from `p`. -/
theorem qnFarNe {d : ℕ} (p : Fin d → Bool) {i j : Fin d} (hij : i ≠ j) :
    flipR (flipR p i) j ≠ p := by
  intro h
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp, hij] at hi

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnfarne
