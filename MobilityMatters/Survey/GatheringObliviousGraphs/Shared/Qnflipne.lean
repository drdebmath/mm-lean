module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Flipping a coordinate moves the word

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] §5.2 p.9 (a move along a coordinate changes the node) | `qnFlipNe` | PROVED |

Shared by the `HypercubeUPath3EndOutHighCOutTAQNbrR…` runs, which each used a private copy of
this proof under the name `qnFlipNe`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnflipne

open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Flipping the coordinate `i` of a word `p` gives a different word. -/
theorem qnFlipNe {d : ℕ} (p : Fin d → Bool) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp] at hi

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnflipne
