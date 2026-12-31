module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Occupancy of a two-robot configuration

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] §3 p.4 (a view depends on the occupied nodes) | `qnPairOcc` | PROVED |

Shared by the `HypercubeUPath3EndOutHighCOutTAQNbrR…` runs (`RNear`, `ROutFInBack`, `RStay`),
which each used a private copy of this proof under the name `qnPairOcc`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnpairocc

/-- A node `x` is occupied by the configuration `![p, q]` exactly when it is one of the
two entries. -/
theorem qnPairOcc {α : Type*} (p q x : α) :
    (∃ j : Fin 2, (![p, q] : Fin 2 → α) j = x) ↔ p = x ∨ q = x := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl (by simpa using hj)
    · exact Or.inr (by simpa using hj)
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnpairocc
