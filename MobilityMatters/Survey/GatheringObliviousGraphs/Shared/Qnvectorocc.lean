module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Occupancy of a three-robot configuration

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] §3 p.4 (a view depends on the occupied nodes) | `qnVectorOcc` | PROVED |

Shared by the `HypercubeUPath3EndOutHighCOutTAQNbrR…` runs (`RNear`, `ROutFInBack`, `RStay`),
which each used a private copy of this proof under the name `qnVectorOcc`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnvectorocc

/-- A node `x` is occupied by the configuration `![p, q, r]` exactly when it is one of the
three entries. -/
theorem qnVectorOcc {α : Type*} (p q r x : α) :
    (∃ j : Fin 3, (![p, q, r] : Fin 3 → α) j = x) ↔ p = x ∨ q = x ∨ r = x := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl (by simpa using hj)
    · exact Or.inr (Or.inl (by simpa using hj))
    · exact Or.inr (Or.inr (by simpa using hj))
  · rintro (h | h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnvectorocc
