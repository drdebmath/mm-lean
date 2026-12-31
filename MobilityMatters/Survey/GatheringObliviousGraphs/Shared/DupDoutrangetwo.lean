module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Shared: the occupied words of a configuration `![x, y]` and `![x, y, z]`

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): membership in the range of a two-robot configuration | `range_two` | PROVED |
| helper (no survey claim): membership in the range of a three-robot configuration | `range_three` | PROVED |

One proof of each replaces the copies `dOutRangeTwo`, `dOutRangeThree` of
`HypercubeUPath3EndOutHighCOntoDOut` and `vOut_range_two`, `vOut_range_three` of
`HypercubeUPath3EndOutHighCOntoDOutVOut`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupDoutrangetwo

/-- The occupied words of `![x, y]` are `x` and `y`. -/
theorem range_two {α : Type*} (x y w : α) :
    (∃ r : Fin 2, (![x, y] : Fin 2 → α) r = w) ↔ w = x ∨ w = y := by
  constructor
  · rintro ⟨r, hr⟩
    fin_cases r
    · exact Or.inl hr.symm
    · exact Or.inr hr.symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The occupied words of `![x, y, z]` are `x`, `y` and `z`. -/
theorem range_three {α : Type*} (x y z w : α) :
    (∃ r : Fin 3, (![x, y, z] : Fin 3 → α) r = w) ↔ w = x ∨ w = y ∨ w = z := by
  constructor
  · rintro ⟨r, hr⟩
    fin_cases r
    · exact Or.inl hr.symm
    · exact Or.inr (Or.inl hr.symm)
    · exact Or.inr (Or.inr hr.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupDoutrangetwo
