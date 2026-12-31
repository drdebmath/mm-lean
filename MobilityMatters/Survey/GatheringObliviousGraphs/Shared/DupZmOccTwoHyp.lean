module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Shared occupancy lemmas for the three-node path on hypercubes (`dup_occ_two`, `dup_occ_three`)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9.  Factored out of
`HypercubeUPath3EndOutHighCOutTFQStayRSideZ{Mid,Out}` (task #6635), which carried identical
private copies (`zm_occ_two = zo_occ_two`, `zm_occ_three = zo_occ_three`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8 (helper) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_occ_two` | PROVED |
| Corollary 1 p.8 (helper) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_occ_three` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- Occupancy of the two-entry vector `![p, q]`: some entry equals `w` if and only if `p = w ∨ q = w`. -/
theorem dup_occ_two {α : Type*} (p q w : α) :
    (∃ j : Fin 2, (![p, q] : Fin 2 → α) j = w) ↔ p = w ∨ q = w := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- Occupancy of the three-entry vector `![p, q, r]`: some entry equals `w` if and only if `p = w ∨ q = w ∨ r = w`. -/
theorem dup_occ_three {α : Type*} (p q r w : α) :
    (∃ j : Fin 3, (![p, q, r] : Fin 3 → α) j = w) ↔ p = w ∨ q = w ∨ r = w := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
