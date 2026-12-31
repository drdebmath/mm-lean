module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.Order.Group.Nat

@[expose] public section

/-!
# Group order of a round-robin permutation

Shared lemma of the 5-ring tower adversaries (`RingRRUC/FiveTowerAwayStayAllAwayAcross`,
`FiveTowerAwayStayAllHoleAcross`, `FiveTowerMoveAAllHoleAcross`): when the round-robin
order `π` lists the robots group by group (`hπ`), the activation rank of a robot of a
different group from `a` is smaller than that of `a` exactly when its group is smaller.

| source | Lean name | status |
|---|---|---|
| helper of [Navarra2025Oblivious] Thm III.3 (p.5) adversaries | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.group_before` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- Robots of different groups are activated in the order of their groups. -/
theorem group_before {k : ℕ} (g : Fin k → Fin 3) (π : Equiv.Perm (Fin k))
    (hπ : ∀ i j, g (π i) < g (π j) → i < j)
    {j a : Fin k} (hne : g j ≠ g a) :
    (π.symm j).val < (π.symm a).val ↔ g j < g a := by
  have hcmp (i l : Fin k) (h : g i < g l) :
      (π.symm i).val < (π.symm l).val :=
    hπ (π.symm i) (π.symm l) (by simpa only [Equiv.apply_symm_apply] using h)
  constructor
  · intro h
    by_contra hnlt
    have hgt : g a < g j := lt_of_le_of_ne (le_of_not_gt hnlt) hne.symm
    exact (not_lt_of_ge (le_of_lt (hcmp a j hgt))) h
  · exact hcmp j a

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
