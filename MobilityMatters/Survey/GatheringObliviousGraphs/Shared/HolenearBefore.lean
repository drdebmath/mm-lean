module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared: group order of a round-robin permutation, for any number of groups

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): if `π` lists the robots group by group, robots of different groups are activated in the order of their groups (`g : Fin k → Fin m`) | `group_before_of_lt` | PROVED |

Reusable helper (hub task 5112) replacing the identical private proofs `holeNear_before`
(`RingRRUC/FiveTowerMoveAAllHoleNear.lean`) and `f1552_group_before`
(`RingRRUC/FiveTowerMoveAAllHoleNearForced.lean`), which are kept as thin applications with
their names and statements. It is the `Fin m` form of `Shared.group_before`
(`Shared/AwaaGroupBefore.lean`, stated for three groups). No new survey claim.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HolenearBefore

/-- Robots of different groups are activated in the order of their groups. -/
theorem group_before_of_lt {k m : ℕ} (g : Fin k → Fin m) (π : Equiv.Perm (Fin k))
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

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HolenearBefore
