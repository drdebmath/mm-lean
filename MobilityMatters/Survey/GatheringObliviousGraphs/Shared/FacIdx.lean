module

public import Mathlib.Algebra.Group.End
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# Shared helper: the round-robin position of a robot against the sorted group order

| source | Lean name | status |
|---|---|---|
| helper of the five-ring tower rotating runs (hub task 4916; copies `fac_idx`, `fat_idx`, `ftw_idx`) | `Shared.perm_idx_cmp` | PROVED |

If the order `π` sorts the group labels `g` (`g ∘ π` monotone), then at round `t` the robots with a
smaller label than the active robot `π (t % k)` have already acted in the current round, and the
robots with a larger label have not.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- In round `t` of the round-robin order `π` with `g ∘ π` monotone: a robot `j` with smaller label
than the active robot is before position `t % k`, one with a larger label is not. -/
theorem perm_idx_cmp {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (g : Fin k → ℕ)
    (hmono : Monotone (g ∘ π)) (t : ℕ) (j : Fin k) :
    (g j < g (π ⟨t % k, Nat.mod_lt _ hk⟩) → (π.symm j).val < t % k) ∧
    (g (π ⟨t % k, Nat.mod_lt _ hk⟩) < g j → ¬ (π.symm j).val < t % k) := by
  constructor
  · intro h
    by_contra h'
    rw [not_lt] at h'
    have := hmono (Fin.le_iff_val_le_val.mpr h' : (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) ≤ π.symm j)
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    omega
  · intro h h'
    have := hmono (Fin.le_iff_val_le_val.mpr (le_of_lt h') :
      π.symm j ≤ (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k))
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    omega

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
