module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# A permutation of `Fin k` with three prescribed first values

Shared helper (hub task #5108).  For `3 ≤ k` and three distinct `r a b : Fin k` some permutation
sends `0 ↦ r`, `1 ↦ a`, `2 ↦ b` (built from three swaps).  Replaces the proof copies

* `RingRRUC.ota_perm3` (`RingRRUC/FiveTowerMoveSOneSMoveInOneTAway.lean`),
* `RingRRUC.ott_perm3` (`RingRRUC/FiveTowerMoveSOneSMoveInOneTToward.lean`).

No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper, no survey claim | `exists_perm_three_prescribed` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- A permutation with three prescribed first values. -/
theorem exists_perm_three_prescribed {k : ℕ} (h3 : 3 ≤ k) (r a b : Fin k) (hra : r ≠ a)
    (hrb : r ≠ b) (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin k), π ⟨0, by omega⟩ = r ∧ π ⟨1, by omega⟩ = a ∧ π ⟨2, by omega⟩ = b := by
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ r
  have hσ0 : σ ⟨0, by omega⟩ = r := Equiv.swap_apply_left _ _
  have hx0 : σ.symm a ≠ ⟨0, by omega⟩ := by
    intro h
    apply hra
    rw [← hσ0, ← h, Equiv.apply_symm_apply]
  let ρ : Equiv.Perm (Fin k) := (Equiv.swap ⟨1, by omega⟩ (σ.symm a)).trans σ
  have hρ1 : ρ ⟨1, by omega⟩ = a := by
    simp only [ρ, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  have hρ0 : ρ ⟨0, by omega⟩ = r := by
    simp only [ρ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hx0)]
    exact hσ0
  have hy0 : ρ.symm b ≠ ⟨0, by omega⟩ := by
    intro h
    apply hrb
    rw [← hρ0, ← h, Equiv.apply_symm_apply]
  have hy1 : ρ.symm b ≠ ⟨1, by omega⟩ := by
    intro h
    apply hab
    rw [← hρ1, ← h, Equiv.apply_symm_apply]
  refine ⟨(Equiv.swap ⟨2, by omega⟩ (ρ.symm b)).trans ρ, ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h02 (Ne.symm hy0)]
    exact hρ0
  · simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h12 (Ne.symm hy1)]
    exact hρ1
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
