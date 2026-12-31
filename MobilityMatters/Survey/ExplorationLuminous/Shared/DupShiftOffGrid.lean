module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.ArrivalDefs

@[expose] public section

/-! Shared helper for `ArrivalStart.lean` and `ArrivalWallRun.lean` (hub task 7768), which
previously each proved the same lemma under file-local names (`shift_off_grid` and
`wre_shift_off_grid`). -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Assemble.GridEgo

/-- A translation by `N * k` steps along a unit direction leaves the `N × N` grid. -/
theorem shift_off_grid_shared {N : ℕ} (u v : Fin N × Fin N) (e : ℤ × ℤ) (he : mNorm e = 1) (k : ℤ)
    (hk : k ≠ 0) (h : gAx v = gAx u + ((N : ℤ) * k) • e) : False := by
  have h1 : (v.1.val : ℤ) = u.1.val + (N : ℤ) * k * e.1 := by
    have := congrArg Prod.fst h; simpa [gAx, mul_comm, mul_left_comm, mul_assoc] using this
  have h2 : (v.2.val : ℤ) = u.2.val + (N : ℤ) * k * e.2 := by
    have := congrArg Prod.snd h; simpa [gAx, mul_comm, mul_left_comm, mul_assoc] using this
  have hv1 := v.1.isLt; have hu1 := u.1.isLt; have hv2 := v.2.isLt; have hu2 := u.2.isLt
  unfold mNorm at he
  have hk' : 1 ≤ k ∨ k ≤ -1 := by omega
  rcases Int.natAbs_eq e.1 with a | a <;> rcases Int.natAbs_eq e.2 with b | b
  all_goals
    rcases (show (e.1.natAbs = 1 ∧ e.2.natAbs = 0) ∨ (e.1.natAbs = 0 ∧ e.2.natAbs = 1) by omega)
      with ⟨x, y⟩ | ⟨x, y⟩
  all_goals
    rw [x] at a; rw [y] at b; push_cast at a b; rw [a] at h1; rw [b] at h2
    rcases hk' with hk' | hk' <;> nlinarith

end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower
