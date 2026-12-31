module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# `(2m)² ≤ 12 ⌊m(m-1)/2⌋` for `m ≥ 3`

Shared helper (cleanup task 5102). It replaces the two identical proof copies of
`two_mul_sq_le` in

* `Survey/Dispersion/Rows/Tree.lean` (`RowsTree.two_mul_sq_le`),
* `Survey/Dispersion/TreeRootedDepthLower.lean` (`TreeRootedDepthLower.two_mul_sq_le`).

The old names stay as thin applications of `Shared.TwoMulSqLe.two_mul_sq_le`.

No survey claim.

| Source | Lean name | Status |
|---|---|---|
| `(2m)² ≤ 12 ⌊m(m-1)/2⌋` for `m ≥ 3` (arithmetic for the `Ω(D²)` tree bound) | `Shared.TwoMulSqLe.two_mul_sq_le` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.Shared.TwoMulSqLe

/-- `3 ≤ m` gives `(2m)² ≤ 12 ⌊m(m-1)/2⌋`. -/
theorem two_mul_sq_le (m : ℕ) (hm : 3 ≤ m) : (2 * m) ^ 2 ≤ 12 * (m * (m - 1) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have h1 : (k + 3) * (k + 3 - 1) = (k + 3) * (k + 2) := by congr 1
  rw [h1]
  have hd := Nat.div_add_mod ((k + 3) * (k + 2)) 2
  have hev : (k + 3) * (k + 2) % 2 = 0 := by
    have := Nat.even_mul_succ_self (k + 2)
    rw [Nat.mul_comm] at this
    exact Nat.even_iff.1 this
  nlinarith

end MobilityMatters.Survey.Dispersion.Shared.TwoMulSqLe
