module

public import MobilityMatters.Survey.CentralisedTransformations.LadderLower

@[expose] public section

/-!
# Centralised transformations, sliding, parallel time: shared quarter-turn lemmas

Shared by `SlidingParallel.Iso` (`vi_add`, `vi_comp`) and `SlidingParallel.Placement` (`pq_add`, `pq_comp`), which kept identical proofs (hub cleanup task #6644).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (not from the paper) | `dup_rotQ_add`, `dup_rotQ_comp` | PROVED |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- `rotQ k` is additive: `rotQ k (x + y) = rotQ k x + rotQ k y`. Induction on `k`. -/
theorem dup_rotQ_add (k : ℕ) (x y : Cell) : rotQ k (x + y) = rotQ k x + rotQ k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show Problems.rot90 (rotQ k (x + y)) =
      Problems.rot90 (rotQ k x) + Problems.rot90 (rotQ k y)
    rw [ih]
    ext <;> simp [Problems.rot90]
    ring

/-- Quarter turns compose by adding counts: `rotQ a (rotQ b x) = rotQ (a + b) x`. -/
theorem dup_rotQ_comp (a b : ℕ) (x : Cell) : rotQ a (rotQ b x) = rotQ (a + b) x := by
  induction a with
  | zero => simp [rotQ]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show Problems.rot90 (rotQ a (rotQ b x)) = Problems.rot90 (rotQ (a + b) x)
    rw [ih]

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
