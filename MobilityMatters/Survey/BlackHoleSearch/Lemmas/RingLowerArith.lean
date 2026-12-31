module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Papers.BlackHoleRingLower

@[expose] public section

/-!
# Black hole search: the glue of the ring lower bound (hub task 457)

A lemma file of the family: it proves no generated row.  It holds the one copy of the two facts
that `GeneratedRingLower.lean` (async-ring) and `GeneratedMapLower.lean` (async-map, hub task 339)
use to turn [Dobrev2007Ring] Theorem 1 (`Papers.BlackHoleRingLower.lower_bound`, p.72) into an
`Ω(n log n)` bound over a generated model.

| source | Lean name | status |
|---|---|---|
| (glue, no survey row) the papers' count of moves is the assembler's (engine finding E6) | `mv_eq_movesBefore` | PROVED |
| (glue, no survey row) `n log₂ n ≤ 64 ⌊n/4⌋ (⌊log₂ ⌊n/4⌋⌋ − 1) + 64` for `n ≥ 64` | `arith` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.RingLowerArith

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole

/-- The papers' count of moves (`BlackHoleRingLower.mv`) is the assembler's
(`Assemble.BlackHole.movesBefore`). -/
theorem mv_eq_movesBefore {V : Type*} {D k : ℕ} {S W : Type*} (N : Net V D) (b h : V)
    (P : Protocol S W D) (σ : ℕ → Fin k × Bool) :
    ∀ T, Papers.BlackHoleRingLower.mv N b h P σ T = movesBefore N b h P σ T
  | 0 => by simp [Papers.BlackHoleRingLower.mv, movesBefore]
  | T + 1 => by
    classical
    rw [Papers.BlackHoleRingLower.mv, mv_eq_movesBefore N b h P σ T]
    unfold movesBefore
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hm : IsMove (run N b h P σ T) (run N b h P σ (T + 1)) (σ T).1
    · have hm' : Papers.BlackHoleRingLower.IsMove (run N b h P σ T) (run N b h P σ (T + 1))
          (σ T).1 := hm
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm'), ite_eq_left_of_eq_true _ _ (eq_true hm),
        Finset.card_insert_of_notMem (by simp)]
    · have hm' : ¬ Papers.BlackHoleRingLower.IsMove (run N b h P σ T)
          (run N b h P σ (T + 1)) (σ T).1 := hm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hm'), ite_eq_right_of_eq_false _ _ (eq_false hm),
        Nat.add_zero]

/-- The arithmetic of the bound: `n log₂ n ≤ 64 ⌊n/4⌋ (⌊log₂ ⌊n/4⌋⌋ − 1) + 64` for `n ≥ 64`. -/
lemma arith (n : ℕ) (hn : 64 ≤ n) :
    n * Nat.log2 n ≤ 64 * ((n / 4) * (Nat.log 2 (n / 4) - 1)) + 64 := by
  rw [Nat.log2_eq_log_two]
  have h4 : Nat.log 2 (n / 4) = Nat.log 2 n - 2 := by
    rw [show n / 4 = n / 2 / 2 by omega, Nat.log_div_base, Nat.log_div_base]; omega
  have hL : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  rw [h4]
  obtain ⟨x, hx⟩ : ∃ x, Nat.log 2 n = x + 6 := ⟨Nat.log 2 n - 6, by omega⟩
  rw [hx, show x + 6 - 2 - 1 = x + 3 by omega]
  obtain ⟨q, hq⟩ : ∃ q, q = n / 4 := ⟨_, rfl⟩
  rw [← hq]
  have hq1 : n ≤ 4 * q + 3 := by omega
  have hq2 : 16 ≤ q := by omega
  have := Nat.mul_le_mul_right (x + 6) hq1
  nlinarith

end MobilityMatters.Survey.BlackHoleSearch.RingLowerArith
