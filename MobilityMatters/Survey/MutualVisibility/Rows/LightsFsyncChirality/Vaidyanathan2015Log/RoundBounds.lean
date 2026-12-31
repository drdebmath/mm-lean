module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Round bounds for the two depletion phases of [Vaidyanathan2015Log] Theorem 11

The arithmetic behind the round counts of the 12-colour opaque FSYNC program (Theorem 11 p. 10):

* Phase 1 (interior robots to the perimeter, §V, Lemmas 1-3, PDF pp. 5-6): every round the
  number `q` of robots on the perimeter grows by at least `min (q / 2) (N - q)`; once it is `N`
  it stays there. `interior_depletion_round_bound` turns that into `q = N` after at most
  `2 * (Nat.log2 N + 1)` rounds.
* Phase 2 (side robots to corners, §VI-IX, PDF pp. 6-10): each insertion halves the number of
  robots left on the side, so `log2 N` insertions of a bounded number of rounds each.

| source | Lean name | status |
| --- | --- | --- |
| [Vaidyanathan2015Log] Lemma 3, PDF p. 6 (perimeter growth `q + min (q/2) (N - q)`) | `interior_depletion_round_bound` | PROVED (arithmetic implication; the growth hypothesis is the Phase-1 obligation) |
| [Vaidyanathan2015Log] §VI-IX, PDF pp. 6-10 (each insertion halves a side) | `side_halving_round_bound` | PROVED (arithmetic implication; the halving hypothesis is the Phase-2 obligation) |
| round total `1 + 2(log2 N+1) + 8(log2 N+1) ≤ 11 log2 N + 11` | `phase_total_round_bound` | PROVED (arithmetic) |
| [Vaidyanathan2015Log] Theorem 11, PDF p. 10, `O(log N)` rounds | — | STATED ONLY (needs the program, task #1741) |

This file states no survey row.  The bound is a round count of the program, not a charge built
into the model.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log

/-- If each round moves at least half as many robots as already lie on the perimeter,
or all remaining robots when fewer remain, every robot is on the perimeter by
`2 * Nat.log2 n + 2` rounds. -/
theorem interior_depletion_round_bound (n : ℕ) (q : ℕ → ℕ)
    (hstart : 2 ≤ q 0) (hle : ∀ t, q t ≤ n)
    (hstep : ∀ t, q t + min (q t / 2) (n - q t) ≤ q (t + 1)) :
    q (2 * (Nat.log2 n + 1)) = n := by
  have hmono : ∀ t, q t ≤ q (t + 1) := fun t =>
    (Nat.le_add_right _ _).trans (hstep t)
  have htwo : ∀ t, 2 ≤ q t := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih => exact ih.trans (hmono t)
  have hprogress (t : ℕ) (hnext : q (t + 1) < n) :
      q t + q t / 2 ≤ q (t + 1) := by
    have hs := hstep t
    have hb := hle t
    have hmin : q t / 2 ≤ n - q t := by
      by_contra! h
      rw [min_eq_right h.le] at hs
      omega
    simpa only [min_eq_left hmin] using hs
  have hpow : ∀ k, q (2 * k) < n → 2 ^ k ≤ q (2 * k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using (show 1 ≤ q 0 by omega)
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      intro hn
      have hmid := lt_of_le_of_lt (hmono (2 * k + 1)) hn
      have hprev := lt_of_le_of_lt (hmono (2 * k)) hmid
      have hp := ih hprev
      have ha := hprogress (2 * k) hmid
      have hb := hprogress (2 * k + 1) hn
      have hc := htwo (2 * k)
      rw [pow_succ]
      omega
  apply le_antisymm (hle _)
  by_contra! hlt
  have hn : n ≠ 0 := by omega
  have hlarge := hpow (Nat.log2 n + 1) hlt
  have hsmall := (Nat.log2_lt hn).mp (Nat.lt_succ_self (Nat.log2 n))
  omega

/-- **Phase 2 halving** ([Vaidyanathan2015Log] §VI-IX, PDF pp. 6-10, arithmetic only): if every
insertion leaves at most half of the robots still on a side, no robot is left on any side after
`Nat.log2 n + 1` insertions. The halving hypothesis is the Phase-2 obligation of the program. -/
theorem side_halving_round_bound (n : ℕ) (m : ℕ → ℕ) (h0 : m 0 ≤ n)
    (hstep : ∀ t, m (t + 1) ≤ m t / 2) : m (Nat.log2 n + 1) = 0 := by
  have hb : ∀ t, m t ≤ n / 2 ^ t := by
    intro t
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      calc m (t + 1) ≤ m t / 2 := hstep t
        _ ≤ n / 2 ^ t / 2 := Nat.div_le_div_right ih
        _ = n / 2 ^ (t + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have := hb (Nat.log2 n + 1)
  rw [Nat.div_eq_of_lt hlt] at this
  omega

/-- **The total** (arithmetic only): one round of Phase 0, at most `2 (log2 n + 1)` rounds of
Phase 1 and at most `8 (log2 n + 1)` rounds of Phase 2 (eight rounds per insertion) fit in
`11 log2 n + 11` rounds, so `C = 11` in the stub's `C * log2 n + C`. -/
theorem phase_total_round_bound (n a b : ℕ) (ha : a ≤ 2 * (Nat.log2 n + 1))
    (hb : b ≤ 8 * (Nat.log2 n + 1)) : 1 + a + b ≤ 11 * Nat.log2 n + 11 := by
  omega

end MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log
