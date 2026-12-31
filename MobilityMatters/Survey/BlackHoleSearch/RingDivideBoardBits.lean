module

public import MobilityMatters.Assemble.BlackHole.BoundedWhiteboards
public import MobilityMatters.Survey.BlackHoleSearch.GeneratedRingDivide

@[expose] public section

/-!
# Whiteboard storage for DIVIDE

Dobrev2007Ring §2.1 (p. 69) bounds the storage at each node by `O(log n)`. In Algorithm 1,
step 4 (p. 76), the message at the frontier records the new assignment. In the Lean protocol,
the frontier invariant bounds the quota in each message and the link marks take values in
`{0, 1, 2}`. Two levels of natural-number pairing give an explicit bit bound for the board
actually used by the generated ring algorithm. The proof covers all port labellings and every
instant of every schedule.

| Source | Lean name | Status |
|---|---|---|
| Dobrev2007Ring §2.1, p. 69 and Algorithm 1, step 4, p. 76 | `divide_whiteboard_bits` | PROVED |
| Dobrev2007Ring Theorem 2, p. 76 with the board bound of §2.1 | `result_async_ring_divide_bounded` | PROVED for DIVIDE, CONDITIONAL survey credit pending generated `bits` wiring |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.RingDivideBoardBits

open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Assemble.BlackHole.BoundedWhiteboards
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleRingDivide
open MobilityMatters.Papers.BlackHoleRingTwoAgents (codeConfig ringL run_code)
open MobilityMatters.Survey.BlackHoleSearch.GeneratedRingDivide
  (divideAlgo divideAlgo_solves divideAlgo_cost)
open MobilityMatters.Survey.BlackHoleSearch.Models (axes_async_ring)

/-- If `a` and `b` are both below `2 ^ bits`, their Cantor pairing `Nat.pair a b` is below `2 ^ (2 * bits)`: pairing doubles the bit width. Used at two pairing levels (three calls) in `board_code_lt`. -/
private theorem pair_fits_double {a b bits : ℕ} (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) :
    Nat.pair a b < 2 ^ (2 * bits) := by
  calc
    Nat.pair a b < (max a b + 1) ^ 2 := Nat.pair_lt_max_add_one_sq a b
    _ ≤ (2 ^ bits) ^ 2 := Nat.pow_le_pow_left (max_lt ha hb) 2
    _ = 2 ^ (2 * bits) := by rw [← pow_mul, mul_comm]

/-- In a frontier invariant `Glob n R A G q B`, the message value `G i` of each robot `i` is at most `n + 1`. The case `2 ≤ G i` uses the quota sum `glob.hsum i`; otherwise `G i ≤ 1`. Used in `board_code_lt`. -/
private theorem message_le {n : ℕ} {R A G q B : Fin 2 → ℕ} (glob : Glob n R A G q B)
    (i : Fin 2) : G i ≤ n + 1 := by
  have hquota := glob.hsum i
  by_cases hg : 2 ≤ G i
  · have hne : G i ≠ 1 := by omega
    have heq : eqv (G i) (q i) (R i) = G i - 2 := by simp [eqv, hne, quota, hg]
    rw [heq] at hquota
    have hle : G i - 2 ≤ n - 1 := by
      rw [← hquota]
      exact Nat.le_add_right _ _
    calc
      G i = (G i - 2) + 2 := (Nat.sub_add_cancel hg).symm
      _ ≤ (n - 1) + 2 := Nat.add_le_add_right hle 2
      _ ≤ n + 1 := by
        have hpos : 1 ≤ n - 1 := by
          rw [← glob.hsum i]
          exact (glob.hq1 i).trans (Nat.le_add_right _ _)
        omega
  · omega

/-- Under the run invariant `Inv hn lab h b c` (ring size `n ≥ 3`), the code `encW` of the whiteboard at any node `v` is below `2 ^ (8 * Nat.log2 n + 8)`. Link marks are at most `2` and messages at most `n + 1` (`message_le`); each fits in `Nat.log2 n + 2` bits, and two levels of `pair_fits_double` give the bound. Used in `divide_whiteboard_bits`. -/
private theorem board_code_lt {n : ℕ} (hn : 3 ≤ n) {lab : ZMod n → Fin 2} {h b : ZMod n}
    {c : Cfg n} (inv : Inv hn lab h b c) (v : ZMod n) :
    encW (c.board v) < 2 ^ (8 * Nat.log2 n + 8) := by
  have hmark (i : Fin 2) : (c.board v).mark i ≤ 2 := by
    have hfront := inv.glob.hA i
    rw [inv.board]
    simp only [boardOf]
    split_ifs <;> omega
  have hmsg (i : Fin 2) : (c.board v).msg i ≤ n + 1 := by
    have hfront := message_le inv.glob i
    rw [inv.board]
    simp only [boardOf]
    split_ifs <;> omega
  have hnlog : n < 2 ^ (Nat.log2 n + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) n
  have hpos : 0 < 2 ^ (Nat.log2 n + 1) := by positivity
  have hsmall : n + 1 < 2 ^ (Nat.log2 n + 2) := by
    rw [show Nat.log2 n + 2 = (Nat.log2 n + 1) + 1 by omega, pow_succ]
    omega
  have hmarkFits (i : Fin 2) : (c.board v).mark i < 2 ^ (Nat.log2 n + 2) :=
    lt_of_le_of_lt ((hmark i).trans (by omega)) hsmall
  have hmsgFits (i : Fin 2) : (c.board v).msg i < 2 ^ (Nat.log2 n + 2) :=
    lt_of_le_of_lt (hmsg i) hsmall
  calc
    encW (c.board v) < 2 ^ (2 * (2 * (Nat.log2 n + 2))) :=
      pair_fits_double (pair_fits_double (hmarkFits 0) (hmarkFits 1))
        (pair_fits_double (hmsgFits 0) (hmsgFits 1))
    _ ≤ 2 ^ (8 * Nat.log2 n + 8) := Nat.pow_le_pow_right (by decide) (by omega)

/-- DIVIDE fits in `8 ⌊log₂ n⌋ + 8` bits at every node of every labelled ring run. -/
theorem divide_whiteboard_bits :
    ∃ C : ℕ, ∀ w : RingInst,
      BoardBoundAt axes_async_ring
        (divideAlgo : Algo axes_async_ring) w (C * Nat.log2 w.n + C) := by
  refine ⟨8, fun w => ?_⟩
  change ∀ b : ZMod w.n, b ≠ w.h →
    WhiteboardBits (net (ringL w.n w.hn w.lab)) b w.h (divideProtocolCoded w.n) 2
      (8 * Nat.log2 w.n + 8)
  intro b hb σ t v
  let : NeZero w.n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) w.hn)⟩
  have hcode :
      run (net (ringL w.n w.hn w.lab)) b w.h (divideProtocolCoded w.n) σ t =
        codeConfig encS encW
          (run (net (ringL w.n w.hn w.lab)) b w.h (divideProtocol w.n) σ t) :=
    run_code _ _ _ _ _ decS_encS decW_encW _ _ _ _ _
  change (run (net (ringL w.n w.hn w.lab)) b w.h (divideProtocolCoded w.n) σ t).board v
    < 2 ^ (8 * Nat.log2 w.n + 8)
  rw [hcode]
  exact board_code_lt w.hn (inv_run w.hn (lab := w.lab) hb σ t) v

/-- The same two-agent DIVIDE algorithm satisfies both the board cap of §2.1 and
the move bound of Theorem 2. -/
theorem result_async_ring_divide_bounded :
    ∃ C : ℕ, divideAlgo.k = 2 ∧ ∀ w : RingInst,
      BoundedSolvesAt axes_async_ring (fun n => C * Nat.log2 n + C)
        (divideAlgo : Algo axes_async_ring) w ∧
      CostBound axes_async_ring (divideAlgo : Algo axes_async_ring) w
        (2 * w.n * Nat.log2 w.n + 5 * w.n + 5) := by
  obtain ⟨C, hbits⟩ := divide_whiteboard_bits
  refine ⟨C, rfl, fun w => ⟨⟨divideAlgo_solves w, hbits w⟩, ?_⟩⟩
  rw [Nat.log2_eq_log_two]
  exact divideAlgo_cost w

#print axioms divide_whiteboard_bits
#print axioms result_async_ring_divide_bounded

end MobilityMatters.Survey.BlackHoleSearch.RingDivideBoardBits
