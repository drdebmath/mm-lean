module

public import MobilityMatters.Survey.Exploration.DiksLower.Bridge
public import MobilityMatters.Survey.Exploration.Models.Assumptions.TreesStop

@[expose] public section

/-!
# Exploration with stop of trees of maximum degree 3 needs `Ω(log log log n)` bits (Diks et al. 2004, Theorem 3.2)

Diks, Fraigniaud, Kranakis, Pelc, *Tree exploration with little memory*, J. Algorithms 51 (2004),
§3, Theorems 3.1 and 3.2 (`papers/Diks2004Tree.pdf`, pp. 590–593): a robot that explores with stop
every `n`-node tree of maximum degree 3 needs `Ω(log log log n)` bits of memory.

## The generated row

`Claims.exploration.obligation_lb_Diks2004Tree_trees_stop_0` over `model_trees_stop` is
`NeedsOmegaT M bits (log₂ log₂ log₂ n) (degree ≤ 3)`: for every algorithm that explores with stop
every admitted tree whose degree bound is at most `3`, there is `c > 0` and, for every `N`, an
admitted such tree `w` with `N ≤ log₂ log₂ log₂ n` and `log₂ log₂ log₂ n ≤ c · bits + c`.  The
memory is measured **on the instance** (`instanceBits`: the bits of the memory values the agent
takes there, plus the bits of the largest register it holds), and a program may keep an unbounded
register, so Diks's counting over one fixed set of `K` states does not apply as it stands.

## The argument

* **A budget.**  For a budget `B`, the agent of the algorithm while its register has at most `B`
  bits is an abstract robot with at most `2 ^ (B + C)` states (`Bridge.bridge`; `C` depends on the
  algorithm only).
* **Diks's theorem for that robot.**  For every `m` there is a proper tree of size between
  `2 ^ 2 ^ m` and `2 ^ 2 ^ ((K + m + 2) ^ 16)` on which a robot with `K` states, started on a leaf,
  does not explore and stop (`Abstract.diks_abstract`, [Diks2004Tree] Theorems 3.1–3.2).
* **The witness.**  The algorithm solves the instance of that tree (it is admitted and of degree
  bound `3`), so its register exceeds `B` bits there: more than `B` bits of memory.  With `B = N`
  and `m = 2 ^ N` the size `n` of the tree has `N ≤ log₂ log₂ log₂ n ≤ 16 (N + C + 2)`, below
  `c · bits + c` for `c = 16 (C + 3)` (`obligation_lb_Diks2004Tree_trees_stop_0_generated`).

## Correspondence

| source / row | Lean name | status |
|---|---|---|
| [Diks2004Tree] §3, proper trees and the robot on them (p. 591) | `Abstract.ProperTree`, `Abstract.Robot`, `Abstract.Robot.ExploresStops` | DEFINED (subtask file `DiksLower/Abstract.lean`) |
| [Diks2004Tree] Theorems 3.1–3.2 (pp. 590–593), for a robot with `K` states | `Abstract.diks_abstract` | PROVED (subtask file; the second tree is built by unfolding the long trips of the run on a ball into straight blocks, a variant of Diks's `T'`; Fine–Wilf and small cancellation keep the copies apart) |
| proper trees as admitted port-labelled trees of `model_trees_stop`; an agent with a register of at most `B` bits as a robot with `2 ^ (B + C)` states | `Bridge.bridge` | PROVED (subtask file `DiksLower/Bridge.lean`) |
| generated row `obligation_lb_Diks2004Tree_trees_stop_0` | `obligation_lb_Diks2004Tree_trees_stop_0_generated` | PROVED, exactly as generated |
| the triple logarithm of the size bounds | `log3_ge`, `log3_le` | PROVED |

**Non-vacuity.**  The class is met in the same model: STACK-OF-PORTS explores with stop every
admitted tree of degree bound at most `3` (`TreeDiks.trees_stop_degree_three_solver`), and the
`O(log n)` claim of [Ambuhl2011Tree] is proved (`TreeLog.Rows.obligation_Ambuhl2011Tree_trees_stop_0_generated`).
-/

namespace MobilityMatters.Survey.Exploration.DiksLower

open MobilityMatters.Formalization
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.DiksLower.Abstract
open MobilityMatters.Survey.Exploration.DiksLower.Bridge

/-- `Nat.log2` is monotone. Used in `log3_ge`, `log3_le` and in the final size estimate of
`obligation_lb_Diks2004Tree_trees_stop_0_generated`. -/
theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

/-- `Nat.log2 (2 ^ k) = k`. Used with `log2_mono` to peel the logarithms in `log3_ge`, `log3_le`
and in `obligation_lb_Diks2004Tree_trees_stop_0_generated`. -/
theorem log2_two_pow (k : ℕ) : Nat.log2 (2 ^ k) = k := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_pow (by norm_num) k

/-- A size of at least `2 ^ 2 ^ m` has a triple logarithm of at least `log₂ m`. -/
theorem log3_ge {n m : ℕ} (h : 2 ^ 2 ^ m ≤ n) :
    Nat.log2 m ≤ Nat.log2 (Nat.log2 (Nat.log2 n)) := by
  have h1 : 2 ^ m ≤ Nat.log2 n := by
    have := log2_mono h
    rw [log2_two_pow] at this
    exact this
  have h2 : m ≤ Nat.log2 (Nat.log2 n) := by
    have := log2_mono h1
    rw [log2_two_pow] at this
    exact this
  exact log2_mono h2

/-- A size of at most `2 ^ 2 ^ E` has a triple logarithm of at most `log₂ E`. -/
theorem log3_le {n E : ℕ} (h : n ≤ 2 ^ 2 ^ E) :
    Nat.log2 (Nat.log2 (Nat.log2 n)) ≤ Nat.log2 E := by
  have h1 : Nat.log2 n ≤ 2 ^ E := by
    have := log2_mono h
    rw [log2_two_pow] at this
    exact this
  have h2 : Nat.log2 (Nat.log2 n) ≤ E := by
    have := log2_mono h1
    rw [log2_two_pow] at this
    exact this
  exact log2_mono h2

/-- **The survey's row** (`obligation_lb_Diks2004Tree_trees_stop_0`, [Diks2004Tree] Theorem 3.2),
generated model: every algorithm that explores with stop every admitted tree of degree bound at
most `3` uses `Ω(log log log n)` bits, with `c = 16 (C + 3)`. -/
theorem obligation_lb_Diks2004Tree_trees_stop_0_generated :
    Claims.exploration.obligation_lb_Diks2004Tree_trees_stop_0 model_trees_stop
      model_trees_stop_assumptions := by
  intro alg hsol
  obtain ⟨C, hC⟩ := bridge alg
  refine ⟨16 * (C + 3), by positivity, fun N => ?_⟩
  obtain ⟨S, hS, hd, R, hcard, hR⟩ := hC N
  obtain ⟨T, hleaf, hlow, hup, hfail⟩ := @diks_abstract S hS hd R (2 ^ N)
  obtain ⟨w, hadm, hdeg, hsize, hor⟩ := hR T hleaf hfail
  have hbits : N < model_trees_stop.bits alg w := by
    rcases hor with h | h
    · exact absurd (hsol w hadm hdeg) h
    · exact h
  refine ⟨w, hadm, hdeg, ?_, ?_⟩
  · have := log3_ge (n := model_trees_stop.size w) (m := 2 ^ N) (by rw [hsize]; exact hlow)
    rw [log2_two_pow] at this
    exact this
  · have hE := log3_le (n := model_trees_stop.size w)
      (E := (Fintype.card S + 2 ^ N + 2) ^ 16) (by rw [hsize]; exact hup)
    have hK : Fintype.card S + 2 ^ N + 2 ≤ 2 ^ (N + C + 2) := by
      have h1 : 2 ^ N ≤ 2 ^ (N + C) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 1 ≤ 2 ^ (N + C) := Nat.one_le_two_pow
      have h3 : 2 ^ (N + C + 2) = 4 * 2 ^ (N + C) := by
        rw [pow_add]; ring
      omega
    have hE16 : (Fintype.card S + 2 ^ N + 2) ^ 16 ≤ 2 ^ (16 * (N + C + 2)) := by
      calc (Fintype.card S + 2 ^ N + 2) ^ 16 ≤ (2 ^ (N + C + 2)) ^ 16 :=
            Nat.pow_le_pow_left hK 16
        _ = 2 ^ (16 * (N + C + 2)) := by rw [← pow_mul, mul_comm]
    have hlogE : Nat.log2 ((Fintype.card S + 2 ^ N + 2) ^ 16) ≤ 16 * (N + C + 2) := by
      have := log2_mono hE16
      rw [log2_two_pow] at this
      exact this
    have hmul : model_trees_stop.bits alg w ≤ (C + 3) * model_trees_stop.bits alg w :=
      Nat.le_mul_of_pos_left _ (by omega)
    have key : 16 * (N + C + 2) ≤
        16 * (C + 3) * model_trees_stop.bits alg w + 16 * (C + 3) := by
      calc 16 * (N + C + 2) ≤ 16 * model_trees_stop.bits alg w + 16 * (C + 3) := by omega
        _ ≤ 16 * ((C + 3) * model_trees_stop.bits alg w) + 16 * (C + 3) := by omega
        _ = 16 * (C + 3) * model_trees_stop.bits alg w + 16 * (C + 3) := by ring
    exact hE.trans (hlogE.trans key)

end MobilityMatters.Survey.Exploration.DiksLower
