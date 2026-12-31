module

public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Shared helpers of the triangle and butterfly counting programs

Four facts that the phase, epoch and composition files of this family all use. They are not survey
rows: two are arithmetic on register sizes, two are facts on a phase run and on its graph.

| Source | Lean name | Status |
|---|---|---|
| register arithmetic (no paper statement) | `pair_lt_two_pow` | PROVED (helper) |
| register arithmetic (no paper statement) | `epochTime_lt_two_pow` | PROVED (helper) |
| labels never change in a phase run | `phaseRun_label` | PROVED (helper) |
| a connected graph on two or more nodes has a port | `degreeBound_pos_of_connected` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

/-- `Nat.pair` of two numbers below `2 ^ p` is below `2 ^ (2 * p)`: pairing two registers of `p`
bits costs at most `2 * p` bits. -/
theorem pair_lt_two_pow {a b p : ℕ} (ha : a < 2 ^ p) (hb : b < 2 ^ p) :
    Nat.pair a b < 2 ^ (2 * p) := by
  have hmax := max_lt ha hb
  calc Nat.pair a b < (max a b + 1) ^ 2 := Nat.pair_lt_max_add_one_sq a b
    _ ≤ (2 ^ p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 2 ^ (2 * p) := by rw [← pow_mul, mul_comm]

/-- An epoch of length at most `C * (2 ^ j * j ^ 2) + C` has a clock of at most `C + 3 * j + 1`
bits. -/
theorem epochTime_lt_two_pow (C j : ℕ) :
    C * (2 ^ j * j ^ 2) + C < 2 ^ (C + 3 * j + 1) := by
  have hj : j ≤ 2 ^ j := (Nat.lt_two_pow_self).le
  have hterm : 2 ^ j * j ^ 2 ≤ 2 ^ (3 * j) := by
    calc
      2 ^ j * j ^ 2 ≤ 2 ^ j * (2 ^ j * 2 ^ j) := by
        rw [sq]
        exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul hj hj)
      _ = 2 ^ (3 * j) := by ring
  have hsum : 2 ^ j * j ^ 2 + 1 ≤ 2 ^ (3 * j) * 2 := by
    have hpos : 1 ≤ 2 ^ (3 * j) := Nat.one_le_two_pow
    omega
  calc
    C * (2 ^ j * j ^ 2) + C = C * (2 ^ j * j ^ 2 + 1) := by ring
    _ ≤ C * (2 ^ (3 * j) * 2) := Nat.mul_le_mul_left C hsum
    _ < 2 ^ C * (2 ^ (3 * j) * 2) :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = 2 ^ (C + 3 * j + 1) := by ring

/-- In a phase run every agent's light carries the agent's own label in every round. -/
theorem phaseRun_label {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1}
    (P : PhaseRun rule w k) (t : ℕ) (i : Fin k) : (P.lt t i).label = some (P.lab i) := by
  induction t with
  | zero => exact P.label0 i
  | succ t ih =>
    rw [(P.hstep t i).2]
    exact ih

/-- The degree bound `D` of a connected instance on at least two nodes is positive. -/
theorem degreeBound_pos_of_connected (w : GraphAgentInstance) (hc : w.H.Connected)
    (hn : 2 ≤ w.n) : 0 < w.D := by
  have firstEdge {x y : Fin w.n} (p : w.H.Walk x y) (hxy : x ≠ y) : ∃ z, w.H.Adj x z := by
    cases p with
    | nil => exact absurd rfl hxy
    | cons h _ => exact ⟨_, h⟩
  obtain ⟨p⟩ := hc.preconnected (⟨0, by omega⟩ : Fin w.n) ⟨1, by omega⟩
  obtain ⟨z, hz⟩ := firstEdge p (by simp [Fin.ext_iff])
  obtain ⟨q, -, -⟩ := (w.compat _ z).mp hz
  exact (Nat.zero_le _).trans_lt q.isLt

end MobilityMatters.Survey.SubgraphCountingAgents
