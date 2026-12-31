module

public import MobilityMatters.Plane.Robots
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-!
# Mutual visibility: every robot is seen or hidden behind a seen robot

Shared helper of `Hull/SeenFirst.lean` and `Hull/ViewSide.lean` (hub task #6761); the two files
held identical proofs. Source: [DiLuna2017Mutual] sect. 2.3 p. 10 (new program, #1844).

| source | Lean name | status |
|---|---|---|
| a point of an open segment is `x + b • (y - x)`, `0 < b < 1` | `openSegment_sub_common` | PROVED |
| every robot is seen, or hidden behind a seen robot in the same direction | `seen_first_common` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane

/-- A point of the open segment from `x` to `y` is `x + b • (y - x)` with `0 < b < 1`. -/
theorem openSegment_sub_common {x y z : P} (h : z ∈ openSegment ℝ x y) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ z - x = b • (y - x) := by
  obtain ⟨a, b, ha, hb, hab, hz⟩ := h
  refine ⟨b, hb, by linarith, ?_⟩
  rw [← hz, show a = 1 - b by linarith]
  module

/-- Every robot is seen, or hidden behind a seen robot in the same direction. -/
theorem seen_first_common :
    ∀ (k : ℕ) (c : Config k), Function.Injective c → ∀ i j : Fin k, j ≠ i →
      ∃ j', j' ≠ i ∧ SeesOpaque c i j' ∧
        ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ c j' - c i = μ • (c j - c i) := by
  intro k c hc i j hji
  classical
  set S : Finset (Fin k) := Finset.univ.filter
    (fun l => l ≠ i ∧ ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ c l - c i = μ • (c j - c i)) with hS
  have hjS : j ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hji, 1, one_pos, le_rfl, by rw [one_smul]⟩
  obtain ⟨j', hj'S, hmin⟩ := S.exists_min_image (fun l => ‖c l - c i‖) ⟨j, hjS⟩
  rw [hS, Finset.mem_filter] at hj'S
  obtain ⟨-, hj'i, μ, hμ0, hμ1, hμ⟩ := hj'S
  refine ⟨j', hj'i, ?_, μ, hμ0, hμ1, hμ⟩
  intro l hli hlj' hl
  obtain ⟨b, hb0, hb1, hb⟩ := openSegment_sub_common hl
  have hlS : l ∈ S := by
    rw [hS, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hli, b * μ, mul_pos hb0 hμ0, ?_, ?_⟩
    · nlinarith
    · rw [hb, hμ, smul_smul]
  have hle := hmin l hlS
  have hpos : 0 < ‖c j' - c i‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hj'i (hc h))
  rw [hb, norm_smul, Real.norm_eq_abs, abs_of_pos hb0] at hle
  nlinarith

end MobilityMatters.Survey.MutualVisibility.Shared
