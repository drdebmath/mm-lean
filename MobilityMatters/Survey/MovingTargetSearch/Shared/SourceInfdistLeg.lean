module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Shared helper for the moving-target-search zigzag proofs (Coleman2024Linear, Algorithm 1;
Alpern2003Theory zigzags).
| Source | Lean name | Status |
| --- | --- | --- |
| zigzag excursion geometry (helper, no survey claim) | MobilityMatters.Survey.MovingTargetSearch.Shared.infDist_leg_of_monotone | PROVED |
-/
namespace MobilityMatters.Survey.MovingTargetSearch.Shared

/-- On the way out of excursion `k`, the distance to the nearest end is the time since its
start (any monotone ends). Shared by `ColemanAway.source_infDist_leg` and
`Proofs.infDist_leg`. -/
lemma infDist_leg_of_monotone {E : ℕ → ℝ} (hmono : Monotone E) (k : ℕ) {t : ℝ} (h1 : E k ≤ t)
    (h2 : t ≤ E k + (E (k + 1) - E k) / 2) : Metric.infDist t (Set.range E) = t - E k := by
  have hk := hmono (Nat.le_succ k)
  apply le_antisymm
  · have := Metric.infDist_le_dist_of_mem (x := t) (Set.mem_range_self (f := E) k)
    rwa [Real.dist_eq, abs_of_nonneg (by linarith)] at this
  · rw [Metric.le_infDist ⟨_, Set.mem_range_self (f := E) 0⟩]
    rintro _ ⟨j, rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt j k with hj | hj
    · have := hmono hj
      rw [abs_of_nonneg (by linarith)]; linarith
    · have := hmono (Nat.succ_le_of_lt hj)
      rw [abs_of_nonpos (by linarith)]; linarith

end MobilityMatters.Survey.MovingTargetSearch.Shared
