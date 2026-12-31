module

public import MobilityMatters.Survey.MovingTargetSearch.Strategies

@[expose] public section

/-! # The restated `toward`/`none` lower bounds hold for a degenerate reason (11 Nov 2026)

Since 11 Nov 2026 the generator states the lower bound `1 + 1/u` of the three variants
"line, target moving toward the origin, nothing known" (`line-one-toward-none`,
`line-two-f2f-toward-none`, `line-two-sr-toward-none`) with the speed **chosen by the adversary
from the algorithm**:

    ∀ alg, (∃ w, admits ∧ 0 < u w) → (∀ w, admits → Solves) →
      ∀ ε > 0, ∃ w, admits ∧ 0 < u w ∧ 1 + 1/u w - ε ≤ cost alg w.

The speed may be chosen **after** `ε`, and nothing bounds it from above.  Every capture is no
earlier than the optimal time `d/(1+u)` (a robot of unit speed from the origin cannot meet a target
approaching from distance `d` sooner), so **every** claimed ratio is at least `1`
(`one_le_cost`); and at the speed `u = 1/ε` the bound is `1 + ε - ε = 1`.  So the statement holds
for every strategy, the waiting one and the zigzag of `toward_none_lb_false` alike: it does not
say that waiting is optimal.  `degenerate_lb` proves it on every line variant with the direction
`toward`; the six rows below (three lower bounds, three optimality rows) are therefore **not
booked**: a proof that comes from the shape of the statement is not a result.

The source's reading ([Coleman2022Line] Theorem 18: from the strategy's first departure the
adversary picks one speed `v = d/(t + d')`, and the strategy's competitive ratio **at that
speed** is at least `1 + 1/v`) fixes the speed before the slack:

    ∀ alg, … → ∃ u₀ > 0, ∀ ε > 0, ∃ w, admits ∧ u w = u₀ ∧ 1 + 1/u₀ - ε ≤ cost alg w.

The defect and this fix are in `proof/defect-queue-2026-11-11.md`. -/

namespace MobilityMatters.Survey.MovingTargetSearch.TowardNoneDegenerate

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (dist_line)
open MobilityMatters.Survey.MovingTargetSearch.Models
open MobilityMatters.Survey.MovingTargetSearch.Proofs

/-- **No capture before the optimal time**: on the line, with the target moving toward the
origin, a strategy that captures the target at time `t ≥ 0` has `optTime w ≤ t`. -/
theorem optTime_le_of_captured (axes : MTAxes) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) {alg : MTStrategy} (hadm : Admissible axes alg)
    {w : MTInstance} (hw : WellFormed axes w) {t : ℝ} (ht : 0 ≤ t)
    (hcap : Captured alg w t) : optTime w ≤ t := by
  have htw := toward_of_wf hdir hw
  have hdw := hw.2.1
  rw [hdom] at hdw
  obtain ⟨hm, hr⟩ := hdw
  have hk1 : 1 ≤ alg.k := one_le_of_robotsOk hadm.1
  let i : Fin alg.k := ⟨0, by omega⟩
  have h0 : alg.γ w i 0 = 0 := hadm.2.1 w hw i
  have hsp : dist (alg.γ w i 0) (alg.γ w i t) ≤ 1 * (t - 0) :=
    hadm.2.2.1 w hw i 0 t le_rfl ht
  rw [h0, hcap i, targetPos_line hm hr, ← linePoint_zero, dist_line, targetDist_toward htw] at hsp
  have habs : |w.d - w.u * t| ≤ t := by
    have hside : |side w| = 1 := by
      rcases side_cases w with hs | hs <;> rw [hs] <;> norm_num
    have := hsp
    rw [zero_sub, abs_neg, abs_mul, hside, one_mul, sub_zero, one_mul] at this
    exact this
  have hd : w.d ≤ (1 + w.u) * t := by
    have := (abs_le.mp habs).2
    linarith
  rw [optTime_toward htw, div_le_iff₀ (by linarith [hw.2.2.2.2.1])]
  linarith

/-- **Every claimed ratio of a solving strategy is at least `1`.** -/
theorem one_le_cost (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) (alg : (assemble axes goal).Algo)
    (w : (assemble axes goal).World) (hs : (assemble axes goal).Solves alg w) :
    1 ≤ (assemble axes goal).cost alg w := by
  obtain ⟨t, ht0, htT, hcap⟩ := hs
  have hle := optTime_le_of_captured axes hdom hdir alg.2 w.2 ht0 hcap
  have hopt := optTime_pos w.2
  change 1 ≤ alg.1.T w.1
  by_contra hlt
  rw [not_le] at hlt
  have : alg.1.T w.1 * optTime w.1 < optTime w.1 := by
    calc alg.1.T w.1 * optTime w.1 < 1 * optTime w.1 := by
          exact mul_lt_mul_of_pos_right hlt hopt
      _ = optTime w.1 := one_mul _
  linarith

/-- **The restated lower bound holds for every strategy** (the degenerate reading): at the speed
`u = 1/ε`, at distance `1`, the bound `1 + 1/u - ε` is `1`. -/
theorem degenerate_lb (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) :
    ∀ alg : (assemble axes goal).Algo,
      (∃ w : (assemble axes goal).World, (assemble axes goal).admits alg w ∧
        (0 : ℝ) < (assemble axes goal).realParam .targetSpeed w) →
      (∀ w : (assemble axes goal).World, (assemble axes goal).admits alg w →
        (assemble axes goal).Solves alg w) →
      ∀ ε > 0, ∃ w : (assemble axes goal).World, (assemble axes goal).admits alg w ∧
        (0 : ℝ) < (assemble axes goal).realParam .targetSpeed w ∧
        (1 : ℝ) + ((1 : ℝ) / ((assemble axes goal).realParam .targetSpeed w)) - ε ≤
          (assemble axes goal).cost alg w := by
  rintro alg ⟨w₀, hw₀, -⟩ hsol ε hε
  have hwf : WellFormed axes ⟨w₀.1.k, 2, 0, true, 1, 1 / ε⟩ :=
    ⟨w₀.2.1, by rw [hdom]; exact ⟨rfl, by norm_num⟩, by rw [hdir]; rfl, le_rfl,
      by positivity, fun h => Bool.noConfusion h⟩
  let w : (assemble axes goal).World := ⟨_, hwf⟩
  have hadm : (assemble axes goal).admits alg w := hw₀
  refine ⟨w, hadm, ?_, ?_⟩
  · show (0 : ℝ) < 1 / ε
    positivity
  · have h1 := one_le_cost axes goal hdom hdir alg w (hsol w hadm)
    show (1 : ℝ) + 1 / (1 / ε) - ε ≤ (assemble axes goal).cost alg w
    rw [one_div_one_div]
    linarith

/-! ## The six rows

Until 11 Nov 2026 the six rows (`lb_Coleman2022Line_line_one_toward_none_0`,
`lb_Jawhar2026Linear_line_two_f2f_toward_none_0`, `lb_Jawhar2025Linear_line_two_sr_toward_none_0`,
`optimal_time_line_{one,two_f2f,two_sr}_toward_none`) were generated with the speed chosen after
`ε`, and `degenerate_lb` proved them for every strategy.  Since the fix of defect queue item 12
the generator quantifies one speed `u₀` from the strategy **before** `ε`, as the sources do
([Coleman2022Line] Theorem 18), and `degenerate_lb` no longer applies: the rows are open in the
library (they need the first-departure adversary). -/

end MobilityMatters.Survey.MovingTargetSearch.TowardNoneDegenerate

#print axioms MobilityMatters.Survey.MovingTargetSearch.TowardNoneDegenerate.degenerate_lb
