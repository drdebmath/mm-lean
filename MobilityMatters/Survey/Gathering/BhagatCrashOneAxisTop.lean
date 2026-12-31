module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHeight
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopSingle
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopFlush

@[expose] public section

/-!
# `GatheringObstructed`: after finite time the top is one fixed point

Hub task #1169 (part of #1164, #772), subtask: [Bhagat2016Faulttolerant] §4.3, Observation 2 and
Lemmas 5-6 (p.60-61), over an abstract event run of the plane whose every *Compute* follows the
global rule of `bhagatProg` (hypothesis `hrule`, proved for the generated model by the sibling
subtask `BhagatCrashOneAxisRule.compute_rule`).  The correct robots complete infinitely many cycles
(`hfair`); the crashed ones have no event after their crash time (`d.frozen`); at least one robot
is correct.

Conclusion: from some time `T` on there is one point `g` such that some robot stands at `g`, every
robot stands at height at most `g 1` and at height `g 1` only at `g`; the target of every correct
moving robot and every point of the snapshot held by every correct robot satisfy the same.

The argument (paper §4.3): the maximal height never decreases (only top-line corners move up,
interior points of the top line move South, the others climb to existing points); nobody passes
above the peak triangle over the extremes of the top line (Observation 2 for `peak`, sides of slope
`2`); each upward move along a side is completed or covers distance at least `1` (non-rigid,
`stopPoint … 1`), so there are finitely many of them; afterwards the top line is a single point, and
the stale snapshots and moves of the correct robots are flushed by fairness.  Proved (sorry-free)
from `TopHeight.height_eventually_const`, `TopSingle.single_top` and `TopFlush.flush`.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTop

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

theorem finite_top {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (hcor : ∃ i, i ∉ d.crashed) :
    ∃ (T : ℕ) (g : P), ∀ t ≥ T,
      ((∃ j, r.posAt t j = g) ∧
        ∀ j, r.posAt t j 1 ≤ g 1 ∧ (r.posAt t j 1 = g 1 → r.posAt t j = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ y : P, (r.state t).phase j = .moving y →
        y 1 ≤ g 1 ∧ (y 1 = g 1 → y = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ a cf, (r.state t).phase j = .looked a cf →
        (∃ l, (show P from (cf l).1) = g) ∧
          ∀ l, (show P from (cf l).1) 1 ≤ g 1 ∧ ((show P from (cf l).1) 1 = g 1 → (show P from (cf l).1) = g)) := by
  obtain ⟨T₀, h, hh⟩ :=
    BhagatCrashOneAxisTopHeight.height_eventually_const r d hrule hfair hcor
  obtain ⟨T, g, hT⟩ :=
    BhagatCrashOneAxisTopSingle.single_top r d hrule hfair hcor T₀ h hh
  obtain ⟨T', hT'T, hT'⟩ := BhagatCrashOneAxisTopFlush.flush r d hrule hfair T g hT
  exact ⟨T', g, fun t ht => ⟨hT t (le_trans hT'T ht), (hT' t ht).1, (hT' t ht).2⟩⟩

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTop
