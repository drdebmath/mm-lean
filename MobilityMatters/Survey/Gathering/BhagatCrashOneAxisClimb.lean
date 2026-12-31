module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbReach

@[expose] public section

/-!
# `GatheringObstructed`: under a fixed single top point, every correct robot climbs to it

Hub task #1169 (part of #1164, #772), subtask: [Bhagat2016Faulttolerant] §4.3, Lemma 7 and the end
of Theorem 3 (p.61), over an abstract event run of the plane whose every *Compute* follows the
global rule of `bhagatProg` (`hrule`, as in the sibling `BhagatCrashOneAxisTop.finite_top`).
Hypothesis `htop` is exactly the conclusion of `finite_top` for `T`, `g`: from `T` on, `g` is
occupied and is the only occupied point at the maximal height `g 1`, and the targets and held
snapshots of the correct robots respect it.

Then the correct robots gather: a robot at `g` computes `g` (nothing above, nobody else on its
line); a robot below climbs to the nearer corner of the lowest occupied line above it, so heights
of correct robots never decrease after `T` (crashed robots freeze after their crash times); line by
line every correct robot eventually has `g` as its only point above and the capture lemma
(`BhagatCrashOneAxisCapture.capture`, sibling #1168) applies.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] Lemma 7 / Thm 3 p.60-61 (correct robots gather at the fixed top point) | `climb` | PROVED (from subtasks #1218 `BhagatCrashOneAxisClimbMono.climb_mono`, #1219 `BhagatCrashOneAxisClimbReach.reach`, both sorry-free) |

`climb` takes the latest of the arrival times given by `reach` over the (finitely many) robots.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimb

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

theorem climb {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T : ℕ) (g : P)
    (htop : ∀ t ≥ T,
      ((∃ j, r.posAt t j = g) ∧
        ∀ j, r.posAt t j 1 ≤ g 1 ∧ (r.posAt t j 1 = g 1 → r.posAt t j = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ y : P, (r.state t).phase j = .moving y →
        y 1 ≤ g 1 ∧ (y 1 = g 1 → y = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ a cf, (r.state t).phase j = .looked a cf →
        (∃ l, (show P from (cf l).1) = g) ∧
          ∀ l, (show P from (cf l).1) 1 ≤ g 1 ∧ ((show P from (cf l).1) 1 = g 1 → (show P from (cf l).1) = g))) :
    ∃ (T' : ℕ) (p : P), ∀ t ≥ T', ∀ i, i ∉ d.crashed → r.posAt t i = p := by
  have hr := BhagatCrashOneAxisClimbReach.reach r d hrule hfair T g htop
  choose! Tf hTf using hr
  exact ⟨Finset.univ.sup Tf, g, fun t ht i hi =>
    hTf i hi t (le_trans (Finset.le_sup (Finset.mem_univ i)) ht)⟩

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimb
