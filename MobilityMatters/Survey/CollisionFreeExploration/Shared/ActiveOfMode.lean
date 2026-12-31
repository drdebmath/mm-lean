module

public import MobilityMatters.Survey.CollisionFreeExploration.Shared.TrStop
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Run

@[expose] public section

/-!
# An agent in a mode from `1` to `5` acts (radius-2 algorithm)

One copy of the helper `active_of_mode` (and its helper `stopped_mode`) for the radius-2
algorithm `r2Algo`, shared by the observation, excursion, settling and frozen-agent files of the
variant `two_radius_2` (`TwoRadius2BothCommon`, `TwoRadius2CycleACommon`,
`TwoRadius2DepartCycleA`, `TwoRadius2DepartCycleB`, `TwoRadius2Frozen`). Each of those files keeps
its old theorem names as thin applications of `ActiveOfMode.active_of_mode` and
`ActiveOfMode.stopped_mode`.

A stopped agent is in mode `6` or more, and an agent whose memory is in a mode from `1` to `5` has
woken and is not stopped, so it acts.

| Source | Lean name | Status |
|---|---|---|
| `r2Algo` run (`TwoRadius2Run.memAt_of_le_wake`, `TrStop.tr_stop`) | `ActiveOfMode.active_of_mode`, `ActiveOfMode.stopped_mode` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ActiveOfMode

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- A stopped agent is in mode `6` or more. -/
theorem stopped_mode (w : CFInstance) (i : Fin w.k) :
    ∀ t, (st w t i).stopped = true → 6 ≤ (memAt w t i).mode
  | 0, h => by simp [st_zero] at h
  | t + 1, h => by
    by_cases ha : Active w t i
    · rw [memAt_succ_active w t i ha]
      rw [st_succ_active w t i ha] at h
      apply TrStop.tr_stop
      revert h
      cases (tr w.bound (memAt w t i) (viewOf w t i)).2 <;> simp [applyAct]
    · rw [memAt_succ_idle w t i ha]
      rw [st_succ_idle w t i ha] at h
      exact stopped_mode w i t h

/-- An agent in a mode from `1` to `5` acts. -/
theorem active_of_mode (w : CFInstance) (t : ℕ) (i : Fin w.k) (h1 : (memAt w t i).mode ≠ 0)
    (h6 : (memAt w t i).mode < 6) : Active w t i := by
  refine ⟨?_, ?_⟩
  · by_contra hc
    exact h1 (by rw [memAt_of_le_wake w i t (by omega)]; rfl)
  · cases hs : (st w t i).stopped
    · rfl
    · have := stopped_mode w i t hs; omega

end MobilityMatters.Survey.CollisionFreeExploration.ActiveOfMode
