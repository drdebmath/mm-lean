module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Run

@[expose] public section

/-!
# An active agent that does not stop stays active (radius-2 algorithm)

One copy of the helper `active_succ` for the radius-2 algorithm `r2Algo`, shared by the
observation, excursion, settling and frozen-agent files of the variant `two_radius_2`
(`TwoRadius2BothCommon`, `TwoRadius2CycleACommon`, `TwoRadius2DepartCycleA`,
`TwoRadius2DepartCycleB`, `TwoRadius2Frozen`). Each of those files keeps its old theorem name as a
thin application of `ActiveSucc.active_succ`.

An agent `P` that acts in round `r` and whose transition does not answer `stop` has woken and is
not stopped at the start of round `r + 1`, so it acts again.

| Source | Lean name | Status |
|---|---|---|
| `r2Algo` run (`TwoRadius2Run.st_succ_active`, `applyAct`) | `ActiveSucc.active_succ` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ActiveSucc

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- An active agent `P` that does not stop in round `r` is still active in round `r + 1`. -/
theorem active_succ (w : CFInstance) (r : ℕ) (P : Fin w.k) (h : Active w r P)
    (hs : (tr w.bound (memAt w r P) (viewOf w r P)).2 ≠ .stop) : Active w (r + 1) P := by
  refine ⟨by have := h.1; omega, ?_⟩
  rw [st_succ_active w r P h]
  revert hs
  cases (tr w.bound (memAt w r P) (viewOf w r P)).2 <;> simp [applyAct]

end MobilityMatters.Survey.CollisionFreeExploration.ActiveSucc
