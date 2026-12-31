module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Run

@[expose] public section

/-!
# The entry port after an active round (radius-2 algorithm)

One copy of the helper `entry_succ` for the radius-2 algorithm `r2Algo`, shared by
`TwoRadius2BothCommon`, `TwoRadius2CycleACommon`, `TwoRadius2DepartCycleA`,
`TwoRadius2DepartCycleB` and `TwoRadius2Frozen` of the variant `two_radius_2`. Each of those files
keeps its old theorem name as a thin application of `EntrySucc.entry_succ`.

| Source | Lean name | Status |
|---|---|---|
| `r2Algo` run (`TwoRadius2Run.st_succ_active`, `applyAct`) | `EntrySucc.entry_succ` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.EntrySucc

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- The entry port of an active agent after round `r`: if its action is `.move q` with `q` a valid port of its node, it is the back port of `q`; otherwise it is unchanged. -/
theorem entry_succ (w : CFInstance) (r : ℕ) (P : Fin w.k) (h : Active w r P) :
    (st w (r + 1) P).entry = match (tr w.bound (memAt w r P) (viewOf w r P)).2 with
      | .move q => if q < w.g.deg (st w r P).pos then some (w.g.back (st w r P).pos q)
          else (st w r P).entry
      | _ => (st w r P).entry := by
  rw [st_succ_active w r P h]
  cases (tr w.bound (memAt w r P) (viewOf w r P)).2 <;> rfl

end MobilityMatters.Survey.CollisionFreeExploration.EntrySucc
