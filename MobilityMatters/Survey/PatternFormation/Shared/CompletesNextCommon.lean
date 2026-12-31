module

public import MobilityMatters.Assemble.Plane.EventCore

@[expose] public section

/-!
# Pattern formation: a robot that completes a cycle is idle at its destination (cleanup of hub task 6773)

Shared by the batch/choice proofs of `AsyncDisorientedBatch`, `AsyncDisorientedChoice` and
`ChiralityBatch`, which each carried a copy for their own axes. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| event-run helper | `completes_next_common` | PROVED |
| event-run helper | `conf_update_self_common` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation

open MobilityMatters.Assemble.Plane
open MobilityMatters.Plane

/-- Updating the configuration of a run at robot `i` and reading robot `i`. -/
theorem conf_update_self_common {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (i : Fin k) (x) :
    Function.update (r.state t).conf i x i = x := Function.update_self _ _ _

/-- A robot that completes a cycle at `b` is idle at `b + 1`, at the end of its move (any axes,
any algorithm). -/
theorem completes_next_common {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (b : ℕ) (j : Fin k) (y : P)
    (hev : r.ev b = .arrive j) (hph : (r.state b).phase j = .moving y) :
    (r.state (b + 1)).phase j = .idle ∧ r.posAt (b + 1) j = y := by
  have hs : r.state (b + 1) = (r.state b).run
      (PlaneAlgo.algorithm axes alg)
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
      (r.adv b) (r.ev b) := rfl
  rw [hev] at hs
  refine ⟨?_, ?_⟩
  · rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph]
  · show ((r.state (b + 1)).conf j).1.1 = y
    rw [hs]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hph, conf_update_self_common]
    rfl

end MobilityMatters.Survey.PatternFormation
