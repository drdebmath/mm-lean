module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Round-robin scheduler of three hypercube robots, activated `t % 3`

Shared helper of the `HypercubeUPath3EndOutHighCOutTFQStayROutZ*` files: the sequential schedule
that activates exactly the robot `f t` in round `t`, where `(f t).val = t % 3`, is a round-robin
schedule of the model `axes_hypercube_rr`.  Each file specialises `sched_of_val` to its local `zfAct`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper, no survey claim | `sched_of_val` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfSched

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The schedule activating `f t` alone in round `t`, with `(f t).val = t % 3`, is allowed by the
round-robin sequential scheduler of `axes_hypercube_rr`. -/
theorem sched_of_val (f : ℕ → Fin 3) (hf : ∀ t, (f t).val = t % 3) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => {f t}) := by
  show MobilityMatters.Schedule.IsSequential (fun t => ({f t} : Set (Fin 3))) ∧
    RoundRobin (fun t => {f t})
  refine ⟨⟨fun t => ⟨f t, rfl⟩, fun j t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * 3 + j.val, by omega, ?_⟩
    change j = f (t * 3 + j.val)
    apply Fin.ext
    rw [hf]
    have := j.isLt
    omega
  · have he : f t = j := Fin.ext ((hf t).trans hj)
    change ({f t} : Set (Fin 3)) = {j}
    rw [he]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfSched
