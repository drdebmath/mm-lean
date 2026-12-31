module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Shared round-robin schedule fact for two robots on hypercubes

Source -> Lean name -> status:
* [Cicerone2025Gathering] round robin with two robots (alternating activation) ->
  `sched2_allowed` -> PROVED (shared proof of `Hypercube.sched2_ok` and `HypercubeAH.sched2_ok`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **The alternating schedule of two robots is an allowed schedule of `axes_hypercube_rr`**:
if `act t` is the robot with index `t % 2`, then activating `act t` in round `t` is sequential
and round robin with the identity order. -/
theorem sched2_allowed (act : ℕ → Fin 2) (h : ∀ t, (act t).val = t % 2) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => {act t}) := by
  show IsSequential (fun t => {act t}) ∧ RoundRobin (fun t => {act t})
  refine ⟨⟨fun t => ⟨act t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨2 * t + a.val, by omega, ?_⟩
    show a ∈ ({act (2 * t + a.val)} : Set (Fin 2))
    rw [Set.mem_singleton_iff]
    ext; rw [h]; omega
  · show ({act t} : Set (Fin 2)) = {(1 : Equiv.Perm (Fin 2)) j}
    congr 1; ext; simp [h, hj]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
