module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Round-robin schedule `0, 1, 2, 0, 1, 2, …` for three robots on hypercubes

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] §3 p.4 (round robin is a sequential scheduler) | `qnSchedule_of_mod` | PROVED |

Shared by the `HypercubeUPath3EndOutHighCOutTAQNbrR…` runs, which each used a private copy of
this proof over their own `qnActive t = t % 3`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnschedule

/-- Any activation `act t` of the robot `t % 3` (one robot per round, in the order `0, 1, 2`) is
an admissible round-robin sequential schedule of the model `axes_hypercube_rr`. -/
theorem qnSchedule_of_mod (act : ℕ → Fin 3) (h : ∀ t, (act t).val = t % 3) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => ({act t} : Set (Fin 3))) := by
  refine ⟨⟨fun t => ⟨act t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * 3 + a.val, by omega, ?_⟩
    show a = act (t * 3 + a.val)
    apply Fin.ext
    rw [h]
    have ha := a.isLt
    omega
  · have he : act t = j := Fin.ext (by rw [h]; exact hj)
    change ({act t} : Set (Fin 3)) = {j}
    rw [he]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnschedule
