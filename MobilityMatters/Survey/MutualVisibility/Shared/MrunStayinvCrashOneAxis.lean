module

public import MobilityMatters.Assemble.Plane.MobilityFault

@[expose] public section

/-!
# A program that targets its own position never moves in a mobility run

Shared lemma of the mutual-visibility models `crash_one_axis` (hub task 827) and `mobility_async`
(hub task 828), factored out by the cleanup task 5134: both files proved the identical statement
`mrun_stayInv_crash_one_axis` / `mrun_stayInv`, now thin applications of
`MobilityMatters.Survey.MutualVisibility.Shared.mrun_stayInv`.

| source | Lean name | status |
|---|---|---|
| mobility-fault event runs ([Pramanick2025Mobility] §2, [Poudel2021FaultTolerant] Thm 1.1) | `mrun_stayInv` | PROVED (helper, no survey claim) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Assemble
open MobilityMatters.Common

noncomputable section

open Classical

/-- **A program that targets its own position never moves in a mobility run**: if every
*Compute* moves the robot to where it is (`hstay`) and a path from a point to itself stays at the
point (`hpath`), then at every time `t` the stay invariant holds with every robot at its time-0
position, whatever the events (including the immobile branches of `EState.mrun`). -/
theorem mrun_stayInv {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    {paths : PlaneEvents.Paths sys} (r : PlaneEvents.MRun sys alg paths)
    (hstay : ∀ a cf i st, sys.move a cf i (alg.compute st (sys.look a cf i)).2.2 = (cf i).1)
    (hpath : ∀ x z, paths.on x x z → z = x) :
    ∀ t, PlaneEvents.StayInv (r.state t) (fun i => ((r.state 0).conf i).1.1) := by
  intro t
  induction t with
  | zero => intro i; exact ⟨rfl, fun a cf h => by simp [PlaneEvents.MRun.state] at h,
      fun y h => by simp [PlaneEvents.MRun.state] at h⟩
  | succ t ih =>
    show PlaneEvents.StayInv ((r.state t).mrun alg paths r.data (r.adv t) t (r.ev t)) _
    rcases hev : r.ev t with _ | j | j | ⟨j, q⟩ | j
    · exact PlaneEvents.stayInv_run _ _ _ _ hstay hpath ih
    · exact PlaneEvents.stayInv_run _ _ _ _ hstay hpath ih
    · exact PlaneEvents.stayInv_run _ _ _ _ hstay hpath ih
    · by_cases hj : r.data.Immobile t j
      · simp only [PlaneEvents.EState.mrun, hj, ite_true]; exact ih
      · simp only [PlaneEvents.EState.mrun, hj, ite_false]
        exact PlaneEvents.stayInv_run _ _ _ _ hstay hpath ih
    · by_cases hj : r.data.Immobile t j
      · simp only [PlaneEvents.EState.mrun, hj, ite_true]
        split
        · intro i
          obtain ⟨hp, hl, hm⟩ := ih i
          refine ⟨hp, fun a cf h' => ?_, fun y h' => ?_⟩
          · dsimp only at h'
            by_cases hij : i = j
            · subst hij; simp at h'
            · rw [Function.update_of_ne hij] at h'; exact hl a cf h'
          · dsimp only at h'
            by_cases hij : i = j
            · subst hij; simp at h'
            · rw [Function.update_of_ne hij] at h'; exact hm y h'
        · exact ih
      · simp only [PlaneEvents.EState.mrun, hj, ite_false]
        exact PlaneEvents.stayInv_run _ _ _ _ hstay hpath ih

end

end MobilityMatters.Survey.MutualVisibility.Shared
