module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.EventRunExists
public import MobilityMatters.Assemble.Plane.Assumptions.Model.FramePersistence

@[expose] public section

/-!
# Frame persistence: the default is today's reading, and the inclusion (hub task 1407)

| source | Lean name | status |
|---|---|---|
| engine finding `PE-frames-per-activation`, the option `Parts.framePersistence` | `framesOkRun_perActivation` | PROVED by rewriting with `hp`, then `Iff.rfl` |
| same | `readings_frames_perActivation` | PROVED by rewriting with `hp`, then `Iff.rfl` |
| inclusion: a per-run event adversary is a per-activation one | `framesOkRun_of_perRun` | PROVED |
| inclusion for the round readings' `frames` | `readings_frames_of_perRun` | PROVED |
| strictness of the per-run reading (generic) | `exists_perActivation_not_perRun` (in `FramePersistence.lean`) | PROVED |
| non-vacuity, event runs, every team size | `exists_admitted_eventRun_perRun` (from the generic `exists_admitted_eventRun`) | PROVED |
| non-vacuity, per-run round runs at team 3 | `exists_admitted_roundRun_perRun` (in `FramePersistenceTransfer.lean`) | PROVED for ASYNC and no faults |
| strictness at the level of an event adversary sequence at team 3 | `exists_framesOkRun_perActivation_not_perRun` (in `FramePersistenceTransfer.lean`) | PROVED for no agreement and variable unit |

The generator opt-in (`PLANE_FRAME_PERSISTENCE`) is the coordinator's step 2b.
-/

namespace MobilityMatters.Assemble.Plane.Compose

open MobilityMatters.Common MobilityMatters.Plane

/-- **Default reading**: with `.perActivation` the event frames constraint is exactly the frames
group constraint of the engine before this option. -/
theorem framesOkRun_perActivation (X : Parts) (hp : X.framePersistence = .perActivation)
    (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (adv : ℕ → (PlaneAlgo.system axes alg).Adv) :
    X.framesOkRun axes alg adv ↔
      axes.unit.withUnit
        (∀ m, ∀ i, Frame.similarity ((show PlaneAdv k from adv m).frames i) ∈
          X.frames.group.frames)
        (fun m i => ((show PlaneAdv k from adv m).frames i).scale) := by
  unfold Parts.framesOkRun
  rw [hp]
  exact Iff.rfl

/-- **Default reading** of the round readings' `frames`. -/
theorem readings_frames_perActivation (X : Parts) (hp : X.framePersistence = .perActivation)
    (axes : PlaneAxes) (goal : PlaneGoal) (k : ℕ) (alg : PlaneAlgo axes k)
    (e : PlaneRun axes alg) :
    (X.readings axes goal).frames k alg e ↔
      axes.unit.withUnit
        (Common.FramesAllowed Common.Plane.Similarity X.frames.group
          .selfInconsistent k (fun t i => Frame.similarity ((e.adv t).frames i)))
        (fun t i => ((e.adv t).frames i).scale) := by
  change axes.unit.withUnit
      (Common.FramesAllowed Common.Plane.Similarity X.frames.group
        X.framePersistence.mode k (fun t i => Frame.similarity ((e.adv t).frames i)))
      (fun t i => ((e.adv t).frames i).scale) ↔ _
  rw [hp]
  exact Iff.rfl

/-- **Inclusion** (event runs): the frames of a per-run adversary meet the per-activation
constraint. -/
theorem framesOkRun_of_perRun (X : Parts) (hp : X.framePersistence = .perRun)
    (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (adv : ℕ → (PlaneAlgo.system axes alg).Adv) (h : X.framesOkRun axes alg adv) :
    ({ X with framePersistence := .perActivation } : Parts).framesOkRun axes alg adv := by
  unfold Parts.framesOkRun at h ⊢
  rw [hp] at h
  exact PlaneUnit.withUnit.map h (fun hh => hh.1) id

/-- **Inclusion** (round runs): the round readings' `frames` of a per-run variant imply those of
the same variant per activation. -/
theorem readings_frames_of_perRun (X : Parts)
    (axes : PlaneAxes) (goal : PlaneGoal) (k : ℕ) (alg : PlaneAlgo axes k)
    (e : PlaneRun axes alg) (h : (X.readings axes goal).frames k alg e) :
    (({ X with framePersistence := .perActivation } : Parts).readings axes goal).frames k alg e := by
  change axes.unit.withUnit
      (Common.FramesAllowed Common.Plane.Similarity X.frames.group
        X.framePersistence.mode k (fun t i => Frame.similarity ((e.adv t).frames i)))
      (fun t i => ((e.adv t).frames i).scale) at h
  change axes.unit.withUnit
      (Common.FramesAllowed Common.Plane.Similarity X.frames.group
        Assumptions.Model.FramePersistence.perActivation.mode k
        (fun t i => Frame.similarity ((e.adv t).frames i)))
      (fun t i => ((e.adv t).frames i).scale)
  have h' := PlaneUnit.withUnit.map h
    (fun hh => Assumptions.Model.FramePersistence.framesAllowed_selfInconsistent hh) id
  exact h'

/-- **Non-vacuity (event runs)**: for the parts at `.perRun` (any parts, any team size, so team 3)
some fault-free event run is admitted from every initial configuration. -/
theorem exists_admitted_eventRun_perRun (X : Parts) {axes : PlaneAxes} {k : ℕ}
    {alg : PlaneAlgo axes k}
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (hev : X.scheduler.eventRun = none := by rfl) :
    ∃ (r : PlaneEventRun axes alg) (d : PlaneEventCrash r),
      ({ X with framePersistence := .perRun } : Parts).eventAdmitted axes c₀ r d ∧
        d.crashed = ∅ :=
  exists_admitted_eventRun { X with framePersistence := .perRun } c₀ hev

end MobilityMatters.Assemble.Plane.Compose
