module

public import MobilityMatters.Common.Frames

@[expose] public section

/-!
# Frames fixed per run or per activation (hub task 1407, engine finding `PE-frames-per-activation`)

An option of the plane engine: whether the adversary chooses a robot's local frame (axes, unit of
distance, chirality; the similarity `Frame.similarity`, not the origin, which moves with the robot)
**once per run** or **anew at every activation**.

| source | Lean name | status |
|---|---|---|
| [Feletti2023Schedulers] §2.4 p. 4 ("its own local coordinate system ωr, unit distance, and chirality"); [Feletti2018Opaque] p. 4; [Feletti2023Log] p. 3; [Dieudonne2010Leader] §2 ("Each robot has its own local coordinate system and unit measure"); [Bose2021Opaque] p. 6 ("the local coordinate systems of the robots are persistent") | `FramePersistence.perRun` | definition |
| the reading of the engine before this option (frames re-chosen at every activation) | `FramePersistence.perActivation` (default) | definition |

`FramePersistence.guard p P Q` is `P` for `.perActivation` (definitionally) and `P ∧ Q` for
`.perRun`: `P` is the frames constraint of today's engine and `Q` says that the frames do not
change.  `FramePersistence.mode` is the matching `Common.FrameMode` of the round readings.  Which
variant reads which value is the generator's table (`PLANE_FRAME_PERSISTENCE`), not this file's;
the default leaves every model as it was.
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model

open MobilityMatters.Common

/-- Whether a robot's frame is fixed for the whole run or re-chosen at every activation. -/
inductive FramePersistence where
  /-- the adversary may change every robot's frame at every activation (the default) -/
  | perActivation
  /-- the adversary fixes each robot's frame once, for the whole run -/
  | perRun
  deriving DecidableEq, Repr

namespace FramePersistence

/-- The frame mode of the round readings: self-inconsistent per activation, self-consistent per
run. -/
def mode : FramePersistence → FrameMode
  | .perActivation => .selfInconsistent
  | .perRun => .selfConsistent

/-- The frames constraint `P` of the event readings, with the persistence `Q` of the frames
conjoined for `.perRun`; for `.perActivation` it *is* `P`, definitionally. -/
def guard : FramePersistence → Prop → Prop → Prop
  | .perActivation, P, _ => P
  | .perRun, P, Q => P ∧ Q

@[simp] theorem mode_perActivation : perActivation.mode = .selfInconsistent := rfl

@[simp] theorem mode_perRun : perRun.mode = .selfConsistent := rfl

@[simp] theorem guard_perActivation (P Q : Prop) : perActivation.guard P Q ↔ P := Iff.rfl

@[simp] theorem guard_perRun (P Q : Prop) : perRun.guard P Q ↔ P ∧ Q := Iff.rfl

/-- The guard gives the constraint `P`, whatever the persistence. -/
theorem guard_left {p : FramePersistence} {P Q : Prop} (h : p.guard P Q) : P := by
  cases p
  · exact h
  · exact h.1

/-- Build the guard from the constraint and the persistence. -/
theorem guard_intro {p : FramePersistence} {P Q : Prop} (hP : P) (hQ : Q) : p.guard P Q := by
  cases p
  · exact hP
  · exact ⟨hP, hQ⟩

/-- The guard is monotone in both arguments. -/
theorem guard_map {p : FramePersistence} {P Q P' Q' : Prop} (hP : P → P') (hQ : Q → Q')
    (h : p.guard P Q) : p.guard P' Q' := by
  cases p
  · exact hP h
  · exact ⟨hP h.1, hQ h.2⟩

/-- **Inclusion**: the per-run guard implies the guard of every persistence. -/
theorem guard_of_perRun {p : FramePersistence} {P Q : Prop} (h : perRun.guard P Q) :
    p.guard P Q :=
  guard_intro h.1 h.2

/-- The guard is the constraint and, per run, the persistence. -/
theorem guard_iff (p : FramePersistence) (P Q : Prop) :
    p.guard P Q ↔ P ∧ (p = .perRun → Q) := by
  cases p
  · exact ⟨fun h => ⟨h, fun h' => FramePersistence.noConfusion h'⟩, fun h => h.1⟩
  · exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 rfl⟩⟩

section Frames

variable {G : Type*} [Group G] {v : AxisValue G} {n : ℕ} {f : FrameSchedule G n}

/-- The frames allowed in the mode of a persistence are allowed per activation. -/
theorem framesAllowed_selfInconsistent {p : FramePersistence}
    (h : FramesAllowed G v p.mode n f) : FramesAllowed G v .selfInconsistent n f := by
  cases p
  · exact h
  · exact FramesAllowed.of_selfConsistent h

/-- Frames allowed per activation that never change are allowed in the mode of every
persistence. -/
theorem framesAllowed_intro {p : FramePersistence} (h : FramesAllowed G v .selfInconsistent n f)
    (hc : ∀ t i, f t i = f 0 i) : FramesAllowed G v p.mode n f := by
  cases p
  · exact h
  · exact ⟨h, hc⟩

/-- **Inclusion**: frames allowed per run are allowed in the mode of every persistence. -/
theorem framesAllowed_of_perRun {p : FramePersistence}
    (h : FramesAllowed G v perRun.mode n f) : FramesAllowed G v p.mode n f :=
  framesAllowed_intro (FramesAllowed.of_selfConsistent h) h.2

/-- The mode of a persistence is its guard on the per-activation constraint. -/
theorem framesAllowed_mode_iff (p : FramePersistence) :
    FramesAllowed G v p.mode n f ↔
      p.guard (FramesAllowed G v .selfInconsistent n f) (∀ t i, f t i = f 0 i) := by
  cases p <;> exact Iff.rfl

/-- **Strictness**: when the group of frames has a frame other than the identity, some frame
schedule is allowed per activation and not per run. -/
theorem exists_perActivation_not_perRun (hn : 0 < n) (h : ∃ g ∈ v.frames, g ≠ 1) :
    ∃ f : FrameSchedule G n, FramesAllowed G v perActivation.mode n f ∧
      ¬ FramesAllowed G v perRun.mode n f := by
  obtain ⟨f, hf, hnc⟩ := FramesAllowed.exists_not_selfConsistent (v := v) hn h
  exact ⟨f, hf, fun h' => hnc h'.2⟩

end Frames

end FramePersistence

end MobilityMatters.Assemble.Plane.Assumptions.Model
