module

public import MobilityMatters.Basic

@[expose] public section

/-!
# Frames: disorientation as a group action

The adversary of a robot system may place each robot in its own local coordinate
system, and the *frames* axis of the survey is exactly the question of how much the
robots agree about those coordinate systems.  This file makes that question
precise, once and for all, in a way that every domain can reuse.

The picture is the following.

* A **disorientation** is an element of a group `G`: the change of frame that takes
  one local coordinate system to another.  The group `G` acts on the **snapshots**
  (what a robot sees when it looks): applying a frame to a snapshot is changing the
  point of view from which the snapshot is seen.

* The value of an agreement axis is a **group of frames** `H ≤ G`: the subgroup of
  the disorientations the adversary may use.  `H = G` is the value *no agreement*
  (the adversary may give every robot any frame); the smaller `H` is, the more the
  robots agree.  The compass is the trivial group of frames, `H = {1}`.

* The frames of an execution are **self-consistent** when each robot keeps the same
  frame for the whole execution, and **self-inconsistent** when the adversary
  re-chooses a robot's frame in every round.  The second is the weaker assumption
  (the adversary has more freedom): it is the model of the self-inconsistent robots
  of [Darwich2023Torus], §2, and of the two robots of [Izumi2012TwoRobots]; the first
  is the model of [Rauch2021Chirality].

The strength of an axis value is thus the *reverse* of the inclusion of its group of
frames: the stronger the agreement, the smaller the group of frames the adversary
may use.  The order of the survey's `frames` axis for the plane is

  `none  <  chirality  <  compass`   and   `none  <  oneAxis  <  compass`,

with `chirality` and `oneAxis` incomparable (they are the two values of level 1),
which is exactly what the groups of frames below give: `SO(2)` and the stabiliser
of the North direction are incomparable subgroups of `O(2)`, and their intersection
is the trivial group of frames, the compass.

Two instances are given.

* **The plane.**  `G` is the group of the similarities that fix the robot's own
  position: a positive scaling composed with an orthogonal map of `O(2)`.  The
  groups of frames are the whole group (no agreement), the rotations `SO(2)`
  (common chirality), the stabiliser of the North direction (one-axis agreement) and
  the trivial rotation (common compass).  These are related to the frames of
  `MobilityMatters.Plane` (`Plane.Frame`, `Plane.CommonChirality`, `Plane.OneAxis`,
  `Plane.Compass`), which is where the survey's plane model is written.  This
  instance is in `MobilityMatters/Plane/Frames.lean`, in the namespace
  `MobilityMatters.Common.Plane`.

* **The ring.**  `G` is `ZMod 2`: the only disorientation of a ring is the *flip*,
  which traverses the ring the other way round.  Common chirality on a ring is the
  trivial group of frames, so that the adversary may not flip the ring; this is the
  `chirality` axis of the survey's `exploration-luminous` family
  ([Blin2010Exclusive], [Bramas2023Chirality], [Rauch2021Chirality]).

The generic part of this file has no geometry; the instances are stated in the
survey's terminology, and the plane instance has to be related to the frames of
`Plane/Robots.lean`.
-/

namespace MobilityMatters.Common

open AtlasAxis

/-! ## The group of disorientations -/

variable {G : Type*} [Group G]

/-- The **frames** the adversary may choose: a group of frames is a subgroup of the
group `G` of disorientations. -/
abbrev FrameSet (G : Type*) [Group G] := Subgroup G

/-- The **trivial group of frames**: the identity is the only frame the adversary
may use.  This is the group of frames of the compass in the plane, and of the
common chirality on a ring. -/
def trivialFrames (G : Type*) [Group G] : Subgroup G where
  carrier := {1}
  mul_mem' := by
    intro a b ha hb
    show a * b ∈ ({1} : Set G)
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha
    subst hb
    simp
  one_mem' := by
    show (1 : G) ∈ ({1} : Set G)
    simp
  inv_mem' := by
    intro x hx
    show x⁻¹ ∈ ({1} : Set G)
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    simp

/-- The trivial group of frames is contained in every group of frames: the compass
is the weakest restriction on the frames the adversary may use. -/
theorem trivialFrames_le {G : Type*} [Group G] (H : FrameSet G) : trivialFrames G ≤ H := by
  intro x hx
  simp only [trivialFrames] at hx
  subst hx
  exact H.one_mem

/-- An **axis value** of an agreement axis: the group of frames the adversary may
use.  The whole group of disorientations is the value *no agreement*. -/
structure AxisValue (G : Type*) [Group G] where
  /-- the group of frames the adversary may use -/
  frames : FrameSet G

namespace AxisValue

/-- **No agreement**: the adversary may choose any frame. -/
def none (G : Type*) [Group G] : AxisValue G := ⟨⊤⟩

/-- The axis value `b` assumes at least as much as the axis value `a` when every
frame the adversary may choose under `b` is also allowed under `a`, that is, when
the group of frames of `b` is a subgroup of the group of frames of `a`.

This is the survey's order on an agreement axis, read on the groups of frames: the
stronger the agreement, the *smaller* the group of frames the adversary may use. -/
def AssumesLess (a b : AxisValue G) : Prop := b.frames ≤ a.frames

theorem assumesLess_refl (a : AxisValue G) : AssumesLess a a := fun _ hx => hx

theorem assumesLess_trans {a b c : AxisValue G} (h₁ : AssumesLess a b) (h₂ : AssumesLess b c) :
    AssumesLess a c := fun _ hx => h₁ (h₂ hx)

theorem assumesLess_antisymm {a b : AxisValue G} (h₁ : AssumesLess a b) (h₂ : AssumesLess b a) :
    a = b := by
  obtain ⟨ha⟩ := a
  obtain ⟨hb⟩ := b
  simp only [AxisValue.mk.injEq]
  exact Subgroup.ext fun x => ⟨fun hx => h₂ hx, fun hx => h₁ hx⟩

/-- **No agreement** assumes less than every other value of the axis. -/
theorem none_assumesLess (a : AxisValue G) : AssumesLess (none G) a := fun _ _ => trivial

/-- The group of frames of `b` is a subgroup of the group of frames of `a` exactly
when `b` assumes at least as much as `a`. -/
theorem frames_le_iff_assumesLess (a b : AxisValue G) :
    b.frames ≤ a.frames ↔ AssumesLess a b := Iff.rfl

end AxisValue

/-- The values of an **agreement axis**: what the robots agree on.  They are the
values of the survey's `frames` axis for the plane (`MobilityMatters.Plane.Frames`)
and, restricted to `none` and `chirality`, the values of the survey's `chirality`
axis for a ring. -/
inductive Agreement where
  /-- **No agreement**: the robots agree on nothing. -/
  | none
  /-- **Common chirality**: the robots agree on the orientation of the plane. -/
  | chirality
  /-- **One-axis agreement**: the robots agree on the direction and the orientation
  of one axis. -/
  | oneAxis
  /-- **Common compass**: the robots agree on the directions and the orientations of
  both axes. -/
  | compass
  deriving DecidableEq

instance : AtlasAxis Agreement where
  level | .none => 0 | .chirality => 1 | .oneAxis => 1 | .compass => 2
  none := .none
  level_eq_zero_iff a := by cases a <;> simp

/-- The frames of the `n` robots in one round. -/
abbrev FrameChoice (G : Type*) (n : ℕ) := Fin n → G

/-- The frames the adversary chooses, round after round: the adversary's *frame
schedule*. -/
abbrev FrameSchedule (G : Type*) (n : ℕ) := ℕ → FrameChoice G n

/-- Whether the adversary may re-choose the frame of a robot in every round. -/
inductive FrameMode where
  /-- **Self-consistent** frames: the frame of a robot is fixed for the whole
  execution, so the robot's local coordinate system never changes. -/
  | selfConsistent
  /-- **Self-inconsistent** frames: the adversary re-chooses the frame of a robot in
  every round, so the robot's local coordinate system may change from one round to
  the next. -/
  | selfInconsistent

/-- The frames an execution may use under an axis value: every frame the adversary
uses is one the value allows, and in the self-consistent model each robot keeps its
frame for the whole execution. -/
def FramesAllowed (G : Type*) [Group G] (v : AxisValue G) :
    FrameMode → (n : ℕ) → FrameSchedule G n → Prop
  | .selfConsistent, _, f => (∀ t i, f t i ∈ v.frames) ∧ (∀ t i, f t i = f 0 i)
  | .selfInconsistent, _, f => ∀ t i, f t i ∈ v.frames

/-- An execution with self-consistent frames is one the self-inconsistent model
allows: the self-inconsistent model is the weaker assumption, the adversary has more
freedom. -/
theorem FramesAllowed.of_selfConsistent {v : AxisValue G} {n : ℕ} {f : FrameSchedule G n}
    (h : FramesAllowed G v .selfConsistent n f) : FramesAllowed G v .selfInconsistent n f :=
  h.1

/-- Under the trivial group of frames the adversary has no frame to change, so
every execution is self-consistent. -/
theorem FramesAllowed.selfConsistent_of_trivial {n : ℕ} {f : FrameSchedule G n}
    (h : FramesAllowed G ⟨trivialFrames G⟩ .selfInconsistent n f) :
    ∀ t i, f t i = f 0 i := by
  intro t i
  have h1 : f t i = 1 := by simpa [trivialFrames] using h t i
  have h0 : f 0 i = 1 := by simpa [trivialFrames] using h 0 i
  rw [h1, h0]

/-- If the axis value allows a frame other than the identity, the adversary can make
the frames self-inconsistent: the two models then differ. -/
theorem FramesAllowed.exists_not_selfConsistent {v : AxisValue G} {n : ℕ} (hn : 0 < n)
    (h : ∃ g ∈ v.frames, g ≠ 1) :
    ∃ f : FrameSchedule G n, FramesAllowed G v .selfInconsistent n f ∧
      ¬ ∀ t i, f t i = f 0 i := by
  obtain ⟨g, hg, hgne⟩ := h
  obtain ⟨i⟩ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ⟨fun t _ => if t = 0 then 1 else g, ?_, ?_⟩
  · intro t _
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht, hg]
  · intro hcons
    have hgi : g = 1 := by
      have h1 := hcons 1 i
      simpa using h1
    exact hgne hgi

/-- The **relative frame** of two robots: the change of frame from the frame of the
robot `i` to the frame of the robot `j`. -/
def RelativeFrame {G : Type*} [Group G] {n : ℕ} (f : FrameChoice G n) (i j : Fin n) : G :=
  f j * (f i)⁻¹

/-- The robots **agree on the axis value** `v`: the frames they use are all in the
group of frames `v`, so that what `v` names (the orientation, the north direction,
...) is the same for all of them. -/
def AgreeOn {G : Type*} [Group G] {n : ℕ} (v : AxisValue G) (f : FrameChoice G n) : Prop :=
  ∀ i, f i ∈ v.frames

/-- Two robots agree on the axis value `v` when the change of frame between them
lies in the group of frames `v`. -/
def AgreeOnRelatively {G : Type*} [Group G] {n : ℕ} (v : AxisValue G) (f : FrameChoice G n) : Prop :=
  ∀ i j, RelativeFrame f i j ∈ v.frames

/-- If the frames of the robots lie in the group of frames `v`, then they agree
relatively: the change of frame between two robots lies in `v` as well. -/
theorem agreeOnRelatively_of_agreeOn {v : AxisValue G} {n : ℕ} {f : FrameChoice G n}
    (h : AgreeOn v f) : AgreeOnRelatively v f := by
  intro i j
  exact v.frames.mul_mem (h j) (v.frames.inv_mem (h i))

/-- The **snapshot** a robot with frame `g` takes: the world's snapshot, seen
through the frame `g`.  The group of disorientations acts on the snapshots by
changing the point of view. -/
def SeenThrough {Snap : Type*} [MulAction G Snap] (g : G) (c : Snap) : Snap :=
  g • c

/-- The identity frame does not change the snapshot. -/
theorem SeenThrough_one {Snap : Type*} [MulAction G Snap] (c : Snap) :
    SeenThrough (1 : G) c = c := by
  simp [SeenThrough]

/-! ## The ring -/

namespace Ring

/-- The **flip group of a ring**: the two-element group of the changes of
orientation of a ring.  The identity leaves the ring as it is labelled; the flip
traverses the ring the other way round.  It is the additive group of `ZMod 2`,
presented multiplicatively. -/
abbrev RingFlip := Multiplicative (ZMod 2)

/-- The identity of the flip group: the ring is traversed as it is labelled. -/
def RingFlip.id : RingFlip := 1

/-- The **flip**: the ring is traversed the other way round. -/
def RingFlip.flip : RingFlip := Multiplicative.ofAdd 1

theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

theorem zmod2_one_add_one : (1 : ZMod 2) + (1 : ZMod 2) = 0 := by decide

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hv : a.val < 2 := a.isLt
  have h : a.val = 0 ∨ a.val = 1 := by omega
  rcases h with h | h
  · refine Or.inl ?_
    have ha := ZMod.natCast_zmod_val a
    rw [h] at ha
    exact ha.symm
  · refine Or.inr ?_
    have ha := ZMod.natCast_zmod_val a
    rw [h] at ha
    exact ha.symm

/-- The flip is not the identity: the adversary really can reverse a ring. -/
theorem RingFlip.flip_ne_id : RingFlip.flip ≠ RingFlip.id := by
  intro h
  have h' := congrArg Multiplicative.toAdd h
  simp [RingFlip.flip, RingFlip.id] at h'

/-- The flip is an involution: flipping a ring twice gives the ring back. -/
theorem RingFlip.flip_sq : RingFlip.flip * RingFlip.flip = 1 := by
  show Multiplicative.ofAdd ((1 : ZMod 2) + (1 : ZMod 2)) = 1
  rw [zmod2_one_add_one]
  rfl

/-- The nodes of a ring of `n` nodes. -/
abbrev RingNode (n : ℕ) := ZMod n

/-- A configuration of the robots on a ring. -/
abbrev RingConfig (n : ℕ) (α : Type*) := RingNode n → α

/-- The **reversal** of a configuration of a ring: the ring is traversed the other
way round. -/
def RingConfig.rev {n : ℕ} {α : Type*} (c : RingConfig n α) : RingConfig n α := fun x => c (-x)

/-- Reversing a configuration twice gives it back. -/
theorem RingConfig.rev_rev {n : ℕ} {α : Type*} (c : RingConfig n α) :
    c.rev.rev = c := by
  funext x
  simp [RingConfig.rev]

/-- The action of the flip group on a configuration of the ring: the identity leaves
it as it is, the flip reverses it. -/
def RingConfig.addAction {n : ℕ} {α : Type*} (a : ZMod 2) (c : RingConfig n α) :
    RingConfig n α := if a = 0 then c else c.rev

instance : AddAction (ZMod 2) (RingConfig n α) where
  vadd := RingConfig.addAction
  zero_vadd := by
    intro c
    show RingConfig.addAction 0 c = c
    simp [RingConfig.addAction]
  add_vadd := by
    intro a b c
    show RingConfig.addAction (a + b) c = RingConfig.addAction a (RingConfig.addAction b c)
    rcases zmod2_cases a with ha | ha <;> rcases zmod2_cases b with hb | hb <;>
      simp [ha, hb, RingConfig.addAction, zmod2_one_add_one, RingConfig.rev_rev]

/-- The flip reverses a configuration of the ring. -/
theorem RingConfig.flip_act {n : ℕ} {α : Type*} (c : RingConfig n α) :
    (RingFlip.flip : Multiplicative (ZMod 2)) • c = c.rev := by
  show RingConfig.addAction 1 c = c.rev
  simp [RingConfig.addAction]

/-- **No agreement** on a ring: the adversary may flip the ring, so the robots may
traverse it in either direction. -/
def noAgreement : AxisValue RingFlip := ⟨⊤⟩

/-- **Common chirality** on a ring: the robots agree on the direction in which the
ring is traversed, so the adversary may not flip it. -/
def commonChirality : AxisValue RingFlip := ⟨trivialFrames RingFlip⟩

/-- The flip is one of the frames the adversary may use when there is no agreement. -/
theorem RingFlip.flip_mem_noAgreement : (RingFlip.flip : RingFlip) ∈ noAgreement.frames :=
  Subgroup.mem_top _

/-- The flip is not one of the frames the adversary may use under the common
chirality: the robots agree on the direction in which the ring is traversed. -/
theorem RingFlip.flip_not_mem_commonChirality :
    (RingFlip.flip : RingFlip) ∉ commonChirality.frames := by
  intro h
  simp only [commonChirality, trivialFrames] at h
  exact RingFlip.flip_ne_id h

/-- The group of frames of the common chirality is a subgroup of the group of frames
of no agreement: common chirality is the stronger agreement. -/
theorem commonChirality_frames_le : commonChirality.frames ≤ noAgreement.frames := le_top

/-- In the survey's order, no agreement assumes less than common chirality. -/
theorem noAgreement_assumesLess_commonChirality :
    AxisValue.AssumesLess noAgreement commonChirality := fun _ _ => trivial

/-- The values of the `chirality` axis of a ring, as the survey records them. -/
inductive RingChirality where
  /-- the robots may traverse the ring in either direction -/
  | none
  /-- the robots agree on the direction in which the ring is traversed -/
  | common
  deriving DecidableEq

instance : AtlasAxis RingChirality where
  level | .none => 0 | .common => 1
  none := .none
  level_eq_zero_iff a := by cases a <;> simp

/-- The values of the `chirality` axis of a ring, read as groups of frames: no
agreement lets the adversary flip the ring, common chirality does not. -/
def RingChirality.toAxisValue : RingChirality → AxisValue RingFlip
  | .none => noAgreement
  | .common => commonChirality

/-- The survey's order on the `chirality` axis of a ring: no agreement assumes less
than common chirality. -/
theorem RingChirality.toAxisValue_order :
    AxisValue.AssumesLess (RingChirality.none.toAxisValue) (RingChirality.common.toAxisValue) :=
  noAgreement_assumesLess_commonChirality

end Ring


end MobilityMatters.Common
