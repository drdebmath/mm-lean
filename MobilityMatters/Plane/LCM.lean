module

public import MobilityMatters.Plane.Robots
public import MobilityMatters.Plane.Frames
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Common.Multiplicity
public import MobilityMatters.Common.Frames
public import MobilityMatters.Common.Memory

@[expose] public section

/-!
# Look–Compute–Move for robots in the plane

This file is the plane's instance of the Look–Compute–Move engine of
`MobilityMatters.Common.Round`: it says what the world of the robots in the plane
consists of, what a robot *looks* at, and what it may *do*.

The model is the one of [Suzuki1999Formation] and [Flocchini2012Book]: `n`
anonymous robots are points of the Euclidean plane; in every round each robot
performs one atomic **Look–Compute–Move** cycle.

* The **position** of a robot is a point of the plane (`Plane.P`).
* The **snapshot** a robot takes in *Look* is the configuration *in its own local
  coordinate system*: the frame it uses (`Plane.Frame`: an origin, a unit of
  length and an orthogonal map), its own position in that frame, and the
  positions of the robots it sees, also in that frame.  What the snapshot
  contains about the other robots is restricted by the **visibility** axis
  (unlimited, or a radius `V`) and by the **multiplicity-detection** axis (the
  robot may see only the occupied points, may see which of them hold more than
  one robot, or may see exactly how many robots each of them holds).
* The **action** a robot's *Compute* returns is a *destination in local
  coordinates*: the point of the plane it wants to reach, written in its own
  frame.
* The **adversary** chooses, in every round, the frame of every robot and --
  when the moves are not rigid -- where each robot stops on the way to its
  destination ([Prencipe2007Impossibility], §2: a non-rigid move covers at least
  a distance `δ`, unless the robot reaches its destination).

Two properties are proved here.

* Under **rigid** moves a robot that is active in a round ends the round
  exactly at its destination: the move is not shortened by the adversary.
* Two robots that share a frame and that both move to the midpoint between them
  **gather in one round** under FSYNC: this is the elementary example of
  [Suzuki1999Formation], §2, in the plane.  The same holds when the two robots
  use *different* frames -- the point at which they meet is the midpoint of
  their two positions, and a frame is a similarity, which preserves the
  midpoints -- so that the two robots gather under a common compass as well,
  whatever origin and unit of length they use.

The file also records the inclusions between the values of the axes it uses: a
stronger level of multiplicity detection determines a weaker one, and unlimited
visibility determines limited visibility, so that an algorithm written for the
weaker assumption runs under the stronger one.

The **multiplicity-detection** axis is the one of `MobilityMatters.Common`:
the plane defines no value of its own, and the three snapshots of
`Plane/Robots.lean` are the three common views of the same configuration
(`plainSnapshot_eq_observe_none`, `weakSnapshot_eq_observe_weak`,
`strongSnapshot_eq_observe_strong`).

The **light** the robots carry is the axis of `MobilityMatters.Common.Memory`:
the system `planeLightSystem` is the plane's system with a light of `c`
colours, and the *Look* of the robots reads no more light than the light access
allows (`planeLightSystem_oblivious`, `planeLightSystem_fsta`,
`planeLightSystem_fcom`, `planeLightSystem_lumi`).

The **frames** the adversary may use are read on the group of the similarities,
as `MobilityMatters.Common.Frames` prescribes: the disorientation of a frame is
`Frame.similarity`, and the group of frames of an axis value is a subgroup of
the group of the similarities (`FramesOk`).
-/

namespace MobilityMatters.Plane

open MobilityMatters.Common (System Algorithm Configuration step Execution ExecUnder
  step_active_position Multiplicity Occupancy)

open MobilityMatters.Schedule (IsFSync)

open Classical

open scoped ENNReal

noncomputable section

variable {n : ℕ}

/-! ## The local coordinates of a frame

A frame `F` of `Plane/Robots.lean` is a local coordinate system: robot `r` sees
the point `x` (global) at `scale • R (x - origin)`.  We write the two
directions explicitly, because the *Look* phase reads the configuration in the
robot's frame and the *Move* phase writes the robot's destination back in the
global plane. -/

/-- The local coordinates of the global point `x` in the frame `F`: the point is
translated by `-F.origin`, turned by the rotation `F.R` and scaled by the unit
`F.scale`.  This is the map that `Plane.Frame` describes. -/
def Frame.toLocal (F : Frame) (x : P) : P :=
  WithLp.toLp (2 : ℝ≥0∞) (F.scale • (F.R.mulVec (WithLp.ofLp (x - F.origin))))

/-- The global point that the local point `u` denotes in the frame `F`: the
inverse of `Frame.toLocal`. -/
def Frame.toGlobal (F : Frame) (u : P) : P :=
  F.origin + WithLp.toLp (2 : ℝ≥0∞) (F.scale⁻¹ • (F.R.transpose.mulVec (WithLp.ofLp u)))

/-- Turning a vector by the frame and then by the frame again, with the
transposed rotation in between, gives the vector back: this is the meaning of
`F.orthogonal`, namely `Rᵀ R = 1`. -/
theorem Frame.rot_rot_transpose (F : Frame) (v : Fin 2 → ℝ) :
    F.R.transpose.mulVec (F.R.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, F.orthogonal, Matrix.one_mulVec]

/-- The same, with the transposed rotation first: `R Rᵀ = 1`.  For a square
matrix over a field, a left inverse is a two-sided inverse. -/
theorem Frame.rot_transpose_rot (F : Frame) (v : Fin 2 → ℝ) :
    F.R.mulVec (F.R.transpose.mulVec v) = v := by
  have h : F.R * F.R.transpose = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 2)) (A := F.R.transpose) (B := F.R)).1
      F.orthogonal
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- **A local point is turned back into the global point it came from.** -/
theorem Frame.toLocal_toGlobal (F : Frame) (u : P) : F.toLocal (F.toGlobal u) = u := by
  have h : (F.toLocal (F.toGlobal u)).ofLp = u.ofLp := by
    simp only [Frame.toLocal, Frame.toGlobal, WithLp.ofLp_toLp, add_sub_cancel_left,
      Matrix.mulVec_smul, Frame.rot_transpose_rot, smul_smul,
      mul_inv_cancel₀ F.scale_pos.ne', one_smul]
  exact (WithLp.equiv (2 : ℝ≥0∞) (Fin 2 → ℝ)).injective h

/-- **A global point is turned back into the local point it came from.** -/
theorem Frame.toGlobal_toLocal (F : Frame) (x : P) : F.toGlobal (F.toLocal x) = x := by
  have h : (F.toGlobal (F.toLocal x)).ofLp = x.ofLp := by
    simp only [Frame.toLocal, Frame.toGlobal, WithLp.ofLp_add, WithLp.ofLp_toLp,
      WithLp.ofLp_sub, add_sub_cancel, Matrix.mulVec_smul, Frame.rot_rot_transpose,
      smul_smul, inv_mul_cancel₀ F.scale_pos.ne', one_smul]
  exact (WithLp.equiv (2 : ℝ≥0∞) (Fin 2 → ℝ)).injective h

/-- The **midpoint** of two points of the plane. -/
def midpoint (p q : P) : P := (1 / 2 : ℝ) • (p + q)

/-- In the plane, the midpoint of a point with itself is that point. -/
theorem half_add_self (x : P) : (1 / 2 : ℝ) • (x + x) = x := by
  have h : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  rw [smul_add, ← add_smul, h, one_smul]

/-- **A frame preserves the midpoint**: the image of the midpoint of two local
points is the midpoint of their global images.

A frame is a *similarity* -- a translation, a rotation and a uniform scaling --
and a similarity is affine: it preserves the midpoints.  This is what makes the
midpoint algorithm of [Suzuki1999Formation], §2, work whatever frame the
adversary gives to the robots: the point they meet at is the midpoint of their
two positions, which does not depend on the frames. -/
theorem Frame.toGlobal_midpoint (F : Frame) (u v : P) :
    F.toGlobal (midpoint u v) = midpoint (F.toGlobal u) (F.toGlobal v) := by
  apply WithLp.ofLp_injective
  simp only [midpoint, Frame.toGlobal, WithLp.ofLp_add, WithLp.ofLp_smul]
  rw [Matrix.mulVec_smul, Matrix.mulVec_add]
  module

/-- **The frame of a robot does not change the midpoint of the positions of the
robots**: the global image of the midpoint of the local images is the midpoint
of the global positions. -/
theorem Frame.toLocal_toGlobal_midpoint (F : Frame) (p q : P) :
    F.toGlobal (midpoint (F.toLocal p) (F.toLocal q)) = midpoint p q := by
  rw [Frame.toGlobal_midpoint, Frame.toGlobal_toLocal, Frame.toGlobal_toLocal]

/-- The **frame of the global axes**: origin at the origin of the plane, unit of
length one, no rotation and no reflection.  Two robots that use this frame agree
on the axes, on their orientations and on the unit of length: this is the
*common compass* of the `frames` axis of [Suzuki1999Formation]. -/
def compassFrame : Frame where
  origin := 0
  scale := 1
  scale_pos := by norm_num
  R := 1
  orthogonal := by simp [Matrix.transpose_one]

/-- In the frame of the global axes, the local coordinates of a point are the
point itself. -/
theorem compassFrame_toLocal (x : P) : compassFrame.toLocal x = x := by
  simp [Frame.toLocal, compassFrame, Matrix.one_mulVec, one_smul, sub_zero]

/-- In the frame of the global axes, the global point of a local point is the
point itself. -/
theorem compassFrame_toGlobal (u : P) : compassFrame.toGlobal u = u := by
  simp [Frame.toGlobal, compassFrame, Matrix.transpose_one, Matrix.one_mulVec, one_smul,
    inv_one]

/-! ## The multiplicity-detection axis

How much a robot's snapshot tells about the number of robots at each occupied
point.  The axis itself is the one of `MobilityMatters.Common.Multiplicity`, and
so are the three *views* it comes with: at level `none` the view is the set of
occupied points, at level `weak` each occupied point is marked by whether it
holds more than one robot, and at level `strong` the view gives the number of
robots at every occupied point.  Here the level is a parameter of the system, so
that the same engine describes a robot with no multiplicity detection and a
robot with strong detection.

These are the plane's instances of the three snapshots of `Plane/Robots.lean`:
`plainSnapshot`, `weakSnapshot` and `strongSnapshot`.  (The weak snapshot of
`Plane/Robots.lean` marks the occupied points by a `Bool`, while the common
weak view marks them by the `Occupancy` of the point -- exactly one robot or
more than one.) -/

/-- The **multiplicity-detection axis of the plane** is the axis of
`MobilityMatters.Common.Multiplicity`: the plane defines no value of its own.
The snapshot of a robot carries the common view (`Multiplicity.View d P`) of the
configuration, and the three snapshots of `Plane/Robots.lean` are the three
common views of the same configuration. -/
abbrev MultiplicityAxis := Common.Multiplicity

/-- The **plain snapshot** of the plane's robots -- the set of the occupied
points -- is the common view of the configuration at the level `none`, that is,
the view of a robot without multiplicity detection. -/
theorem plainSnapshot_eq_observe_none (c : Config n) :
    plainSnapshot c = Multiplicity.observe .none (Finset.univ.val.map c) := by
  ext p
  simp [plainSnapshot, Multiplicity.observe]

/-- The **strong snapshot** of the plane's robots -- the multiset of the
positions of the robots -- is the multiset read off the common view at the
level `strong`, that is, the view of a robot that knows how many robots there
are at every occupied point. -/
theorem strongSnapshot_eq_observe_strong (c : Config n) :
    strongSnapshot c
      = Finsupp.toMultiset (Multiplicity.observe .strong (Finset.univ.val.map c)) := by
  rw [strongSnapshot, Multiplicity.observe, Multiset.toFinsupp_toMultiset]

/-- **The two marks of a point agree**: the `Bool` of the plane's weak snapshot
and the `Occupancy` of the common weak view mark a point that holds more than
one robot in the same way. -/
theorem decide_count_eq_decide_occ (m : Multiset P) (p : P) (hp : 0 < m.count p) :
    decide (1 < m.count p) = decide ((Occupancy.ofCount (m.count p)) = Occupancy.multiple) := by
  by_cases hone : m.count p = 1
  · have h1 : ¬ (1 < m.count p) := by simp [hone]
    have h2 : Occupancy.ofCount (m.count p) = Occupancy.single := by
      simp [Occupancy.ofCount, hone]
    simp [h1, h2]
  · have hne : 2 ≤ m.count p := by omega
    have h1 : 1 < m.count p := by omega
    have h2 : Occupancy.ofCount (m.count p) = Occupancy.multiple := by
      simp [Occupancy.ofCount, hone]
    simp [h1, h2]

/-- The **weak snapshot** of the plane's robots -- the occupied points, each of
them marked by whether it holds more than one robot -- is the common view of
the configuration at the level `weak`, with the occupancy of the point written
as a `Bool`: the point holds more than one robot exactly when the common view
marks it `multiple`. -/
theorem weakSnapshot_eq_observe_weak (c : Config n) :
    weakSnapshot c = (Multiplicity.observe .weak (Finset.univ.val.map c)).image
      (fun x => (x.1, decide (x.2 = Occupancy.multiple))) := by
  have hsup : (Finset.univ.image c) = (Finset.univ.val.map c).toFinset := by
    ext p
    simp
  rw [weakSnapshot, hsup, strongSnapshot]
  simp only [Multiplicity.observe]
  rw [Finset.image_image]
  apply Finset.image_congr
  intro p hp
  refine Prod.ext rfl ?_
  exact decide_count_eq_decide_occ _ p
    (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp))

/-- The support of a multiset of copies of one point is that point. -/
theorem Multiplicity.toFinset_two (p : P) : ({p, p} : Multiset P).toFinset = {p} := by
  ext q
  simp

/-- The support of a multiset of three copies of one point is that point. -/
theorem Multiplicity.toFinset_three (p : P) : ({p, p, p} : Multiset P).toFinset = {p} := by
  ext q
  simp

/-- The two robots at a point and the three robots at a point look the same to a
robot with weak multiplicity detection: the weak view does not tell how many
robots there are. -/
theorem Multiplicity.weak_same (p : P) :
    Multiplicity.observe .weak ({p, p} : Multiset P)
      = Multiplicity.observe .weak ({p, p, p} : Multiset P) := by
  have h2 : ({p, p} : Multiset P).toFinset = {p} := Multiplicity.toFinset_two p
  have h3 : ({p, p, p} : Multiset P).toFinset = {p} := Multiplicity.toFinset_three p
  have c1 : ({p, p} : Multiset P).count p = 2 := by simp
  have c2 : ({p, p, p} : Multiset P).count p = 3 := by simp
  simp only [Multiplicity.observe, h2, h3]
  apply Finset.ext
  intro x
  simp [Occupancy.ofCount]

/-- The two robots at a point and the three robots at a point do *not* look the
same to a robot with strong multiplicity detection: the strong view tells how
many robots there are. -/
theorem Multiplicity.strong_ne (p : P) :
    Multiplicity.observe .strong ({p, p} : Multiset P)
      ≠ Multiplicity.observe .strong ({p, p, p} : Multiset P) := by
  intro h
  have c1 : ({p, p} : Multiset P).count p = 2 := by simp
  have c2 : ({p, p, p} : Multiset P).count p = 3 := by simp
  have h' := congrArg (fun v : Multiplicity.View .strong P => v p) h
  simp [Multiplicity.observe, Multiset.toFinsupp_apply] at h'

/-! ## The visibility axis

How far a robot sees.  The plane model of `Plane/Robots.lean` already fixes the
two levels: `SeesUnlimited` (a robot sees every other robot) and `SeesLimited V`
(a robot sees exactly the robots within the distance `V`). -/

/-- The **visibility** axis of the plane: *unlimited* visibility (a robot sees
every other robot) or *limited* visibility with a radius `V` (a robot sees
exactly the robots within the distance `V`). -/
inductive Visibility where
  /-- Unlimited visibility. -/
  | unlimited : Visibility
  /-- Limited visibility with radius `V`. -/
  | limited : ℝ → Visibility
  deriving DecidableEq

/-- Whether the robot `i` sees the robot `j` under the visibility `vis`. -/
def Visibility.Sees (vis : Visibility) (c : Config n) (i j : Fin n) : Prop :=
  match vis with
  | .unlimited => SeesUnlimited c i j
  | .limited V => SeesLimited V c i j

/-- **Unlimited visibility sees everything**: what a robot with limited
visibility sees, a robot with unlimited visibility sees as well. -/
theorem Visibility.limited_sees_unlimited (V : ℝ) (c : Config n) (i j : Fin n) :
    SeesLimited V c i j → SeesUnlimited c i j :=
  fun h => ((seesLimited_of_unlimited V c i j).mp h).1

instance (vis : Visibility) (c : Config n) (i j : Fin n) :
    Decidable (Visibility.Sees vis c i j) := by
  cases vis with
  | unlimited =>
      unfold Visibility.Sees
      exact isTrue trivial
  | limited V =>
      unfold Visibility.Sees SeesLimited
      infer_instance

/-- The robots that the robot `i` sees. -/
def visibleRobots (vis : Visibility) (c : Config n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j ≠ i ∧ Visibility.Sees vis c i j

/-- The positions of the robots that the robot `i` sees, in the local coordinates
of the frame `F`: **its own position and** those of the robots it has in view.

A robot's snapshot is the set of the occupied points *including its own*
([Suzuki–Yamashita], [Prencipe2007Impossibility] §2): a robot that shares its point with
another one sees that point once, without multiplicity detection, exactly as it sees a
point it does not share.  A view that left the robot itself out would give it multiplicity
detection for free (`own ∈ seen` exactly when another robot shares its point), and every
impossibility that rests on equal views -- the black and the white robots of
[Prencipe2007Impossibility] -- would be false in the model. -/
def visiblePositions (vis : Visibility) (F : Frame) (c : Config n) (i : Fin n) : Multiset P :=
  F.toLocal (c i) ::ₘ (visibleRobots vis c i).val.map fun j => F.toLocal (c j)

/-- The restriction of a view to the positions that satisfy a predicate: the
positions that do not satisfy it are dropped.  This is what a robot with
limited visibility sees: the view of a robot with unlimited visibility,
restricted to the positions that are within its radius. -/
noncomputable def restrictView : (d : Multiplicity) → (p : P → Prop) →
    Multiplicity.View d P → Multiplicity.View d P
  | .none, p, s => s.filter p
  | .weak, p, s => s.filter fun x => p x.1
  | .strong, p, m => m.filter p

/-- **The restriction of a view is the view of the restricted configuration**: the
positions that are dropped are exactly the ones that do not satisfy the
predicate. -/
theorem observe_restrict (d : Multiplicity) (m : Multiset P) (p : P → Prop) :
    restrictView d p (Multiplicity.observe d m) = Multiplicity.observe d (m.filter p) := by
  cases d with
  | none =>
      simp only [restrictView, Multiplicity.observe]
      apply Finset.ext
      intro x
      simp [Multiset.mem_toFinset]
  | weak =>
      simp only [restrictView, Multiplicity.observe]
      apply Finset.ext
      intro x
      simp only [Finset.mem_filter, Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_filter]
      constructor
      · rintro ⟨⟨a, ha, hEq⟩, hpx⟩
        have hfst : x.1 = a := (congrArg Prod.fst hEq).symm
        have hpa : p a := by rwa [hfst] at hpx
        refine ⟨a, ⟨ha, hpa⟩, ?_⟩
        have hcount : (m.filter p).count a = m.count a := by simp [hpa]
        rw [hcount]
        exact hEq
      · rintro ⟨a, ⟨ha, hp⟩, hEq⟩
        have hcount : (m.filter p).count a = m.count a := by simp [hp]
        have hEq' : (a, Occupancy.ofCount (m.count a)) = x := by rw [hcount] at hEq; exact hEq
        have hfst : x.1 = a := (congrArg Prod.fst hEq').symm
        exact ⟨⟨a, ha, hEq'⟩, hfst ▸ hp⟩
  | strong =>
      simp only [restrictView, Multiplicity.observe]
      apply Finsupp.ext
      intro x
      simp [Finsupp.filter_apply, Multiset.toFinsupp_apply, Multiset.count_filter]

/-- **Unlimited visibility determines limited visibility**: the robots that a
robot with limited visibility sees are the robots that a robot with unlimited
visibility sees, restricted to those within the radius. -/
theorem Visibility.limited_visibleRobots (V : ℝ) (c : Config n) (i : Fin n) :
    visibleRobots (.limited V) c i
      = (visibleRobots .unlimited c i).filter (fun j => dist (c i) (c j) ≤ V) := by
  ext j
  simp only [visibleRobots]
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp [Finset.mem_univ, Visibility.Sees, SeesLimited, SeesUnlimited]

/-! ## The snapshot

What a robot sees when it looks. -/

/-- The **snapshot** of a robot in the plane: its own local coordinate system, its
own position in that system, and the robots it sees, in that system, at the
level `d` of multiplicity detection. -/
structure Snapshot (d : Multiplicity) where
  /-- The local coordinate system in which the robot sees the world. -/
  frame : Frame
  /-- The position of the robot itself, in its own local coordinates. -/
  own : P
  /-- The robots the robot sees, in its own local coordinates. -/
  seen : Multiplicity.View d P

/-- **A stronger multiplicity detection determines a weaker one**: the snapshot
at the level `d'` is read off the snapshot at the level `d`. -/
def Snapshot.Determines (d d' : Multiplicity) : Prop :=
  ∃ f : Snapshot d → Snapshot d',
    ∀ F own m, f ⟨F, own, Multiplicity.observe d m⟩ = ⟨F, own, Multiplicity.observe d' m⟩

/-- **Strong detection determines weak detection.** -/
theorem Snapshot.strong_determines_weak : Snapshot.Determines .strong .weak := by
  refine ⟨fun s => { frame := s.frame, own := s.own, seen := Multiplicity.weakOfStrong s.seen }, ?_⟩
  intro F own m
  simp [Multiplicity.observe_weak]

/-- **Weak detection determines no detection.** -/
theorem Snapshot.weak_determines_none : Snapshot.Determines .weak .none := by
  refine ⟨fun s => { frame := s.frame, own := s.own, seen := Multiplicity.noneOfWeak s.seen }, ?_⟩
  intro F own m
  rw [Multiplicity.observe_none]

/-- **Strong detection determines no detection.** -/
theorem Snapshot.strong_determines_none : Snapshot.Determines .strong .none := by
  refine ⟨fun s => { frame := s.frame, own := s.own, seen := Multiplicity.forget .none s.seen }, ?_⟩
  intro F own m
  simp [Multiplicity.forget_observe]

/-- **Unlimited visibility determines limited visibility**: the snapshot of a
robot with limited visibility is read off the snapshot of a robot with unlimited
visibility -- it is the same snapshot, with the view restricted to the positions
within the radius. -/
def Snapshot.restricts (d : Multiplicity) (V : ℝ) : Prop :=
  ∃ f : Snapshot d → Snapshot d, ∀ F own m,
    f ⟨F, own, Multiplicity.observe d m⟩
      = ⟨F, own, Multiplicity.observe d
          (m.filter fun u => dist (F.toGlobal own) (F.toGlobal u) ≤ V)⟩

/-- **Unlimited visibility determines limited visibility.** -/
theorem Snapshot.unlimited_determines_limited (d : Multiplicity) (V : ℝ) :
    Snapshot.restricts d V := by
  refine ⟨fun s =>
    { frame := s.frame
      own := s.own
      seen := restrictView d
        (fun u => dist (s.frame.toGlobal s.own) (s.frame.toGlobal u) ≤ V) s.seen }, ?_⟩
  intro F own m
  simp [observe_restrict]

/-! ## The adversary and the movement axis

The adversary chooses, in every round, the frame of every robot.  When the moves
are not rigid, it also chooses where each robot stops on the way to its
destination. -/

/-- The **movement** axis of the plane.

* `rigid`: every move ends at the computed destination (`Plane.RigidMove`).
* `nonRigid δ`: the robot moves along the segment to its destination and may be
  stopped, but only after travelling at least `δ` (or on reaching the
  destination) (`Plane.NonRigidMove`). -/
inductive Movement where
  /-- Rigid moves: the robot ends at its destination. -/
  | rigid : Movement
  /-- Non-rigid moves with a minimum distance `δ` travelled. -/
  | nonRigid : ℝ → Movement
  deriving DecidableEq

/-- The adversary's per-round choice for the robots in the plane: the frame of
each robot, and how far along the path to its destination each robot travels. -/
structure PlaneAdv (n : ℕ) where
  /-- The frame of each robot: the local coordinate system in which it sees the
  world in this round.  The adversary may change it in every round, which is the
  *self-inconsistent* model of [Izumi2012TwoRobots]. -/
  frames : Fin n → Frame
  /-- How far along the path to its destination each robot goes: `1` is the
  destination itself, `0` is the position the robot started from.  This is the
  adversary's choice of the stopping point of a non-rigid move. -/
  travel : Fin n → ℝ

/-- Where a robot stops when the adversary chooses the stopping point of its
move from `p` towards `D`: the point at the fraction `τ` of the path, unless
that would make the robot travel less than `δ`, in which case the robot travels
at least `δ` -- or reaches the destination, which is always allowed. -/
def stopPoint (p D : P) (τ δ : ℝ) : P :=
  if _h1 : 1 ≤ τ then D
  else if _h2 : 0 ≤ τ ∧ δ ≤ τ * dist p D then p + τ • (D - p)
  else if _h3 : 0 < δ ∧ δ ≤ dist p D then p + (δ / dist p D) • (D - p)
  else D

/-- The stopping point of a non-rigid move lies on the segment that joins the
robot's position to its destination. -/
theorem stopPoint_mem_segment (p D : P) (τ δ : ℝ) : stopPoint p D τ δ ∈ segment ℝ p D := by
  simp only [stopPoint]
  split_ifs with h1 h2 h3
  · exact right_mem_segment ℝ p D
  · have hlt : τ < 1 := lt_of_not_ge h1
    refine ⟨1 - τ, τ, by linarith, h2.1, by ring, ?_⟩
    simp only [smul_sub, one_smul, sub_smul]
    abel
  · have hD : 0 < dist p D := lt_of_lt_of_le h3.1 h3.2
    have hle : δ / dist p D ≤ 1 := (div_le_one hD).2 h3.2
    refine ⟨1 - δ / dist p D, δ / dist p D, by linarith,
      div_nonneg h3.1.le (le_of_lt hD), by ring, ?_⟩
    simp only [smul_sub, one_smul, sub_smul]
    abel
  · exact right_mem_segment ℝ p D

/-- The stopping point of a non-rigid move is either the destination itself, or
at least `δ` away from the position the robot started from. -/
theorem stopPoint_reaches_or_far (p D : P) (τ δ : ℝ) :
    stopPoint p D τ δ = D ∨ δ ≤ dist p (stopPoint p D τ δ) := by
  have hnorm : ‖D - p‖ = dist p D := by rw [norm_sub_rev, dist_eq_norm]
  simp only [stopPoint]
  split_ifs with _h1 h2 h3
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hsub : p - (p + τ • (D - p)) = -(τ • (D - p)) := by
      rw [sub_eq_add_neg, neg_add, add_neg_cancel_left]
    have hdist : dist p (p + τ • (D - p)) = τ * dist p D := by
      rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h2.1, hnorm]
    rw [hdist]
    exact h2.2
  · refine Or.inr ?_
    have hD : 0 < dist p D := lt_of_lt_of_le h3.1 h3.2
    have hsub : p - (p + (δ / dist p D) • (D - p)) = -((δ / dist p D) • (D - p)) := by
      rw [sub_eq_add_neg, neg_add, add_neg_cancel_left]
    have hdist : dist p (p + (δ / dist p D) • (D - p)) = δ := by
      rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg h3.1.le (le_of_lt hD)), hnorm,
        div_mul_cancel₀ _ hD.ne']
    rw [hdist]
  · exact Or.inl rfl

/-- **A non-rigid move stops on the path to the destination, having travelled at
least `δ`** ([Prencipe2007Impossibility], §2). -/
theorem stopPoint_nonRigid (p D : P) (τ δ : ℝ) : NonRigidMove δ p D (stopPoint p D τ δ) :=
  ⟨stopPoint_mem_segment p D τ δ, stopPoint_reaches_or_far p D τ δ⟩

/-! ## The frames axis

How much the robots agree about their local coordinate systems.  The survey's
`frames` axis is read, in `MobilityMatters.Common.Frames`, on the *groups of
frames*: the value of the axis is the group of disorientations the adversary may
use, and the group of disorientations of the plane is the group of the
*similarities* -- a positive scaling composed with an orthogonal map, which is
what a frame of `Plane/Robots.lean` is once its origin is forgotten.

* `none`: the adversary may use any disorientation (`Common.Plane.noAgreement`);
* `chirality`: the disorientation preserves the orientation of the plane, that
  is, the robots agree on the sense of *clockwise* (`Common.Plane.chirality`);
* `one-axis`: the disorientation fixes the North direction, that is, the robots
  agree on the direction and the orientation of one axis
  (`Common.Plane.oneAxis`);
* `compass`: the disorientation has a trivial rotation, that is, the robots
  agree on the directions and the orientations of both axes
  (`Common.Plane.compass`).

The unit of length and the origin of a frame are *not* part of the
disorientation, so the compass lets the robots disagree on them, as the atlas
records. -/

/-- **The rotation of a frame is its own inverse**: the transpose of the
rotation of a frame is its inverse, so `R Rᵀ = 1` as well as `Rᵀ R = 1`. -/
theorem Frame.rot_mul_transpose (F : Frame) : F.R * F.R.transpose = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 2)) (A := F.R.transpose) (B := F.R)).1
    F.orthogonal

/-- The **disorientation** of a frame: the similarity that takes the global
coordinates to the local ones -- the rotation of the frame composed with the
uniform scaling of its unit of length.  This is the group of disorientations of
the plane of `MobilityMatters.Common.Frames`, and the `frames` axis of the
survey is read on the subgroups of this group. -/
def Frame.similarity (F : Frame) : Common.Plane.Similarity where
  rot := ⟨F.R, by
    show star F.R * F.R = 1 ∧ F.R * star F.R = 1
    rw [show star F.R = F.R.transpose from rfl]
    exact ⟨F.orthogonal, F.rot_mul_transpose⟩⟩
  scale := ⟨F.scale, F.scale_pos⟩

/-- The **frames** the adversary may use in a round: the disorientation of the
frame of every robot must belong to the group of frames of the axis value `v`.
This is the constraint the `frames` axis puts on the executions. -/
def FramesOk {n : ℕ} (v : Common.AxisValue Common.Plane.Similarity)
    (adv : PlaneAdv n) : Prop :=
  ∀ i, (adv.frames i).similarity ∈ v.frames

/-- The **frames** the adversary may use, read on the group of frames of the
axis value: this is the constraint of the `frames` axis on the executions, in
the vocabulary of `MobilityMatters.Common.Frames` -- the adversary may use any
frame of the group, and it may change it in every round (the self-inconsistent
model of [Izumi2012TwoRobots] and [Darwich2023Torus]). -/
theorem FramesAllowed_iff_FramesOk {n : ℕ} (v : Common.AxisValue Common.Plane.Similarity)
    (f : ℕ → Fin n → Frame) :
    Common.FramesAllowed Common.Plane.Similarity v .selfInconsistent n
        (fun t i => (f t i).similarity) ↔ ∀ t i, (f t i).similarity ∈ v.frames := by
  rfl

/-- **The common compass**: the disorientation of the frame of a robot is in the
group of the compass exactly when the rotation of the frame is the identity,
that is, when the robot agrees with the global axes. -/
theorem mem_compassFrames_similarity {F : Frame} :
    F.similarity ∈ Common.Plane.compassFrames ↔ F.R = 1 := by
  rw [Common.Plane.mem_compassFrames]
  rfl

/-- **The common chirality**: the disorientation of the frame of a robot is in
the group of the common chirality exactly when the rotation of the frame
preserves the orientation of the plane, that is, when the robot agrees with the
others on the sense of *clockwise*. -/
theorem mem_chiralityFrames_similarity {F : Frame} :
    F.similarity ∈ Common.Plane.chiralityFrames ↔ F.R.det = 1 := by
  rw [Common.Plane.mem_chiralityFrames]
  rfl

/-- **The one-axis agreement**: the disorientation of the frame of a robot is in
the group of the one-axis agreement exactly when the rotation of the frame fixes
the North direction, that is, when the robot agrees with the others on the
direction and the orientation of that axis. -/
theorem mem_oneAxisFrames_similarity {F : Frame} :
    F.similarity ∈ Common.Plane.oneAxisFrames ↔ F.R 0 1 = 0 ∧ F.R 1 1 = 1 := by
  rw [Common.Plane.mem_oneAxisFrames]
  rfl

/-! ## The system

The Look–Compute–Move system for the robots in the plane. -/

/-- The **Move** phase of the robots of the plane: the robot goes to its
destination; when the moves are not rigid, the adversary stops it on the way. -/
def planeMove {L : Type} {n : ℕ} (mv : Movement) (adv : PlaneAdv n)
    (cfg : Fin n → P × L) (i : Fin n) (a : P) : P :=
  match mv with
  | .rigid => (adv.frames i).toGlobal a
  | .nonRigid δ => stopPoint (cfg i).1 ((adv.frames i).toGlobal a) (adv.travel i) δ

/-- The **Look–Compute–Move system for the robots in the plane**, with `n` robots,
the level `d` of multiplicity detection, the visibility `vis` and the movement
`mv`. -/
def planeSystem (n : ℕ) (d : Multiplicity) (vis : Visibility) (mv : Movement) :
    System (Fin n) where
  -- The position of a robot is a point of the plane.
  Pos := P
  -- The robots of this model have no lights: they are oblivious.
  Light := Unit
  -- The snapshot is the configuration in the robot's own local coordinates.
  Snap := Snapshot d
  -- The action is a destination in the robot's own local coordinates.
  Act := P
  -- The adversary chooses the frames and the stopping points.
  Adv := PlaneAdv n
  -- *Look*: the robot sees the visible robots in its own local coordinates.
  look := fun adv c i =>
    { frame := adv.frames i
      own := (adv.frames i).toLocal (c i).1
      seen := Multiplicity.observe d (visiblePositions vis (adv.frames i) (fun j => (c j).1) i) }
  -- *Move*: the robot goes to its destination -- or the adversary stops it on
  -- the way, when the moves are not rigid.
  move := fun adv c i a => planeMove mv adv c i a

/-- **Under rigid moves the robot reaches its destination**: the *Move* phase
puts the robot exactly at the global point that its destination denotes. -/
theorem planeSystem_rigid (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (adv : PlaneAdv n) (c : Fin n → P × Unit) (i : Fin n) (a : P) :
    (planeSystem n d vis Movement.rigid).move adv c i a = (adv.frames i).toGlobal a := rfl

/-- **Under non-rigid moves the robot stops on the path to its destination**: the
*Move* phase puts the robot at the stopping point the adversary chose. -/
theorem planeSystem_nonRigid (n : ℕ) (d : Multiplicity) (vis : Visibility) (δ : ℝ)
    (adv : PlaneAdv n) (c : Fin n → P × Unit) (i : Fin n) (a : P) :
    (planeSystem n d vis (Movement.nonRigid δ)).move adv c i a
      = stopPoint (c i).1 ((adv.frames i).toGlobal a) (adv.travel i) δ := rfl

/-! ## The light: the memory the robots show

The `memory` axis of the survey is the axis of the *light* ([Das2016Lights], §1;
[Flocchini2016Constant], §2): the oblivious robots have no light at all, the
FSTA robots read their own light and nobody else's, the FCOM robots read the
lights of the others and not their own, and the LUMI robots read them all.  The
axis itself is the one of `MobilityMatters.Common.Memory`, and its semantics is
the constraint `Common.LightConstraint` on the *Look* phase of the system.

The system `planeSystem` above has no light: its robots are oblivious.  The
system `planeLightSystem` below is the same one with a light of `c` colours, and
the light access says which colours a robot reads in its *Look*: the colour of
the robot itself, the colours of the robots it sees, or both. -/

/-- The **light** of the robots of the plane, under the light access `a`: the
oblivious robots carry no light at all, the others carry a light with `c`
colours. -/
def planeLight (a : Common.LightAccess) (c : ℕ) : Type :=
  match a with
  | .none => Unit
  | _ => Fin c

/-- The **snapshot** of a robot that carries a light: its local coordinate
system, its own position in it, the robots it sees, and the colours it reads.
A colour that the robot may not read is absent from its view. -/
structure LightSnapshot (d : Multiplicity) (L : Type) (n : ℕ) where
  /-- the local coordinate system in which the robot sees the world -/
  frame : Frame
  /-- the position of the robot itself, in its own local coordinates -/
  own : P
  /-- the robots the robot sees, in its own local coordinates -/
  seen : Multiplicity.View d P
  /-- the colour of the robot itself, when the access level lets it read it -/
  ownLight : Option L
  /-- The anonymous multiset of local positions and colours of the robots the
      robot sees. Robot indices are deliberately absent. -/
  othersLights : Multiplicity.View d (P × L)

/-- The **snapshot** of the robots of the plane, under the light access `a`. -/
def planeSnapshot (d : Multiplicity) (a : Common.LightAccess) (c : ℕ) (n : ℕ) : Type :=
  match a with
  | .none => Snapshot d
  | _ => LightSnapshot d (Fin c) n

/-! ### What *Compute* may read: the snapshot without the coordinate system

The snapshot carries the robot's `frame` -- its origin, its unit and its rotation **in the global
coordinates** -- because the engine needs it to move the robot (the destination is a local
vector) and to cut the view at the visibility radius, which is a global length.  A *program*
must not read it: a robot has no access to the global coordinates, and a program that read the
frame could recover them, which would make every symmetry argument of the literature false in
the model (two robots would gather at a fixed point of the plane).  The program of an algorithm
therefore takes a **view**: the snapshot with the frame forgotten. -/

/-- The **view** of a robot without a light: its own position and the robots it sees, in its own
local coordinates -- the snapshot without the frame. -/
structure View (d : Multiplicity) where
  /-- the position of the robot itself, in its own local coordinates -/
  own : P
  /-- the robots the robot sees, in its own local coordinates -/
  seen : Multiplicity.View d P

/-- The **view** of a robot that carries a light: the snapshot without the frame. -/
structure LightView (d : Multiplicity) (L : Type) (n : ℕ) where
  /-- the position of the robot itself, in its own local coordinates -/
  own : P
  /-- the robots the robot sees, in its own local coordinates -/
  seen : Multiplicity.View d P
  /-- the colour of the robot itself, when the access level lets it read it -/
  ownLight : Option L
  /-- The anonymous multiset of local positions and colours of the robots the
      robot sees. Robot indices are deliberately absent. -/
  othersLights : Multiplicity.View d (P × L)

/-- The **view** of the robots of the plane, under the light access `a`. -/
def planeView (d : Multiplicity) (a : Common.LightAccess) (c : ℕ) (n : ℕ) : Type :=
  match a with
  | .none => View d
  | _ => LightView d (Fin c) n

/-- **The frame is forgotten**: the view of a snapshot. -/
def planeSnapshot.view {d : Multiplicity} {c n : ℕ} :
    (a : Common.LightAccess) → planeSnapshot d a c n → planeView d a c n
  | .none => fun s => ⟨s.own, s.seen⟩
  | .own => fun s => ⟨s.own, s.seen, s.ownLight, s.othersLights⟩
  | .others => fun s => ⟨s.own, s.seen, s.ownLight, s.othersLights⟩
  | .both => fun s => ⟨s.own, s.seen, s.ownLight, s.othersLights⟩

/-- The local position-colour pairs of the robots visible to `i`, with the
robot indices erased before they enter a robot's view. -/
def visibleColoredRobots (vis : Visibility) (F : Frame) (cfg : Config n)
    (light : Fin n → L) (i : Fin n) : Multiset (P × L) :=
  (visibleRobots vis cfg i).val.map fun j => (F.toLocal (cfg j), light j)

/-- The **Look–Compute–Move system of the plane with a light**: the robots carry
a light with `c` colours, and the light access `a` says which of those colours
a robot reads in its *Look*. -/
def planeLightSystem (n : ℕ) (d : Multiplicity) (vis : Visibility) (mv : Movement)
    (a : Common.LightAccess) (c : ℕ) : System (Fin n) where
  Pos := P
  Light := planeLight a c
  Snap := planeSnapshot d a c n
  Act := P
  Adv := PlaneAdv n
  look := match a with
    | .none => fun adv cfg i =>
        { frame := adv.frames i
          own := (adv.frames i).toLocal (cfg i).1
          seen := Multiplicity.observe d
            (visiblePositions vis (adv.frames i) (fun j => (cfg j).1) i) }
    | .own => fun adv cfg i =>
        { frame := adv.frames i
          own := (adv.frames i).toLocal (cfg i).1
          seen := Multiplicity.observe d
            (visiblePositions vis (adv.frames i) (fun j => (cfg j).1) i)
          ownLight := some (cfg i).2
          othersLights := Multiplicity.observe d (0 : Multiset (P × Fin c)) }
    | .others => fun adv cfg i =>
        { frame := adv.frames i
          own := (adv.frames i).toLocal (cfg i).1
          seen := Multiplicity.observe d
            (visiblePositions vis (adv.frames i) (fun j => (cfg j).1) i)
          ownLight := none
          othersLights := Multiplicity.observe d
            (visibleColoredRobots vis (adv.frames i) (fun j => (cfg j).1)
              (fun j => (cfg j).2) i) }
    | .both => fun adv cfg i =>
        { frame := adv.frames i
          own := (adv.frames i).toLocal (cfg i).1
          seen := Multiplicity.observe d
            (visiblePositions vis (adv.frames i) (fun j => (cfg j).1) i)
          ownLight := some (cfg i).2
          othersLights := Multiplicity.observe d
            (((adv.frames i).toLocal (cfg i).1, (cfg i).2) ::ₘ
              (visibleColoredRobots vis (adv.frames i) (fun j => (cfg j).1)
                (fun j => (cfg j).2) i)) }
  move := fun adv cfg i a => planeMove mv adv cfg i a

/-- The robots a robot sees depend on the positions of the robots only. -/
theorem visibleRobots_congr {n : ℕ} (vis : Visibility) (c c' : Config n)
    (h : ∀ j, c j = c' j) (i : Fin n) : visibleRobots vis c i = visibleRobots vis c' i := by
  ext j
  simp only [visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hsees⟩
    refine ⟨hne, ?_⟩
    cases vis with
    | unlimited => exact trivial
    | limited V =>
        have hd : dist (c i) (c j) = dist (c' i) (c' j) := by rw [h i, h j]
        simpa [Visibility.Sees, SeesLimited, hd] using hsees

  · rintro ⟨hne, hsees⟩
    refine ⟨hne, ?_⟩
    cases vis with
    | unlimited => exact trivial
    | limited V =>
        have hd : dist (c i) (c j) = dist (c' i) (c' j) := by rw [h i, h j]
        simpa [Visibility.Sees, SeesLimited, hd] using hsees

/-- Visible position-colour multisets respect pointwise equality of positions
and colours; robot indices are erased from the resulting view. -/
theorem visibleColoredRobots_congr {n : ℕ} (vis : Visibility) (F : Frame)
    (pos pos' : Config n) (light light' : Fin n → L) (i : Fin n)
    (hpos : ∀ j, pos j = pos' j)
    (hlight : ∀ j, j ∈ visibleRobots vis pos i → light j = light' j)
    (hvisible : visibleRobots vis pos i = visibleRobots vis pos' i) :
    visibleColoredRobots vis F pos light i = visibleColoredRobots vis F pos' light' i := by
  unfold visibleColoredRobots
  rw [hvisible]
  apply Multiset.map_congr rfl
  intro j hj
  have hj' : j ∈ (visibleRobots vis pos i).val :=
    (congrArg Finset.val hvisible).symm ▸ hj
  simp [hpos j, hlight j (Finset.mem_val.mp hj')]

/-- The positions a robot sees depend on the positions of the robots only. -/
theorem visiblePositions_congr {n : ℕ} (vis : Visibility) (F : Frame)
    (pos pos' : Fin n → P) (h : ∀ j, pos j = pos' j) (i : Fin n) :
    visiblePositions vis F pos i = visiblePositions vis F pos' i := by
  unfold visiblePositions
  rw [visibleRobots_congr vis pos pos' h i, h i]
  exact congrArg _ (Multiset.map_congr rfl (fun j _ => by rw [h j]))

/-- Two snapshots of the robots of the plane are equal when their frames, their
own positions, the robots they see and the colours they read are equal. -/
theorem LightSnapshot.ext {d : Multiplicity} {L : Type} {n : ℕ}
    {s s' : LightSnapshot d L n}
    (hframe : s.frame = s'.frame) (hown : s.own = s'.own) (hseen : s.seen = s'.seen)
    (hownLight : s.ownLight = s'.ownLight)
    (hothers : s.othersLights = s'.othersLights) : s = s' := by
  cases s
  cases s'
  simp_all

/-- **The oblivious model**: the robots carry no light, so the view of a robot
reads no light at all.  This is the constraint of the memory axis at the level
`none` ([Das2016Lights], §1). -/
theorem planeLightSystem_oblivious (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) : Common.LightConstraint .none (planeLightSystem n d vis mv .none 1) := by
  intro adv c c' i hpos _
  have hc : c = c' := by
    funext j
    exact Prod.ext (hpos j) rfl
  rw [hc]

/-- **The oblivious model**: the robots of the plain system carry no light, so
the view of a robot reads no light at all.  This is the constraint of the memory
axis at the level `none` ([Das2016Lights], §1). -/
theorem planeSystem_oblivious (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) : Common.LightConstraint .none (planeSystem n d vis mv) := by
  intro adv c c' i hpos _
  have hc : c = c' := by
    funext j
    exact Prod.ext (hpos j) rfl
  rw [hc]

/-- **The internal light (FSTA)**: a robot reads its own light and no other.
This is the constraint of the memory axis at the level `own`
([Flocchini2016Constant], §2). -/
theorem planeLightSystem_fsta (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) (c : ℕ) :
    Common.LightConstraint .own (planeLightSystem n d vis mv .own c) := by
  intro adv cfg cfg' i hpos hlight
  have hown : (cfg i).2 = (cfg' i).2 := hlight i rfl
  simp only [planeLightSystem, planeSnapshot]
  apply LightSnapshot.ext
  · rfl
  · rw [hpos]
  · rw [visiblePositions_congr vis (adv.frames i) (fun j => (cfg j).1) (fun j => (cfg' j).1)
      (fun j => hpos j) i]
  · rw [hown]
  · rfl

/-- **The external light (FCOM)**: a robot reads the lights of the other robots
and not its own.  This is the constraint of the memory axis at the level
`others` ([Flocchini2016Constant], §2). -/
theorem planeLightSystem_fcom (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) (c : ℕ) :
    Common.LightConstraint .others (planeLightSystem n d vis mv .others c) := by
  intro adv cfg cfg' i hpos hlight
  have hvis : visibleRobots vis (fun j => (cfg j).1) i = visibleRobots vis (fun j => (cfg' j).1) i :=
    visibleRobots_congr vis _ _ (fun j => hpos j) i
  simp only [planeLightSystem, planeSnapshot]
  apply LightSnapshot.ext
  · rfl
  · rw [hpos]
  · rw [visiblePositions_congr vis (adv.frames i) (fun j => (cfg j).1) (fun j => (cfg' j).1)
      (fun j => hpos j) i]
  · rfl
  · dsimp only [planeLightSystem, planeSnapshot]
    apply congrArg (Multiplicity.observe d)
    exact visibleColoredRobots_congr vis (adv.frames i) _ _ (fun j => (cfg j).2)
      (fun j => (cfg' j).2) i (fun j => hpos j)
      (fun j hj => by
        simp only [visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hne : j ≠ i := hj.1
        exact hlight j (Ne.symm hne)) hvis

/-- **The full light (LUMI)**: a robot reads every light, its own included.
This is the constraint of the memory axis at the level `both`
([Das2016Lights], §1). -/
theorem planeLightSystem_lumi (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) (c : ℕ) :
    Common.LightConstraint .both (planeLightSystem n d vis mv .both c) :=
  Common.lightConstraint_both _

/-! ## The rounds: what a robot does in one round
The two theorems below are the content of the *movement* axis at the level of a
round: under rigid moves the robot that is active in the round ends the round at
its destination, and under non-rigid moves it ends the round somewhere on the
way, at least `δ` away from where it started. -/

/-- **Under rigid moves, an active robot ends the round at its destination.** -/
theorem planeStep_rigid_reaches {n : ℕ} {d : Multiplicity} {vis : Visibility} {S : Type*}
    (alg : Algorithm (planeSystem n d vis Movement.rigid) S) (active : Set (Fin n))
    (adv : PlaneAdv n) (c : Configuration (planeSystem n d vis Movement.rigid) S) {i : Fin n}
    (hi : i ∈ active) :
    RigidMove (c i).1.1
      ((adv.frames i).toGlobal
        ((alg.compute (c i).2
          ((planeSystem n d vis Movement.rigid).look adv (fun j => (c j).1) i)).2.2))
      ((step (planeSystem n d vis Movement.rigid) alg active adv c i).1.1) := by
  unfold RigidMove
  rw [step_active_position (planeSystem n d vis Movement.rigid) alg active adv c hi]
  rfl

/-- **Under non-rigid moves, an active robot ends the round on the way to its
destination.** -/
theorem planeStep_nonRigid_stops {n : ℕ} {d : Multiplicity} {vis : Visibility} {S : Type*}
    (δ : ℝ) (alg : Algorithm (planeSystem n d vis (Movement.nonRigid δ)) S)
    (active : Set (Fin n)) (adv : PlaneAdv n)
    (c : Configuration (planeSystem n d vis (Movement.nonRigid δ)) S) {i : Fin n} (hi : i ∈ active) :
    NonRigidMove δ (c i).1.1
      ((adv.frames i).toGlobal
        ((alg.compute (c i).2
          ((planeSystem n d vis (Movement.nonRigid δ)).look adv (fun j => (c j).1) i)).2.2))
      ((step (planeSystem n d vis (Movement.nonRigid δ)) alg active adv c i).1.1) := by
  unfold NonRigidMove
  refine ⟨?_, ?_⟩
  · rw [step_active_position (planeSystem n d vis (Movement.nonRigid δ)) alg active adv c hi]
    exact stopPoint_mem_segment _ _ _ _
  · rw [step_active_position (planeSystem n d vis (Movement.nonRigid δ)) alg active adv c hi]
    exact stopPoint_reaches_or_far _ _ _ _

/-! ## An example: two robots gather in one round

The elementary example of [Suzuki1999Formation], §2, in the plane: two robots
that share a frame and that both move to the midpoint between them meet after a
single round.  The model is the weakest one: the robots are oblivious (no
lights), they see each other (unlimited visibility), they do not detect
multiplicities, their moves are rigid, and they act in every round (FSYNC). -/

/-- The origin of the plane. -/
def origin : P := WithLp.toLp (2 : ℝ≥0∞) (![0, 0])

/-- The point `(2, 0)` of the plane. -/
def east2 : P := WithLp.toLp (2 : ℝ≥0∞) (![2, 0])

/-- The midpoint of the two initial positions of the example. -/
def gatherMid : P := (1 / 2 : ℝ) • (origin + east2)

/-- The other robot of the pair. -/
def other (i : Fin 2) : Fin 2 := ⟨1 - i.val, by omega⟩

/-- The position of the robot `i` at the beginning of the example. -/
def startPos (i : Fin 2) : P := if i = 0 then origin else east2

/-- The **midpoint algorithm**: a robot moves to the midpoint between its own
position and the position of the robot it sees.  It is written for robots
without multiplicity detection; for a pair of robots that is enough, as each of
them sees exactly one other robot. -/
def midpointDest (own : P) (seen : Finset P) : P :=
  if (seen.erase own).card = 1 then (1 / 2 : ℝ) • (own + (seen.erase own).sum (fun x => x))
  else own

/-- The destination of a robot whose view is its own point and one other point: the
midpoint of the two; when the two coincide, the robot stays. -/
lemma midpointDest_pair (a b : P) :
    midpointDest a ({a, b} : Finset P) = (1 / 2 : ℝ) • (a + b) := by
  by_cases h : a = b
  · subst h
    have : ({a, a} : Finset P).erase a = ∅ := by simp
    simp only [midpointDest, this]
    simp [← two_smul ℝ a, smul_smul]
  · have : ({a, b} : Finset P).erase a = {b} := Finset.erase_insert (by simpa using h)
    simp [midpointDest, this]

/-- The algorithm of the example. -/
def midpointAlg : Algorithm (planeSystem 2 .none .unlimited Movement.rigid) Unit where
  init := ()
  initLight := ()
  compute := fun _ snap => ((), (), midpointDest snap.own snap.seen)

/-- With unlimited visibility, a robot of a pair of robots sees exactly the
other one. -/
lemma visibleRobots_unlimited_two (c : Config 2) (i : Fin 2) :
    visibleRobots .unlimited c i = {other i} := by
  ext j
  simp only [visibleRobots, Visibility.Sees, SeesUnlimited, Finset.mem_singleton]
  fin_cases j <;> fin_cases i <;> simp [other]

/-- The positions the robot `i` sees, in the local coordinates of the frame `F`. -/
lemma visiblePositions_unlimited_two (pos : Fin 2 → P) (i : Fin 2) (F : Frame) :
    visiblePositions .unlimited F pos i
      = F.toLocal (pos i) ::ₘ {F.toLocal (pos (other i))} := by
  rw [visiblePositions, visibleRobots_unlimited_two]
  exact congrArg _ (Multiset.map_singleton _ _)

/-- The snapshot of the robot `i` of a pair of robots that stand at the positions
`pos` and share the frame `F`. -/
lemma look_two (pos : Fin 2 → P) (i : Fin 2) (F : Frame) :
    (planeSystem 2 .none .unlimited Movement.rigid).look
        ⟨fun _ => F, fun _ => 1⟩ (fun j => (pos j, ())) i
      = { frame := F, own := F.toLocal (pos i),
          seen := ({F.toLocal (pos i), F.toLocal (pos (other i))} : Finset P) } := by
  simp [planeSystem, visiblePositions_unlimited_two, Multiplicity.observe]

/-- **Two robots that share a frame gather in one round**: after one fully
synchronous round, the robot that was at `pos 0` and the robot that was at
`pos 1` stand at the same point.

This is the case of a common coordinate system; `gather_in_one_round_frames`
below is the general case, in which the two robots use frames that differ --
which is what the atlas's compass allows. -/
theorem gather_in_one_round (pos : Fin 2 → P) (F : Frame) :
    (step (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg Set.univ
        ⟨fun _ => F, fun _ => 1⟩ (fun j => ((pos j, ()), ())) 0).1.1
      = (step (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg Set.univ
        ⟨fun _ => F, fun _ => 1⟩ (fun j => ((pos j, ()), ())) 1).1.1 := by
  simp only [step, Set.mem_univ, ite_true]
  rw [look_two pos 0 F, look_two pos 1 F]
  simp only [midpointAlg, midpointDest_pair]
  simp only [planeSystem, planeMove]
  have h0 : other (0 : Fin 2) = 1 := by simp [other]
  have h1 : other (1 : Fin 2) = 0 := by simp [other]
  rw [h0, h1, add_comm]

/-- **The two robots meet at the midpoint**: the point at which they gather is
the image, in their common frame, of the midpoint of their two positions. -/
theorem gather_in_one_round_at (pos : Fin 2 → P) (F : Frame) :
    (step (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg Set.univ
        ⟨fun _ => F, fun _ => 1⟩ (fun j => ((pos j, ()), ())) 0).1.1
      = F.toGlobal ((1 / 2 : ℝ) • (F.toLocal (pos 0) + F.toLocal (pos 1))) := by
  simp only [step, Set.mem_univ, ite_true]
  rw [look_two pos 0 F]
  simp only [midpointAlg, midpointDest_pair]
  simp only [planeSystem, planeMove]
  have h0 : other (0 : Fin 2) = 1 := by simp [other]
  rw [h0]

/-! ### Two robots, whatever frames the adversary gives them

The theorem above asks the two robots to *share* a frame.  The atlas's compass
lets them disagree on the origin and on the unit of length, so the gathering has
to hold for frames that differ.  It does: the point at which the two robots meet
is the midpoint of their two positions, and a frame is a similarity, which
preserves the midpoints.

The three theorems below are the ones the assembler of the model uses: they say
that two robots that see each other gather in one round, whatever frames the
adversary gives them, that they stay gathered, and that this holds in every
fully synchronous execution. -/

/-- The **midpoint** of two points does not depend on the order of the points. -/
@[simp] theorem midpoint_comm (p q : P) : midpoint p q = midpoint q p := by
  simp [midpoint, add_comm]

/-- The **midpoint** of a point with itself is that point. -/
@[simp] theorem midpoint_self (p : P) : midpoint p p = p := by
  rw [midpoint, half_add_self]

/-- The snapshot of the robot `i` of a pair of robots that stand at the positions
`pos` and that uses the frame `F i`: the robot sees the other one, in its own
coordinates. -/
lemma look_two_frames (pos : Fin 2 → P) (i : Fin 2) (F : Fin 2 → Frame) :
    (planeSystem 2 .none .unlimited Movement.rigid).look
        ⟨F, fun _ => 1⟩ (fun j => (pos j, ())) i
      = { frame := F i, own := (F i).toLocal (pos i),
          seen := ({(F i).toLocal (pos i), (F i).toLocal (pos (other i))} : Finset P) } := by
  simp [planeSystem, visiblePositions_unlimited_two, Multiplicity.observe]

/-- The **destination** of the robot `i` of a pair of robots: the midpoint of the
two positions, in the robot's own frame. -/
lemma midpointDest_two (pos : Fin 2 → P) (i j : Fin 2) (F : Fin 2 → Frame) :
    midpointDest ((F i).toLocal (pos i))
        ({(F i).toLocal (pos i), (F i).toLocal (pos j)} : Finset P)
      = midpoint ((F i).toLocal (pos i)) ((F i).toLocal (pos j)) := by
  rw [midpointDest_pair]; rfl

/-- **Two robots that see each other gather in one round**: after one round the
two robots stand at the midpoint of their two initial positions, whatever frames
the adversary gives them.

This is the case of two robots of [Suzuki1999Formation], §2: the point at which
they meet is the midpoint of their positions, and it does not depend on the
frames, because a frame is a similarity and a similarity preserves the
midpoints. -/
theorem gather_in_one_round_frames (pos : Fin 2 → P) (F : Fin 2 → Frame) :
    (step (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg Set.univ
        ⟨F, fun _ => 1⟩ (fun j => ((pos j, ()), ())) 0).1.1
      = midpoint (pos 0) (pos 1) ∧
    (step (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg Set.univ
        ⟨F, fun _ => 1⟩ (fun j => ((pos j, ()), ())) 1).1.1
      = midpoint (pos 0) (pos 1) := by
  have h0 : other (0 : Fin 2) = 1 := by simp [other]
  have h1 : other (1 : Fin 2) = 0 := by simp [other]
  simp only [step, Set.mem_univ, ite_true]
  rw [look_two_frames pos 0 F, look_two_frames pos 1 F]
  simp only [midpointAlg]
  rw [h0, h1]
  simp only [planeSystem, planeMove]
  rw [midpointDest_two pos 0 1 F, midpointDest_two pos 1 0 F]
  constructor
  · rw [Frame.toLocal_toGlobal_midpoint]
  · rw [Frame.toLocal_toGlobal_midpoint, midpoint_comm]

/-- **Two robots that have gathered stay gathered**: if the two robots stand at
the same point, the next round leaves them there, whatever frames the adversary
gives them.  The states of the robots do not matter: the *Look* reads the
positions only. -/
theorem gather_stays_pos (pos : Fin 2 → P) (m : P) (F : Fin 2 → Frame)
    (hpos : ∀ j, pos j = m) :
    (step (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg Set.univ
        ⟨F, fun _ => 1⟩ (fun j => ((pos j, ()), ())) 0).1.1 = m ∧
    (step (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg Set.univ
        ⟨F, fun _ => 1⟩ (fun j => ((pos j, ()), ())) 1).1.1 = m := by
  have h0 : other (0 : Fin 2) = 1 := by simp [other]
  have h1 : other (1 : Fin 2) = 0 := by simp [other]
  simp only [step, Set.mem_univ, ite_true]
  rw [look_two_frames pos 0 F, look_two_frames pos 1 F]
  simp only [midpointAlg]
  rw [h0, h1]
  simp only [planeSystem, planeMove]
  rw [midpointDest_two pos 0 1 F, midpointDest_two pos 1 0 F]
  rw [hpos 0, hpos 1]
  constructor <;> simp only [midpoint_self, Frame.toGlobal_toLocal]

/-- The **run of two robots** that move to the midpoint between them: the two
robots gather in the first round and stay gathered, whatever frames the
adversary gives them. -/
def twoRun (pos : Fin 2 → P) (adv : ℕ → PlaneAdv 2) :
    ℕ → Configuration (planeSystem 2 .none .unlimited Movement.rigid) Unit
  | 0 => fun j => ((pos j, ()), ())
  | t + 1 => step (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg Set.univ
      (adv t) (twoRun pos adv t)

/-- The **execution of two robots** that move to the midpoint between them:
the two robots gather in the first round and stay gathered, whatever frames the
adversary gives them. -/
def twoExec (pos : Fin 2 → P) (adv : ℕ → PlaneAdv 2) :
    Execution (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg where
  conf := twoRun pos adv
  sched := fun _ => Set.univ
  adv := adv
  step_eq := by
    intro t
    rfl

/-- **Two robots that see each other gather in one round and stay gathered**:
from the second round on, the two robots stand at the midpoint of their two
initial positions, whatever frames the adversary gives them. -/
theorem twoRun_gathers (pos : Fin 2 → P) (adv : ℕ → PlaneAdv 2) :
    ∀ t, 1 ≤ t → (twoRun pos adv t 0).1.1 = midpoint (pos 0) (pos 1) ∧
      (twoRun pos adv t 1).1.1 = midpoint (pos 0) (pos 1) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases h : t = 0
      · subst h
        simp only [twoRun]
        exact gather_in_one_round_frames pos (fun i => (adv 0).frames i)
      · have ht' : 1 ≤ t := by omega
        obtain ⟨h0, h1⟩ := ih ht'
        simp only [twoRun]
        exact gather_stays_pos (fun j => (twoRun pos adv t j).1.1) (midpoint (pos 0) (pos 1))
          (fun i => (adv t).frames i) (by
            intro j
            fin_cases j
            · exact h0
            · exact h1)

/-- **In every fully synchronous execution of the midpoint algorithm, the two
robots gather**: from the second round on, the two robots stand at the midpoint
of their two initial positions, whatever frames the adversary gives them. -/
theorem twoRobotsGather (pos : Fin 2 → P)
    (e : Execution (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg)
    (hsched : e.sched = fun _ => Set.univ)
    (h0 : e.conf 0 = fun j => ((pos j, ()), ())) :
    ∀ t, 1 ≤ t → (e.conf t 0).1.1 = midpoint (pos 0) (pos 1) ∧
      (e.conf t 1).1.1 = midpoint (pos 0) (pos 1) := by
  have hconf : e.conf = (twoExec pos e.adv).conf := by
    apply Execution.unique
    · exact h0
    · exact hsched
    · rfl
  intro t ht
  rw [hconf]
  exact twoRun_gathers pos e.adv t ht

/-- **In every fully synchronous execution of the midpoint algorithm, the two
robots gather**: from the second round on, every robot stands at the midpoint of
the two initial positions, whatever frames the adversary gives them. -/
theorem twoRobotsGatherAll (pos : Fin 2 → P)
    (e : Execution (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg)
    (hsched : e.sched = fun _ => Set.univ)
    (h0 : e.conf 0 = fun j => ((pos j, ()), ())) :
    ∀ t, 1 ≤ t → ∀ i, (e.conf t i).1.1 = midpoint (pos 0) (pos 1) := by
  have hconf : e.conf = (twoExec pos e.adv).conf := by
    apply Execution.unique
    · exact h0
    · exact hsched
    · rfl
  intro t ht i
  rw [hconf]
  obtain ⟨h1, h2⟩ := twoRun_gathers pos e.adv t ht
  -- the robot `i` is one of the two robots of the pair
  have hi : i.val < 2 := i.isLt
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with hval | hval
  · have hi' : i = 0 := Fin.ext hval
    rw [hi']
    exact h1
  · have hi' : i = 1 := Fin.ext hval
    rw [hi']
    exact h2

/-- The configuration of the example: in the first round the two robots stand at
`origin` and `east2`; from the second round on they both stand at the midpoint
of the two. -/
def gatherConf : ℕ → Configuration (planeSystem 2 .none .unlimited Movement.rigid) Unit
  | 0 => fun i => ((startPos i, ()), ())
  | _ + 1 => fun _ => ((gatherMid, ()), ())

/-- The **fully synchronous execution of the example**: the two robots share the
frame of the global axes, their moves are rigid, and they move to the midpoint
between them in the first round. -/
def gatherExec : Execution (planeSystem 2 .none .unlimited Movement.rigid) midpointAlg where
  conf := gatherConf
  sched := fun _ => Set.univ
  adv := fun _ => ⟨fun _ => compassFrame, fun _ => 1⟩
  step_eq := by
    intro t
    funext i
    cases t with
    | zero =>
        simp only [gatherConf, step, Set.mem_univ, ite_true]
        rw [look_two startPos i compassFrame]
        simp only [midpointAlg, midpointDest_pair, planeSystem, planeMove]
        simp only [compassFrame_toLocal, compassFrame_toGlobal]
        fin_cases i <;> simp [other, startPos, gatherMid, add_comm]
    | succ t =>
        simp only [gatherConf, step, Set.mem_univ, ite_true]
        rw [look_two (fun _ => gatherMid) i compassFrame]
        simp only [midpointAlg, midpointDest_pair, planeSystem, planeMove]
        simp only [compassFrame_toLocal, compassFrame_toGlobal, half_add_self]

/-- The execution of the example is fully synchronous: every robot acts in every
round. -/
theorem gatherExec_isFSync : ExecUnder IsFSync gatherExec := by
  simp [ExecUnder, gatherExec, IsFSync]

/-- **The two robots of the example gather after one round**: from the second
round on, both stand at the midpoint of their initial positions. -/
theorem gatherExec_gathers (t : ℕ) (h : 1 ≤ t) :
    (gatherExec.conf t 0).1.1 = gatherMid ∧ (gatherExec.conf t 1).1.1 = gatherMid := by
  have ht : t = (t - 1) + 1 := by omega
  rw [ht]
  simp only [gatherExec, gatherConf.eq_2]
  constructor <;> rfl

end

end MobilityMatters.Plane
