module

public import MobilityMatters.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Mobile robots in the plane

Axes `body`, `memory` (lights), `frames`, `movement`, `multiplicity`, `visibility`,
`opacity`, `faults`, `algorithm` and `ids`. The `scheduler` axis is in
`MobilityMatters.Common.Schedule`.

Robots are `Fin n`; positions are points of `ℝ²`.
-/

namespace MobilityMatters.Plane

open AtlasAxis

/-- The Euclidean plane. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- A configuration of `n` robots. -/
abbrev Config (n : ℕ) := Fin n → P

variable {n : ℕ}

/-! ## Body -/

-- atlas: mobile-robots-in-the-plane/body/fat
/-- **Fat robots**: unit discs that may not overlap, i.e. centres at distance at least
`2`. -/
def FatConfig (c : Config n) : Prop := ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)

-- atlas: mobile-robots-in-the-plane/body/point
/-- **Point robots**: any configuration, several robots may share a point. -/
def PointConfig (_ : Config n) : Prop := True

/-- Fat robots never share a point. -/
theorem FatConfig.injective {c : Config n} (h : FatConfig c) : Function.Injective c := by
  intro i j hij
  by_contra hne
  have := h i j hne
  rw [hij, dist_self] at this
  norm_num at this

/-- The goal of gathering fat robots: the union of discs is connected (the graph of
touching discs is connected) and every robot sees every other one. The visibility
part depends on the opacity model; here we state the connectivity part. -/
def FatGathered (c : Config n) : Prop :=
  (SimpleGraph.fromRel fun i j => dist (c i) (c j) ≤ 2).Connected

/-! ## Local coordinate systems -/

/-- A local coordinate system: robot `r` sees the point `x` (global) at
`scale • R (x - origin)`, for an orthogonal map `R` and a positive scale. -/
structure Frame where
  origin : P
  scale : ℝ
  scale_pos : 0 < scale
  R : Matrix (Fin 2) (Fin 2) ℝ
  orthogonal : R.transpose * R = 1

/-- The direction of the local `y`-axis (North) in global coordinates is fixed by the
second column of `R`; the local `x`-axis (East) by the first. -/
def Frame.northCol (F : Frame) : Fin 2 → ℝ := fun i => F.R i 1
def Frame.eastCol (F : Frame) : Fin 2 → ℝ := fun i => F.R i 0

-- result: no chirality
-- atlas: mobile-robots-in-the-plane/frames/none
/-- **No agreement**: any similarity, possibly with reflection, per robot. -/
def NoAgreement (_ : Fin n → Frame) : Prop := True

-- result: chirality
-- result: common chirality
-- atlas: mobile-robots-in-the-plane/frames/chirality
/-- **Common chirality**: no frame is reflected. -/
def CommonChirality (F : Fin n → Frame) : Prop := ∀ i, (F i).R.det = 1

-- atlas: mobile-robots-in-the-plane/frames/one-axis
/-- **One-axis agreement**: all robots agree on the direction and orientation of the
`y`-axis (North). Without loss of generality the common North is the global one. -/
def OneAxis (F : Fin n → Frame) : Prop := ∀ i, (F i).R 0 1 = 0 ∧ (F i).R 1 1 = 1

-- result: agreement on the directions and orientations of both axes, not on unit or origin
-- atlas: mobile-robots-in-the-plane/frames/compass
/-- **Common compass**: all robots agree on both axes (directions and orientations);
origin and unit may differ. -/
def Compass (F : Fin n → Frame) : Prop := ∀ i, (F i).R = 1

/-- A frame with the global North and no reflection is the identity rotation: in a
2×2 orthogonal matrix, a fixed second column forces the first up to sign, and the
determinant fixes the sign. -/
theorem Frame.R_eq_one_of_north_of_det (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1)
    (hdet : F.R.det = 1) : F.R = 1 := by
  have hO := F.orthogonal
  have e01 := congrFun (congrFun hO 0) 1
  have e00 := congrFun (congrFun hO 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] at e01 e00
  rw [Matrix.det_fin_two, h01, h11] at hdet
  have h00 : F.R 0 0 = 1 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, e01]

/-- **One axis and chirality together amount to a common compass**, as the atlas
states. -/
theorem compass_iff_oneAxis_and_chirality (F : Fin n → Frame) :
    Compass F ↔ OneAxis F ∧ CommonChirality F := by
  constructor
  · intro h
    exact ⟨fun i => by simp [h i], fun i => by simp [h i]⟩
  · rintro ⟨h1, h2⟩ i
    exact (F i).R_eq_one_of_north_of_det (h1 i).1 (h1 i).2 (h2 i)

/-- The `frames` axis. -/
inductive Frames | none | chirality | oneAxis | compass
  deriving DecidableEq

instance : AtlasAxis Frames where
  level | .none => 0 | .chirality => 1 | .oneAxis => 1 | .compass => 2
  none := .none
  level_eq_zero_iff a := by cases a <;> simp

def Frames.holds : Frames → (Fin n → Frame) → Prop
  | .none, F => NoAgreement F
  | .chirality, F => CommonChirality F
  | .oneAxis, F => OneAxis F
  | .compass, F => Compass F

theorem Frames.monotone : AtlasAxis.Monotone (Frames.holds (n := n)) := by
  apply monotone_of_lt
  intro a b hab F hF
  cases a <;> cases b <;> simp [AtlasAxis.level] at hab <;> simp only [Frames.holds] at *
  all_goals first
    | trivial
    | exact ((compass_iff_oneAxis_and_chirality F).1 hF).2
    | exact ((compass_iff_oneAxis_and_chirality F).1 hF).1

/-! ## Movement -/

-- result: rigid moves
-- atlas: mobile-robots-in-the-plane/movement/rigid
/-- **Rigid**: every Move ends at the computed destination. -/
def RigidMove (_p dest q : P) : Prop := q = dest

-- atlas: mobile-robots-in-the-plane/movement/non-rigid
/-- **Non-rigid** with parameter `δ > 0`: the robot moves along the segment to its
destination and may be stopped, but only after travelling at least `δ` (or on
reaching the destination). -/
def NonRigidMove (δ : ℝ) (p dest q : P) : Prop :=
  q ∈ segment ℝ p dest ∧ (q = dest ∨ δ ≤ dist p q)

theorem RigidMove.nonRigid {δ : ℝ} {p dest q : P} (h : RigidMove p dest q) :
    NonRigidMove δ p dest q :=
  ⟨h ▸ right_mem_segment ℝ p dest, Or.inl h⟩

/-! ## Snapshots: multiplicity, visibility and opacity

A Look returns a snapshot of the configuration. Each axis says how much of the
configuration the snapshot keeps. We show that each weaker snapshot is computable
from the stronger one, which is what makes an algorithm for the weaker assumption
run under the stronger one. -/

-- result: strong multiplicity detection
-- result: a Look returns a multiset (multiplicities are seen)
-- atlas: mobile-robots-in-the-plane/multiplicity/strong
/-- **Strong multiplicity detection**: the snapshot is the multiset of positions. -/
def strongSnapshot (c : Config n) : Multiset P := Finset.univ.val.map c

-- atlas: mobile-robots-in-the-plane/multiplicity/weak
/-- **Weak multiplicity detection**: each occupied point, marked by whether it holds
more than one robot. -/
noncomputable def weakSnapshot (c : Config n) : Finset (P × Bool) :=
  open Classical in
  (Finset.univ.image c).image fun p => (p, decide (1 < (strongSnapshot c).count p))

-- result: no multiplicity detection
-- atlas: mobile-robots-in-the-plane/multiplicity/none
/-- **No multiplicity detection**: the snapshot is the set of occupied points. -/
noncomputable def plainSnapshot (c : Config n) : Finset P :=
  open Classical in Finset.univ.image c

open Classical in
theorem plainSnapshot_eq_toFinset (c : Config n) :
    plainSnapshot c = (strongSnapshot c).toFinset := by
  ext p; simp [plainSnapshot, strongSnapshot]

open Classical in
/-- The weak snapshot is a function of the strong one. -/
theorem weakSnapshot_of_strong (c : Config n) :
    weakSnapshot c = (strongSnapshot c).toFinset.image
      fun p => (p, decide (1 < (strongSnapshot c).count p)) := by
  rw [weakSnapshot, ← plainSnapshot, plainSnapshot_eq_toFinset]

open Classical in
/-- The plain snapshot is a function of the weak one. -/
theorem plainSnapshot_of_weak (c : Config n) :
    plainSnapshot c = (weakSnapshot c).image Prod.fst := by
  rw [weakSnapshot, Finset.image_image]
  simp [plainSnapshot, Function.comp_def]

-- atlas: mobile-robots-in-the-plane/visibility/limited
/-- **Limited visibility** with radius `V`: robot `i` sees exactly the robots within
distance `V`. -/
def SeesLimited (V : ℝ) (c : Config n) (i j : Fin n) : Prop := dist (c i) (c j) ≤ V

-- atlas: mobile-robots-in-the-plane/visibility/unlimited
/-- **Unlimited visibility**: every robot is within range. -/
def SeesUnlimited (_c : Config n) (_i _j : Fin n) : Prop := True

-- result: opaque robots
-- atlas: mobile-robots-in-the-plane/opacity/opaque
/-- **Opaque robots**: `i` sees `j` iff no third robot lies on the open segment
between them. -/
def SeesOpaque (c : Config n) (i j : Fin n) : Prop :=
  ∀ l, l ≠ i → l ≠ j → c l ∉ openSegment ℝ (c i) (c j)

-- result: transparent robots (no opacity)
-- atlas: mobile-robots-in-the-plane/opacity/transparent
/-- **Transparent robots**: robots do not obstruct each other. -/
def SeesTransparent (_c : Config n) (_i _j : Fin n) : Prop := True

/-- The limited view is computable from the unlimited one: it is the set of robots
within distance `V` of the observer, which a robot with unlimited visibility can
compute from its snapshot. -/
theorem seesLimited_of_unlimited (V : ℝ) (c : Config n) (i j : Fin n) :
    SeesLimited V c i j ↔ SeesUnlimited c i j ∧ dist (c i) (c j) ≤ V := by
  simp [SeesLimited, SeesUnlimited]

/-! ## Lights -/

/-- What a robot's Compute may read: the positions (in its frame), its own light
(if `own`), the other robots' lights (if `others`). `c` is the number of colours. -/
structure LightModel where
  own : Bool
  others : Bool

-- atlas: mobile-robots-in-the-plane/memory/oblivious
-- atlas: exploration-luminous/memory/oblivious
/-- **OBLOT**: no light (equivalently, one colour). -/
def OBLOT : LightModel := ⟨false, false⟩
-- atlas: mobile-robots-in-the-plane/memory/fsta
-- atlas: exploration-luminous/memory/fsta
/-- **FSTA**: internal light: persistent memory, no communication. -/
def FSTA : LightModel := ⟨true, false⟩
-- atlas: mobile-robots-in-the-plane/memory/fcom
-- atlas: exploration-luminous/memory/fcom
/-- **FCOM**: external light: communication, no persistent memory. -/
def FCOM : LightModel := ⟨false, true⟩
-- atlas: mobile-robots-in-the-plane/memory/lights
-- atlas: exploration-luminous/memory/lights
/-- **LUMI**: full light, visible to all including the robot itself. -/
def LUMI : LightModel := ⟨true, true⟩

/-- The input of Compute under a light model with colours `C`: the snapshot of
positions, the own colour if visible, and the others' colours if visible. -/
def ComputeInput (S C : Type) (m : LightModel) :=
  S × (if m.own then C else Unit) × (if m.others then (Fin n → C) else Unit)

/-- One light model *subsumes* another when it lets Compute read everything the other
does. -/
def LightModel.Subsumes (m m' : LightModel) : Prop :=
  (m'.own → m.own) ∧ (m'.others → m.others)

theorem LUMI_subsumes (m : LightModel) : LUMI.Subsumes m := by
  simp [LightModel.Subsumes, LUMI]

theorem subsumes_OBLOT (m : LightModel) : m.Subsumes OBLOT := by
  simp [LightModel.Subsumes, OBLOT]

/-- FSTA and FCOM are incomparable as models of what Compute reads, matching their
equal level in the atlas (the atlas's *landscape* records the finer, problem-based
comparison). -/
theorem FSTA_FCOM_incomparable : ¬ FSTA.Subsumes FCOM ∧ ¬ FCOM.Subsumes FSTA := by
  simp [LightModel.Subsumes, FSTA, FCOM]

/-! ## Faults -/

-- atlas: mobile-robots-in-the-plane/faults/none
/-- **No faults**: every robot follows the algorithm forever. -/
def PlaneNoFaults (Follows : ℕ → Fin n → Prop) : Prop := ∀ t i, Follows t i

-- atlas: mobile-robots-in-the-plane/faults/crash
/-- **Crash faults**: up to `f` robots stop forever at adversarial times and remain at
their last position. `pos t` is the configuration after the robots' `t`-th
activation step. -/
def PlaneCrash (f : ℕ) (Follows : ℕ → Fin n → Prop) (pos : ℕ → Config n) : Prop :=
  ∃ F : Finset (Fin n), F.card ≤ f ∧ (∀ i ∉ F, ∀ t, Follows t i) ∧
    ∀ i ∈ F, ∃ tc, (∀ t < tc, Follows t i) ∧ ∀ t ≥ tc, pos t i = pos tc i

-- atlas: mobile-robots-in-the-plane/faults/byzantine
/-- **Byzantine**: up to `f` robots move (and set lights) arbitrarily. -/
def PlaneByzantine (f : ℕ) (Follows : ℕ → Fin n → Prop) : Prop :=
  ∃ F : Finset (Fin n), F.card ≤ f ∧ ∀ i ∉ F, ∀ t, Follows t i

theorem PlaneNoFaults.crash {f : ℕ} {Follows : ℕ → Fin n → Prop} {pos : ℕ → Config n}
    (h : PlaneNoFaults Follows) : PlaneCrash f Follows pos :=
  ⟨∅, by simp, fun i _ t => h t i, by simp⟩

theorem PlaneCrash.byzantine {f : ℕ} {Follows : ℕ → Fin n → Prop} {pos : ℕ → Config n}
    (h : PlaneCrash f Follows pos) : PlaneByzantine f Follows := by
  obtain ⟨F, hF, hfollow, -⟩ := h
  exact ⟨F, hF, hfollow⟩

/-! ## Randomness and identifiers -/

-- atlas: mobile-robots-in-the-plane/algorithm/deterministic
/-- **Deterministic**: the destination is a function of the snapshot (and light). -/
def DeterministicCompute (I : Type*) := I → P

-- atlas: mobile-robots-in-the-plane/algorithm/randomized
/-- **Randomized**: Compute may also read random bits. -/
def RandomizedCompute (I : Type*) := I → (ℕ → Bool) → P

-- atlas: mobile-robots-in-the-plane/ids/anonymous
/-- **Anonymous robots**: one algorithm for all. -/
def AnonymousRobots {Alg : Type*} (alg : Fin n → Alg) : Prop := ∀ i j, alg i = alg j

-- atlas: mobile-robots-in-the-plane/ids/homonymous
/-- **Homonymous** with `ℓ` labels: robots run one of `ℓ` algorithms. -/
def HomonymousRobots {Alg : Type*} (ℓ : ℕ) (alg : Fin n → Alg) : Prop :=
  (Set.range alg).ncard ≤ ℓ

-- atlas: mobile-robots-in-the-plane/ids/unique
/-- **Distinct identifiers**: pairwise distinct labels. -/
def UniqueRobotIds {L : Type*} (id : Fin n → L) : Prop := Function.Injective id

theorem anonymous_iff_homonymous_one {Alg : Type*} (alg : Fin n → Alg) (hn : 0 < n) :
    AnonymousRobots alg ↔ HomonymousRobots 1 alg := by
  constructor
  · intro h
    have : Set.range alg = {alg ⟨0, hn⟩} := by
      ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ h i _, fun hx => ⟨_, hx.symm⟩⟩
    simp [HomonymousRobots, this]
  · intro h i j
    have hne : (Set.range alg).Nonempty := ⟨alg i, i, rfl⟩
    have hfin : (Set.range alg).Finite := Set.finite_range alg
    obtain ⟨x, hx⟩ := (Set.ncard_le_one_iff_eq hfin).1 h |>.resolve_left hne.ne_empty
    have hi : alg i ∈ Set.range alg := ⟨i, rfl⟩
    have hj : alg j ∈ Set.range alg := ⟨j, rfl⟩
    rw [hx] at hi hj
    exact hi.trans hj.symm

end MobilityMatters.Plane
