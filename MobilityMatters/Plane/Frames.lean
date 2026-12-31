module

public import MobilityMatters.Common.Frames
public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Frames of the robots in the plane

The **plane instance** of the frames of `MobilityMatters.Common.Frames`: the group
of disorientations of a robot in the plane is the group of the similarities that fix
the robot's own position -- a positive scaling composed with an orthogonal map of
`O(2)` -- and the groups of frames are the whole group (no agreement), the rotations
`SO(2)` (common chirality), the stabiliser of the North direction (one-axis
agreement) and the trivial rotation (common compass).

This section used to live at the end of `MobilityMatters/Common/Frames.lean`; it
moved here so that the generic engine no longer depends on the atlas file
`MobilityMatters/Plane/Robots.lean`.  The **namespace is unchanged**: every name is
still `MobilityMatters.Common.Plane.…`.
-/

namespace MobilityMatters.Common

/-! ## The plane -/

namespace Plane

open MobilityMatters.Plane
open Matrix

attribute [local instance] starRingOfComm

/-- The **orthogonal group** `O(2)`: the rotations and the reflections of the plane,
the `2 × 2` real matrices whose transpose is their inverse. -/
abbrev O2 := Matrix.orthogonalGroup (Fin 2) ℝ

/-- The **special orthogonal group** `SO(2)`: the rotations of the plane, the
orthogonal maps that preserve the orientation. -/
abbrev SO2 := Matrix.specialOrthogonalGroup (Fin 2) ℝ

/-- The **positive scalings**: the positive factors by which a robot may scale its
view of the plane. -/
structure PosScale where
  /-- the factor -/
  val : ℝ
  /-- the factor is positive -/
  pos : 0 < val

instance : Mul PosScale where
  mul := fun a b => ⟨a.val * b.val, mul_pos a.pos b.pos⟩

instance : One PosScale where
  one := ⟨1, by norm_num⟩

noncomputable instance : Inv PosScale where
  inv := fun a => ⟨a.val⁻¹, inv_pos.mpr a.pos⟩

theorem PosScale.ext {a b : PosScale} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

noncomputable instance : Group PosScale where
  mul_assoc := by
    intro a b c
    exact PosScale.ext (mul_assoc a.val b.val c.val)
  one_mul := by
    intro a
    exact PosScale.ext (one_mul a.val)
  mul_one := by
    intro a
    exact PosScale.ext (mul_one a.val)
  inv_mul_cancel := by
    intro a
    exact PosScale.ext (inv_mul_cancel₀ (ne_of_gt a.pos))

/-- The **disorientations of a robot in the plane**: the similarities that fix the
robot's own position, that is, a positive scaling composed with an orthogonal map.
Such a similarity is the robot's local coordinate system: the robot sees the world
through it. -/
structure Similarity where
  /-- the orthogonal part: a rotation or a reflection of the plane -/
  rot : O2
  /-- the positive scaling -/
  scale : PosScale

instance : Mul Similarity where
  mul := fun g h => ⟨g.rot * h.rot, g.scale * h.scale⟩

instance : One Similarity where
  one := ⟨1, 1⟩

noncomputable instance : Inv Similarity where
  inv := fun g => ⟨g.rot⁻¹, g.scale⁻¹⟩

theorem Similarity.ext {g h : Similarity} (hr : g.rot = h.rot) (hs : g.scale = h.scale) :
    g = h := by
  cases g
  cases h
  cases hr
  cases hs
  rfl

noncomputable instance : Group Similarity where
  mul_assoc := by
    intro a b c
    obtain ⟨ar, as⟩ := a
    obtain ⟨br, bs⟩ := b
    obtain ⟨cr, cs⟩ := c
    exact Similarity.ext (mul_assoc ar br cr) (mul_assoc as bs cs)
  one_mul := by
    intro a
    obtain ⟨ar, as⟩ := a
    exact Similarity.ext (one_mul ar) (one_mul as)
  mul_one := by
    intro a
    obtain ⟨ar, as⟩ := a
    exact Similarity.ext (mul_one ar) (mul_one as)
  inv_mul_cancel := by
    intro a
    obtain ⟨ar, as⟩ := a
    exact Similarity.ext (inv_mul_cancel ar) (inv_mul_cancel as)

/-- A vector of the plane. -/
abbrev Vector := Fin 2 → ℝ

/-- The action of an orthogonal map on a vector of the plane. -/
def rotAct (R : O2) (x : Vector) : Vector := R.val.mulVec x

/-- The product of two `2 × 2` matrices acts on vectors by composition. -/
theorem mulVec_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) (x : Vector) :
    (M * N).mulVec x = M.mulVec (N.mulVec x) := by
  have h1 : (M * N).mulVec x = (M * N).mulVecLin x := (Matrix.mulVecLin_apply _ _).symm
  have h2 : M.mulVec (N.mulVec x) = M.mulVecLin (N.mulVecLin x) := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  rw [h1, h2, Matrix.mulVecLin_mul, LinearMap.comp_apply]

/-- An orthogonal map acts on a scalar multiple of a vector by the same scalar. -/
theorem rotAct_smul (R : O2) (c : ℝ) (x : Vector) : rotAct R (c • x) = c • (rotAct R x) := by
  show R.val.mulVec (c • x) = c • (R.val.mulVec x)
  rw [Matrix.mulVec_smul]

instance : MulAction O2 Vector where
  smul := rotAct
  mul_smul := by
    intro R S x
    show rotAct (R * S) x = rotAct R (rotAct S x)
    rw [rotAct, rotAct, rotAct, Submonoid.coe_mul, mulVec_mul]
  one_smul := by
    intro x
    show rotAct 1 x = x
    simp [rotAct]

/-- The action of a similarity on a vector of the plane: the scaling composed with
the orthogonal map. -/
def Similarity.act (g : Similarity) (x : Vector) : Vector :=
  g.scale.val • (rotAct g.rot x)

/-- On a real vector space, scaling by `a` and then by `b` is scaling by `a * b`. -/
theorem smul_mul_vec (a b : ℝ) (x : Vector) : a • (b • x) = (a * b) • x := by
  funext i
  simp [Pi.smul_apply, mul_assoc]

/-- The action of a similarity on a vector composes with the composition of the
similarities: this is the group law of the disorientations. -/
theorem Similarity.act_mul (g h : Similarity) (x : Vector) :
    g.act (h.act x) = (g * h).act x := by
  have hrot : (g * h).rot.val = g.rot.val * h.rot.val := by
    show (g.rot * h.rot).val = _
    rw [Submonoid.coe_mul]
  have hscale : (g * h).scale.val = g.scale.val * h.scale.val := by
    show (g.scale * h.scale).val = _
    rfl
  have hrot' : rotAct g.rot (rotAct h.rot x) = rotAct (g.rot * h.rot) x :=
    (mul_smul g.rot h.rot x).symm
  simp only [Similarity.act]
  rw [rotAct_smul, smul_mul_vec, hscale, hrot']
  rfl

/-- The identity frame does not change a vector. -/
theorem Similarity.act_one (x : Vector) : (1 : Similarity).act x = x := by
  show Similarity.act 1 x = x
  have h1 : (1 : Similarity).scale.val = 1 := rfl
  have h2 : (1 : Similarity).rot = 1 := rfl
  rw [Similarity.act, h1, h2, rotAct]
  simp

instance : MulAction Similarity Vector where
  smul := Similarity.act
  mul_smul := by
    intro g h x
    show Similarity.act (g * h) x = Similarity.act g (Similarity.act h x)
    exact (Similarity.act_mul g h x).symm
  one_smul := by
    intro x
    exact Similarity.act_one x

/-- The action of a similarity on a configuration of the plane, in the coordinates
`MobilityMatters.Plane` uses. -/
noncomputable def Similarity.actConfig {n : ℕ} (g : Similarity) (c : Fin n → P) : Fin n → P :=
  fun i => (WithLp.equiv 2 (Fin 2 → ℝ)).symm (g.act ((WithLp.equiv 2 (Fin 2 → ℝ)) (c i)))

noncomputable instance : MulAction Similarity (Fin n → P) where
  smul := Similarity.actConfig
  mul_smul := by
    intro g h c
    funext i
    have e := Similarity.act_mul g h ((WithLp.equiv 2 (Fin 2 → ℝ)) (c i))
    show Similarity.actConfig (g * h) c i = Similarity.actConfig g (Similarity.actConfig h c) i
    simp only [Similarity.actConfig]
    rw [← e, Equiv.apply_symm_apply]
  one_smul := by
    intro c
    funext i
    show Similarity.actConfig 1 c i = c i
    simp only [Similarity.actConfig]
    rw [Similarity.act_one]
    exact (WithLp.equiv 2 (Fin 2 → ℝ)).symm_apply_apply _

/-- The group of frames of the **common chirality**: the similarities that preserve
the orientation, that is, the rotations with any scaling. -/
noncomputable def chiralityFrames : Subgroup Similarity where
  carrier := {g | g.rot.val.det = 1}
  mul_mem' := by
    intro g h hg hh
    show (g * h).rot.val.det = 1
    rw [show (g * h).rot = g.rot * h.rot from rfl, Submonoid.coe_mul, Matrix.det_mul, hg, hh]
    ring
  one_mem' := by
    show (1 : Similarity).rot.val.det = 1
    rw [show (1 : Similarity).rot = 1 by rfl, Submonoid.coe_one]
    simp
  inv_mem' := by
    intro g hg
    show (g⁻¹).rot.val.det = 1
    rw [show (g⁻¹).rot = g.rot⁻¹ by rfl]
    rw [show (g.rot⁻¹).val = g.rot.valᵀ by
      have h : g.rot⁻¹ = star g.rot := Unitary.star_eq_inv g.rot
      rw [h, Unitary.coe_star]
      rfl]
    rw [Matrix.det_transpose]
    exact hg

/-- The group of frames of the **one-axis agreement**: the similarities that fix the
North direction, that is, the rotations about the vertical axis and the reflection
in it. -/
noncomputable def oneAxisFrames : Subgroup Similarity where
  carrier := {g | g.rot.val 0 1 = 0 ∧ g.rot.val 1 1 = 1}
  mul_mem' := by
    intro g h hg hh
    show (g * h).rot.val 0 1 = 0 ∧ (g * h).rot.val 1 1 = 1
    rw [show (g * h).rot = g.rot * h.rot from rfl, Submonoid.coe_mul]
    constructor
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hh.1, hg.1, hh.2]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hh.1, hg.2, hh.2]
      ring
  one_mem' := by
    show (1 : Similarity).rot.val 0 1 = 0 ∧ (1 : Similarity).rot.val 1 1 = 1
    rw [show (1 : Similarity).rot = 1 by rfl, Submonoid.coe_one]
    simp
  inv_mem' := by
    intro g hg
    show (g⁻¹).rot.val 0 1 = 0 ∧ (g⁻¹).rot.val 1 1 = 1
    rw [show (g⁻¹).rot = g.rot⁻¹ by rfl]
    rw [show (g.rot⁻¹).val = g.rot.valᵀ by
      have h : g.rot⁻¹ = star g.rot := Unitary.star_eq_inv g.rot
      rw [h, Unitary.coe_star]
      rfl]
    constructor
    · rw [Matrix.transpose_apply]
      have horth : g.rot.valᵀ * g.rot.val = 1 := by
        have h := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ (A := g.rot.val)).mp (by
          show g.rot.val ∈ Matrix.orthogonalGroup (Fin 2) ℝ
          show g.rot.val ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ)
          show (star g.rot.val * g.rot.val = 1 ∧ g.rot.val * star g.rot.val = 1)
          exact g.rot.property)
        exact h
      have e01 := congrFun (congrFun horth 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply] at e01
      rw [hg.1, hg.2] at e01
      simp at e01
      linarith
    · rw [Matrix.transpose_apply]
      exact hg.2

/-- The group of frames of the **common compass**: the similarities with a trivial
rotation, that is, the scalings alone. -/
noncomputable def compassFrames : Subgroup Similarity where
  carrier := {g | g.rot.val = 1}
  mul_mem' := by
    intro g h hg hh
    show (g * h).rot.val = 1
    rw [show (g * h).rot = g.rot * h.rot from rfl, Submonoid.coe_mul, hg, hh]
    simp
  one_mem' := by
    show (1 : Similarity).rot.val = 1
    rw [show (1 : Similarity).rot = 1 by rfl, Submonoid.coe_one]
  inv_mem' := by
    intro g hg
    show (g⁻¹).rot.val = 1
    rw [show (g⁻¹).rot = g.rot⁻¹ by rfl]
    rw [show (g.rot⁻¹).val = g.rot.valᵀ by
      have h : g.rot⁻¹ = star g.rot := Unitary.star_eq_inv g.rot
      rw [h, Unitary.coe_star]
      rfl]
    rw [hg]
    simp

/-- Membership in the group of frames of the common chirality. -/
theorem mem_chiralityFrames {x : Similarity} : x ∈ chiralityFrames ↔ x.rot.val.det = 1 := Iff.rfl

/-- Membership in the group of frames of the one-axis agreement. -/
theorem mem_oneAxisFrames {x : Similarity} :
    x ∈ oneAxisFrames ↔ x.rot.val 0 1 = 0 ∧ x.rot.val 1 1 = 1 := Iff.rfl

/-- Membership in the group of frames of the common compass. -/
theorem mem_compassFrames {x : Similarity} : x ∈ compassFrames ↔ x.rot.val = 1 := Iff.rfl

/-- **No agreement** in the plane: the adversary may give every robot any frame. -/
noncomputable def noAgreement : AxisValue Similarity := ⟨⊤⟩

/-- **Common chirality** in the plane: the frames of the robots preserve the
orientation of the plane. -/
noncomputable def chirality : AxisValue Similarity := ⟨chiralityFrames⟩

/-- **One-axis agreement** in the plane: the frames of the robots agree on the
direction and the orientation of the North axis. -/
noncomputable def oneAxis : AxisValue Similarity := ⟨oneAxisFrames⟩

/-- **Common compass** in the plane: the frames of the robots agree on both axes;
they may still differ in their origin and their unit. -/
noncomputable def compass : AxisValue Similarity := ⟨compassFrames⟩

/-- The group of frames of the compass is a subgroup of the group of frames of the
one-axis agreement: a common compass is a one-axis agreement. -/
theorem compassFrames_le_oneAxisFrames : compassFrames ≤ oneAxisFrames := by
  intro x hx
  have hx' : x.rot.val = 1 := by
    show x ∈ {g | g.rot.val = 1}
    exact hx
  show x.rot.val 0 1 = 0 ∧ x.rot.val 1 1 = 1
  rw [hx']
  simp

/-- The group of frames of the compass is a subgroup of the group of frames of the
common chirality: a common compass is a common chirality. -/
theorem compassFrames_le_chiralityFrames : compassFrames ≤ chiralityFrames := by
  intro x hx
  have hx' : x.rot.val = 1 := by
    show x ∈ {g | g.rot.val = 1}
    exact hx
  show x.rot.val.det = 1
  rw [hx']
  simp

/-- The group of frames of the common chirality is a subgroup of the group of frames
of no agreement. -/
theorem chiralityFrames_le_noAgreementFrames : chiralityFrames ≤ noAgreement.frames := le_top

/-- The group of frames of the one-axis agreement is a subgroup of the group of frames
of no agreement. -/
theorem oneAxisFrames_le_noAgreementFrames : oneAxisFrames ≤ noAgreement.frames := le_top

/-- In the survey's order, no agreement assumes less than the common chirality. -/
theorem noAgreement_assumesLess_chirality :
    AxisValue.AssumesLess noAgreement chirality := fun _ _ => trivial

/-- In the survey's order, the common chirality assumes less than the common
compass. -/
theorem chirality_assumesLess_compass :
    AxisValue.AssumesLess chirality compass := fun _ hx => compassFrames_le_chiralityFrames hx

/-- In the survey's order, the one-axis agreement assumes less than the common
compass.  This is the inclusion `compass ≤ one-axis` read on the *groups of frames*:
the compass allows fewer frames than the one-axis agreement, so the compass is the
stronger agreement. -/
theorem oneAxis_assumesLess_compass :
    AxisValue.AssumesLess oneAxis compass := fun _ hx => compassFrames_le_oneAxisFrames hx

/-- The reflection in the vertical axis: it fixes the North direction and reverses
the East one. -/
def northReflection : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if j = 0 then (if i = 0 then -1 else 0) else (if i = 1 then 1 else 0)

/-- The rotation by a quarter turn: it takes the East direction to the North one. -/
def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if j = 0 then (if i = 1 then 1 else 0) else (if i = 0 then -1 else 0)

theorem northReflection_orthogonal : northReflectionᵀ * northReflection = 1 := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [northReflection]

theorem northReflection_orthogonal' : northReflection * northReflectionᵀ = 1 := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [northReflection]

theorem quarterTurn_orthogonal : quarterTurnᵀ * quarterTurn = 1 := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [quarterTurn]

theorem quarterTurn_orthogonal' : quarterTurn * quarterTurnᵀ = 1 := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [quarterTurn]

/-- The reflection in the vertical axis is an element of `O(2)`. -/
def northReflectionRot : O2 :=
  ⟨northReflection, by
    show northReflection ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ)
    show (star northReflection * northReflection = 1 ∧ northReflection * star northReflection = 1)
    rw [show star northReflection = northReflectionᵀ from rfl]
    exact ⟨northReflection_orthogonal, northReflection_orthogonal'⟩⟩

/-- The rotation by a quarter turn is an element of `O(2)`. -/
def quarterTurnRot : O2 :=
  ⟨quarterTurn, by
    show quarterTurn ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ)
    show (star quarterTurn * quarterTurn = 1 ∧ quarterTurn * star quarterTurn = 1)
    rw [show star quarterTurn = quarterTurnᵀ from rfl]
    exact ⟨quarterTurn_orthogonal, quarterTurn_orthogonal'⟩⟩

/-- The reflection in the vertical axis fixes the North direction. -/
theorem northReflection_fixes_north :
    northReflectionRot.val 0 1 = 0 ∧ northReflectionRot.val 1 1 = 1 := by
  simp [northReflectionRot, northReflection]

/-- The reflection in the vertical axis reverses the orientation. -/
theorem northReflection_det : northReflectionRot.val.det = -1 := by
  rw [Matrix.det_fin_two]
  simp [northReflectionRot, northReflection]

/-- The rotation by a quarter turn does not fix the North direction. -/
theorem quarterTurn_not_north : quarterTurnRot.val 0 1 = -1 := by
  simp [quarterTurnRot, quarterTurn]

/-- The rotation by a quarter turn preserves the orientation. -/
theorem quarterTurn_det : quarterTurnRot.val.det = 1 := by
  rw [Matrix.det_fin_two]
  simp [quarterTurnRot, quarterTurn]

/-- The reflection in the vertical axis, as a frame of the plane. -/
def northReflectionFrame : Similarity := ⟨northReflectionRot, ⟨1, by norm_num⟩⟩

/-- The rotation by a quarter turn, as a frame of the plane. -/
def quarterTurnFrame : Similarity := ⟨quarterTurnRot, ⟨1, by norm_num⟩⟩

/-- The reflection in the vertical axis fixes the North direction, as a frame. -/
theorem northReflectionFrame_fixes_north :
    northReflectionFrame.rot.val 0 1 = 0 ∧ northReflectionFrame.rot.val 1 1 = 1 :=
  northReflection_fixes_north

/-- The reflection in the vertical axis reverses the orientation, as a frame. -/
theorem northReflectionFrame_det : northReflectionFrame.rot.val.det = -1 :=
  northReflection_det

/-- The rotation by a quarter turn does not fix the North direction, as a frame. -/
theorem quarterTurnFrame_not_north : quarterTurnFrame.rot.val 0 1 = -1 :=
  quarterTurn_not_north

/-- The rotation by a quarter turn preserves the orientation, as a frame. -/
theorem quarterTurnFrame_det : quarterTurnFrame.rot.val.det = 1 :=
  quarterTurn_det

/-- The reflection in the vertical axis is not the identity frame. -/
theorem northReflectionFrame_ne_one : northReflectionFrame.rot.val ≠ 1 := by
  intro h
  have hdet : northReflectionFrame.rot.val.det = 1 := by
    rw [h]
    simp
  rw [northReflectionFrame_det] at hdet
  norm_num at hdet

/-- The common compass is a genuine restriction: the adversary may still give a
robot a reflected frame. -/
theorem compassFrames_ne_top : compassFrames ≠ (⊤ : Subgroup Similarity) := by
  intro h
  have hmem : northReflectionFrame ∈ (⊤ : Subgroup Similarity) := Subgroup.mem_top _
  have h2 : northReflectionFrame ∈ compassFrames := h ▸ hmem
  rw [mem_compassFrames] at h2
  exact northReflectionFrame_ne_one h2

/-- The one-axis agreement and the common chirality are incomparable: the reflection
in the vertical axis agrees on the North axis but reverses the orientation.  This is
why they are the two alternatives of level 1 of the survey's `frames` axis. -/
theorem not_oneAxisFrames_le_chiralityFrames : ¬ (oneAxisFrames ≤ chiralityFrames) := by
  intro h
  have hmem : northReflectionFrame ∈ oneAxisFrames := by
    rw [mem_oneAxisFrames]
    exact ⟨northReflectionFrame_fixes_north.1, northReflectionFrame_fixes_north.2⟩
  have h1 := h hmem
  rw [mem_chiralityFrames] at h1
  rw [northReflectionFrame_det] at h1
  norm_num at h1

/-- The common chirality and the one-axis agreement are incomparable: the rotation by
a quarter turn preserves the orientation but does not agree on the North axis. -/
theorem not_chiralityFrames_le_oneAxisFrames : ¬ (chiralityFrames ≤ oneAxisFrames) := by
  intro h
  have hmem : quarterTurnFrame ∈ chiralityFrames := by
    rw [mem_chiralityFrames]
    exact quarterTurnFrame_det
  have h1 := h hmem
  rw [mem_oneAxisFrames] at h1
  rcases h1 with ⟨h0, h2⟩
  rw [quarterTurnFrame_not_north] at h0
  exact absurd h0 (by simp)


/-- In the survey's order, no agreement assumes less than the one-axis agreement. -/
theorem noAgreement_assumesLess_oneAxis :
    AxisValue.AssumesLess noAgreement oneAxis := fun _ _ => trivial

/-- The survey's order on the `frames` axis of the plane: no agreement is the weakest
value, the common compass is the strongest, and the common chirality and the
one-axis agreement lie in between.  The order is read on the *groups of frames*, in
the reverse direction: the stronger the agreement, the smaller the group of frames
the adversary may use. -/
theorem frames_axis_order :
    AxisValue.AssumesLess noAgreement chirality ∧
      AxisValue.AssumesLess noAgreement oneAxis ∧
      AxisValue.AssumesLess chirality compass ∧
      AxisValue.AssumesLess oneAxis compass :=
  ⟨noAgreement_assumesLess_chirality, noAgreement_assumesLess_oneAxis,
    chirality_assumesLess_compass, oneAxis_assumesLess_compass⟩

/-- The common chirality and the one-axis agreement are the two alternatives of
level 1 of the survey's `frames` axis: they do not imply each other. -/
theorem chirality_oneAxis_incomparable :
    ¬ AxisValue.AssumesLess chirality oneAxis ∧
      ¬ AxisValue.AssumesLess oneAxis chirality := by
  refine ⟨fun h => not_oneAxisFrames_le_chiralityFrames h,
    fun h => not_chiralityFrames_le_oneAxisFrames h⟩

/-- An orthogonal `2 × 2` matrix that fixes the North direction and preserves the
orientation is the identity. -/
theorem eq_one_of_north_of_det {R : Matrix (Fin 2) (Fin 2) ℝ} (horth : Rᵀ * R = 1)
    (h01 : R 0 1 = 0) (h11 : R 1 1 = 1) (hdet : R.det = 1) : R = 1 := by
  have e01 := congrFun (congrFun horth 0) 1
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at e01
  rw [h01, h11] at e01
  have h10 : R 1 0 = 0 := by linarith
  rw [Matrix.det_fin_two, h01, h11] at hdet
  ring_nf at hdet
  have h00 : R 0 0 = 1 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, h10]

/-- **A common compass is a common chirality *and* a one-axis agreement**: the group
of frames of the compass is the intersection of the group of frames of the common
chirality and of the group of frames of the one-axis agreement.  This is the
group-theoretic form of `MobilityMatters.Plane.compass_iff_oneAxis_and_chirality`. -/
theorem mem_compassFrames_iff (x : Similarity) :
    x ∈ compassFrames ↔ (x ∈ chiralityFrames ∧ x ∈ oneAxisFrames) := by
  rw [mem_compassFrames, mem_chiralityFrames, mem_oneAxisFrames]
  constructor
  · intro h
    refine ⟨by rw [h]; simp, by rw [h]; simp⟩
  · rintro ⟨hdet, h0, h1⟩
    have horth : x.rot.valᵀ * x.rot.val = 1 := by
      have h := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ (A := x.rot.val)).mp (by
        show x.rot.val ∈ Matrix.orthogonalGroup (Fin 2) ℝ
        show x.rot.val ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ)
        show (star x.rot.val * x.rot.val = 1 ∧ x.rot.val * star x.rot.val = 1)
        exact x.rot.property)
      exact h
    show x.rot.val = 1
    exact eq_one_of_north_of_det horth h0 h1 hdet

/-- The `frames` axis of the survey's plane model, read as the generic agreement
axis of this file. -/
def toAgreement : MobilityMatters.Plane.Frames → Agreement
  | .none => .none
  | .chirality => .chirality
  | .oneAxis => .oneAxis
  | .compass => .compass

/-- The two axes have the same levels: the values of the plane's `frames` axis and
the values of the generic agreement axis are the same, at the same level. -/
theorem toAgreement_level (a : MobilityMatters.Plane.Frames) :
    AtlasAxis.level (toAgreement a) = AtlasAxis.level a := by
  cases a <;> rfl

/-- The survey's plane condition for the common chirality says exactly that the
rotation part of the frame of every robot is a rotation. -/
theorem chirality_iff {n : ℕ} (F : Fin n → Frame) :
    CommonChirality F ↔ ∀ i, (F i).R ∈ SO2 := by
  constructor
  · intro h i
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    exact ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ (A := (F i).R)).mpr (F i).orthogonal, h i⟩
  · intro h i
    have hi := h i
    rw [Matrix.mem_specialOrthogonalGroup_iff] at hi
    exact hi.2

/-- The survey's plane condition for the one-axis agreement says exactly that the
rotation part of the frame of every robot fixes the North direction. -/
theorem oneAxis_iff {n : ℕ} (F : Fin n → Frame) :
    OneAxis F ↔ ∀ i, (F i).R 0 1 = 0 ∧ (F i).R 1 1 = 1 := Iff.rfl

/-- The survey's plane condition for the common compass says exactly that the
rotation part of the frame of every robot is the identity. -/
theorem compass_iff {n : ℕ} (F : Fin n → Frame) :
    Compass F ↔ ∀ i, (F i).R = 1 := Iff.rfl

end Plane

end MobilityMatters.Common
