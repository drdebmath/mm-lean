module

public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Survey.MutualVisibility.Shared.SeenFirstCommon
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

/-!
# Clearances, near targets and targets in general position

Plane geometry shared by our own programs for mutual visibility with lights: the SSYNC program of
hub task #7005 (`ProtocolTwo.lean`) and the ASYNC program of hub task #1845 (`Protocol.lean`).
Moved out of `ProtocolTwo.lean` by hub task #1845 (29 Dec 2026).  The full names are unchanged, so
the namespace is still that of the SSYNC program.  This file keeps the namespace
`Lights.Sharma2016Complete.ProtocolTwo` for compatibility with `ProtocolTwo.lean` and its
importers; the declarations it holds are the shared geometry, not the SSYNC program.

| source | Lean name | status |
|---|---|---|
| our own (#7005) | `Small`, `OffLines`, `Near`, `CornerTo`, `LineTo`, `Tgt`, `Good` | DEFINED |
| our own (#7005), frames | `planar_img`, `corner_img`, `near_img`, `lineTo_img` | PROVED |
| our own (#7005), hidden robots | `clear_pair`, `small_dist` | PROVED |
| our own (#7005), three corners | `threeCorners` | PROVED |
| our own (#7005), a target function in general position | `generic` | PROVED |

The target function of `generic` is chosen with the axiom of choice: it is NOT COMPUTABLE.
No survey row is stated or booked here.
-/

namespace MobilityMatters.Survey.MutualVisibility.Lights.Sharma2016Complete.ProtocolTwo

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane

/-! ## Colours, views and the geometry of the moves -/

/-- The five colours: `start` (initial), `corner1` (an anchor), `corner2` (an anchor that has seen
that no `start` robot is left), `mid` (not a corner, waiting), `fin` (placed). -/
def cSt : Fin 5 := 0
/-- `corner1`: a corner that has made its one move. -/
def cOne : Fin 5 := 1
/-- `corner2`: a moved corner that saw no `start` robot. -/
def cTwo : Fin 5 := 2
/-- `mid`: not a corner when it was first activated in a planar configuration. -/
def cMid : Fin 5 := 3
/-- `fin`: placed in general position. -/
def cFin : Fin 5 := 4

/-- A coloured view (own robot included). -/
abbrev View := Finset (P × Fin 5)

/-- The points of a view. -/
noncomputable def pts (O : View) : Finset P := O.image Prod.fst

/-- The anchors of a view: the points shown with `corner1` or `corner2`. -/
noncomputable def anch (O : View) : Finset P :=
  (O.filter (fun x => x.2 = cOne ∨ x.2 = cTwo)).image Prod.fst

/-- The cross product of two plane vectors. -/
def cross (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

/-- From `p` two points of `V` are seen on different lines. -/
def Planar (p : P) (V : Finset P) : Prop := ∃ a ∈ V, ∃ b ∈ V, cross (a - p) (b - p) ≠ 0

/-- `p` is a corner of `V`: not in the hull of the other points. -/
def IsCorner (p : P) (V : Finset P) : Prop := p ∉ convexHull ℝ ((V.erase p : Finset P) : Set P)

/-- `t` is a **clearance** at `p`: `4 t ≤ min (|a - p|, |b - p|) · sin (a p b)` for all seen `a`,
`b` in different directions. -/
def Small (p : P) (V : Finset P) (t : ℝ) : Prop :=
  0 < t ∧ ∀ a ∈ V, ∀ b ∈ V, cross (a - p) (b - p) ≠ 0 →
    4 * t * max ‖a - p‖ ‖b - p‖ ≤ |cross (a - p) (b - p)|

/-- `x` is off every line through `p` and a seen point. -/
def OffLines (p : P) (V : Finset P) (x : P) : Prop :=
  ∀ a ∈ V, a ≠ p → cross (x - p) (a - p) ≠ 0

/-- `x` is a **near** target: inside a clearance disc of `p` and off the lines of sight. -/
def Near (p : P) (V : Finset P) (x : P) : Prop :=
  OffLines p V x ∧ ∃ t, Small p V t ∧ ‖x - p‖ < t

/-- `x` is a target of a **corner** `p`: off the lines of sight, and in the open triangle that a
clearance `t` cuts from the angle at `p` (`a`, `b` seen on the two boundary rays). -/
def CornerTo (p : P) (V : Finset P) (x : P) : Prop :=
  OffLines p V x ∧ ∃ t a b α β, Small p V t ∧ a ∈ V ∧ b ∈ V ∧ cross (a - p) (b - p) ≠ 0 ∧
    (∀ v ∈ V, 0 ≤ cross (a - p) (v - p) * cross (a - p) (b - p) ∧
      0 ≤ cross (v - p) (b - p) * cross (a - p) (b - p)) ∧
    0 < α ∧ 0 < β ∧ α * ‖a - p‖ + β * ‖b - p‖ < t ∧ x = p + (α • (a - p) + β • (b - p))

/-- `x` is a target of a robot between two others when all robots are on one line: a point off
that line on the perpendicular at `p`. -/
def LineTo (p : P) (V : Finset P) (x : P) : Prop :=
  ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ p ∈ openSegment ℝ a b ∧ x ≠ p ∧ inner ℝ (x - p) (b - a) = 0

/-- The targets of the `mid` robots: a function of the view and the own point. -/
abbrev Targets := View → P → P

/-- The image of a view under a frame's map to global coordinates. -/
noncomputable def imgV (F : Frame) (O : View) : View := O.image (fun x => (F.toGlobal x.1, x.2))

/-! ## Frames: the rule read in global coordinates (proved) -/

theorem toGlobal_injective (F : Frame) : Function.Injective F.toGlobal := fun x y h => by
  rw [← F.toLocal_toGlobal x, ← F.toLocal_toGlobal y, h]

theorem toGlobal_affine (F : Frame) (p a b : P) (α β : ℝ) :
    F.toGlobal (p + (α • (a - p) + β • (b - p))) =
      F.toGlobal p + (α • (F.toGlobal a - F.toGlobal p) + β • (F.toGlobal b - F.toGlobal p)) := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> simp [Frame.toGlobal] <;> ring

theorem frame_rows (F : Frame) :
    F.R 0 0 ^ 2 + F.R 0 1 ^ 2 = 1 ∧ F.R 1 0 ^ 2 + F.R 1 1 ^ 2 = 1 ∧
      F.R 0 0 * F.R 1 0 + F.R 0 1 * F.R 1 1 = 0 := by
  have hO := F.rot_mul_transpose
  have e00 := congrFun (congrFun hO 0) 0
  have e01 := congrFun (congrFun hO 0) 1
  have e11 := congrFun (congrFun hO 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
  exact ⟨by linarith, by linarith, e01⟩

theorem toGlobal_inner (F : Frame) (x y z w : P) :
    inner ℝ (F.toGlobal x - F.toGlobal y) (F.toGlobal z - F.toGlobal w) =
      F.scale⁻¹ ^ 2 * inner ℝ (x - y) (z - w) := by
  obtain ⟨e0, e1, e2⟩ := frame_rows F
  simp [Frame.toGlobal, dotProduct, Fin.sum_univ_two,
    EuclideanSpace.inner_eq_star_dotProduct]
  linear_combination (F.scale⁻¹ ^ 2 * (x 0 - y 0) * (z 0 - w 0)) * e0 +
    (F.scale⁻¹ ^ 2 * (x 1 - y 1) * (z 1 - w 1)) * e1 +
    (F.scale⁻¹ ^ 2 * ((x 0 - y 0) * (z 1 - w 1) + (x 1 - y 1) * (z 0 - w 0))) * e2

theorem toGlobal_norm (F : Frame) (x y : P) :
    ‖F.toGlobal x - F.toGlobal y‖ = F.scale⁻¹ * ‖x - y‖ := by
  have h := toGlobal_inner F x y x y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _)
    (mul_nonneg (inv_pos.2 F.scale_pos).le (norm_nonneg _)) two_ne_zero).1 h

/-- The factor of the cross product under a frame. -/
noncomputable def crossF (F : Frame) : ℝ :=
  F.scale⁻¹ ^ 2 * (F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0)

theorem toGlobal_cross (F : Frame) (x y z : P) :
    cross (F.toGlobal x - F.toGlobal z) (F.toGlobal y - F.toGlobal z) =
      crossF F * cross (x - z) (y - z) := by
  simp [cross, crossF, Frame.toGlobal]
  ring

theorem crossF_sq (F : Frame) : crossF F ^ 2 = (F.scale⁻¹ ^ 2) ^ 2 := by
  obtain ⟨e0, e1, e2⟩ := frame_rows F
  unfold crossF
  linear_combination (F.scale⁻¹ ^ 4) * ((F.R 1 0 ^ 2 + F.R 1 1 ^ 2) * e0 + e1 -
    (F.R 0 0 * F.R 1 0 + F.R 0 1 * F.R 1 1) * e2)

theorem crossF_abs (F : Frame) : |crossF F| = F.scale⁻¹ ^ 2 := by
  have h := crossF_sq F
  rw [← sq_abs] at h
  exact (pow_left_inj₀ (abs_nonneg _) (sq_nonneg _) two_ne_zero).1 h

theorem crossF_ne (F : Frame) : crossF F ≠ 0 := by
  intro h
  have := crossF_abs F
  rw [h, abs_zero] at this
  exact (pow_pos (inv_pos.2 F.scale_pos) 2).ne this

/-- The image of a point set under a frame. -/
noncomputable def imgP (F : Frame) (V : Finset P) : Finset P := V.image F.toGlobal

theorem mem_imgP {F : Frame} {V : Finset P} {x : P} : F.toGlobal x ∈ imgP F V ↔ x ∈ V := by
  unfold imgP
  rw [Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ => toGlobal_injective F h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem forall_imgP {F : Frame} {V : Finset P} {C : P → Prop} :
    (∀ x ∈ imgP F V, C x) ↔ ∀ x ∈ V, C (F.toGlobal x) := by
  unfold imgP
  exact Finset.forall_mem_image

theorem exists_imgP {F : Frame} {V : Finset P} {C : P → Prop} :
    (∃ x ∈ imgP F V, C x) ↔ ∃ x ∈ V, C (F.toGlobal x) := by
  unfold imgP
  exact Finset.exists_mem_image

theorem pts_imgV (F : Frame) (O : View) : pts (imgV F O) = imgP F (pts O) := by
  unfold pts imgV imgP
  rw [Finset.image_image, Finset.image_image]
  rfl

theorem mem_imgV {F : Frame} {O : View} {x : P} {q : Fin 5} :
    (F.toGlobal x, q) ∈ imgV F O ↔ (x, q) ∈ O := by
  unfold imgV
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨y, r⟩, hy, h⟩
    rw [Prod.mk.injEq] at h
    rw [← toGlobal_injective F h.1, ← h.2]
    exact hy
  · exact fun h => ⟨_, h, rfl⟩

theorem exists_imgV {F : Frame} {O : View} {q : Fin 5} :
    (∃ y, (y, q) ∈ imgV F O) ↔ ∃ y, (y, q) ∈ O := by
  constructor
  · rintro ⟨y, hy⟩
    rw [← F.toGlobal_toLocal y] at hy
    exact ⟨_, mem_imgV.1 hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, mem_imgV.2 hy⟩

theorem planar_img (F : Frame) (p : P) (V : Finset P) :
    Planar (F.toGlobal p) (imgP F V) ↔ Planar p V := by
  unfold Planar
  rw [exists_imgP]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [exists_imgP]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  rw [toGlobal_cross, mul_ne_zero_iff]
  exact and_iff_right (crossF_ne F)

/-- A frame's map to global coordinates as an affine map. -/
noncomputable def globA (F : Frame) : P →ᵃ[ℝ] P where
  toFun := F.toGlobal
  linear :=
    { toFun := fun v => F.toGlobal v - F.toGlobal 0
      map_add' := fun v w => by
        have h := toGlobal_affine F 0 v w 1 1
        simp only [sub_zero, one_smul, zero_add] at h
        rw [h]
        abel
      map_smul' := fun r v => by
        have h := toGlobal_affine F 0 v 0 r 0
        simp only [sub_zero, zero_smul, zero_add, add_zero] at h
        rw [h, RingHom.id_apply, add_sub_cancel_left] }
  map_vadd' := fun p v => by
    have h := toGlobal_affine F 0 v p 1 1
    simp only [sub_zero, one_smul, zero_add] at h
    show F.toGlobal (v + p) = (F.toGlobal v - F.toGlobal 0) + F.toGlobal p
    rw [h]
    abel

theorem corner_img (F : Frame) (p : P) (V : Finset P) :
    IsCorner (F.toGlobal p) (imgP F V) ↔ IsCorner p V := by
  unfold IsCorner
  rw [not_iff_not]
  have he : (((imgP F V).erase (F.toGlobal p) : Finset P) : Set P) =
      globA F '' ((V.erase p : Finset P) : Set P) := by
    unfold imgP
    rw [← Finset.image_erase (toGlobal_injective F), Finset.coe_image]
    rfl
  rw [he, ← (globA F).image_convexHull]
  exact (toGlobal_injective F).mem_set_image

theorem small_img (F : Frame) (p : P) (V : Finset P) (t : ℝ) (h : Small p V t) :
    Small (F.toGlobal p) (imgP F V) (F.scale⁻¹ * t) := by
  have hs : 0 < F.scale⁻¹ := inv_pos.2 F.scale_pos
  refine ⟨mul_pos hs h.1, ?_⟩
  rw [forall_imgP]
  intro a ha
  rw [forall_imgP]
  intro b hb hc
  rw [toGlobal_cross] at hc ⊢
  rw [toGlobal_norm, toGlobal_norm, ← mul_max_of_nonneg _ _ hs.le, abs_mul, crossF_abs]
  have := h.2 a ha b hb (right_ne_zero_of_mul hc)
  calc 4 * (F.scale⁻¹ * t) * (F.scale⁻¹ * max ‖a - p‖ ‖b - p‖)
      = F.scale⁻¹ ^ 2 * (4 * t * max ‖a - p‖ ‖b - p‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (sq_nonneg _)

theorem offLines_img (F : Frame) (p : P) (V : Finset P) (x : P) (h : OffLines p V x) :
    OffLines (F.toGlobal p) (imgP F V) (F.toGlobal x) := by
  unfold OffLines
  rw [forall_imgP]
  intro a ha hne
  rw [toGlobal_cross]
  exact mul_ne_zero (crossF_ne F) (h a ha fun h0 => hne (by rw [h0]))

theorem near_img (F : Frame) (p : P) (V : Finset P) (x : P) (h : Near p V x) :
    Near (F.toGlobal p) (imgP F V) (F.toGlobal x) := by
  obtain ⟨h1, t, ht, hx⟩ := h
  refine ⟨offLines_img F p V x h1, _, small_img F p V t ht, ?_⟩
  rw [toGlobal_norm]
  exact mul_lt_mul_of_pos_left hx (inv_pos.2 F.scale_pos)

theorem cornerTo_img (F : Frame) (p : P) (V : Finset P) (x : P) (h : CornerTo p V x) :
    CornerTo (F.toGlobal p) (imgP F V) (F.toGlobal x) := by
  obtain ⟨h1, t, a, b, α, β, ht, ha, hb, hab, hv, hα, hβ, hl, rfl⟩ := h
  have hs : 0 < F.scale⁻¹ := inv_pos.2 F.scale_pos
  refine ⟨offLines_img F p V _ h1, _, F.toGlobal a, F.toGlobal b, α, β, small_img F p V t ht,
    mem_imgP.2 ha, mem_imgP.2 hb, ?_, ?_, hα, hβ, ?_, toGlobal_affine F p a b α β⟩
  · rw [toGlobal_cross]
    exact mul_ne_zero (crossF_ne F) hab
  · rw [forall_imgP]
    intro v hv'
    rw [toGlobal_cross, toGlobal_cross, toGlobal_cross]
    have h2 := hv v hv'
    constructor
    · calc (0 : ℝ) ≤ crossF F ^ 2 * (cross (a - p) (v - p) * cross (a - p) (b - p)) :=
            mul_nonneg (sq_nonneg _) h2.1
        _ = _ := by ring
    · calc (0 : ℝ) ≤ crossF F ^ 2 * (cross (v - p) (b - p) * cross (a - p) (b - p)) :=
            mul_nonneg (sq_nonneg _) h2.2
        _ = _ := by ring
  · rw [toGlobal_norm, toGlobal_norm]
    calc α * (F.scale⁻¹ * ‖a - p‖) + β * (F.scale⁻¹ * ‖b - p‖)
        = F.scale⁻¹ * (α * ‖a - p‖ + β * ‖b - p‖) := by ring
      _ < _ := mul_lt_mul_of_pos_left hl hs

theorem openSegment_toGlobal (F : Frame) {p a b : P} (h : p ∈ openSegment ℝ a b) :
    F.toGlobal p ∈ openSegment ℝ (F.toGlobal a) (F.toGlobal b) := by
  rw [openSegment_eq_image'] at h ⊢
  obtain ⟨θ, hθ, rfl⟩ := h
  refine ⟨θ, hθ, ?_⟩
  have := toGlobal_affine F a b b θ 0
  simp only [zero_smul, add_zero] at this
  exact this.symm

theorem openSegment_toLocal (F : Frame) {p a b : P}
    (h : F.toGlobal p ∈ openSegment ℝ (F.toGlobal a) (F.toGlobal b)) : p ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image'] at h ⊢
  obtain ⟨θ, hθ, h⟩ := h
  refine ⟨θ, hθ, toGlobal_injective F ?_⟩
  have := toGlobal_affine F a b b θ 0
  simp only [zero_smul, add_zero] at this
  exact this.trans h

theorem lineTo_img (F : Frame) (p : P) (V : Finset P) (x : P) :
    LineTo (F.toGlobal p) (imgP F V) (F.toGlobal x) ↔ LineTo p V x := by
  unfold LineTo
  rw [exists_imgP]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [exists_imgP]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  rw [toGlobal_inner, (toGlobal_injective F).ne_iff, (toGlobal_injective F).ne_iff,
    mul_eq_zero, or_iff_right (pow_pos (inv_pos.2 F.scale_pos) 2).ne']
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨openSegment_toLocal F, openSegment_toGlobal F⟩

open Classical in
/-- **The view of robot `i` in global coordinates**: the robots it sees (itself included). -/
noncomputable def gview {k : ℕ} (c : Config k) (l : Fin k → Fin 5) (i : Fin k) : View :=
  (Finset.univ.filter (fun j => j = i ∨ SeesOpaque c i j)).image (fun j => (c j, l j))

/-- Robot `i` is an **anchor**: it shows `corner1` or `corner2`. -/
def Anch {k : ℕ} (l : Fin k → Fin 5) (i : Fin k) : Prop := l i = cOne ∨ l i = cTwo

open Classical in
/-- The points of the anchors. -/
noncomputable def anchP {k : ℕ} (c : Config k) (l : Fin k → Fin 5) : Finset P :=
  (Finset.univ.filter (fun i => Anch l i)).image c

/-- Robot `i` is a corner of the configuration. -/
def ExtIn {k : ℕ} (c : Config k) (i : Fin k) : Prop := c i ∉ convexHull ℝ (c '' {j | j ≠ i})

/-- The robots are not all on one line. -/
def PlanarC {k : ℕ} (c : Config k) : Prop :=
  ∃ i j m, cross (c i - c m) (c j - c m) ≠ 0

/-- At least three points, each a corner of their hull. -/
def ConvexPos (A : Finset P) : Prop := 3 ≤ A.card ∧ ∀ a ∈ A, IsCorner a A

/-- `x` is a target of `τ` for a robot at `b` whose view, in some frame, has the anchors `A`. -/
def Tgt (τ : Targets) (A : Finset P) (b x : P) : Prop :=
  ∃ (F : Frame) (O : View) (p : P), Planar p (pts O) ∧ anch (imgV F O) = A ∧
    F.toGlobal p = b ∧ F.toGlobal (τ O p) = x

/-- `τ` is **in general position**: every target is near; and for every anchor set `A`, no target
is on a line through two anchors, no line through two targets of different robots passes an
anchor, and no three targets of three different robots are on a line. -/
def Good (τ : Targets) : Prop :=
  (∀ O p, Planar p (pts O) → Near p (pts O) (τ O p)) ∧
  ∀ A, ConvexPos A →
    (∀ b x, Tgt τ A b x → ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → cross (a - x) (a' - x) ≠ 0) ∧
    (∀ b x b' x', Tgt τ A b x → Tgt τ A b' x' → b ≠ b' → ∀ a ∈ A, cross (x - a) (x' - a) ≠ 0) ∧
    (∀ b x b' x' b'' x'', Tgt τ A b x → Tgt τ A b' x' → Tgt τ A b'' x'' →
      b ≠ b' → b ≠ b'' → b' ≠ b'' → cross (x - x'') (x' - x'') ≠ 0)

/-- **O1 (choice of the targets)**: a target function in general position exists.  By transfinite
recursion over the views (as many as real numbers): the new value has to avoid, in an open set,
fewer than continuum many curves of degree at most two. -/
def GenericStmt : Prop := ∃ τ : Targets, Good τ

open Classical in
/-- **O3**: a configuration that is not on one line has at least three corners. -/
def ThreeCornersStmt : Prop :=
  ∀ (k : ℕ) (c : Config k), Function.Injective c → PlanarC c →
    3 ≤ (Finset.univ.filter (fun i => ExtIn c i)).card

section Views
variable {k : ℕ} {c : Config k} {l : Fin k → Fin 5}

theorem mem_gview {i : Fin k} {x : P × Fin 5} :
    x ∈ gview c l i ↔ ∃ j, (j = i ∨ SeesOpaque c i j) ∧ (c j, l j) = x := by
  classical
  unfold gview
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_pts_gview {i : Fin k} {x : P} :
    x ∈ pts (gview c l i) ↔ ∃ j, (j = i ∨ SeesOpaque c i j) ∧ c j = x := by
  unfold pts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, hj, rfl⟩ := mem_gview.1 hy
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, mem_gview.2 ⟨j, hj, rfl⟩, rfl⟩

theorem own_mem (hc : Function.Injective c) {i : Fin k} {q : Fin 5} :
    (c i, q) ∈ gview c l i ↔ l i = q := by
  rw [mem_gview]
  constructor
  · rintro ⟨j, -, h⟩
    rw [Prod.mk.injEq] at h
    rw [← hc h.1]
    exact h.2
  · rintro rfl
    exact ⟨i, Or.inl rfl, rfl⟩

theorem seen_colour {i : Fin k} {q : Fin 5} (h : ∃ y, (y, q) ∈ gview c l i) : ∃ j, l j = q := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨j, -, hj⟩ := mem_gview.1 hy
  rw [Prod.mk.injEq] at hj
  exact ⟨j, hj.2⟩

theorem cross_smul (a b : ℝ) (u v : P) : cross (a • u) (b • v) = a * b * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **A robot sees the plane iff the configuration is planar.** -/
theorem view_planar (hc : Function.Injective c) (i : Fin k) :
    Planar (c i) (pts (gview c l i)) ↔ PlanarC c := by
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    obtain ⟨j, -, rfl⟩ := mem_pts_gview.1 ha
    obtain ⟨m, -, rfl⟩ := mem_pts_gview.1 hb
    exact ⟨j, m, i, h⟩
  · rintro ⟨x, y, z, h⟩
    by_contra hn
    have h0 : ∀ j m, cross (c j - c i) (c m - c i) = 0 := by
      intro j m
      by_contra hjm
      apply hn
      have hj : j ≠ i := fun h1 => hjm (by rw [h1]; simp [cross])
      have hm : m ≠ i := fun h1 => hjm (by rw [h1]; simp [cross])
      obtain ⟨j', -, hj', μ, hμ, -, e1⟩ := Shared.seen_first_common k c hc i j hj
      obtain ⟨m', -, hm', ν, hν, -, e2⟩ := Shared.seen_first_common k c hc i m hm
      refine ⟨c j', mem_pts_gview.2 ⟨j', Or.inr hj', rfl⟩, c m',
        mem_pts_gview.2 ⟨m', Or.inr hm', rfl⟩, ?_⟩
      rw [e1, e2, cross_smul]
      exact mul_ne_zero (mul_pos hμ hν).ne' hjm
    apply h
    have e : cross (c x - c z) (c y - c z) = cross (c x - c i) (c y - c i) -
        cross (c x - c i) (c z - c i) - cross (c z - c i) (c y - c i) := by
      simp only [cross, PiLp.sub_apply]
      ring
    rw [e, h0, h0, h0]
    ring

end Views

section Clear
variable {k : ℕ} {c : Config k} {l : Fin k → Fin 5}

theorem abs_cross_le (u v : P) : |cross u v| ≤ ‖u‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, cross]
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]

/-- Every other robot is a seen one, scaled away from the viewer. -/
theorem seen_scaled (hc : Function.Injective c) {i j : Fin k} (hj : j ≠ i) :
    ∃ a ∈ pts (gview c l i), a ≠ c i ∧ ∃ r : ℝ, 1 ≤ r ∧ c j - c i = r • (a - c i) := by
  obtain ⟨j', h1, h2, μ, h3, h4, h5⟩ := Shared.seen_first_common k c hc i j hj
  refine ⟨c j', mem_pts_gview.2 ⟨j', Or.inr h2, rfl⟩, fun h => h1 (hc h), μ⁻¹,
    (one_le_inv₀ h3).2 h4, ?_⟩
  rw [h5, smul_smul, inv_mul_cancel₀ h3.ne', one_smul]

/-- **The clearance bound (L6 of hub task #1935)**: a near target of robot `i` is on no line
through two other robots, hidden ones included. -/
theorem clear_pair (hc : Function.Injective c) {i j m : Fin k} (hj : j ≠ i) (hm : m ≠ i)
    (hjm : j ≠ m) {x : P} (hx : OffLines (c i) (pts (gview c l i)) x) {t : ℝ}
    (ht : Small (c i) (pts (gview c l i)) t) (hxt : ‖x - c i‖ < t) :
    cross (c j - x) (c m - x) ≠ 0 := by
  obtain ⟨a, ha, hai, r, hr, ea⟩ := seen_scaled (l := l) hc hj
  obtain ⟨b, hb, hbi, q, hq, eb⟩ := seen_scaled (l := l) hc hm
  have e : cross (c j - x) (c m - x) = cross (c j - c i) (c m - c i) -
      cross (c j - c i) (x - c i) - cross (x - c i) (c m - c i) := by
    simp only [cross, PiLp.sub_apply]
    ring
  by_cases h0 : cross (a - c i) (b - c i) = 0
  · -- `i`, `j`, `m` on one line: the target is off it
    have h1 : cross (c j - c i) (c m - c i) = 0 := by rw [ea, eb, cross_smul, h0, mul_zero]
    have hoff := hx a ha hai
    rw [e, h1]
    intro h
    have h2 : cross (x - c i) (c j - c m) = 0 := by
      have : cross (x - c i) (c j - c m) = -cross (c j - c i) (x - c i) -
          cross (x - c i) (c m - c i) := by
        simp only [cross, PiLp.sub_apply]
        ring
      rw [this]
      linarith
    -- `c j - c m` is a nonzero multiple of `a - c i`
    have hjm' : c j - c m ≠ 0 := sub_ne_zero.2 fun h => hjm (hc h)
    have h3 : cross (a - c i) (c j - c m) = 0 := by
      have : cross (a - c i) (c j - c m) = cross (a - c i) (c j - c i) -
          cross (a - c i) (c m - c i) := by
        simp only [cross, PiLp.sub_apply]
        ring
      rw [this, ea, eb]
      have h4 := cross_smul 1 r (a - c i) (a - c i)
      have h5 := cross_smul 1 q (a - c i) (b - c i)
      rw [one_smul] at h4 h5
      rw [h4, h5, h0]
      simp only [cross]
      ring
    apply hjm'
    have h6 : ∀ n : Fin 2, cross (x - c i) (a - c i) * (c j - c m) n = 0 := by
      intro n
      simp only [cross] at h2 h3 ⊢
      fin_cases n
      · simp only [Fin.zero_eta]
        linear_combination (a - c i) 0 * h2 - (x - c i) 0 * h3
      · simp only [Fin.mk_one]
        linear_combination (a - c i) 1 * h2 - (x - c i) 1 * h3
    ext n
    exact (mul_eq_zero.1 (h6 n)).resolve_left hoff
  · -- a proper angle: the clearance keeps the target away from the line
    have h1 := ht.2 a ha b hb h0
    have ht0 := ht.1
    have hu : ‖c j - c i‖ = r * ‖a - c i‖ := by
      rw [ea, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hv : ‖c m - c i‖ = q * ‖b - c i‖ := by
      rw [eb, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h2 : |cross (c j - c i) (c m - c i)| = r * q * |cross (a - c i) (b - c i)| := by
      rw [ea, eb, cross_smul, abs_mul, abs_of_nonneg (by nlinarith)]
    have h3 := abs_cross_le (c j - c i) (x - c i)
    have h4 := abs_cross_le (x - c i) (c m - c i)
    have hA : 0 < ‖a - c i‖ := norm_pos_iff.2 (sub_ne_zero.2 hai)
    have hB : 0 < ‖b - c i‖ := norm_pos_iff.2 (sub_ne_zero.2 hbi)
    have h5 : 2 * t * (‖a - c i‖ + ‖b - c i‖) ≤ |cross (a - c i) (b - c i)| := by
      have := le_max_left ‖a - c i‖ ‖b - c i‖
      have := le_max_right ‖a - c i‖ ‖b - c i‖
      nlinarith
    have hrq : 0 < r * q := by nlinarith
    have h6 : 2 * t * (‖c j - c i‖ + ‖c m - c i‖) ≤ |cross (c j - c i) (c m - c i)| := by
      rw [h2, hu, hv]
      have h7 := mul_le_mul_of_nonneg_left h5 hrq.le
      have h8 : r * ‖a - c i‖ ≤ r * q * ‖a - c i‖ := by nlinarith [mul_pos (by linarith : 0 < r) hA]
      have h9 : q * ‖b - c i‖ ≤ r * q * ‖b - c i‖ := by nlinarith [mul_pos (by linarith : 0 < q) hB]
      nlinarith
    have hU : 0 < ‖c j - c i‖ := by rw [hu]; positivity
    have hV : 0 < ‖c m - c i‖ := by rw [hv]; positivity
    intro h
    rw [e] at h
    have h7 : |cross (c j - c i) (c m - c i)| ≤
        ‖c j - c i‖ * ‖x - c i‖ + ‖x - c i‖ * ‖c m - c i‖ := by
      have : cross (c j - c i) (c m - c i) = cross (c j - c i) (x - c i) +
        cross (x - c i) (c m - c i) := by linarith
      rw [this]
      exact (abs_add_le _ _).trans (add_le_add h3 h4)
    nlinarith

/-- A clearance is at most a quarter of the distance to every other robot. -/
theorem small_dist (hc : Function.Injective c) (hP : PlanarC c) {i j : Fin k} (hj : j ≠ i) {t : ℝ}
    (ht : Small (c i) (pts (gview c l i)) t) : 4 * t ≤ ‖c j - c i‖ := by
  obtain ⟨a, ha, hai, r, hr, ea⟩ := seen_scaled (l := l) hc hj
  have hA : 0 < ‖a - c i‖ := norm_pos_iff.2 (sub_ne_zero.2 hai)
  have key : 4 * t ≤ ‖a - c i‖ := by
    -- some seen point is off the line towards `a`
    have : ∃ b ∈ pts (gview c l i), cross (a - c i) (b - c i) ≠ 0 := by
      by_contra hn
      push Not at hn
      obtain ⟨u, hu, v, hv, huv⟩ := (view_planar (l := l) hc i).2 hP
      have h1 := hn u hu
      have h2 := hn v hv
      apply sub_ne_zero.2 hai
      have h6 : ∀ n : Fin 2, cross (u - c i) (v - c i) * (a - c i) n = 0 := by
        intro n
        simp only [cross] at h1 h2 ⊢
        fin_cases n
        · simp only [Fin.zero_eta]
          linear_combination (u - c i) 0 * h2 - (v - c i) 0 * h1
        · simp only [Fin.mk_one]
          linear_combination (u - c i) 1 * h2 - (v - c i) 1 * h1
      ext n
      exact (mul_eq_zero.1 (h6 n)).resolve_left huv
    obtain ⟨b, hb, hab⟩ := this
    have h1 := ht.2 a ha b hb hab
    have h2 := abs_cross_le (a - c i) (b - c i)
    have hB : 0 < ‖b - c i‖ := by
      refine norm_pos_iff.2 fun h => hab ?_
      rw [h]
      simp [cross]
    have h3 := le_max_right ‖a - c i‖ ‖b - c i‖
    have ht0 := ht.1
    by_contra hlt
    push Not at hlt
    nlinarith
  rw [ea, norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- A corner target is within its clearance. -/
theorem cornerTo_near {p : P} {V : Finset P} {x : P} (h : CornerTo p V x) : Near p V x := by
  obtain ⟨h1, t, a, b, α, β, ht, -, -, -, -, hα, hβ, hl, rfl⟩ := h
  refine ⟨h1, t, ht, ?_⟩
  rw [add_sub_cancel_left]
  refine (norm_add_le _ _).trans_lt ?_
  rwa [norm_smul, norm_smul, Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hβ.le]

end Clear
theorem cross_openSegment {x y z : P} (h : z ∈ openSegment ℝ x y) :
    cross (x - z) (y - z) = 0 := by
  obtain ⟨b, -, -, hb⟩ := Shared.openSegment_sub_common h
  have e : cross (x - z) (y - z) = cross (y - x) (z - x) := by
    simp only [cross, PiLp.sub_apply]
    ring
  rw [e, hb]
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Two vectors with cross product zero are parallel. -/
theorem parallel_of_cross {u v : P} (hu : u ≠ 0) (h : cross u v = 0) : ∃ r : ℝ, v = r • u := by
  have hn : u 0 * u 0 + u 1 * u 1 ≠ 0 := by
    intro h0
    apply hu
    have h1 : u 0 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
    have h2 : u 1 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
    ext n
    fin_cases n
    · exact h1
    · exact h2
  refine ⟨(u 0 * v 0 + u 1 * v 1) / (u 0 * u 0 + u 1 * u 1), ?_⟩
  unfold cross at h
  ext n
  fin_cases n
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination (-u 1) * h
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination (u 0) * h

/-- Coordinates on the common line. -/
theorem line_coord {k : ℕ} {c : Config k} (hc : Function.Injective c) (hP : ¬ PlanarC c)
    {i₀ j₀ : Fin k} (h0 : i₀ ≠ j₀) :
    ∃ (d : P) (f : Fin k → ℝ), d ≠ 0 ∧ Function.Injective f ∧ ∀ j, c j = c i₀ + f j • d := by
  have hd : c j₀ - c i₀ ≠ 0 := sub_ne_zero.2 fun h => h0 (hc h).symm
  have h : ∀ j, ∃ r : ℝ, c j - c i₀ = r • (c j₀ - c i₀) := fun j =>
    parallel_of_cross hd (by
      by_contra hn
      exact hP ⟨j₀, j, i₀, hn⟩)
  choose f hf using h
  have hf' : ∀ j, c j = c i₀ + f j • (c j₀ - c i₀) := fun j => by rw [← hf]; abel
  refine ⟨_, f, hd, fun a b hab => hc ?_, hf'⟩
  rw [hf' a, hf' b, hab]

theorem mem_openSegment_line {q d : P} {a b m : ℝ} (h1 : a < m) (h2 : m < b) :
    q + m • d ∈ openSegment ℝ (q + a • d) (q + b • d) := by
  have hab : 0 < b - a := by linarith
  refine ⟨(b - m) / (b - a), (m - a) / (b - a), div_pos (by linarith) hab,
    div_pos (by linarith) hab, by field_simp; ring, ?_⟩
  have e : (b - m) / (b - a) * a + (m - a) / (b - a) * b = m := by field_simp; ring
  have e1 : (b - m) / (b - a) + (m - a) / (b - a) = 1 := by field_simp; ring
  calc _ = ((b - m) / (b - a) + (m - a) / (b - a)) • q +
        ((b - m) / (b - a) * a + (m - a) / (b - a) * b) • d := by module
    _ = _ := by rw [e, e1, one_smul]

theorem openSegment_line {q d : P} (hd : d ≠ 0) {a b m : ℝ} (hab : a ≠ b)
    (h : q + m • d ∈ openSegment ℝ (q + a • d) (q + b • d)) : a < m ∧ m < b ∨ b < m ∧ m < a := by
  obtain ⟨t, h0, h1, h2⟩ := Shared.openSegment_sub_common h
  have h3 : ((m - a) - t * (b - a)) • d = 0 := by
    have e : ((m - a) - t * (b - a)) • d =
        (q + m • d - (q + a • d)) - t • (q + b • d - (q + a • d)) := by module
    rw [e, h2, sub_self]
  have h4 := (smul_eq_zero.1 h3).resolve_right hd
  rcases lt_or_gt_of_ne hab with h | h
  · left
    constructor <;> nlinarith
  · right
    constructor <;> nlinarith

/-- A finite set of positive numbers has a positive lower bound. -/
theorem exists_pos_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ S, 0 < f i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S, t ≤ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S _ ih =>
    obtain ⟨t, ht, h1⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min t (f a), lt_min ht (h a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h1 i hi)

theorem ne_zero_of_cross_left {u v : P} (h : cross u v ≠ 0) : u ≠ 0 := by
  rintro rfl
  exact h (by simp [cross])

theorem ne_zero_of_cross_right {u v : P} (h : cross u v ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact h (by simp [cross])

/-- A clearance exists. -/
theorem exists_small (p : P) (V : Finset P) : ∃ t, Small p V t := by
  classical
  obtain ⟨t, ht, h⟩ := exists_pos_le
    ((V ×ˢ V).filter fun x => cross (x.1 - p) (x.2 - p) ≠ 0)
    (fun x => |cross (x.1 - p) (x.2 - p)| / (4 * max ‖x.1 - p‖ ‖x.2 - p‖)) (by
      intro x hx
      have hx := (Finset.mem_filter.1 hx).2
      have := norm_pos_iff.2 (ne_zero_of_cross_left hx)
      exact div_pos (abs_pos.2 hx) (mul_pos (by norm_num) (this.trans_le (le_max_left _ _))))
  refine ⟨t, ht, fun a ha b hb hab => ?_⟩
  have h1 := h (a, b) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩)
  have := norm_pos_iff.2 (ne_zero_of_cross_left hab)
  have h2 : 0 < 4 * max ‖a - p‖ ‖b - p‖ :=
    mul_pos (by norm_num) (this.trans_le (le_max_left _ _))
  have h3 := (le_div_iff₀ h2).1 h1
  linarith

/-- A corner is strictly separated from the other points by a linear form. -/
theorem sep_of_corner {x : P} {B : Set P} (hB : B.Finite) (hx : x ∉ convexHull ℝ B) :
    ∃ n0 n1 : ℝ, ∀ b ∈ B, 0 < n0 * (b - x) 0 + n1 * (b - x) 1 := by
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ B)
    (hB.isCompact_convexHull (𝕜 := ℝ)).isClosed hx
  refine ⟨-f (WithLp.toLp 2 ![1, 0]), -f (WithLp.toLp 2 ![0, 1]), fun b hb => ?_⟩
  have h1 := hfu b (subset_convexHull ℝ B hb)
  have h2 : f (b - x) = (b - x) 0 * f (WithLp.toLp 2 ![1, 0]) +
      (b - x) 1 * f (WithLp.toLp 2 ![0, 1]) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext n
    fin_cases n <;> simp
  rw [map_sub] at h2
  linarith

/-- Three robots none of which is in the hull of the other two are not on one line. -/
theorem planar_of_three {k : ℕ} {c : Config k} (hc : Function.Injective c) (S : Finset (Fin k))
    (h3 : 3 ≤ S.card) (h : ∀ i ∈ S, c i ∉ convexHull ℝ (c '' {j | j ≠ i ∧ j ∈ S})) :
    PlanarC c := by
  by_contra hP
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.1 h3
  obtain ⟨d, f, hd, hf, hcf⟩ := line_coord hc hP huv
  have key : ∀ a ∈ S, ∀ b ∈ S, ∀ m ∈ S, f a < f m → f m < f b → False := by
    intro a ha b hb m hm h1 h2
    apply h m hm
    have ha' : c a ∈ c '' {j | j ≠ m ∧ j ∈ S} := ⟨a, ⟨fun h => h1.ne (by rw [h]), ha⟩, rfl⟩
    have hb' : c b ∈ c '' {j | j ≠ m ∧ j ∈ S} := ⟨b, ⟨fun h => h2.ne' (by rw [h]), hb⟩, rfl⟩
    refine segment_subset_convexHull ha' hb' (openSegment_subset_segment ℝ _ _ ?_)
    rw [hcf a, hcf b, hcf m]
    exact mem_openSegment_line h1 h2
  rcases lt_or_gt_of_ne (hf.ne huv) with a | a <;> rcases lt_or_gt_of_ne (hf.ne huw) with b | b <;>
    rcases lt_or_gt_of_ne (hf.ne hvw) with e | e
  · exact key u hu w hw v hv a e
  · exact key u hu v hv w hw b e
  · exact absurd (a.trans e) (not_lt.2 b.le)
  · exact key w hw v hv u hu b a
  · exact key v hv w hw u hu a b
  · exact absurd (e.trans a) (not_lt.2 b.le)
  · exact key v hv u hu w hw e b
  · exact key w hw u hu v hv e a

/-- The points of a line through two given points form a convex set. -/
theorem convex_line (x y : P) : Convex ℝ {z : P | cross (y - x) (z - x) = 0} := by
  intro a ha b hb s t _ _ hst
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  have e : cross (y - x) (s • a + t • b - x) = s * cross (y - x) (a - x) +
      t * cross (y - x) (b - x) + (1 - s - t) * cross (y - x) (-x) := by
    simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  rw [e, ha, hb, show 1 - s - t = 0 by linarith]
  ring

/-- **O3 is proved**: at least three corners (Krein-Milman for a finite set). -/
theorem threeCorners : ThreeCornersStmt := by
  classical
  intro k c hc hP
  by_contra hlt
  push Not at hlt
  set S := Finset.univ.filter (fun i => ExtIn c i) with hS
  set K := convexHull ℝ (Set.range c) with hK
  have hKc : IsCompact K := (Set.finite_range c).isCompact_convexHull (𝕜 := ℝ)
  have hE : Set.extremePoints ℝ K ⊆ c '' (S : Set (Fin k)) := by
    intro x hx
    obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_coe, hS, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun hin => ?_⟩
    have h1 := ((convex_convexHull ℝ (Set.range c)).mem_extremePoints_iff_convex_sdiff.1 hx).2
    have h2 : c '' {j | j ≠ i} ⊆ K \ {c i} := by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨subset_convexHull ℝ _ ⟨j, rfl⟩, fun h => hj (hc h)⟩
    exact (convexHull_min h2 h1 hin).2 rfl
  -- all corners on one line, so all robots
  obtain ⟨x, y, hyx, hxy⟩ : ∃ x y : P, y - x ≠ 0 ∧ ∀ i ∈ S, cross (y - x) (c i - x) = 0 := by
    have he : (WithLp.toLp 2 ![1, 0] : P) ≠ 0 := fun h => by
      have := congrArg (fun v : P => v 0) h
      simp at this
    rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact ⟨0, WithLp.toLp 2 ![1, 0], by rwa [sub_zero], by simp [h]⟩
    · by_cases h : ∃ b ∈ S, b ≠ a
      · obtain ⟨b, hb, hba⟩ := h
        refine ⟨c a, c b, sub_ne_zero.2 fun h => hba (hc h), fun i hi => ?_⟩
        have : i = a ∨ i = b := by
          by_contra hn
          push Not at hn
          have : 2 < S.card :=
            Finset.two_lt_card.2 ⟨a, ha, b, hb, i, hi, hba.symm, hn.1.symm, hn.2.symm⟩
          omega
        rcases this with rfl | rfl
        · simp [cross]
        · simp only [cross]; ring
      · push Not at h
        exact ⟨c a, c a + WithLp.toLp 2 ![1, 0], by rwa [add_sub_cancel_left],
          fun i hi => by simp [h i hi, cross]⟩
  have hline : K ⊆ {z | cross (y - x) (z - x) = 0} := by
    rw [← closure_convexHull_extremePoints hKc (convex_convexHull ℝ _)]
    refine closure_minimal (convexHull_min ?_ (convex_line x y)) ?_
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := hE hz
      exact hxy i hi
    · refine isClosed_eq ?_ continuous_const
      unfold cross
      fun_prop
  have hall : ∀ i, cross (y - x) (c i - x) = 0 := fun i =>
    hline (subset_convexHull ℝ _ ⟨i, rfl⟩)
  obtain ⟨u, v, w, huvw⟩ := hP
  apply huvw
  obtain ⟨r1, e1⟩ := parallel_of_cross hyx (hall u)
  obtain ⟨r2, e2⟩ := parallel_of_cross hyx (hall v)
  obtain ⟨r3, e3⟩ := parallel_of_cross hyx (hall w)
  have f1 : c u - c w = (r1 - r3) • (y - x) := by rw [sub_smul, ← e1, ← e3]; abel
  have f2 : c v - c w = (r2 - r3) • (y - x) := by rw [sub_smul, ← e2, ← e3]; abel
  rw [f1, f2, cross_smul]
  simp only [cross]
  ring

section Views
variable {k : ℕ} {c : Config k} {l : Fin k → Fin 5}

/-- A robot that sees every anchor has all anchors in its view. -/
theorem anch_gview {j : Fin k} (h : ∀ i, Anch l i → SeesOpaque c j i) :
    anch (gview c l j) = anchP c l := by
  classical
  ext x
  unfold anch anchP
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, ⟨hy, hA⟩, rfl⟩
    obtain ⟨i, -, rfl⟩ := mem_gview.1 hy
    exact ⟨i, hA, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(c i, l i), ⟨mem_gview.2 ⟨i, Or.inr (h i hi), rfl⟩, hi⟩, rfl⟩

end Views

/-! ## O1: the targets in general position, by transfinite recursion -/

/-- A map of the plane that respects combinations `p + α (a - p) + β (b - p)`. -/
def Aff (S : P → P) : Prop := ∀ (p a b : P) (α β : ℝ),
  S (p + (α • (a - p) + β • (b - p))) = S p + (α • (S a - S p) + β • (S b - S p))

/-- A similarity of the plane. -/
def IsSim (S : P → P) : Prop :=
  Aff S ∧ (∃ r : ℝ, 0 < r ∧ ∀ x y, ‖S x - S y‖ = r * ‖x - y‖) ∧ Function.Surjective S

/-- The similarities that map the finite set `B₁` onto `B`. -/
def Sims (B₁ B : Finset P) : Set (P → P) := {S | IsSim S ∧ S '' (B₁ : Set P) = B}

theorem isSim_toGlobal (F : Frame) : IsSim F.toGlobal :=
  ⟨toGlobal_affine F, ⟨_, inv_pos.2 F.scale_pos, toGlobal_norm F⟩,
    fun y => ⟨_, F.toGlobal_toLocal y⟩⟩

theorem isSim_toLocal (F : Frame) : IsSim F.toLocal := by
  refine ⟨fun p a b α β => ?_, ⟨F.scale, F.scale_pos, fun x y => ?_⟩,
    fun y => ⟨_, F.toLocal_toGlobal y⟩⟩
  · apply toGlobal_injective F
    rw [toGlobal_affine]
    simp only [F.toGlobal_toLocal]
  · have h := toGlobal_norm F (F.toLocal x) (F.toLocal y)
    rw [F.toGlobal_toLocal, F.toGlobal_toLocal] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ F.scale_pos.ne', one_mul]

theorem IsSim.comp {S T : P → P} (hS : IsSim S) (hT : IsSim T) : IsSim (S ∘ T) := by
  obtain ⟨a1, ⟨r1, h1, n1⟩, s1⟩ := hS
  obtain ⟨a2, ⟨r2, h2, n2⟩, s2⟩ := hT
  refine ⟨fun p a b α β => ?_, ⟨r1 * r2, mul_pos h1 h2, fun x y => ?_⟩, s1.comp s2⟩
  · simp only [Function.comp_apply]
    rw [a2, a1]
  · simp only [Function.comp_apply]
    rw [n1, n2, mul_assoc]

theorem IsSim.injective {S : P → P} (hS : IsSim S) : Function.Injective S := by
  obtain ⟨-, ⟨r, h, n⟩, -⟩ := hS
  intro x y hxy
  have := n x y
  rw [hxy, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left h.ne'))

/-- Coordinates with respect to two independent vectors. -/
theorem decomp {u v : P} (h : cross u v ≠ 0) (w : P) :
    w = (cross w v / cross u v) • u + (cross u w / cross u v) • v := by
  ext n
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  simp only [cross]
  fin_cases n <;> simp <;> ring

/-- Two affine maps that agree on three points in general position are equal. -/
theorem aff_ext {S T : P → P} (hS : Aff S) (hT : Aff T) {p a b : P}
    (h : cross (a - p) (b - p) ≠ 0) (h0 : S p = T p) (h1 : S a = T a) (h2 : S b = T b) :
    S = T := by
  funext x
  have e : x = p + ((cross (x - p) (b - p) / cross (a - p) (b - p)) • (a - p) +
      (cross (a - p) (x - p) / cross (a - p) (b - p)) • (b - p)) := by
    rw [← decomp h (x - p)]
    abel
  rw [e, hS, hT, h0, h1, h2]

/-- A set in convex position has three points in general position. -/
theorem three_of_convexPos {A : Finset P} (h : ConvexPos A) :
    ∃ p ∈ A, ∃ a ∈ A, ∃ b ∈ A, cross (a - p) (b - p) ≠ 0 := by
  classical
  let c : Config A.card := fun i => (A.equivFin.symm i).1
  have hc : Function.Injective c := fun i j hij =>
    A.equivFin.symm.injective (Subtype.ext hij)
  obtain ⟨i, j, m, hijm⟩ := planar_of_three hc Finset.univ (by simpa using h.1) (by
    intro i _ hin
    refine h.2 (c i) (A.equivFin.symm i).2 (convexHull_mono ?_ hin)
    rintro _ ⟨j, hj, rfl⟩
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun h => hj.1 (hc h), (A.equivFin.symm j).2⟩)
  exact ⟨c m, (A.equivFin.symm m).2, c i, (A.equivFin.symm i).2, c j, (A.equivFin.symm j).2, hijm⟩

/-- Only finitely many similarities map one set in convex position onto another finite set. -/
theorem sims_finite {B₁ B : Finset P} (h : ConvexPos B₁) : (Sims B₁ B).Finite := by
  classical
  obtain ⟨p, hp, a, ha, b, hb, hab⟩ := three_of_convexPos h
  refine Set.Finite.of_finite_image (f := fun S : P → P => (S p, S a, S b)) ?_ ?_
  · refine ((B ×ˢ (B ×ˢ B) : Finset (P × P × P)).finite_toSet).subset ?_
    rintro _ ⟨S, hS, rfl⟩
    have hm : ∀ x ∈ B₁, S x ∈ B := fun x hx => by
      rw [← Finset.mem_coe, ← hS.2]
      exact ⟨x, hx, rfl⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨hm p hp, hm a ha, hm b hb⟩
  · intro S hS T hT hST
    simp only [Prod.mk.injEq] at hST
    exact aff_ext hS.1.1 hT.1.1 hab hST.1 hST.2.1 hST.2.2

/-- The centroid of a finite set. -/
noncomputable def cen (B : Finset P) : P := (B.card : ℝ)⁻¹ • ∑ b ∈ B, b

/-- Affine maps in coordinates. -/
theorem aff_coord {S : P → P} (hS : Aff S) (x : P) :
    S x = S 0 + (x 0 • (S (WithLp.toLp 2 ![1, 0]) - S 0) +
      x 1 • (S (WithLp.toLp 2 ![0, 1]) - S 0)) := by
  have h := hS 0 (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) (x 0) (x 1)
  rw [← h]
  congr 1
  ext n
  fin_cases n <;> simp

theorem image_eq_of_sims {B₁ B : Finset P} {S : P → P} (hS : S ∈ Sims B₁ B) [DecidableEq P] :
    B₁.image S = B := by
  apply Finset.coe_injective
  rw [Finset.coe_image]
  exact hS.2

/-- A similarity maps centroid to centroid. -/
theorem cen_map {B₁ B : Finset P} (h : B₁.Nonempty) {S : P → P} (hS : S ∈ Sims B₁ B) :
    S (cen B₁) = cen B := by
  classical
  have hn : (B₁.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  have hB := image_eq_of_sims hS
  have h1 : cen B = (B₁.card : ℝ)⁻¹ • ∑ b ∈ B₁, S b := by
    unfold cen
    rw [← hB, Finset.card_image_of_injective _ hS.1.injective,
      Finset.sum_image fun x _ y _ h => hS.1.injective h]
  rw [h1, aff_coord hS.1.1 (cen B₁)]
  set e := S (WithLp.toLp 2 ![1, 0]) - S 0
  set f := S (WithLp.toLp 2 ![0, 1]) - S 0
  have h2 : ∑ b ∈ B₁, S b = (B₁.card : ℝ) • S 0 +
      ((∑ b ∈ B₁, b 0) • e + (∑ b ∈ B₁, b 1) • f) := by
    rw [Finset.sum_congr rfl fun b _ => aff_coord hS.1.1 b, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.sum_smul, Finset.sum_smul,
      ← Nat.cast_smul_eq_nsmul ℝ]
  have h3 : ∀ n, (cen B₁) n = (B₁.card : ℝ)⁻¹ * ∑ b ∈ B₁, b n := by
    intro n
    unfold cen
    simp [WithLp.ofLp_sum]
  rw [h2, h3, h3, smul_add, smul_smul, inv_mul_cancel₀ hn, one_smul, smul_add, smul_smul, smul_smul]

/-- A similarity that maps a set of at least two points onto itself is an isometry. -/
theorem sims_self_norm {B : Finset P} (h : 2 ≤ B.card) {S : P → P} (hS : S ∈ Sims B B) (x y : P) :
    ‖S x - S y‖ = ‖x - y‖ := by
  classical
  obtain ⟨r, hr, hn⟩ := hS.1.2.1
  have hB := image_eq_of_sims hS
  have h1 : ∑ a ∈ B, ∑ b ∈ B, ‖a - b‖ = r * ∑ a ∈ B, ∑ b ∈ B, ‖a - b‖ := by
    have hsum : ∀ g : P → ℝ, ∑ a ∈ B, g a = ∑ a ∈ B, g (S a) := fun g => by
      conv_lhs => rw [← hB]
      exact Finset.sum_image fun x _ y _ h => hS.1.injective h
    conv_lhs => rw [hsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [hsum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hn a b
  have h2 : 0 < ∑ a ∈ B, ∑ b ∈ B, ‖a - b‖ := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
    refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) ⟨a, ha, ?_⟩
    exact Finset.sum_pos' (fun b _ => norm_nonneg _) ⟨b, hb, norm_pos_iff.2 (sub_ne_zero.2 hab)⟩
  have h3 : r = 1 := by
    have : (r - 1) * ∑ a ∈ B, ∑ b ∈ B, ‖a - b‖ = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right h2.ne']
  rw [hn, h3, one_mul]

/-! ### Avoiding fewer than continuum many quadratic curves -/

/-- An affine function of the point. -/
def IsLin (f : P → ℝ) : Prop := ∃ a b c : ℝ, ∀ x, f x = a + b * x 0 + c * x 1

/-- A quadratic function of the point. -/
def IsQuad (f : P → ℝ) : Prop :=
  ∃ a b c d e g : ℝ, ∀ x, f x = a + b * x 0 + c * x 1 + d * x 0 ^ 2 + e * (x 0 * x 1) + g * x 1 ^ 2

theorem IsLin.sub {f g : P → ℝ} (hf : IsLin f) (hg : IsLin g) : IsLin fun x => f x - g x := by
  obtain ⟨a, b, c, h⟩ := hf
  obtain ⟨a', b', c', h'⟩ := hg
  exact ⟨a - a', b - b', c - c', fun x => by beta_reduce; rw [h, h']; ring⟩

theorem isLin_const (r : ℝ) : IsLin fun _ => r := ⟨r, 0, 0, fun x => by ring⟩

theorem isLin_apply {S : P → P} (hS : Aff S) (n : Fin 2) : IsLin fun x => S x n := by
  refine ⟨S 0 n, (S (WithLp.toLp 2 ![1, 0]) - S 0) n, (S (WithLp.toLp 2 ![0, 1]) - S 0) n,
    fun x => ?_⟩
  have := congrArg (fun v : P => v n) (aff_coord hS x)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
  beta_reduce
  rw [this]
  ring

theorem isQuad_cross {u₀ u₁ v₀ v₁ : P → ℝ} (h1 : IsLin u₀) (h2 : IsLin u₁) (h3 : IsLin v₀)
    (h4 : IsLin v₁) : IsQuad fun x => u₀ x * v₁ x - u₁ x * v₀ x := by
  obtain ⟨a1, b1, c1, h1⟩ := h1
  obtain ⟨a2, b2, c2, h2⟩ := h2
  obtain ⟨a3, b3, c3, h3⟩ := h3
  obtain ⟨a4, b4, c4, h4⟩ := h4
  refine ⟨a1 * a4 - a2 * a3, a1 * b4 + b1 * a4 - a2 * b3 - b2 * a3,
    a1 * c4 + c1 * a4 - a2 * c3 - c2 * a3, b1 * b4 - b2 * b3,
    b1 * c4 + c1 * b4 - b2 * c3 - c2 * b3, c1 * c4 - c2 * c3, fun x => ?_⟩
  beta_reduce
  rw [h1, h2, h3, h4]
  ring

/-- A set with fewer than continuum many elements. -/
def Few {α : Type} (X : Set α) : Prop := Cardinal.mk X < Cardinal.continuum

theorem few_finite {α : Type} {X : Set α} (h : X.Finite) : Few X :=
  h.lt_aleph0.trans Cardinal.aleph0_lt_continuum

theorem Few.mono {α : Type} {X Y : Set α} (h : Few Y) (hXY : X ⊆ Y) : Few X :=
  (Cardinal.mk_le_mk_of_subset hXY).trans_lt h

theorem Few.union {α : Type} {X Y : Set α} (hX : Few X) (hY : Few Y) : Few (X ∪ Y) :=
  (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hX hY)

theorem Few.image {α β : Type} {X : Set α} (f : α → β) (hX : Few X) : Few (f '' X) :=
  Cardinal.mk_image_le.trans_lt hX

theorem Few.prod {α β : Type} {X : Set α} {Y : Set β} (hX : Few X) (hY : Few Y) :
    Few (X ×ˢ Y) := by
  unfold Few
  rw [Cardinal.mk_congr (Equiv.Set.prod X Y), Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hX hY

theorem few_biUnion {ι α : Type} {I : Set ι} (hI : Few I) (A : ι → Set α)
    (hA : ∀ i ∈ I, (A i).Finite) : Few (⋃ i ∈ I, A i) := by
  unfold Few
  rw [Set.biUnion_eq_iUnion]
  refine (Cardinal.mk_iUnion_le_sum_mk).trans_lt ?_
  refine (Cardinal.sum_le_sum _ (fun _ : I => Cardinal.aleph0)
    fun i : I => (hA i.1 i.2).lt_aleph0.le).trans_lt ?_
  rw [Cardinal.sum_const']
  exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hI Cardinal.aleph0_lt_continuum

/-- **The avoiding lemma**: in every disc there is a point at which none of fewer than continuum
many quadratic functions vanishes, if none of them is the zero function.  On the curve
`(s, s ^ 3)` a nonzero quadratic function is a nonzero polynomial in `s`. -/
theorem avoid (J : Set (P → ℝ)) (hJ : Few J) (hq : ∀ f ∈ J, IsQuad f)
    (h0 : ∀ f ∈ J, ∃ x, f x ≠ 0) (p : P) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, ‖x - p‖ < ε ∧ ∀ f ∈ J, f x ≠ 0 := by
  let γ : ℝ → P := fun s => p + WithLp.toLp 2 ![s, s ^ 3]
  have hfin : ∀ f ∈ J, {s : ℝ | f (γ s) = 0}.Finite := by
    intro f hf
    obtain ⟨a, b, c, d, e, g, h⟩ := hq f hf
    obtain ⟨y, hy⟩ := h0 f hf
    -- coefficients at `p`
    set A := a + b * p 0 + c * p 1 + d * p 0 ^ 2 + e * (p 0 * p 1) + g * p 1 ^ 2 with hA
    set B := b + 2 * d * p 0 + e * p 1 with hB
    set C := c + e * p 0 + 2 * g * p 1 with hC
    let q : Polynomial ℝ := Polynomial.C A + Polynomial.C B * Polynomial.X +
      Polynomial.C d * Polynomial.X ^ 2 + Polynomial.C C * Polynomial.X ^ 3 +
      Polynomial.C e * Polynomial.X ^ 4 + Polynomial.C g * Polynomial.X ^ 6
    have hev : ∀ s, f (γ s) = q.eval s := by
      intro s
      rw [h]
      simp only [γ, q, PiLp.add_apply, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, hA, hB, hC]
      simp
      ring
    have hq0 : q ≠ 0 := by
      intro hq0
      have hc : ∀ n, q.coeff n = 0 := fun n => by rw [hq0, Polynomial.coeff_zero]
      have c0 := hc 0
      have c1 := hc 1
      have c2 := hc 2
      have c3 := hc 3
      have c4 := hc 4
      have c6 := hc 6
      simp [q, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at c0 c1 c2 c3 c4 c6
      apply hy
      rw [h]
      have hb : b = 0 := by rw [hB, c2, c4] at c1; linarith
      have hc' : c = 0 := by rw [hC, c4, c6] at c3; linarith
      have ha : a = 0 := by rw [hA, hb, hc', c2, c4, c6] at c0; linarith
      rw [ha, hb, hc', c2, c4, c6]
      ring
    refine (q.roots.toFinset.finite_toSet).subset fun s hs => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot, ← hev]
    exact hs
  have hbad := few_biUnion hJ (fun f => {s : ℝ | f (γ s) = 0}) hfin
  have hδ : (0 : ℝ) < min 1 (ε / 2) := lt_min one_pos (by linarith)
  obtain ⟨s, hs, hsb⟩ : ∃ s ∈ Set.Ioo (0 : ℝ) (min 1 (ε / 2)),
      s ∉ ⋃ f ∈ J, {s : ℝ | f (γ s) = 0} := by
    by_contra hn
    push Not at hn
    have h1 : Few (Set.Ioo (0 : ℝ) (min 1 (ε / 2))) := hbad.mono hn
    unfold Few at h1
    rw [Cardinal.mk_Ioo_real hδ] at h1
    exact lt_irrefl _ h1
  refine ⟨γ s, ?_, fun f hf h => hsb (Set.mem_biUnion hf h)⟩
  have hs1 : s < 1 := hs.2.trans_le (min_le_left _ _)
  have hs2 : s < ε / 2 := hs.2.trans_le (min_le_right _ _)
  have hs0 := hs.1
  have h3 : s ^ 3 ≤ s := by nlinarith [mul_pos hs0 hs0]
  have h4 : ‖(WithLp.toLp 2 ![s, s ^ 3] : P)‖ ≤ 2 * s := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp
    nlinarith [pow_pos hs0 3]
  simp only [γ, add_sub_cancel_left]
  linarith

/-! ### The curves to avoid are not the whole plane -/

/-- Three points of a circle on one line: two of them are equal. -/
theorem circle_line {u v w : P} (h1 : ‖u‖ = ‖w‖) (h2 : ‖v‖ = ‖w‖)
    (h : cross (u - w) (v - w) = 0) : u = w ∨ v = w ∨ u = v := by
  by_cases huw : u - w = 0
  · exact Or.inl (sub_eq_zero.1 huw)
  obtain ⟨r, hr⟩ := parallel_of_cross huw h
  have n1 : ‖w + (u - w)‖ ^ 2 = ‖w‖ ^ 2 := by rw [add_sub_cancel, h1]
  have n2 : ‖w + r • (u - w)‖ ^ 2 = ‖w‖ ^ 2 := by rw [← hr, add_sub_cancel, h2]
  rw [norm_add_sq_real] at n1 n2
  rw [inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at n2
  have hpos : 0 < ‖u - w‖ ^ 2 := pow_pos (norm_pos_iff.2 huw) 2
  have h3 : (r * (r - 1)) * ‖u - w‖ ^ 2 = 0 := by linear_combination n2 - r * n1
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hpos.ne') with h4 | h4
  · right; left
    rw [h4, zero_smul] at hr
    exact sub_eq_zero.1 hr
  · right; right
    rw [show r = 1 by linarith, one_smul] at hr
    exact (sub_left_injective hr).symm

/-- A line through two fixed points does not contain all images of a similarity. -/
theorem curve_one {T : P → P} (hT : IsSim T) {y y' : P} (h : y ≠ y') :
    ∃ x, cross (y - T x) (y' - T x) ≠ 0 := by
  obtain ⟨x, hx⟩ := hT.2.2 (y + WithLp.toLp 2 ![-(y' - y) 1, (y' - y) 0])
  refine ⟨x, ?_⟩
  rw [hx]
  have hne : y' - y ≠ 0 := sub_ne_zero.2 h.symm
  intro h0
  apply hne
  have e : (y' - y) 0 ^ 2 + (y' - y) 1 ^ 2 = 0 := by
    simp only [cross, PiLp.sub_apply, PiLp.add_apply] at h0 ⊢
    simp at h0
    linear_combination h0
  ext n
  fin_cases n
  · have : (y' - y) 0 = 0 := by nlinarith [sq_nonneg ((y' - y) 0), sq_nonneg ((y' - y) 1)]
    exact this
  · have : (y' - y) 1 = 0 := by nlinarith [sq_nonneg ((y' - y) 0), sq_nonneg ((y' - y) 1)]
    exact this

/-- Two different symmetries `T`, `T'` of a set in convex position and a point `y` other than the
centroid: `T x`, `T' x`, `y` are not on one line for all `x`. -/
theorem curve_two {B : Finset P} (hB : ConvexPos B) {T T' : P → P} (hT : T ∈ Sims B B)
    (hT' : T' ∈ Sims B B) (hne : T ≠ T') {y : P} (hy : y ≠ cen B) :
    ∃ x, cross (T x - y) (T' x - y) ≠ 0 := by
  by_contra hn
  push Not at hn
  have hBn : B.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) hB.1)
  have hB2 : 2 ≤ B.card := le_trans (by norm_num) hB.1
  set o := cen B with ho
  have c1 : T o = o := cen_map hBn hT
  have c2 : T' o = o := cen_map hBn hT'
  set e := o - y with he
  have he0 : e ≠ 0 := sub_ne_zero.2 hy.symm
  -- every `a`: the two images agree, or `T a - o` is parallel to `e`
  have key : ∀ a, T' a = T a ∨ cross e (T a - o) = 0 := by
    intro a
    have hl : ∀ t : ℝ, T (o + (t • (a - o) + (0 : ℝ) • (a - o))) - y = e + t • (T a - o) ∧
        T' (o + (t • (a - o) + (0 : ℝ) • (a - o))) - y = e + t • (T' a - o) := by
      intro t
      rw [hT.1.1, hT'.1.1, c1, c2, he]
      constructor <;> module
    have p1 := hn (o + ((1 : ℝ) • (a - o) + (0 : ℝ) • (a - o)))
    have p2 := hn (o + ((-1 : ℝ) • (a - o) + (0 : ℝ) • (a - o)))
    rw [(hl 1).1, (hl 1).2] at p1
    rw [(hl (-1)).1, (hl (-1)).2] at p2
    have q1 : cross (T a - o) (T' a - o) = 0 := by
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at p1 p2 ⊢
      linarith
    have q2 : cross e (T' a - o) = cross e (T a - o) := by
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at p1 p2 ⊢
      linarith
    have n1 : ‖T a - o‖ = ‖a - o‖ := by
      conv_lhs => rw [← c1]
      exact sims_self_norm hB2 hT a o
    have n2 : ‖T' a - o‖ = ‖a - o‖ := by
      conv_lhs => rw [← c2]
      exact sims_self_norm hB2 hT' a o
    by_cases hz : T a - o = 0
    · right
      rw [hz]
      simp [cross]
    obtain ⟨r, hr⟩ := parallel_of_cross hz q1
    have hz' := norm_pos_iff.2 hz
    have hr1 : |r| = 1 := by
      have := n2.trans n1.symm
      rw [hr, norm_smul, Real.norm_eq_abs] at this
      exact mul_right_cancel₀ hz'.ne' (this.trans (one_mul _).symm)
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hr1 with h | h
    · left
      rw [h, one_smul] at hr
      exact sub_left_injective hr
    · right
      rw [hr, h] at q2
      have : cross e ((-1 : ℝ) • (T a - o)) = -cross e (T a - o) := by
        simp only [cross, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [this] at q2
      linarith
  -- two independent directions that are not parallel to `e`
  set f : P := WithLp.toLp 2 ![-e 1, e 0] with hf
  have hE : 0 < e 0 ^ 2 + e 1 ^ 2 := by
    rcases (by positivity : 0 ≤ e 0 ^ 2 + e 1 ^ 2).lt_or_eq with h | h
    · exact h
    · exfalso
      apply he0
      ext n
      fin_cases n
      · have : e 0 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
        exact this
      · have : e 1 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
        exact this
  have hef : cross e f = e 0 ^ 2 + e 1 ^ 2 := by
    simp [cross, hf]
    ring
  have hef' : cross e (f + e) = e 0 ^ 2 + e 1 ^ 2 := by
    rw [← hef]
    simp only [cross, PiLp.add_apply]
    ring
  obtain ⟨a, ha⟩ := hT.1.2.2 (o + f)
  obtain ⟨b, hb⟩ := hT.1.2.2 (o + (f + e))
  have ha' := (key a).resolve_right (by rw [ha, add_sub_cancel_left, hef]; exact hE.ne')
  have hb' := (key b).resolve_right (by rw [hb, add_sub_cancel_left, hef']; exact hE.ne')
  refine hne (aff_ext hT.1.1 hT'.1.1 (p := o) (a := a) (b := b) ?_ (c1.trans c2.symm) ha'.symm
    hb'.symm)
  intro hab
  -- dependent points have dependent images
  have haz : a - o ≠ 0 := by
    intro h
    rw [sub_eq_zero.1 h, c1] at ha
    have : f = 0 := by
      have := congrArg (fun v => v - o) ha
      simpa using this.symm
    rw [this] at hef
    simp [cross] at hef
    exact hE.ne hef
  obtain ⟨r, hr⟩ := parallel_of_cross haz hab
  have hbr : b = o + (r • (a - o) + (0 : ℝ) • (a - o)) := by
    rw [zero_smul, add_zero, ← hr]
    abel
  have h1 : T b - o = r • (T a - o) := by
    rw [hbr, hT.1.1, c1]
    module
  rw [ha, hb, add_sub_cancel_left, add_sub_cancel_left] at h1
  have h2 : cross f (f + e) = 0 := by
    rw [h1]
    simp only [cross, PiLp.smul_apply, smul_eq_mul]
    ring
  have h3 : cross f (f + e) = -(e 0 ^ 2 + e 1 ^ 2) := by
    rw [← hef]
    simp only [cross, PiLp.add_apply]
    ring
  rw [h3] at h2
  linarith

theorem few_three {α : Type} (a b c : α) : Few ({a, b, c} : Set α) := few_finite (Set.toFinite _)

/-- The squared distance of two affine maps is quadratic. -/
theorem isQuad_dist {T T' : P → P} (hT : Aff T) (hT' : Aff T') :
    IsQuad fun x => (T x - T' x) 0 ^ 2 + (T x - T' x) 1 ^ 2 := by
  have h0 := (isLin_apply hT 0).sub (isLin_apply hT' 0)
  have h1 := (isLin_apply hT 1).sub (isLin_apply hT' 1)
  have h1' : IsLin fun x => -(T x 1 - T' x 1) := by
    obtain ⟨a, b, c, h⟩ := h1
    beta_reduce at h
    exact ⟨-a, -b, -c, fun x => by beta_reduce; rw [h]; ring⟩
  obtain ⟨a, b, c, d, e, g, h⟩ := isQuad_cross h0 h1' h1 h0
  refine ⟨a, b, c, d, e, g, fun x => ?_⟩
  beta_reduce at h ⊢
  rw [← h]
  simp only [PiLp.sub_apply]
  ring

theorem dist_sq_ne {u v : P} : (u - v) 0 ^ 2 + (u - v) 1 ^ 2 ≠ 0 ↔ u ≠ v := by
  constructor
  · rintro h rfl
    exact h (by simp)
  · intro h h0
    apply h
    rw [← sub_eq_zero]
    ext n
    fin_cases n
    · have : (u - v) 0 = 0 := by nlinarith [sq_nonneg ((u - v) 0), sq_nonneg ((u - v) 1)]
      exact this
    · have : (u - v) 1 = 0 := by nlinarith [sq_nonneg ((u - v) 0), sq_nonneg ((u - v) 1)]
      exact this

/-- Three different symmetries of a set in convex position: the three images of `x` are not on one
line for all `x`. -/
theorem curve_three {B : Finset P} (hB : ConvexPos B) {T T' T'' : P → P} (hT : T ∈ Sims B B)
    (hT' : T' ∈ Sims B B) (hT'' : T'' ∈ Sims B B) (h1 : T ≠ T') (h2 : T ≠ T'') (h3 : T' ≠ T'') :
    ∃ x, cross (T x - T'' x) (T' x - T'' x) ≠ 0 := by
  have hBn : B.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) hB.1)
  have hB2 : 2 ≤ B.card := le_trans (by norm_num) hB.1
  have hex : ∀ {S S' : P → P}, S ≠ S' → ∃ x, (S x - S' x) 0 ^ 2 + (S x - S' x) 1 ^ 2 ≠ 0 := by
    intro S S' h
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    exact ⟨x, dist_sq_ne.2 hx⟩
  obtain ⟨x, -, hx⟩ := avoid
    {fun x => (T x - T' x) 0 ^ 2 + (T x - T' x) 1 ^ 2,
      fun x => (T x - T'' x) 0 ^ 2 + (T x - T'' x) 1 ^ 2,
      fun x => (T' x - T'' x) 0 ^ 2 + (T' x - T'' x) 1 ^ 2} (few_three _ _ _)
    (by
      rintro f (rfl | rfl | rfl)
      · exact isQuad_dist hT.1.1 hT'.1.1
      · exact isQuad_dist hT.1.1 hT''.1.1
      · exact isQuad_dist hT'.1.1 hT''.1.1)
    (by
      rintro f (rfl | rfl | rfl)
      · exact hex h1
      · exact hex h2
      · exact hex h3) 0 one_pos
  have n : ∀ S ∈ Sims B B, ‖S x - cen B‖ = ‖x - cen B‖ := by
    intro S hS
    conv_lhs => rw [← cen_map hBn hS]
    exact sims_self_norm hB2 hS _ _
  refine ⟨x, fun h => ?_⟩
  have e : cross (T x - T'' x) (T' x - T'' x) =
      cross ((T x - cen B) - (T'' x - cen B)) ((T' x - cen B) - (T'' x - cen B)) := by
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  rw [e] at h
  rcases circle_line ((n T hT).trans (n T'' hT'').symm) ((n T' hT').trans (n T'' hT'').symm) h
    with h | h | h
  · exact dist_sq_ne.1 (hx _ (Or.inr (Or.inl rfl))) (sub_left_injective h)
  · exact dist_sq_ne.1 (hx _ (Or.inr (Or.inr rfl))) (sub_left_injective h)
  · exact dist_sq_ne.1 (hx _ (Or.inl rfl)) (sub_left_injective h)

/-! ### The recursion -/

/-- The index of the recursion: a view and an own point. -/
abbrev Idx := View × P

/-- A well-order all of whose proper initial segments are smaller than the type. -/
theorem exists_order (α : Type) : ∃ r : α → α → Prop, WellFounded r ∧
    (∀ a b, r a b ∨ a = b ∨ r b a) ∧ (∀ a b d, r a b → r b d → r a d) ∧
    ∀ a, Cardinal.mk {b | r b a} < Cardinal.mk α := by
  obtain ⟨_, _, h⟩ := Cardinal.exists_ord_eq_type_lt α
  exact ⟨(· < ·), wellFounded_lt, lt_trichotomy, fun _ _ _ => lt_trans,
    fun a => Cardinal.mk_Iio_lt a h⟩

theorem mk_plane : Cardinal.mk P = Cardinal.continuum := by
  have e : P ≃ (Fin 2 → ℝ) := WithLp.equiv 2 (Fin 2 → ℝ)
  rw [Cardinal.mk_congr (e.trans (finTwoArrowEquiv ℝ)), Cardinal.mk_prod, Cardinal.lift_id,
    Cardinal.mk_real, Cardinal.continuum_mul_self]

theorem mk_idx : Cardinal.mk Idx ≤ Cardinal.continuum := by
  have : Infinite P := by
    rw [Cardinal.infinite_iff, mk_plane]
    exact Cardinal.aleph0_le_continuum
  have h1 : Cardinal.mk (P × Fin 5) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_plane]
    exact Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum le_rfl
      ((Cardinal.lt_aleph0_of_finite _).le.trans Cardinal.aleph0_le_continuum)
  have h2 : Cardinal.mk View ≤ Cardinal.continuum := by
    rw [show Cardinal.mk View = Cardinal.mk (P × Fin 5) from Cardinal.mk_finset_of_infinite _]
    exact h1
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_plane]
  exact Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum h2 le_rfl

/-- The index `v` matters: a planar view with anchors in convex position. -/
def Live (v : Idx) : Prop := Planar v.2 (pts v.1) ∧ ConvexPos (anch v.1)

/-- The fixed points for the choice at `v`: the anchors of `v`, and the images of the earlier
targets under the similarities that match the anchors. -/
def Old (r : Idx → Idx → Prop) (v : Idx) (G : Idx → P) : Set P :=
  (anch v.1 : Set P) ∪ ⋃ v₁ ∈ {v₁ | r v₁ v ∧ Live v₁},
    (fun S : P → P => S (G v₁)) '' Sims (anch v₁.1) (anch v.1)

/-- The curves for the choice at `v`. -/
def Raw (r : Idx → Idx → Prop) (v : Idx) (G : Idx → P) : Set (P → ℝ) :=
  (({fun x => (x - cen (anch v.1)) 0 ^ 2 + (x - cen (anch v.1)) 1 ^ 2} ∪
    (fun t : (P → P) × (P × P) => fun x => cross (t.2.1 - t.1 x) (t.2.2 - t.1 x)) ''
      (Sims (anch v.1) (anch v.1) ×ˢ (Old r v G ×ˢ Old r v G))) ∪
    (fun t : (P → P) × ((P → P) × P) => fun x => cross (t.1 x - t.2.2) (t.2.1 x - t.2.2)) ''
      (Sims (anch v.1) (anch v.1) ×ˢ (Sims (anch v.1) (anch v.1) ×ˢ Old r v G))) ∪
    (fun t : (P → P) × ((P → P) × (P → P)) =>
      fun x => cross (t.1 x - t.2.2 x) (t.2.1 x - t.2.2 x)) ''
      (Sims (anch v.1) (anch v.1) ×ˢ (Sims (anch v.1) (anch v.1) ×ˢ Sims (anch v.1) (anch v.1)))

/-- What the choice at `v` has to satisfy. -/
def Cond (r : Idx → Idx → Prop) (v : Idx) (G : Idx → P) (x : P) : Prop :=
  (Planar v.2 (pts v.1) → Near v.2 (pts v.1) x) ∧
    (Live v → ∀ f ∈ Raw r v G, (∃ y, f y ≠ 0) → f x ≠ 0)

theorem aff_const (y : P) : Aff fun _ => y := fun p a b α β => by simp

theorem aff_id : Aff fun x => x := fun _ _ _ _ _ => rfl

theorem isLin_neg_apply {S : P → P} (hS : Aff S) (n : Fin 2) (y : P) :
    IsLin fun x => (y - S x) n :=
  (isLin_const (y n)).sub (isLin_apply hS n)

theorem isLin_sub_apply {S T : P → P} (hS : Aff S) (hT : Aff T) (n : Fin 2) :
    IsLin fun x => (S x - T x) n :=
  (isLin_apply hS n).sub (isLin_apply hT n)

theorem raw_quad {r : Idx → Idx → Prop} {v : Idx} {G : Idx → P} : ∀ f ∈ Raw r v G, IsQuad f := by
  rintro f (((rfl | ⟨⟨T, y, y'⟩, h, rfl⟩) | ⟨⟨T, T', y⟩, h, rfl⟩) | ⟨⟨T, T', T''⟩, h, rfl⟩)
  · exact isQuad_dist aff_id (aff_const _)
  · have hT := h.1.1.1
    exact isQuad_cross (isLin_neg_apply hT 0 y) (isLin_neg_apply hT 1 y)
      (isLin_neg_apply hT 0 y') (isLin_neg_apply hT 1 y')
  · have hT := h.1.1.1
    have hT' := h.2.1.1.1
    exact isQuad_cross (isLin_sub_apply hT (aff_const y) 0) (isLin_sub_apply hT (aff_const y) 1)
      (isLin_sub_apply hT' (aff_const y) 0) (isLin_sub_apply hT' (aff_const y) 1)
  · have hT := h.1.1.1
    have hT' := h.2.1.1.1
    have hT'' := h.2.2.1.1
    exact isQuad_cross (isLin_sub_apply hT hT'' 0) (isLin_sub_apply hT hT'' 1)
      (isLin_sub_apply hT' hT'' 0) (isLin_sub_apply hT' hT'' 1)

theorem raw_few {r : Idx → Idx → Prop} (hr : ∀ v, Few {v₁ | r v₁ v}) {v : Idx} {G : Idx → P}
    (hv : Live v) : Few (Raw r v G) := by
  have h1 : Few (Sims (anch v.1) (anch v.1)) := few_finite (sims_finite hv.2)
  have h2 : Few (Old r v G) := by
    refine (few_finite (Finset.finite_toSet _)).union (few_biUnion ?_ _ ?_)
    · exact (hr v).mono fun v₁ h => h.1
    · exact fun v₁ h => (sims_finite h.2.2).image _
  exact (((few_finite (Set.finite_singleton _)).union ((h1.prod (h2.prod h2)).image _)).union
    ((h1.prod (h1.prod h2)).image _)).union ((h1.prod (h1.prod h1)).image _)

/-- **Every choice can be made.** -/
theorem exists_cond {r : Idx → Idx → Prop} (hr : ∀ v, Few {v₁ | r v₁ v}) (v : Idx) (G : Idx → P) :
    ∃ x, Cond r v G x := by
  classical
  by_cases hP : Planar v.2 (pts v.1)
  swap
  · exact ⟨0, fun h => absurd h hP, fun h => absurd h.1 hP⟩
  obtain ⟨t, ht⟩ := exists_small v.2 (pts v.1)
  let Off : Set (P → ℝ) := (fun a : P => fun x => cross (x - v.2) (a - v.2)) ''
    ((pts v.1).erase v.2 : Finset P)
  let K : Set (P → ℝ) := {f | Live v ∧ f ∈ Raw r v G ∧ ∃ y, f y ≠ 0}
  have hoff : Few Off := (few_finite (Finset.finite_toSet _)).image _
  have hK : Few K := by
    by_cases hv : Live v
    · exact (raw_few hr (G := G) hv).mono fun f h => h.2.1
    · exact few_finite (Set.finite_empty.subset fun f h => hv h.1)
  obtain ⟨x, hx, h⟩ := avoid (Off ∪ K) (hoff.union hK) (by
      rintro f (⟨a, -, rfl⟩ | h)
      · exact isQuad_cross (isLin_sub_apply aff_id (aff_const v.2) 0)
          (isLin_sub_apply aff_id (aff_const v.2) 1) (isLin_const ((a - v.2) 0))
          (isLin_const ((a - v.2) 1))
      · exact raw_quad f h.2.1) (by
      rintro f (⟨a, ha, rfl⟩ | h)
      · have hne : v.2 ≠ a := (Finset.ne_of_mem_erase (Finset.mem_coe.1 ha)).symm
        obtain ⟨x, hx⟩ := curve_one (T := fun x => x)
          ⟨aff_id, ⟨1, one_pos, fun x y => (one_mul _).symm⟩, fun y => ⟨y, rfl⟩⟩ hne
        refine ⟨x, fun h => hx ?_⟩
        rw [← neg_eq_zero, ← h]
        simp only [cross, PiLp.sub_apply]
        ring
      · exact h.2.2) v.2 ht.1
  refine ⟨x, fun _ => ⟨fun a ha hne => ?_, t, ht, hx⟩, fun hv f hf hy => ?_⟩
  · exact h _ (Or.inl ⟨a, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, ha⟩), rfl⟩)
  · exact h f (Or.inr ⟨hv, hf, hy⟩)

theorem old_congr {r : Idx → Idx → Prop} {v : Idx} {G G' : Idx → P}
    (h : ∀ v₁, r v₁ v → G v₁ = G' v₁) : Old r v G = Old r v G' := by
  unfold Old
  congr 1
  refine Set.iUnion₂_congr fun v₁ hv₁ => ?_
  rw [h v₁ hv₁.1]

open Classical in
/-- **The recursion**: a function that satisfies the condition at every index with respect to
its own earlier values. -/
theorem exists_choice {r : Idx → Idx → Prop} (hw : WellFounded r)
    (hr : ∀ v, Few {v₁ | r v₁ v}) : ∃ G : Idx → P, ∀ v, Cond r v G (G v) := by
  let ext : (v : Idx) → ((v₁ : Idx) → r v₁ v → P) → Idx → P :=
    fun v g v₁ => if h : r v₁ v then g v₁ h else 0
  let G : Idx → P := hw.fix fun v g => (exists_cond hr v (ext v g)).choose
  refine ⟨G, fun v => ?_⟩
  have h1 : G v = (exists_cond hr v (ext v fun v₁ _ => G v₁)).choose := hw.fix_eq _ v
  have h2 := (exists_cond hr v (ext v fun v₁ _ => G v₁)).choose_spec
  rw [← h1] at h2
  have h3 : Old r v (ext v fun v₁ _ => G v₁) = Old r v G :=
    old_congr fun v₁ h => dite_eq_left h
  refine ⟨h2.1, fun hv f hf => h2.2 hv f ?_⟩
  unfold Raw at hf ⊢
  rwa [h3]

/-! ### From the recursion to general position -/

section Use
variable {r : Idx → Idx → Prop} {G : Idx → P} (hG : ∀ v, Cond r v G (G v))
include hG

theorem use_cen {v : Idx} (hv : Live v) : G v ≠ cen (anch v.1) := by
  refine dist_sq_ne.1 ((hG v).2 hv _ (Or.inl (Or.inl (Or.inl rfl)))
    ⟨cen (anch v.1) + WithLp.toLp 2 ![1, 0], ?_⟩)
  simp

theorem use_one {v : Idx} (hv : Live v) {T : P → P} (hT : T ∈ Sims (anch v.1) (anch v.1))
    {y y' : P} (hy : y ∈ Old r v G) (hy' : y' ∈ Old r v G) (h : y ≠ y') :
    cross (y - T (G v)) (y' - T (G v)) ≠ 0 :=
  (hG v).2 hv _ (Or.inl (Or.inl (Or.inr ⟨(T, y, y'), ⟨hT, hy, hy'⟩, rfl⟩))) (curve_one hT.1 h)

theorem use_two {v : Idx} (hv : Live v) {T T' : P → P} (hT : T ∈ Sims (anch v.1) (anch v.1))
    (hT' : T' ∈ Sims (anch v.1) (anch v.1)) (h : T ≠ T') {y : P} (hy : y ∈ Old r v G)
    (hc : y ≠ cen (anch v.1)) : cross (T (G v) - y) (T' (G v) - y) ≠ 0 :=
  (hG v).2 hv _ (Or.inl (Or.inr ⟨(T, T', y), ⟨hT, hT', hy⟩, rfl⟩)) (curve_two hv.2 hT hT' h hc)

theorem use_three {v : Idx} (hv : Live v) {T T' T'' : P → P}
    (hT : T ∈ Sims (anch v.1) (anch v.1)) (hT' : T' ∈ Sims (anch v.1) (anch v.1))
    (hT'' : T'' ∈ Sims (anch v.1) (anch v.1)) (h1 : T ≠ T') (h2 : T ≠ T'') (h3 : T' ≠ T'') :
    cross (T (G v) - T'' (G v)) (T' (G v) - T'' (G v)) ≠ 0 :=
  (hG v).2 hv _ (Or.inr ⟨(T, T', T''), ⟨hT, hT', hT''⟩, rfl⟩)
    (curve_three hv.2 hT hT' hT'' h1 h2 h3)

omit hG in
/-- A corner of a set in convex position is not its centroid. -/
theorem anchor_ne_cen {B : Finset P} (h : ConvexPos B) {a : P} (ha : a ∈ B) : a ≠ cen B := by
  classical
  intro hc
  obtain ⟨n0, n1, hn⟩ := sep_of_corner (Finset.finite_toSet _) (h.2 a ha)
  have hcard : (B.card : ℝ) ≠ 0 := by
    have := h.1
    exact_mod_cast (by omega : B.card ≠ 0)
  have h1 : ∀ n, ∑ b ∈ B, (b - a) n = 0 := by
    intro n
    have h2 : a n = (B.card : ℝ)⁻¹ * ∑ b ∈ B, b n := by
      conv_lhs => rw [hc]
      unfold cen
      simp [WithLp.ofLp_sum]
    simp only [PiLp.sub_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h2]
    field_simp
    ring
  have h3 : ∑ b ∈ B, (n0 * (b - a) 0 + n1 * (b - a) 1) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h1]
    ring
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ B, b ≠ a := Finset.exists_mem_ne (by have := h.1; omega) a
  have h4 : 0 < ∑ b ∈ B, (n0 * (b - a) 0 + n1 * (b - a) 1) := by
    refine Finset.sum_pos' (fun x hx => ?_)
      ⟨b, hb, hn b (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hba, hb⟩))⟩
    by_cases hxa : x = a
    · rw [hxa, sub_self]
      simp
    · exact (hn x (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hxa, hx⟩))).le
  linarith

/-- No fixed point is the centroid. -/
theorem old_ne_cen {v : Idx} (hv : Live v) {y : P} (hy : y ∈ Old r v G) :
    y ≠ cen (anch v.1) := by
  rcases hy with hy | hy
  · exact anchor_ne_cen hv.2 (Finset.mem_coe.1 hy)
  · simp only [Set.mem_iUnion] at hy
    obtain ⟨v₁, h1, S, hS, rfl⟩ := hy
    have hn : (anch v₁.1).Nonempty :=
      Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h1.2.2.1)
    rw [← cen_map hn hS]
    exact fun h => use_cen hG h1.2 (hS.1.injective h)

end Use

theorem anch_img (F : Frame) (O : View) : anch (imgV F O) = imgP F (anch O) := by
  classical
  ext x
  unfold anch imgV imgP
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hq⟩, rfl⟩
    exact ⟨y.1, ⟨y, ⟨hy, hq⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, ⟨hy, hq⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨y, hy, rfl⟩, hq⟩, rfl⟩

theorem convexPos_img {F : Frame} {B : Finset P} (h : ConvexPos (imgP F B)) : ConvexPos B := by
  refine ⟨?_, fun a ha => (corner_img F a B).1 (h.2 _ (mem_imgP.2 ha))⟩
  have := h.1
  unfold imgP at this
  rwa [Finset.card_image_of_injective _ (toGlobal_injective F)] at this

/-- `x` is the target at index `v` seen through the frame `F`, for a robot at `b`. -/
structure Rep (G : Idx → P) (A : Finset P) (v : Idx) (F : Frame) (b x : P) : Prop where
  /-- the index matters -/
  live : Live v
  /-- the anchors -/
  anchors : imgP F (anch v.1) = A
  /-- the own point -/
  own : F.toGlobal v.2 = b
  /-- the target -/
  target : F.toGlobal (G v) = x

section World
variable {r : Idx → Idx → Prop} {G : Idx → P} {A : Finset P} {v v₁ v₂ v₃ : Idx}
  {F F₁ F₂ F₃ : Frame} {a b x b₁ x₁ b₂ x₂ b₃ x₃ : P}

/-- The change of frames is a similarity between the anchor sets. -/
theorem change (h₁ : Rep G A v₁ F₁ b₁ x₁) (h : Rep G A v F b x) :
    F.toLocal ∘ F₁.toGlobal ∈ Sims (anch v₁.1) (anch v.1) := by
  refine ⟨(isSim_toLocal F).comp (isSim_toGlobal F₁), ?_⟩
  have h2 : F₁.toGlobal '' (anch v₁.1 : Set P) = F.toGlobal '' (anch v.1 : Set P) := by
    have := h₁.anchors.trans h.anchors.symm
    unfold imgP at this
    rw [← Finset.coe_image, ← Finset.coe_image, this]
  rw [Set.image_comp, h2, Set.image_image]
  simp only [F.toLocal_toGlobal, Set.image_id']

theorem pull_cross (F : Frame) {x y z : P} (h : cross (x - z) (y - z) ≠ 0) :
    cross (F.toGlobal x - F.toGlobal z) (F.toGlobal y - F.toGlobal z) ≠ 0 := by
  rw [toGlobal_cross]
  exact mul_ne_zero (crossF_ne F) h

theorem back (F F₁ : Frame) (x : P) : F.toGlobal ((F.toLocal ∘ F₁.toGlobal) x) = F₁.toGlobal x :=
  F.toGlobal_toLocal _

theorem anchor_local (h : Rep G A v F b x) (ha : a ∈ A) :
    ∃ a₀ ∈ anch v.1, F.toGlobal a₀ = a := by
  have := h.anchors
  unfold imgP at this
  rw [← this, Finset.mem_image] at ha
  exact ha

theorem id_mem (v : Idx) : (fun x => x) ∈ Sims (anch v.1) (anch v.1) :=
  ⟨⟨aff_id, ⟨1, one_pos, fun x y => (one_mul _).symm⟩, fun y => ⟨y, rfl⟩⟩, by simp⟩

theorem old_mem (h₁ : Rep G A v₁ F₁ b₁ x₁) (h : Rep G A v F b x) (hr : r v₁ v) :
    (F.toLocal ∘ F₁.toGlobal) (G v₁) ∈ Old r v G :=
  Or.inr (Set.mem_biUnion (show v₁ ∈ {v₁ | r v₁ v ∧ Live v₁} from ⟨hr, h₁.live⟩)
    ⟨_, change h₁ h, rfl⟩)

/-- Different robots with the same index: the change of frames is not the identity. -/
theorem change_ne (h₁ : Rep G A v F₁ b₁ x₁) (h₂ : Rep G A v F₂ b₂ x₂) (h : b₁ ≠ b₂) (F : Frame) :
    F.toLocal ∘ F₁.toGlobal ≠ F.toLocal ∘ F₂.toGlobal := by
  intro he
  apply h
  have := congrArg F.toGlobal (congrFun he v.2)
  rw [back, back, h₁.own, h₂.own] at this
  exact this

theorem change_ne_id (h₁ : Rep G A v F₁ b₁ x₁) (h₂ : Rep G A v F₂ b₂ x₂) (h : b₁ ≠ b₂) :
    F₂.toLocal ∘ F₁.toGlobal ≠ fun x => x := by
  intro he
  apply h
  have := congrArg F₂.toGlobal (congrFun he v.2)
  rw [back, h₁.own, h₂.own] at this
  exact this

variable (hG : ∀ v, Cond r v G (G v))
include hG

theorem world_one (h : Rep G A v F b x) {a a' : P} (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a') :
    cross (a - x) (a' - x) ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := anchor_local h ha
  obtain ⟨y', hy', rfl⟩ := anchor_local h ha'
  rw [← h.target]
  exact pull_cross F (use_one hG h.live (id_mem v) (Or.inl hy) (Or.inl hy')
    fun h => hne (by rw [h]))

theorem world_ne_anchor (hA : ConvexPos A) (h : Rep G A v F b x) (ha : a ∈ A) : x ≠ a := by
  rintro rfl
  obtain ⟨a', ha', hne⟩ := Finset.exists_mem_ne (by have := hA.1; omega : 1 < A.card) x
  apply world_one hG h ha ha' hne.symm
  rw [sub_self]
  simp [cross]

theorem world_two_aux (hA : ConvexPos A) (h₁ : Rep G A v₁ F₁ b₁ x₁) (h₂ : Rep G A v₂ F₂ b₂ x₂)
    (hb : b₁ ≠ b₂) (ha : a ∈ A) (hr : r v₁ v₂ ∨ v₁ = v₂) : cross (x₁ - a) (x₂ - a) ≠ 0 := by
  have hxa := world_ne_anchor hG hA h₁ ha
  obtain ⟨y, hy, rfl⟩ := anchor_local h₂ ha
  rcases hr with hr | rfl
  · have h := pull_cross F₂ (use_one hG h₂.live (id_mem v₂) (old_mem h₁ h₂ hr) (Or.inl hy)
      (fun h => hxa (by rw [← h, back, h₁.target])))
    rw [back, h₁.target, h₂.target] at h
    intro h0
    apply h
    rw [← neg_eq_zero, ← h0]
    simp only [cross, PiLp.sub_apply]
    ring
  · have h := pull_cross F₂ (use_two hG h₂.live (change h₁ h₂) (id_mem v₁)
      (change_ne_id h₁ h₂ hb) (Or.inl hy) (anchor_ne_cen h₂.live.2 hy))
    rwa [back, h₁.target, h₂.target] at h

theorem world_two (ht : ∀ a b, r a b ∨ a = b ∨ r b a) (hA : ConvexPos A)
    (h₁ : Rep G A v₁ F₁ b₁ x₁) (h₂ : Rep G A v₂ F₂ b₂ x₂) (hb : b₁ ≠ b₂) (ha : a ∈ A) :
    cross (x₁ - a) (x₂ - a) ≠ 0 := by
  rcases ht v₁ v₂ with h | h | h
  · exact world_two_aux hG hA h₁ h₂ hb ha (Or.inl h)
  · exact world_two_aux hG hA h₁ h₂ hb ha (Or.inr h)
  · intro h0
    apply world_two_aux hG hA h₂ h₁ hb.symm ha (Or.inl h)
    rw [← neg_eq_zero, ← h0]
    simp only [cross]
    ring

theorem world_ne (ht : ∀ a b, r a b ∨ a = b ∨ r b a) (hA : ConvexPos A)
    (h₁ : Rep G A v₁ F₁ b₁ x₁) (h₂ : Rep G A v₂ F₂ b₂ x₂) (hb : b₁ ≠ b₂) : x₁ ≠ x₂ := by
  rintro rfl
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) hA.1 : 0 < A.card)
  apply world_two hG ht hA h₁ h₂ hb ha
  simp only [cross]
  ring

/-- Three targets, the third index the last one in the recursion. -/
theorem world_three_aux (ht : ∀ a b, r a b ∨ a = b ∨ r b a) (hA : ConvexPos A)
    (h₁ : Rep G A v₁ F₁ b₁ x₁) (h₂ : Rep G A v₂ F₂ b₂ x₂) (h₃ : Rep G A v₃ F₃ b₃ x₃)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) (hr1 : r v₁ v₃ ∨ v₁ = v₃)
    (hr2 : r v₂ v₃ ∨ v₂ = v₃) : cross (x₁ - x₃) (x₂ - x₃) ≠ 0 := by
  have hne := world_ne hG ht hA h₁ h₂ h12
  rcases hr1 with hr1 | rfl
  · rcases hr2 with hr2 | rfl
    · have h := pull_cross F₃ (use_one hG h₃.live (id_mem v₃) (old_mem h₁ h₃ hr1)
        (old_mem h₂ h₃ hr2) (fun h => hne (by
          have := congrArg F₃.toGlobal h
          rwa [back, back, h₁.target, h₂.target] at this)))
      rwa [back, back, h₁.target, h₂.target, h₃.target] at h
    · have hy := old_mem h₁ h₃ hr1
      have h := pull_cross F₃ (use_two hG h₃.live (change h₂ h₃) (id_mem v₂)
        (change_ne_id h₂ h₃ h23) hy (old_ne_cen hG h₃.live hy))
      rw [back, back, h₁.target, h₂.target, h₃.target] at h
      intro h0
      apply h
      rw [← h0]
      simp only [cross, PiLp.sub_apply]
      ring
  · rcases hr2 with hr2 | rfl
    · have hy := old_mem h₂ h₃ hr2
      have h := pull_cross F₃ (use_two hG h₃.live (change h₁ h₃) (id_mem v₁)
        (change_ne_id h₁ h₃ h13) hy (old_ne_cen hG h₃.live hy))
      rw [back, back, h₁.target, h₂.target, h₃.target] at h
      intro h0
      apply h
      rw [← neg_eq_zero, ← h0]
      simp only [cross, PiLp.sub_apply]
      ring
    · have h := pull_cross F₃ (use_three hG h₃.live (change h₁ h₃) (change h₂ h₃) (id_mem v₂)
        (change_ne h₁ h₂ h12 F₃) (change_ne_id h₁ h₃ h13) (change_ne_id h₂ h₃ h23))
      rwa [back, back, h₁.target, h₂.target, h₃.target] at h

theorem world_three (ht : ∀ a b, r a b ∨ a = b ∨ r b a) (htr : ∀ a b d, r a b → r b d → r a d)
    (hA : ConvexPos A) (h₁ : Rep G A v₁ F₁ b₁ x₁) (h₂ : Rep G A v₂ F₂ b₂ x₂)
    (h₃ : Rep G A v₃ F₃ b₃ x₃) (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) :
    cross (x₁ - x₃) (x₂ - x₃) ≠ 0 := by
  have hle : ∀ a b, (r a b ∨ a = b) ∨ (r b a ∨ b = a) := fun a b => by
    rcases ht a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  have htr' : ∀ a b d, (r a b ∨ a = b) → (r b d ∨ b = d) → (r a d ∨ a = d) := by
    rintro a b d (h | rfl) (h' | rfl)
    · exact Or.inl (htr _ _ _ h h')
    · exact Or.inl h
    · exact Or.inl h'
    · exact Or.inr rfl
  -- the last index is the third, the second or the first
  have c3 : (r v₁ v₃ ∨ v₁ = v₃) → (r v₂ v₃ ∨ v₂ = v₃) → cross (x₁ - x₃) (x₂ - x₃) ≠ 0 :=
    world_three_aux hG ht hA h₁ h₂ h₃ h12 h13 h23
  have c2 : (r v₃ v₂ ∨ v₃ = v₂) → (r v₁ v₂ ∨ v₁ = v₂) → cross (x₁ - x₃) (x₂ - x₃) ≠ 0 := by
    intro a b h0
    apply world_three_aux hG ht hA h₃ h₁ h₂ h13.symm h23.symm h12 a b
    rw [← h0]
    simp only [cross, PiLp.sub_apply]
    ring
  have c1 : (r v₂ v₁ ∨ v₂ = v₁) → (r v₃ v₁ ∨ v₃ = v₁) → cross (x₁ - x₃) (x₂ - x₃) ≠ 0 := by
    intro a b h0
    apply world_three_aux hG ht hA h₂ h₃ h₁ h23 h12.symm h13.symm a b
    rw [← h0]
    simp only [cross, PiLp.sub_apply]
    ring
  rcases hle v₁ v₃ with a | a <;> rcases hle v₂ v₃ with b | b
  · exact c3 a b
  · exact c2 b (htr' _ _ _ a b)
  · exact c1 (htr' _ _ _ b a) a
  · rcases hle v₁ v₂ with d | d
    · exact c2 b d
    · exact c1 d a

end World

/-- **O1 is proved**: a target function in general position exists. -/
theorem generic : GenericStmt := by
  obtain ⟨r, hw, ht, htr, hr⟩ := exists_order Idx
  obtain ⟨G, hG⟩ := exists_choice hw fun v => (hr v).trans_le mk_idx
  refine ⟨fun O p => G (O, p), fun O p h => (hG (O, p)).1 h, fun A hA => ?_⟩
  have hrep : ∀ b x, Tgt (fun O p => G (O, p)) A b x → ∃ v F, Rep G A v F b x := by
    rintro b x ⟨F, O, p, h1, h2, h3, h4⟩
    rw [anch_img] at h2
    exact ⟨(O, p), F, ⟨h1, convexPos_img (h2 ▸ hA)⟩, h2, h3, h4⟩
  refine ⟨fun b x h a ha a' ha' hne => ?_, fun b x b' x' h h' hne a ha => ?_,
    fun b x b' x' b'' x'' h h' h'' h1 h2 h3 => ?_⟩
  · obtain ⟨v, F, h⟩ := hrep b x h
    exact world_one hG h ha ha' hne
  · obtain ⟨v, F, h⟩ := hrep b x h
    obtain ⟨v', F', h'⟩ := hrep b' x' h'
    exact world_two hG ht hA h h' hne ha
  · obtain ⟨v, F, h⟩ := hrep b x h
    obtain ⟨v', F', h'⟩ := hrep b' x' h'
    obtain ⟨v'', F'', h''⟩ := hrep b'' x'' h''
    exact world_three hG ht htr hA h h' h'' h1 h2 h3

end MobilityMatters.Survey.MutualVisibility.Lights.Sharma2016Complete.ProtocolTwo
