module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.Shared.IssedNonempty
public import MobilityMatters.Survey.UniformCircleFormation.Shared.IssedUnique

@[expose] public section

/-!
# Uniform circle formation in ASYNC: similarity frames, the smallest enclosing disk and the basic
predicates

Source: [Flocchini2017Uniform] (arXiv version), §4.1 pp. 19-20 and Remark 4.1.13 p. 26 (robots
compute the same objects in every frame). Subtask of #748 (part A of #732).

A frame `F` maps the global plane to local coordinates by `x ↦ F.scale • F.R (x - F.origin)`,
`F.R` orthogonal (a rotation, or a reflection when `F.R.det = -1`). This file shows that `F`
scales distances, preserves angles, turns `cross` by `F.R.det`, that the smallest enclosing disk
exists and is unique (so `center` and `radius` commute with `F`), and that the basic predicates
(`OnSEC`, `SED/3`, footprints, co-radial, Central, Half-disk) are similarity-invariant.

| Source | Lean name | Status |
| --- | --- | --- |
| frames are similarities | `frame_dist`, `frame_injective`, `frame_det`, `frame_dot`, `frame_cross`, `frame_lineMap`, `frame_sameRay`, `frame_segment`, `frame_midpoint`, `frame_angle`, `frame_cw` | PROVED |
| §4.1 SED exists and is unique | `isSED_unique`, `exists_isSED`, `isSED_center`, `isSED_frame`, `center_frame`, `radius_frame`, `radius_pos` | PROVED |
| §4.1 basic predicates are invariant | `onSEC_frame` … `isHalfDisk_frame` | PROVED |

The affine form of a frame and the smallest enclosing disk itself are in `Plane/SmallestDisk.lean`
(moved 23 Dec 2026, same names).

Helpers: `linF` (the linear part `v ↦ scale • R v`), `affF` (the frame as an affine map), `zc`
(a vector as a complex number), `isSED_nonempty`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-! ## Frames are similarities -/

/-- Differences of local coordinates depend only on the difference of the global points:
the frame's origin cancels, leaving `linF F (x - y)`. This is what lets the frame act
on vectors (differences) exactly as its linear part. -/
theorem toLocal_sub' (F : Frame) (x y : P) : F.toLocal x - F.toLocal y = linF F (x - y) := by
  rw [toLocal_eq_linF, toLocal_eq_linF, ← map_sub]
  congr 1
  abel

/-- The `0`-coordinate (the local `x`-coordinate) of `linF F v` is `F.scale` times the
first row of `F.R` applied to `v`'s coordinates. -/
theorem linF_apply0 (F : Frame) (v : P) :
    (linF F v).ofLp 0 = F.scale * (F.R 0 0 * v.ofLp 0 + F.R 0 1 * v.ofLp 1) := by
  simp [linF]

/-- The `1`-coordinate (the local `y`-coordinate) of `linF F v` is `F.scale` times the
second row of `F.R` applied to `v`'s coordinates. -/
theorem linF_apply1 (F : Frame) (v : P) :
    (linF F v).ofLp 1 = F.scale * (F.R 1 0 * v.ofLp 0 + F.R 1 1 * v.ofLp 1) := by
  simp [linF]

/-- Orthogonality of `F.R` (`F.R.transpose * F.R = 1`) in coordinates: the columns are
unit vectors (`F.R 0 0 ^ 2 + F.R 1 0 ^ 2 = 1` and `F.R 0 1 ^ 2 + F.R 1 1 ^ 2 = 1`) and
orthogonal to each other (`F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1 = 0`). -/
theorem frame_orth (F : Frame) :
    F.R 0 0 ^ 2 + F.R 1 0 ^ 2 = 1 ∧ F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1 = 0 ∧
      F.R 0 1 ^ 2 + F.R 1 1 ^ 2 = 1 := by
  have h00 := congrFun (congrFun F.orthogonal 0) 0
  have h01 := congrFun (congrFun F.orthogonal 0) 1
  have h11 := congrFun (congrFun F.orthogonal 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one] at h00 h01 h11
  refine ⟨by linear_combination h00, by linear_combination h01, by linear_combination h11⟩

/-- The determinant of a 2×2 matrix in entries: `det = F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0`.
For an orthogonal matrix this is `±1`, so it records rotation versus reflection. -/
theorem frame_det_eq (F : Frame) : F.R.det = F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0 := by
  rw [Matrix.det_fin_two]

/-- The second column of the orthogonal matrix `F.R` is the first column rotated by
90° and signed by the determinant: `F.R 0 1 = -F.R 1 0 * det` and
`F.R 1 1 = F.R 0 0 * det`. With `det = 1` this is a rotation; with `det = -1`, a reflection. -/
theorem frame_col2 (F : Frame) :
    F.R 0 1 = -F.R 1 0 * F.R.det ∧ F.R 1 1 = F.R 0 0 * F.R.det := by
  obtain ⟨h00, h01, -⟩ := frame_orth F
  rw [frame_det_eq]
  constructor
  · linear_combination (-F.R 0 1) * h00 + F.R 0 0 * h01
  · linear_combination (-F.R 1 1) * h00 + F.R 1 0 * h01

/-! ## Frames are similarities -/

/-- Local coordinates determine the global point: `F.toLocal` is injective, since it has
a two-sided inverse `F.toGlobal`. -/
theorem frame_injective (F : Frame) : Function.Injective F.toLocal := by
  intro x y h
  have hg := congrArg F.toGlobal h
  simpa only [Frame.toGlobal_toLocal] using hg

/-- The linear part `linF F` is injective: distinct displacement vectors get distinct
local displacement vectors. Deduced from injectivity of `F.toLocal` via `toLocal_sub'`. -/
theorem linF_injective (F : Frame) : Function.Injective (linF F) := by
  intro u v h
  have h1 : F.toLocal u - F.toLocal 0 = F.toLocal v - F.toLocal 0 := by
    rw [toLocal_sub', toLocal_sub', sub_zero, sub_zero, h]
  exact frame_injective F (sub_left_injective h1)

/-- The linear part scales norms by `F.scale`: `‖linF F v‖ = F.scale * ‖v‖` for every
vector `v`, the vector form of `frame_dist` (distance to the origin). -/
theorem norm_linF (F : Frame) (v : P) : ‖linF F v‖ = F.scale * ‖v‖ := by
  have h := frame_dist F v 0
  rw [dist_eq_norm, dist_eq_norm, toLocal_sub', sub_zero] at h
  exact h

/-- The determinant of the orthogonal matrix `F.R` is `1` or `-1`: a rotation
(`det = 1`) or a reflection (`det = -1`). Follows from `frame_orth`, since
orthogonality forces `F.R.det ^ 2 = 1`. No hypothesis on `F` beyond being a
frame. -/
theorem frame_det (F : Frame) : F.R.det = 1 ∨ F.R.det = -1 := by
  obtain ⟨h00, h01, h11⟩ := frame_orth F
  have h : F.R.det ^ 2 = 1 := by
    rw [frame_det_eq]
    linear_combination (F.R 0 1 ^ 2 + F.R 1 1 ^ 2) * h00 + h11 - (F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1) * h01
  have h' : (F.R.det - 1) * (F.R.det + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · left; linarith
  · right; linarith

/-- The determinant of `F.R` squares to `1`, in multiplicative form: from
`frame_det`, `F.R.det` is `1` or `-1`, and both square to `1`. -/
theorem det_sq (F : Frame) : F.R.det * F.R.det = 1 := by
  rcases frame_det F with h | h <;> rw [h] <;> norm_num

/-- The linear part `linF` scales the coordinate dot product by `F.scale ^ 2`:
the orthogonal matrix `F.R` preserves `dot` (via `frame_orth`), and the scale
factor contributes `F.scale ^ 2`. No hypothesis on `u` or `v`. -/
theorem dot_linF (F : Frame) (u v : P) :
    dot (linF F u) (linF F v) = F.scale ^ 2 * dot u v := by
  obtain ⟨h00, h01, h11⟩ := frame_orth F
  simp only [dot, linF_apply0, linF_apply1]
  linear_combination (F.scale ^ 2 * u.ofLp 0 * v.ofLp 0) * h00 +
    (F.scale ^ 2 * (u.ofLp 0 * v.ofLp 1 + u.ofLp 1 * v.ofLp 0)) * h01 +
    (F.scale ^ 2 * u.ofLp 1 * v.ofLp 1) * h11

/-- Differences of local coordinates have scaled dot product: by `toLocal_sub'`
each difference is `linF F` applied to the corresponding global difference,
so `dot_linF` gives the factor `F.scale ^ 2`. No hypothesis on the points. -/
theorem frame_dot (F : Frame) (a b c d : P) :
    dot (F.toLocal a - F.toLocal b) (F.toLocal c - F.toLocal d) =
      F.scale ^ 2 * dot (a - b) (c - d) := by
  rw [toLocal_sub', toLocal_sub', dot_linF]

/-- Differences of local coordinates have scaled cross product, signed by the
determinant: `cross u v = u 0 * v 1 - u 1 * v 0`, so the orthogonal part
contributes `F.R.det` (a reflection reverses orientation) and the scale
contributes `F.scale ^ 2`. No hypothesis on the points. -/
theorem frame_cross (F : Frame) (a b c d : P) :
    cross (F.toLocal a - F.toLocal b) (F.toLocal c - F.toLocal d) =
      F.R.det * F.scale ^ 2 * cross (a - b) (c - d) := by
  rw [toLocal_sub', toLocal_sub', frame_det_eq]
  simp only [cross, linF_apply0, linF_apply1]
  ring

/-- Local coordinates commute with affine interpolation: the point
`a + t • (b - a)` (for any real `t`, not only `0 ≤ t ≤ 1`) maps to
`F.toLocal a + t • (F.toLocal b - F.toLocal a)`, since `linF` is linear and
the origin cancels. -/
theorem frame_lineMap (F : Frame) (a b : P) (t : ℝ) :
    F.toLocal (a + t • (b - a)) = F.toLocal a + t • (F.toLocal b - F.toLocal a) := by
  rw [toLocal_sub', toLocal_eq_linF, toLocal_eq_linF,
    show a + t • (b - a) - F.origin = (a - F.origin) + t • (b - a) by abel, map_add, map_smul]

/-- Being on the same ray is preserved by a frame, in both directions: by
`toLocal_sub'` the local differences are `linF F` applied to the global ones,
and `linF F` is injective (`linF_injective`), which preserves `SameRay`. -/
theorem frame_sameRay (F : Frame) (a b c d : P) :
    SameRay ℝ (F.toLocal a - F.toLocal b) (F.toLocal c - F.toLocal d) ↔
      SameRay ℝ (a - b) (c - d) := by
  rw [toLocal_sub', toLocal_sub']
  exact (linF_injective F).sameRay_map_iff

/-- The Euclidean inner product on `P` is the coordinate dot product
`dot u v = u 0 * v 0 + u 1 * v 1`. No hypothesis on `u` or `v`. -/
theorem inner_eq_dot (u v : P) : inner ℝ u v = dot u v := by
  simp [dot, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Frames preserve Euclidean angles: the angle of the triple (a, b, c) is the same after applying F.toLocal to each point. No hypothesis on a, b or c is needed: dot_linF and norm_linF scale the dot product and the norms by powers of F.scale, and the scale cancels in the angle formula. -/
theorem frame_angle (F : Frame) (a b c : P) :
    EuclideanGeometry.angle (F.toLocal a) (F.toLocal b) (F.toLocal c) =
      EuclideanGeometry.angle a b c := by
  simp only [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub]
  rw [toLocal_sub', toLocal_sub', inner_eq_dot, inner_eq_dot, dot_linF, norm_linF, norm_linF]
  congr 1
  have hs : F.scale ^ 2 ≠ 0 := pow_ne_zero 2 F.scale_pos.ne'
  rw [show F.scale * ‖a - b‖ * (F.scale * ‖c - b‖) = F.scale ^ 2 * (‖a - b‖ * ‖c - b‖) by ring,
    mul_div_mul_left _ _ hs]


/-- The linear part linF F scales the cross product by F.R.det * F.scale ^ 2: the orthogonal part F.R contributes its determinant (a reflection reverses orientation), and the scale contributes F.scale ^ 2. This is the vector form of frame_cross, with no hypothesis on u or w. -/
theorem cross_linF (F : Frame) (u w : P) :
    cross (linF F u) (linF F w) = F.R.det * F.scale ^ 2 * cross u w := by
  rw [frame_det_eq]
  simp only [cross, linF_apply0, linF_apply1]
  ring

/-- The cross product is linear in its first argument: scaling u by the real scalar k scales cross u w by k. No hypothesis on k, u or w is needed. -/
theorem cross_smul_left (k : ℝ) (u w : P) : cross (k • u) w = k * cross u w := by
  simp [cross]
  ring

/-- The identification of a plane vector v : P with a complex number, using its coordinates: the real part is the 0-coordinate and the imaginary part is the 1-coordinate. -/
def zc (v : P) : ℂ := ⟨v.ofLp 0, v.ofLp 1⟩

/-- A nonzero vector v maps under zc to a nonzero complex number. Contrapositively, if both coordinates of v vanished then v would be 0. -/
theorem zc_ne {v : P} (hv : v ≠ 0) : zc v ≠ 0 := by
  intro h
  apply hv
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [zc, Complex.zero_re, Complex.zero_im] at h0 h1
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- In complex coordinates, linF F v is F.scale times the product of the first column of F.R, as the complex number <F.R 0 0, F.R 1 0>, with <v.ofLp 0, F.R.det * v.ofLp 1>. The second factor folds in the second column of F.R via frame_col2, so the determinant records the orientation (rotation versus reflection). -/
theorem zc_linF (F : Frame) (v : P) :
    zc (linF F v) = (F.scale : ℂ) * (⟨F.R 0 0, F.R 1 0⟩ * ⟨v.ofLp 0, F.R.det * v.ofLp 1⟩) := by
  obtain ⟨h1, h2⟩ := frame_col2 F
  apply Complex.ext
  · simp only [zc, linF_apply0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im]
    rw [h1]
    ring
  · simp only [zc, linF_apply1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im]
    rw [h2]
    ring

/-- Clockwise angles are kept by a rotation and reversed by a reflection (points other than the
centre: `argAt c c = 0` is a convention). -/
theorem frame_cw (F : Frame) (c a b : P) (ha : a ≠ c) (hb : b ≠ c) :
    cw (F.toLocal c) (F.toLocal a) (F.toLocal b) =
      if 0 < F.R.det then cw c a b else cw c b a := by
  set u : ℂ := ⟨F.R 0 0, F.R 1 0⟩ with hu_def
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [hu_def, Complex.zero_re, Complex.zero_im] at h0 h1
    have := (frame_orth F).1
    rw [h0, h1] at this
    norm_num at this
  unfold cw
  rcases frame_det F with hd | hd
  · have key : ∀ y, y ≠ c → ((argAt (F.toLocal c) (F.toLocal y) : ℝ) : Real.Angle) =
        (Complex.arg u : Real.Angle) + (argAt c y : Real.Angle) := by
      intro y hy
      have hz : zc (y - c) ≠ 0 := zc_ne (sub_ne_zero.2 hy)
      have e : zc (linF F (y - c)) = (F.scale : ℂ) * (u * zc (y - c)) := by
        rw [zc_linF, hd, one_mul]
        rfl
      show ((Complex.arg (zc (F.toLocal y - F.toLocal c)) : ℝ) : Real.Angle) =
        _ + ((Complex.arg (zc (y - c)) : ℝ) : Real.Angle)
      rw [toLocal_sub', e, Complex.arg_real_mul _ F.scale_pos, Complex.arg_mul_coe_angle hu hz]
    simp only [hd, zero_lt_one, ↓reduceIte]
    rw [toIcoMod_eq_toIcoMod]
    have h : ((argAt c a - argAt c b : ℝ) : Real.Angle) =
        ((argAt (F.toLocal c) (F.toLocal a) - argAt (F.toLocal c) (F.toLocal b) : ℝ) :
          Real.Angle) := by
      rw [Real.Angle.coe_sub, Real.Angle.coe_sub, key a ha, key b hb]
      abel
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    exact ⟨k, by rw [hk, zsmul_eq_mul]; ring⟩
  · have key : ∀ y, y ≠ c → ((argAt (F.toLocal c) (F.toLocal y) : ℝ) : Real.Angle) =
        (Complex.arg u : Real.Angle) - (argAt c y : Real.Angle) := by
      intro y hy
      have hz : zc (y - c) ≠ 0 := zc_ne (sub_ne_zero.2 hy)
      have hz' : (starRingEnd ℂ) (zc (y - c)) ≠ 0 := (map_ne_zero _).2 hz
      have e : zc (linF F (y - c)) = (F.scale : ℂ) * (u * (starRingEnd ℂ) (zc (y - c))) := by
        rw [zc_linF, hd]
        congr 2
        apply Complex.ext <;> simp [zc]
      show ((Complex.arg (zc (F.toLocal y - F.toLocal c)) : ℝ) : Real.Angle) =
        _ - ((Complex.arg (zc (y - c)) : ℝ) : Real.Angle)
      rw [toLocal_sub', e, Complex.arg_real_mul _ F.scale_pos, Complex.arg_mul_coe_angle hu hz',
        Complex.arg_conj_coe_angle, ← sub_eq_add_neg]
    simp only [hd, show ¬ (0 : ℝ) < -1 by norm_num, ↓reduceIte]
    rw [toIcoMod_eq_toIcoMod]
    have h : ((argAt c b - argAt c a : ℝ) : Real.Angle) =
        ((argAt (F.toLocal c) (F.toLocal a) - argAt (F.toLocal c) (F.toLocal b) : ℝ) :
          Real.Angle) := by
      rw [Real.Angle.coe_sub, Real.Angle.coe_sub, key a ha, key b hb]
      abel
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    exact ⟨k, by rw [hk, zsmul_eq_mul]; ring⟩

/-! ## The radius is positive -/

/-- Two distinct points force a positive radius. -/
theorem radius_pos {S : Finset P} {x y : P} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    0 < radius S := by
  have h := isSED_center ⟨x, hx⟩
  have h1 := h.1 x hx
  have h2 := h.1 y hy
  have h3 := dist_pos.2 hxy
  have h4 := dist_triangle_right x y (center S)
  linarith

/-! ## The basic predicates are similarity-invariant -/

theorem onSEC_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    OnSEC (S.image F.toLocal) (F.toLocal x) ↔ OnSEC S x := by
  simp only [OnSEC]
  rw [center_frame F hS, radius_frame F hS, frame_dist]
  exact mul_right_inj' F.scale_pos.ne'

theorem inSED3_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    InSED3 (S.image F.toLocal) (F.toLocal x) ↔ InSED3 S x := by
  simp only [InSED3]
  rw [center_frame F hS, radius_frame F hS, frame_dist, mul_div_assoc]
  exact ⟨fun h => le_of_mul_le_mul_left h F.scale_pos,
    fun h => mul_le_mul_of_nonneg_left h F.scale_pos.le⟩

theorem inInt3_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    InInt3 (S.image F.toLocal) (F.toLocal x) ↔ InInt3 S x := by
  simp only [InInt3]
  rw [center_frame F hS, radius_frame F hS, frame_dist, mul_div_assoc]
  exact ⟨fun h => lt_of_mul_lt_mul_left h F.scale_pos.le,
    fun h => mul_lt_mul_of_pos_left h F.scale_pos⟩

theorem onSEC3_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    OnSEC3 (S.image F.toLocal) (F.toLocal x) ↔ OnSEC3 S x := by
  simp only [OnSEC3]
  rw [center_frame F hS, radius_frame F hS, frame_dist, mul_div_assoc]
  exact mul_right_inj' F.scale_pos.ne'

theorem theta_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (a b : P) :
    theta (S.image F.toLocal) (F.toLocal a) (F.toLocal b) = theta S a b := by
  simp only [theta]
  rw [center_frame F hS, frame_angle]

theorem foot_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    foot (S.image F.toLocal) (F.toLocal x) = F.toLocal (foot S x) := by
  simp only [foot]
  rw [center_frame F hS, radius_frame F hS, frame_dist, mul_div_mul_left _ _ F.scale_pos.ne',
    frame_lineMap]

theorem antiFoot_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    antiFoot (S.image F.toLocal) (F.toLocal x) = F.toLocal (antiFoot S x) := by
  simp only [antiFoot]
  rw [center_frame F hS, radius_frame F hS, frame_dist, mul_div_assoc F.scale (radius S) 3,
    mul_div_mul_left _ _ F.scale_pos.ne', frame_lineMap]

theorem antipode_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    antipode (S.image F.toLocal) (F.toLocal x) = F.toLocal (antipode S x) := by
  simp only [antipode]
  have e : ∀ a b : P, a - (b - a) = a + (-1 : ℝ) • (b - a) := by intros; module
  rw [center_frame F hS, e, e, frame_lineMap]

theorem extPts_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    extPts (S.image F.toLocal) = (extPts S).image F.toLocal := by
  ext y
  simp only [extPts, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, ⟨hx, (onSEC_frame F hS x).1 h⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (onSEC_frame F hS x).2 h⟩

theorem intPts_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    intPts (S.image F.toLocal) = (intPts S).image F.toLocal := by
  ext y
  simp only [intPts, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, ⟨hx, fun h' => h ((onSEC_frame F hS x).2 h')⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, fun h' => h ((onSEC_frame F hS x).1 h')⟩

theorem coRadialWith_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x y : P) :
    CoRadialWith (S.image F.toLocal) (F.toLocal x) (F.toLocal y) ↔ CoRadialWith S x y := by
  simp only [CoRadialWith]
  rw [center_frame F hS, frame_sameRay, (frame_injective F).ne_iff]

theorem isCoRadialPt_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    IsCoRadialPt (S.image F.toLocal) (F.toLocal x) ↔ IsCoRadialPt S x := by
  simp only [IsCoRadialPt]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨z, hz, (coRadialWith_frame F hS x z).1 h⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ hz, (coRadialWith_frame F hS x z).2 h⟩

theorem isCoRadial_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    IsCoRadial (S.image F.toLocal) ↔ IsCoRadial S := by
  simp only [IsCoRadial]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨z, hz, (isCoRadialPt_frame F hS z).1 h⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ hz, (isCoRadialPt_frame F hS z).2 h⟩

theorem isCentral_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    IsCentral (S.image F.toLocal) ↔ IsCentral S := by
  simp only [IsCentral]
  rw [center_frame F hS]
  exact (frame_injective F).mem_finset_image

/-- A principal direction `v` becomes `det R • (F v - F 0)` (a reflection flips the side). -/
theorem isPrincipalDir_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (v : P) :
    IsPrincipalDir (S.image F.toLocal) (F.R.det • (F.toLocal v - F.toLocal 0)) ↔
      IsPrincipalDir S v := by
  simp only [IsPrincipalDir]
  rw [center_frame F hS, toLocal_sub', sub_zero]
  have hd : F.R.det ≠ 0 := by rcases frame_det F with h | h <;> rw [h] <;> norm_num
  have hsq : 0 < F.scale ^ 2 := by have := F.scale_pos; positivity
  have key : ∀ x, cross (F.R.det • linF F v) (F.toLocal x - F.toLocal (center S)) =
      F.scale ^ 2 * cross v (x - center S) := by
    intro x
    rw [toLocal_sub', cross_smul_left, cross_linF, ← mul_assoc, ← mul_assoc, det_sq, one_mul]
  apply and_congr
  · rw [Ne, smul_eq_zero, not_or, map_eq_zero_iff (linF F) (linF_injective F)]
    exact ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
  · constructor
    · intro h x hx
      have := h _ (Finset.mem_image_of_mem _ hx)
      rw [key] at this
      by_contra h'
      have := mul_pos hsq (not_le.1 h')
      linarith
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [key]
      exact mul_nonpos_of_nonneg_of_nonpos hsq.le (h x hx)

theorem isHalfDisk_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    IsHalfDisk (S.image F.toLocal) ↔ IsHalfDisk S := by
  simp only [IsHalfDisk]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨F.toGlobal (F.R.det • w + F.toLocal 0), (isPrincipalDir_frame F hS _).1 ?_⟩
    rwa [Frame.toLocal_toGlobal, add_sub_cancel_right, smul_smul, det_sq, one_smul]
  · rintro ⟨v, hv⟩
    exact ⟨_, (isPrincipalDir_frame F hS v).2 hv⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
