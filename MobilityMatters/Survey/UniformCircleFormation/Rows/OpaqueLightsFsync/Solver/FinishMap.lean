module

public import MobilityMatters.Survey.UniformCircleFormation.Models.OpaqueLightsFsync
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-!
# UCF opaque lights FSYNC (hub task #1884 split): the finishing map

Stub.  The similarity-equivariant map `F` of the finishing round of the solver (design note of
#1884, part 2/2): from a convex-independent configuration of at least three robots, radial
projection onto the smallest enclosing circle followed by the zero-mean-displacement assignment to
a regular n-gon.  Replaces the Cycles 1-5 of [Feletti2018Opaque] sect. 4.1-4.5 pp. 324-329.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- The plane as the complex line. -/
noncomputable abbrev fmE : ℂ ≃ₗᵢ[ℝ] P := Complex.orthonormalBasisOneI.repr

/-- The orientation-preserving similarity `z ↦ a z + b` of `ℂ`. -/
def fmAff (a b : ℂ) (z : ℂ) : ℂ := a * z + b

/-- Complex conjugation (the reflection in the real axis). -/
noncomputable def fmConj (z : ℂ) : ℂ := (starRingEnd ℂ) z

/-- The centroid of a finite set. -/
noncomputable def fmCentre (S : Finset ℂ) : ℂ := ((S.card : ℂ))⁻¹ * ∑ y ∈ S, y

/-- The unit direction of `y` seen from the centroid. -/
noncomputable def fmDir (S : Finset ℂ) (y : ℂ) : ℂ :=
  (y - fmCentre S) / ((‖y - fmCentre S‖ : ℝ) : ℂ)

/-- The centroid is not a point and the radial projection is injective. -/
def fmGood (S : Finset ℂ) : Prop := fmCentre S ∉ S ∧ Set.InjOn (fmDir S) (S : Set ℂ)

/-- The radius: the sum of the distances to the centroid. -/
noncomputable def fmRad (S : Finset ℂ) : ℝ := ∑ y ∈ S, ‖y - fmCentre S‖

/-- The argument of `q`, read in `[0, 2π)`. -/
noncomputable def fmAng (q : ℂ) : ℝ :=
  if 0 ≤ Complex.arg q then Complex.arg q else Complex.arg q + 2 * Real.pi

/-- The counter-clockwise angle from the direction of `x` to that of `y`. -/
noncomputable def fmDelta (S : Finset ℂ) (x y : ℂ) : ℝ :=
  fmAng ((y - fmCentre S) / (x - fmCentre S))

/-- The rotation of the robot `x`: the mean angle minus the mean angle of a regular polygon. -/
noncomputable def fmShift (S : Finset ℂ) (x : ℂ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ y ∈ S, fmDelta S x y - Real.pi * ((S.card : ℝ) - 1) / S.card

open Classical in
/-- The finishing map in complex coordinates (hub task #1885).  For a set `S` whose centroid `O`
is not a point of `S` and sees no two points of `S` on one ray (`fmGood`), the robot at `x ∈ S`
goes to `O + R e^{i c_x} (x - O)/|x - O|`, where `R` is the sum of the distances to `O` and `c_x`
is the mean of the counter-clockwise angles `δ_x(y) ∈ [0, 2π)` from `x` to the robots `y`, minus
`π (n - 1)/n`; otherwise it stays.  `c_x` satisfies the shift identity
`c_y = c_x - δ_x(y) + 2π rank_x(y)/n` (`fmShift_shift`) and the reflection identity
`c' = -c` (`fmShift_conj`).

| source | Lean | status |
|---|---|---|
| design note of #1884 part 2/2 (finishing map replacing Cycles 1-5 of [Feletti2018Opaque] sect. 4.1-4.5) | `finish_exists` | PROVED (centroid and sum of radii as the canonical centre/radius; the brief allows any similarity-equivariant choice) |
| equivariance under every `Frame` (rotations, reflections, any scale and origin) | `fm_frame`, `fmG_aff`, `fmG_conj` | PROVED |
| centroid of a convex-independent set lies on no segment from it to a robot | `fm_core`, `fm_good_of` | PROVED |
| one robot per vertex of a regular n-gon | `fm_regular` | PROVED | -/
noncomputable def fmG (S : Finset ℂ) (x : ℂ) : ℂ :=
  if fmGood S ∧ x ∈ S then
    fmCentre S + (fmRad S : ℂ) * Complex.exp ((fmShift S x : ℂ) * Complex.I) * fmDir S x
  else x


/-- The angle `fmAng q` lies in `[0, 2 * Real.pi)`: `Complex.arg q` lies in `(-Real.pi, Real.pi]`, and `fmAng` adds `2 * Real.pi` exactly when the argument is negative. -/
theorem fmAng_bounds (q : ℂ) : 0 ≤ fmAng q ∧ fmAng q < 2 * Real.pi := by
  have h1 := Complex.neg_pi_lt_arg q
  have h2 := Complex.arg_le_pi q
  have hp := Real.pi_pos
  unfold fmAng
  split_ifs with h <;> constructor <;> linarith

/-- For `q ≠ 0`, `Complex.exp ((fmAng q : ℂ) * Complex.I)` is the unit complex number `q / ‖q‖` in the direction of `q`; shifting `Complex.arg q` by `2 * Real.pi` does not change the exponential. -/
theorem fmAng_exp (q : ℂ) (hq : q ≠ 0) :
    Complex.exp ((fmAng q : ℂ) * Complex.I) = q / ((‖q‖ : ℝ) : ℂ) := by
  have hn : ((‖q‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hq).ne'
  have key : Complex.exp ((Complex.arg q : ℂ) * Complex.I) = q / ((‖q‖ : ℝ) : ℂ) := by
    rw [eq_div_iff hn, mul_comm]; exact Complex.norm_mul_exp_arg_mul_I q
  unfold fmAng
  split_ifs
  · exact key
  · rw [← key, show ((Complex.arg q + 2 * Real.pi : ℝ) : ℂ) * Complex.I
        = (Complex.arg q : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Angles in `[0, 2 * Real.pi)` are determined by their exponentials: if `α` and `β` both lie in that range and `Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I)`, then `α = β`. -/
theorem fmAng_unique {α β : ℝ} (hα : 0 ≤ α ∧ α < 2 * Real.pi) (hβ : 0 ≤ β ∧ β < 2 * Real.pi)
    (h : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I)) : α = β := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hk' : (α : ℂ) = β + k * (2 * Real.pi) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hk]; ring
  have hk'' : α = β + k * (2 * Real.pi) := by exact_mod_cast hk'
  have hp := Real.pi_pos
  have h1 : (k : ℝ) < 1 := by
    by_contra hc; nlinarith [not_lt.1 hc]
  have h2 : (-1 : ℝ) < k := by
    by_contra hc; nlinarith [not_lt.1 hc]
  have h1' : k < 1 := by exact_mod_cast h1
  have h2' : -1 < k := by exact_mod_cast h2
  have : k = 0 := by omega
  rw [hk'', this]; simp

/-- The reference direction `1` has angle `0`, since `Complex.arg 1 = 0`. -/
theorem fmAng_one : fmAng 1 = 0 := by simp [fmAng]

/-- Conjugation reverses the counter-clockwise angle: for `q` with `Complex.arg q ≠ 0`, the angle of `(starRingEnd ℂ) q` is `2 * Real.pi - fmAng q`. The hypothesis excludes the positive-real case, where both angles are `0` rather than summing to `2 * Real.pi`. -/
theorem fmAng_conj (q : ℂ) (h0 : Complex.arg q ≠ 0) :
    fmAng ((starRingEnd ℂ) q) = 2 * Real.pi - fmAng q := by
  have hp := Real.pi_pos
  unfold fmAng
  rw [Complex.arg_conj]
  by_cases hπ : Complex.arg q = Real.pi
  · simp only [hπ, ite_true, ite_eq_left hp.le]; ring
  · rw [ite_eq_right hπ]
    rcases lt_or_gt_of_ne h0 with h | h <;> split_ifs <;> linarith


/-- If `y ≠ fmCentre S`, then `fmDir S y ≠ 0`: the numerator `y - fmCentre S` is nonzero, and the denominator is its nonzero norm. -/
theorem fmDir_ne (S : Finset ℂ) {y : ℂ} (hy : y ≠ fmCentre S) : fmDir S y ≠ 0 := by
  have h : y - fmCentre S ≠ 0 := sub_ne_zero.2 hy
  have hn : ((‖y - fmCentre S‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h).ne'
  exact div_ne_zero h hn

/-- If `y ≠ fmCentre S`, then `fmDir S y` has norm `1`: it is the displacement `y - fmCentre S` divided by its own norm. -/
theorem fmDir_norm (S : Finset ℂ) {y : ℂ} (hy : y ≠ fmCentre S) : ‖fmDir S y‖ = 1 := by
  have h : y - fmCentre S ≠ 0 := sub_ne_zero.2 hy
  have hn : ‖y - fmCentre S‖ ≠ 0 := (norm_pos_iff.2 h).ne'
  rw [fmDir, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn]

/-- If `x` and `y` both differ from `fmCentre S`, then the exponential of `fmDelta S x y` is the quotient of the unit directions `fmDir S y / fmDir S x`; `fmDelta S x y` is `fmAng` of the quotient `(y - fmCentre S) / (x - fmCentre S)`. -/
theorem fmDelta_exp (S : Finset ℂ) {x y : ℂ} (hx : x ≠ fmCentre S) (hy : y ≠ fmCentre S) :
    Complex.exp ((fmDelta S x y : ℂ) * Complex.I) = fmDir S y / fmDir S x := by
  have hx' : x - fmCentre S ≠ 0 := sub_ne_zero.2 hx
  have hy' : y - fmCentre S ≠ 0 := sub_ne_zero.2 hy
  have hxn : ((‖x - fmCentre S‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hx').ne'
  have hyn : ((‖y - fmCentre S‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hy').ne'
  rw [fmDelta, fmAng_exp _ (div_ne_zero hy' hx'), norm_div, fmDir, fmDir]
  push_cast
  field_simp

/-- If `x ≠ fmCentre S`, the counter-clockwise angle from `x` to itself is `0`: the quotient `(x - fmCentre S) / (x - fmCentre S)` is `1`. -/
theorem fmDelta_self (S : Finset ℂ) {x : ℂ} (hx : x ≠ fmCentre S) : fmDelta S x x = 0 := by
  rw [fmDelta, div_self (sub_ne_zero.2 hx), fmAng_one]

/-- Under `fmGood S`, the angle from a fixed `x ∈ S` distinguishes the points of `S`: if `x, y, z ∈ S` and `fmDelta S x y = fmDelta S x z`, then `y = z`. The first part of `fmGood` keeps every point of `S` off the centroid, and the second part gives injectivity of `fmDir S` on `S`. -/
theorem fmDelta_inj (S : Finset ℂ) (hS : fmGood S) {x y z : ℂ} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (h : fmDelta S x y = fmDelta S x z) : y = z := by
  have hxO : x ≠ fmCentre S := fun e => hS.1 (e ▸ hx)
  have hyO : y ≠ fmCentre S := fun e => hS.1 (e ▸ hy)
  have hzO : z ≠ fmCentre S := fun e => hS.1 (e ▸ hz)
  have e1 := fmDelta_exp S hxO hyO
  have e2 := fmDelta_exp S hxO hzO
  rw [h, e2] at e1
  have hd := fmDir_ne S hxO
  have : fmDir S y = fmDir S z := by
    have := congrArg (· * fmDir S x) e1
    simpa [div_mul_cancel₀ _ hd] using this.symm
  exact hS.2 hy hz this


/-- For `a ≠ 0`, the similarity `fmAff a b`, namely `z ↦ a * z + b`, is injective: equal images give equal values after cancelling the translation, and `a ≠ 0` allows cancelling the multiplication by `a`. -/
theorem fmAff_inj {a : ℂ} (b : ℂ) (ha : a ≠ 0) : Function.Injective (fmAff a b) := by
  intro u v h
  simp only [fmAff, add_left_inj] at h
  exact mul_left_cancel₀ ha h

/-- For nonempty `S` and `a ≠ 0`, the centroid is equivariant under the similarity `fmAff a b`: `fmCentre (S.image (fmAff a b)) = fmAff a b (fmCentre S)`. Nonemptiness makes the cardinality nonzero for the centroid average, and `a ≠ 0` makes `fmAff a b` injective, so the image has the same cardinality and its sum is the image sum. -/
theorem fmCentre_aff {S : Finset ℂ} (hS : S.Nonempty) {a : ℂ} (b : ℂ) (ha : a ≠ 0) :
    fmCentre (S.image (fmAff a b)) = fmAff a b (fmCentre S) := by
  have hc : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [fmCentre, fmCentre, Finset.card_image_of_injective _ (fmAff_inj b ha),
    Finset.sum_image (fun u _ v _ h => fmAff_inj b ha h)]
  simp only [fmAff, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  rw [Finset.mul_sum]

/-- The similarity `fmAff a b`, namely `z ↦ a * z + b`, scales differences by `a` and cancels the translation `b`: for all `a b y O : ℂ`, `fmAff a b y - fmAff a b O = a * (y - O)`. -/
theorem fmSub_aff (a b y O : ℂ) : fmAff a b y - fmAff a b O = a * (y - O) := by
  simp only [fmAff]; ring

/-- The unit direction `fmDir` is equivariant under the similarity `fmAff a b`: if `S` is nonempty (`hS`) and `a ≠ 0` (`ha`), then the direction of `fmAff a b y` seen from the centroid of `S.image (fmAff a b)` is the unit direction `a / ((‖a‖ : ℝ) : ℂ)` times the direction `fmDir S y` of `y` seen from `fmCentre S`. The factor `a / ‖a‖` records the rotation (and conjugation-free scaling) contributed by `a`. -/
theorem fmDir_aff {S : Finset ℂ} (hS : S.Nonempty) {a : ℂ} (b : ℂ) (ha : a ≠ 0) (y : ℂ) :
    fmDir (S.image (fmAff a b)) (fmAff a b y) = (a / ((‖a‖ : ℝ) : ℂ)) * fmDir S y := by
  rw [fmDir, fmDir, fmCentre_aff hS b ha, fmSub_aff, norm_mul]
  push_cast
  rw [mul_div_mul_comm]

/-- The counter-clockwise angle `fmDelta` is invariant under the similarity `fmAff a b`: if `S` is nonempty (`hS`) and `a ≠ 0` (`ha`), then `fmDelta (S.image (fmAff a b)) (fmAff a b x) (fmAff a b y) = fmDelta S x y`, since the common factor `a` cancels in the quotient of the two displacements from the centroid. -/
theorem fmDelta_aff {S : Finset ℂ} (hS : S.Nonempty) {a : ℂ} (b : ℂ) (ha : a ≠ 0) (x y : ℂ) :
    fmDelta (S.image (fmAff a b)) (fmAff a b x) (fmAff a b y) = fmDelta S x y := by
  rw [fmDelta, fmDelta, fmCentre_aff hS b ha, fmSub_aff, fmSub_aff, mul_div_mul_left _ _ ha]

/-- The rotation `fmShift` is invariant under the similarity `fmAff a b`: if `S` is nonempty (`hS`) and `a ≠ 0` (`ha`), then `fmShift (S.image (fmAff a b)) (fmAff a b x) = fmShift S x`, because every `fmDelta` in its mean is invariant and the image has the same cardinality as `S`. -/
theorem fmShift_aff {S : Finset ℂ} (hS : S.Nonempty) {a : ℂ} (b : ℂ) (ha : a ≠ 0) (x : ℂ) :
    fmShift (S.image (fmAff a b)) (fmAff a b x) = fmShift S x := by
  rw [fmShift, fmShift, Finset.card_image_of_injective _ (fmAff_inj b ha),
    Finset.sum_image (fun u _ v _ h => fmAff_inj b ha h)]
  simp only [fmDelta_aff hS b ha]

/-- The radius `fmRad`, the sum of the distances to the centroid, scales by `‖a‖` under the similarity `fmAff a b`: if `S` is nonempty (`hS`) and `a ≠ 0` (`ha`), then `fmRad (S.image (fmAff a b)) = ‖a‖ * fmRad S`, since each distance from the image centroid is `‖a‖` times the corresponding distance from `fmCentre S`. -/
theorem fmRad_aff {S : Finset ℂ} (hS : S.Nonempty) {a : ℂ} (b : ℂ) (ha : a ≠ 0) :
    fmRad (S.image (fmAff a b)) = ‖a‖ * fmRad S := by
  rw [fmRad, fmRad, Finset.sum_image (fun u _ v _ h => fmAff_inj b ha h), Finset.mul_sum,
    fmCentre_aff hS b ha]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [fmSub_aff, norm_mul]

/-- The goodness predicate `fmGood` is preserved under the similarity `fmAff a b` when `a ≠ 0` (`ha`): if `fmGood S` (`hG`, i.e. `fmCentre S ∉ S` and `fmDir S` is injective on `S`), then `fmGood (S.image (fmAff a b))`, with the image centroid not in the image and `fmDir` injective on the image. -/
theorem fmGood_aff {S : Finset ℂ} {a : ℂ} (b : ℂ) (ha : a ≠ 0) (hG : fmGood S) :
    fmGood (S.image (fmAff a b)) := by
  rcases S.eq_empty_or_nonempty with h | hS
  · subst h; simp [fmGood]
  refine ⟨?_, ?_⟩
  · rw [fmCentre_aff hS b ha, (fmAff_inj b ha).mem_finset_image]
    exact hG.1
  · intro y' hy' z' hz' h
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy' hz'
    obtain ⟨y, hy, rfl⟩ := hy'
    obtain ⟨z, hz, rfl⟩ := hz'
    rw [fmDir_aff hS b ha, fmDir_aff hS b ha] at h
    have hk : a / ((‖a‖ : ℝ) : ℂ) ≠ 0 :=
      div_ne_zero ha (by exact_mod_cast (norm_pos_iff.2 ha).ne')
    rw [hG.2 hy hz (mul_left_cancel₀ hk h)]

/-- The similarity `fmAff a⁻¹ (-(a⁻¹ * b))` is the inverse of `fmAff a b` when `a ≠ 0` (`ha`): for every `z : ℂ`, `fmAff a⁻¹ (-(a⁻¹ * b)) (fmAff a b z) = z`. -/
theorem fmAff_inv (a b : ℂ) (ha : a ≠ 0) (z : ℂ) : fmAff a⁻¹ (-(a⁻¹ * b)) (fmAff a b z) = z := by
  simp only [fmAff]; field_simp; ring

/-- The finishing map `fmG` is equivariant under the similarity `fmAff a b` when `a ≠ 0` (`ha`): for every `x : ℂ`, `fmG (S.image (fmAff a b)) (fmAff a b x) = fmAff a b (fmG S x)`. In the good case this combines equivariance of the centroid, radius, shift and direction; otherwise both sides leave the point fixed. -/
theorem fmG_aff (S : Finset ℂ) {a : ℂ} (b : ℂ) (ha : a ≠ 0) (x : ℂ) :
    fmG (S.image (fmAff a b)) (fmAff a b x) = fmAff a b (fmG S x) := by
  by_cases h : fmGood S ∧ x ∈ S
  · have hS : S.Nonempty := ⟨x, h.2⟩
    have h' : fmGood (S.image (fmAff a b)) ∧ fmAff a b x ∈ S.image (fmAff a b) :=
      ⟨fmGood_aff b ha h.1, Finset.mem_image_of_mem _ h.2⟩
    rw [fmG, ite_eq_left h', fmG, ite_eq_left h, fmCentre_aff hS b ha, fmRad_aff hS b ha,
      fmShift_aff hS b ha, fmDir_aff hS b ha]
    have hn : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 ha).ne'
    simp only [fmAff]
    push_cast
    field_simp
    ring
  · have h' : ¬ (fmGood (S.image (fmAff a b)) ∧ fmAff a b x ∈ S.image (fmAff a b)) := by
      rintro ⟨hg, hm⟩
      apply h
      refine ⟨?_, (fmAff_inj b ha).mem_finset_image.1 hm⟩
      have := fmGood_aff (-(a⁻¹ * b)) (inv_ne_zero ha) hg
      rwa [Finset.image_image, show fmAff a⁻¹ (-(a⁻¹ * b)) ∘ fmAff a b = id from
        funext (fmAff_inv a b ha), Finset.image_id] at this
    rw [fmG, ite_eq_right h', fmG, ite_eq_right h]


/-- Complex conjugation `fmConj` is injective: distinct complex numbers have distinct conjugates, since conjugating twice returns the original number. -/
theorem fmConj_inj : Function.Injective fmConj := by
  intro u v h
  have := congrArg (starRingEnd ℂ) h
  simpa [fmConj] using this

/-- Conjugating twice is the identity: for every `z : ℂ`, `fmConj (fmConj z) = z`. -/
theorem fmConj_conj (z : ℂ) : fmConj (fmConj z) = z := by simp [fmConj]

/-- The centroid is equivariant under conjugation: for every finite set `S`, `fmCentre (S.image fmConj) = fmConj (fmCentre S)`, since conjugation commutes with the sum and with division by the cardinality. -/
theorem fmCentre_conj (S : Finset ℂ) : fmCentre (S.image fmConj) = fmConj (fmCentre S) := by
  rw [fmCentre, fmCentre, Finset.card_image_of_injective _ fmConj_inj,
    Finset.sum_image (fun u _ v _ h => fmConj_inj h)]
  simp only [fmConj, map_mul, map_inv₀, map_natCast, map_sum]

/-- The unit direction `fmDir` is equivariant under conjugation: for every finite set `S` and every `y : ℂ`, `fmDir (S.image fmConj) (fmConj y) = fmConj (fmDir S y)`, since the displacement from the (conjugated) centroid is conjugated and the norm is unchanged by conjugation. -/
theorem fmDir_conj (S : Finset ℂ) (y : ℂ) :
    fmDir (S.image fmConj) (fmConj y) = fmConj (fmDir S y) := by
  rw [fmDir, fmDir, fmCentre_conj]
  simp only [fmConj]
  rw [← map_sub, Complex.norm_conj, map_div₀, Complex.conj_ofReal]

theorem fmRad_conj (S : Finset ℂ) : fmRad (S.image fmConj) = fmRad S := by
  rw [fmRad, fmRad, Finset.sum_image (fun u _ v _ h => fmConj_inj h), fmCentre_conj]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [fmConj]
  rw [← map_sub, Complex.norm_conj]

theorem fmGood_conj {S : Finset ℂ} (hG : fmGood S) : fmGood (S.image fmConj) := by
  refine ⟨?_, ?_⟩
  · rw [fmCentre_conj, fmConj_inj.mem_finset_image]
    exact hG.1
  · intro y' hy' z' hz' h
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy' hz'
    obtain ⟨y, hy, rfl⟩ := hy'
    obtain ⟨z, hz, rfl⟩ := hz'
    rw [fmDir_conj, fmDir_conj] at h
    rw [hG.2 hy hz (fmConj_inj h)]

theorem fmShift_conj {S : Finset ℂ} (hG : fmGood S) {x : ℂ} (hx : x ∈ S) :
    fmShift (S.image fmConj) (fmConj x) = - fmShift S x := by
  have hxO : x ≠ fmCentre S := fun e => hG.1 (e ▸ hx)
  have hpt : ∀ y ∈ S, fmDelta (S.image fmConj) (fmConj x) (fmConj y)
      = (2 * Real.pi - if y = x then 2 * Real.pi else 0) - fmDelta S x y := by
    intro y hy
    have hyO : y ≠ fmCentre S := fun e => hG.1 (e ▸ hy)
    have e : fmDelta (S.image fmConj) (fmConj x) (fmConj y)
        = fmAng ((starRingEnd ℂ) ((y - fmCentre S) / (x - fmCentre S))) := by
      rw [fmDelta, fmCentre_conj]; simp only [fmConj]; rw [← map_sub, ← map_sub, map_div₀]
    rw [e]
    by_cases hyx : y = x
    · subst hyx
      rw [div_self (sub_ne_zero.2 hxO), map_one, fmAng_one, fmDelta_self S hxO, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hyx, fmAng_conj, ← fmDelta]
      · ring
      · intro h0
        apply hyx
        apply fmDelta_inj S hG hx hy hx
        rw [fmDelta_self S hxO, fmDelta, fmAng, ite_eq_left h0.ge, h0]
  rw [fmShift, fmShift, Finset.card_image_of_injective _ fmConj_inj,
    Finset.sum_image (fun u _ v _ h => fmConj_inj h), Finset.sum_congr rfl hpt,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' S x, ite_eq_left hx,
    Finset.sum_const, nsmul_eq_mul]
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨x, hx⟩).ne'
  field_simp
  ring

theorem fmG_conj (S : Finset ℂ) (x : ℂ) :
    fmG (S.image fmConj) (fmConj x) = fmConj (fmG S x) := by
  by_cases h : fmGood S ∧ x ∈ S
  · have h' : fmGood (S.image fmConj) ∧ fmConj x ∈ S.image fmConj :=
      ⟨fmGood_conj h.1, Finset.mem_image_of_mem _ h.2⟩
    rw [fmG, ite_eq_left h', fmG, ite_eq_left h, fmCentre_conj, fmRad_conj, fmShift_conj h.1 h.2,
      fmDir_conj]
    simp only [fmConj, map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I]
    push_cast
    ring_nf
  · have h' : ¬ (fmGood (S.image fmConj) ∧ fmConj x ∈ S.image fmConj) := by
      rintro ⟨hg, hm⟩
      apply h
      refine ⟨?_, fmConj_inj.mem_finset_image.1 hm⟩
      have := fmGood_conj hg
      rwa [Finset.image_image, show fmConj ∘ fmConj = id from funext fmConj_conj,
        Finset.image_id] at this
    rw [fmG, ite_eq_right h', fmG, ite_eq_right h]


theorem fm_frame (f : Frame) : ∃ a b : ℂ, a ≠ 0 ∧
    ((∀ x, fmE.symm (f.toLocal x) = fmAff a b (fmE.symm x)) ∨
      (∀ x, fmE.symm (f.toLocal x) = fmAff a b (fmConj (fmE.symm x)))) := by
  have eq := f.orthogonal
  have e00 := congrFun (congrFun eq 0) 0
  have e01 := congrFun (congrFun eq 0) 1
  have e11 := congrFun (congrFun eq 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = f.R 0 0 * f.R 1 1 - f.R 0 1 * f.R 1 0 := ⟨_, rfl⟩
  have h1 : f.R 1 1 = d * f.R 0 0 := by
    rw [hd]; linear_combination (-(f.R 1 1)) * e00 + f.R 1 0 * e01
  have h2 : f.R 0 1 = -(d * f.R 1 0) := by
    rw [hd]; linear_combination f.R 0 0 * e01 - f.R 0 1 * e00
  rw [h1, h2] at e11
  have hsq : (d - 1) * (d + 1) = 0 := by linear_combination e11 - d ^ 2 * e00
  have hsc := f.scale_pos
  have hpq : ((f.R 0 0 : ℂ) + (f.R 1 0 : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    rw [hre, him] at e00
    norm_num at e00
  have ha : ((f.scale : ℂ) * ((f.R 0 0 : ℂ) + (f.R 1 0 : ℂ) * Complex.I)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hsc.ne') hpq
  rcases mul_eq_zero.1 hsq with hd1 | hd1
  · have hd1' : d = 1 := by linarith
    refine ⟨_, -(((f.scale : ℂ) * ((f.R 0 0 : ℂ) + (f.R 1 0 : ℂ) * Complex.I)) *
      fmE.symm f.origin), ha, Or.inl fun x => ?_⟩
    apply Complex.ext <;>
      simp [Frame.toLocal, fmAff, h1, h2, hd1'] <;>
      ring
  · have hd1' : d = -1 := by linarith
    refine ⟨_, -(((f.scale : ℂ) * ((f.R 0 0 : ℂ) + (f.R 1 0 : ℂ) * Complex.I)) *
      fmConj (fmE.symm f.origin)), ha, Or.inr fun x => ?_⟩
    apply Complex.ext <;>
      simp [Frame.toLocal, fmAff, fmConj, h1, h2,
        hd1'] <;>
      ring


theorem fm_core (S : Finset ℂ) (hS : 2 ≤ S.card) {z y : ℂ} (hz : z ∈ S) (hy : y ∈ S)
    (hyz : y ≠ z) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h : z - fmCentre S = (t : ℂ) * (y - fmCentre S)) :
    z ∈ convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ) := by
  have hn : (2:ℝ) ≤ S.card := by exact_mod_cast hS
  have hnpos : (0:ℝ) < S.card := by linarith
  have hsum : ∑ u ∈ S, u = (S.card : ℂ) * fmCentre S := by
    rw [fmCentre, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hnpos.ne'), one_mul]
  set α : ℝ := (1 - t) / S.card with hα
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hnpos.le
  have hαn : α * S.card = 1 - t := by rw [hα]; field_simp
  have hα1 : α < 1 := by nlinarith
  let wt : ℂ → ℝ := fun u => α + if u = y then t else 0
  have hyS : y ∈ S.erase z := Finset.mem_erase.2 ⟨hyz, hy⟩
  have hcard : ((S.erase z).card : ℝ) = S.card - 1 := by
    rw [Finset.card_erase_of_mem hz, Nat.cast_sub (by omega), Nat.cast_one]
  have hw0 : ∀ u ∈ S.erase z, 0 ≤ wt u := fun u _ => by
    simp only [wt]; split_ifs <;> linarith
  have hwsum : ∑ u ∈ S.erase z, wt u = 1 - α := by
    simp only [wt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq',
      hyS, ite_true, hcard]
    linear_combination hαn
  have hsm : ∑ u ∈ S.erase z, wt u • u = ((1 - α : ℝ) : ℂ) * z := by
    simp only [wt, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      hyS, ite_true, Complex.real_smul]
    rw [Finset.sum_erase_eq_sub hz, ← Finset.mul_sum, hsum]
    have hαC : (α : ℂ) * S.card = 1 - t := by exact_mod_cast hαn
    push_cast
    linear_combination (fmCentre S) * hαC - h
  have hcm : (S.erase z).centerMass wt id = z := by
    rw [Finset.centerMass, hwsum]
    simp only [id]
    rw [hsm, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (sub_pos.2 hα1).ne', Complex.ofReal_one, one_mul]
  have hmem := Finset.centerMass_mem_convexHull (S.erase z) (z := id) hw0
    (by rw [hwsum]; linarith) (fun i hi => Finset.mem_coe.2 hi)
  rwa [hcm] at hmem

theorem fm_good_of (S : Finset ℂ) (hS : 2 ≤ S.card)
    (hNH : ∀ z ∈ S, z ∉ convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ)) : fmGood S := by
  have hO : fmCentre S ∉ S := by
    intro hO
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (show 1 < S.card by omega) (fmCentre S)
    exact hNH _ hO (fm_core S hS hO hy hne le_rfl zero_lt_one (by simp))
  refine ⟨hO, ?_⟩
  have key : ∀ y ∈ S, ∀ z ∈ S, fmDir S y = fmDir S z →
      ‖z - fmCentre S‖ ≤ ‖y - fmCentre S‖ → y = z := by
    intro y hy z hz hd hle
    by_contra hyz
    have hy' : y - fmCentre S ≠ 0 := sub_ne_zero.2 (fun e => hO (e ▸ hy))
    have hz' : z - fmCentre S ≠ 0 := sub_ne_zero.2 (fun e => hO (e ▸ hz))
    have hyn : 0 < ‖y - fmCentre S‖ := norm_pos_iff.2 hy'
    have hzn : 0 < ‖z - fmCentre S‖ := norm_pos_iff.2 hz'
    have hyC : ((‖y - fmCentre S‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hyn.ne'
    have hzC : ((‖z - fmCentre S‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hzn.ne'
    have hdir : z - fmCentre S
        = ((‖z - fmCentre S‖ / ‖y - fmCentre S‖ : ℝ) : ℂ) * (y - fmCentre S) := by
      rw [fmDir, fmDir, div_eq_div_iff hyC hzC] at hd
      push_cast
      field_simp
      linear_combination -hd
    have ht1 : ‖z - fmCentre S‖ / ‖y - fmCentre S‖ < 1 := by
      rw [div_lt_one hyn]
      refine lt_of_le_of_ne hle (fun he => hyz ?_)
      have : z - fmCentre S = y - fmCentre S := by
        rw [hdir, he, div_self hyn.ne']; simp
      exact (sub_left_inj.1 this).symm
    exact hNH z hz (fm_core S hS hz hy hyz (div_nonneg (norm_nonneg _) hyn.le) ht1 hdir)
  intro y hy z hz hd
  rcases le_total ‖z - fmCentre S‖ ‖y - fmCentre S‖ with h | h
  · exact key y hy z hz hd h
  · exact (key z hz y hy hd.symm h).symm


theorem fmDelta_shift (S : Finset ℂ) (hG : fmGood S) {x y z : ℂ} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) :
    fmDelta S y z = fmDelta S x z - fmDelta S x y
      + (if fmDelta S x z < fmDelta S x y then 2 * Real.pi else 0) := by
  have hxO : x ≠ fmCentre S := fun e => hG.1 (e ▸ hx)
  have hyO : y ≠ fmCentre S := fun e => hG.1 (e ▸ hy)
  have hzO : z ≠ fmCentre S := fun e => hG.1 (e ▸ hz)
  have bz : 0 ≤ fmDelta S x z ∧ fmDelta S x z < 2 * Real.pi := fmAng_bounds _
  have by' : 0 ≤ fmDelta S x y ∧ fmDelta S x y < 2 * Real.pi := fmAng_bounds _
  obtain ⟨E, hE, hEe⟩ : ∃ E : ℝ,
      E = (if fmDelta S x z < fmDelta S x y then 2 * Real.pi else 0) ∧
        Complex.exp ((E : ℂ) * Complex.I) = 1 :=
    ⟨_, rfl, by split_ifs <;> simp [Complex.exp_two_pi_mul_I]⟩
  rw [← hE]
  apply fmAng_unique (fmAng_bounds _)
  · rw [hE]
    split_ifs with hlt
    · constructor <;> linarith
    · have := not_lt.1 hlt
      constructor <;> linarith
  · show Complex.exp ((fmDelta S y z : ℂ) * Complex.I) = _
    rw [fmDelta_exp S hyO hzO, show ((fmDelta S x z - fmDelta S x y + E : ℝ) : ℂ) * Complex.I
        = (fmDelta S x z : ℂ) * Complex.I - (fmDelta S x y : ℂ) * Complex.I
          + (E : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_sub, hEe, mul_one, fmDelta_exp S hxO hzO,
      fmDelta_exp S hxO hyO]
    have h1 := fmDir_ne S hxO
    have h2 := fmDir_ne S hyO
    field_simp

theorem fmShift_shift (S : Finset ℂ) (hG : fmGood S) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    fmShift S y = fmShift S x - fmDelta S x y
      + 2 * Real.pi * ((S.filter (fun z => fmDelta S x z < fmDelta S x y)).card : ℝ) / S.card := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨x, hx⟩).ne'
  rw [fmShift, fmShift, Finset.sum_congr rfl (fun z hz => fmDelta_shift S hG hx hy hz),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

theorem fmG_eq (S : Finset ℂ) (hG : fmGood S) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    fmG S y = fmCentre S + (fmRad S : ℂ) * Complex.exp (((fmShift S x + 2 * Real.pi *
      ((S.filter (fun z => fmDelta S x z < fmDelta S x y)).card : ℝ) / S.card : ℝ) : ℂ)
        * Complex.I) * fmDir S x := by
  have hxO : x ≠ fmCentre S := fun e => hG.1 (e ▸ hx)
  have hyO : y ≠ fmCentre S := fun e => hG.1 (e ▸ hy)
  have hdy : fmDir S y = fmDir S x * Complex.exp ((fmDelta S x y : ℂ) * Complex.I) := by
    rw [fmDelta_exp S hxO hyO]
    have := fmDir_ne S hxO
    field_simp
  rw [fmG, ite_eq_left ⟨hG, hy⟩, fmShift_shift S hG hx hy, hdy]
  have he : Complex.exp (((fmShift S x - fmDelta S x y + 2 * Real.pi *
      ((S.filter (fun z => fmDelta S x z < fmDelta S x y)).card : ℝ) / S.card : ℝ) : ℂ)
        * Complex.I) * Complex.exp ((fmDelta S x y : ℂ) * Complex.I)
      = Complex.exp (((fmShift S x + 2 * Real.pi *
      ((S.filter (fun z => fmDelta S x z < fmDelta S x y)).card : ℝ) / S.card : ℝ) : ℂ)
        * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination ((fmRad S : ℂ) * fmDir S x) * he


theorem fm_regular (n : ℕ) (w : Fin n → ℂ) (hn : 3 ≤ n) (hw : Function.Injective w)
    (hNH : ∀ i, w i ∉ convexHull ℝ (w '' {j | j ≠ i})) :
    Survey.UniformCircleFormation.IsRegularPolygon
      (fun i => fmE (fmG (Finset.univ.image w) (w i))) := by
  set S := Finset.univ.image w with hSdef
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ i, w i ∈ S := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hNH' : ∀ z ∈ S, z ∉ convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ) := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    have hset : ((S.erase (w i) : Finset ℂ) : Set ℂ) = w '' {j | j ≠ i} := by
      ext u
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
        Set.mem_image, Set.mem_ofPred_eq, hSdef, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hne⟩; exact ⟨j, fun h => hne (h ▸ rfl), rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, fun h => hj (hw h)⟩
    rw [hset]; exact hNH i
  have hG : fmGood S := fm_good_of S (by omega) hNH'
  set x := w ⟨0, by omega⟩ with hxdef
  have hx : x ∈ S := hmem _
  have hxO : x ≠ fmCentre S := fun e => hG.1 (e ▸ hx)
  let rk : Fin n → ℕ := fun j => (S.filter (fun z => fmDelta S x z < fmDelta S x (w j))).card
  have hrk : ∀ j, rk j < n := by
    intro j; rw [← hcard]
    apply Finset.card_lt_card
    rw [Finset.filter_ssubset]
    exact ⟨w j, hmem j, lt_irrefl _⟩
  have hlt : ∀ i j, fmDelta S x (w i) < fmDelta S x (w j) → rk i < rk j := by
    intro i j h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (fun u hu => ?_)]
    · exact ⟨w i, Finset.mem_filter.2 ⟨hmem i, h⟩,
        fun hm => lt_irrefl _ (Finset.mem_filter.1 hm).2⟩
    · rw [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans h⟩
  let τ : Fin n → Fin n := fun j => ⟨rk j, hrk j⟩
  have hτ : Function.Injective τ := by
    intro i j hij
    have hij' : rk i = rk j := congrArg Fin.val hij
    by_contra hne
    have hd : fmDelta S x (w i) ≠ fmDelta S x (w j) :=
      fun h => hne (hw (fmDelta_inj S hG hx (hmem i) (hmem j) h))
    rcases lt_or_gt_of_ne hd with h | h
    · exact absurd hij' (hlt i j h).ne
    · exact absurd hij' (hlt j i h).ne'
  let σ : Fin n ≃ Fin n := (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)).symm
  have hdx : Complex.exp ((Complex.arg (fmDir S x) : ℂ) * Complex.I) = fmDir S x := by
    have := Complex.norm_mul_exp_arg_mul_I (fmDir S x)
    rwa [fmDir_norm S hxO, Complex.ofReal_one, one_mul] at this
  refine ⟨fmE (fmCentre S), fmRad S, fmShift S x + Complex.arg (fmDir S x), σ, ?_, fun i => ?_⟩
  · exact Finset.sum_pos (fun y hy => norm_pos_iff.2 (sub_ne_zero.2 (fun e => hG.1 (e ▸ hy))))
      ⟨x, hx⟩
  · have hτσ : τ (σ i) = i := Equiv.ofBijective_apply_symm_apply _ _ i
    have h0 : (S.filter (fun z => fmDelta S x z < fmDelta S x (w (σ i)))).card = (i : ℕ) :=
      congrArg Fin.val hτσ
    show fmE (fmG S (w (σ i))) = _
    rw [fmG_eq S hG hx (hmem _), h0, hcard, MobilityMatters.Specs.ngonVertex, LinearIsometryEquiv.map_add]
    congr 1
    have : (fmRad S : ℂ) * Complex.exp (((fmShift S x + 2 * Real.pi * ((i : ℕ) : ℝ) / n : ℝ) : ℂ)
        * Complex.I) * fmDir S x = (fmRad S : ℂ) * Complex.exp (((fmShift S x
          + Complex.arg (fmDir S x) + 2 * Real.pi * ((i : ℕ) : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← hdx]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [this]
    generalize (fmShift S x + Complex.arg (fmDir S x) + 2 * Real.pi * ((i : ℕ) : ℝ) / n : ℝ) = φ
    ext j
    fin_cases j <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

open Classical in
theorem finish_exists :
    ∃ F : Finset P → P → P,
      (∀ (f : Frame) (S : Finset P) (x : P),
        F (S.image f.toLocal) (f.toLocal x) = f.toLocal (F S x)) ∧
      (∀ (n : ℕ) (c : Config n), 3 ≤ n → Function.Injective c → ConvexIndependent ℝ c →
        Survey.UniformCircleFormation.IsRegularPolygon
          (fun i => F (Finset.univ.image c) (c i))) := by
  refine ⟨fun S x => fmE (fmG (S.image fmE.symm) (fmE.symm x)), ?_, ?_⟩
  · intro f S x
    show fmE (fmG ((S.image f.toLocal).image fmE.symm) (fmE.symm (f.toLocal x)))
      = f.toLocal (fmE (fmG (S.image fmE.symm) (fmE.symm x)))
    obtain ⟨a, b, ha, hfr⟩ := fm_frame f
    have himg : ∀ g : ℂ → ℂ, (∀ y, fmE.symm (f.toLocal y) = g (fmE.symm y)) →
        (S.image f.toLocal).image fmE.symm = (S.image fmE.symm).image g := by
      intro g hg; rw [Finset.image_image, Finset.image_image]; congr 1; funext y; exact hg y
    have hback : ∀ g : ℂ → ℂ, (∀ y, fmE.symm (f.toLocal y) = g (fmE.symm y)) →
        ∀ v, fmE (g v) = f.toLocal (fmE v) := by
      intro g hg v
      have := hg (fmE v)
      rw [LinearIsometryEquiv.symm_apply_apply] at this
      rw [← this, LinearIsometryEquiv.apply_symm_apply]
    rcases hfr with hfr | hfr
    · rw [himg _ hfr, hfr x, fmG_aff _ b ha]; exact hback _ hfr _
    · have hg : ∀ y, fmE.symm (f.toLocal y) = (fmAff a b ∘ fmConj) (fmE.symm y) := hfr
      rw [himg _ hg, hg x, Function.comp_apply, ← Finset.image_image, fmG_aff _ b ha, fmG_conj]
      exact hback _ hg _
  · intro n c hn hinj hc
    have hw : Function.Injective (fun i => fmE.symm (c i)) :=
      fun i j h => hinj (fmE.symm.injective h)
    have hNH : ∀ i, (fun i => fmE.symm (c i)) i
        ∉ convexHull ℝ ((fun i => fmE.symm (c i)) '' {j | j ≠ i}) := by
      intro i h
      let L : P →ₗ[ℝ] ℂ := fmE.symm.toLinearEquiv.toLinearMap
      have hw' : (fun i => fmE.symm (c i)) '' {j | j ≠ i} = L '' (c '' {j | j ≠ i}) := by
        rw [Set.image_image]; rfl
      rw [hw', ← LinearMap.image_convexHull] at h
      obtain ⟨p, hp, hpe⟩ := h
      have hpc : p = c i := fmE.symm.injective hpe
      rw [hpc] at hp
      exact (hc _ _ hp : i ≠ i) rfl
    have hS0 : (Finset.univ.image c).image fmE.symm
        = Finset.univ.image (fun i => fmE.symm (c i)) := by
      rw [Finset.image_image]; rfl
    show Survey.UniformCircleFormation.IsRegularPolygon
      (fun i => fmE (fmG ((Finset.univ.image c).image fmE.symm) (fmE.symm (c i))))
    rw [hS0]
    exact fm_regular n _ hn hw hNH

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver
