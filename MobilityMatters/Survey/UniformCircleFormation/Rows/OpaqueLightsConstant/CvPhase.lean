module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Contract
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Compose
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Tactic

@[expose] public section

/-!
# UCF, opaque lights, ASYNC, phase 1: complete visibility in O(1) epochs (split of hub task #6287)

| Source | Lean name | Status |
|---|---|---|
| [Feletti2024Optimal] sect. 4, transition 1 (the paper takes ASYNC complete visibility in O(1) epochs with O(1) colours from its reference [30]) | `cv_phase` | PROVED |

From distinct points to the vertices of a strictly convex polygon. The team ends in one colour, and a
robot that shows it and sees only it knows that everything is still.

The algorithm is not that of the paper's reference [30]. It needs at most 18 epochs.
* *Start from a line* (`cvLI`): the ends step off the line, and a middle robot that is alone steps
  off the line of the ends.
* *Main part* (`cvMain`): the corners of the hull shift a little outwards into general position and
  then stay for ever, and their colours pace the others. Every other robot belongs to its nearest
  corner `h`. It takes a small step towards `h` and flies through a stop `A` on its ray to its final
  point `U` on a small convex arc near `h` (`cvPlan`). A robot has no memory, so its distance to `h`
  encodes the next stop, through a function that takes every value on every interval (`cvDense`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant

open MobilityMatters.Plane
open MobilityMatters.Assemble.PlaneEvents

/-! ## Plane geometry with the cross product -/

/-- The cross product of two plane vectors. -/
noncomputable def cvX (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

/-- `cvX` is additive in its second argument: the cross product of `u` with the sum `v + w` is the sum of the cross products with `v` and with `w`. There are no hypotheses. -/
theorem cvX_add_right (u v w : P) : cvX u (v + w) = cvX u v + cvX u w := by simp [cvX]; ring
/-- `cvX` is additive in its first argument: the cross product of the sum `u + v` with `w` is the sum of the cross products of `u` and of `v` with `w`. There are no hypotheses. -/
theorem cvX_add_left (u v w : P) : cvX (u + v) w = cvX u w + cvX v w := by simp [cvX]; ring
/-- `cvX` is subtractive in its second argument: the cross product of `u` with the difference `v - w` is the difference of the cross products with `v` and with `w`. There are no hypotheses. -/
theorem cvX_sub_right (u v w : P) : cvX u (v - w) = cvX u v - cvX u w := by simp [cvX]; ring
/-- `cvX` is subtractive in its first argument: the cross product of the difference `u - v` with `w` is the difference of the cross products of `u` and of `v` with `w`. There are no hypotheses. -/
theorem cvX_sub_left (u v w : P) : cvX (u - v) w = cvX u w - cvX v w := by simp [cvX]; ring
/-- `cvX` is homogeneous in its second argument: scaling `v` by the real scalar `c` scales the cross product `cvX u v` by `c`. There are no hypotheses. -/
theorem cvX_smul_right (c : ℝ) (u v : P) : cvX u (c • v) = c * cvX u v := by simp [cvX]; ring
/-- `cvX` is homogeneous in its first argument: scaling `u` by the real scalar `c` scales the cross product `cvX u v` by `c`. There are no hypotheses. -/
theorem cvX_smul_left (c : ℝ) (u v : P) : cvX (c • u) v = c * cvX u v := by simp [cvX]; ring
/-- `cvX` is odd in its second argument: negating `v` negates the cross product `cvX u v`. There are no hypotheses. -/
theorem cvX_neg_right (u v : P) : cvX u (-v) = -cvX u v := by simp [cvX]; ring
/-- `cvX` is odd in its first argument: negating `u` negates the cross product `cvX u v`. There are no hypotheses. -/
theorem cvX_neg_left (u v : P) : cvX (-u) v = -cvX u v := by simp [cvX]; ring
/-- The cross product of a vector `u` with itself is zero. There are no hypotheses. -/
theorem cvX_self (u : P) : cvX u u = 0 := by simp [cvX]; ring
/-- `cvX` is antisymmetric: swapping the arguments negates the cross product, so `cvX v u = -cvX u v`. There are no hypotheses. -/
theorem cvX_swap (u v : P) : cvX v u = -cvX u v := by simp [cvX]; ring
/-- The cross product of `u` with the zero vector is zero. There are no hypotheses. -/
theorem cvX_zero_right (u : P) : cvX u 0 = 0 := by simp [cvX]
/-- The cross product of the zero vector with `u` is zero. There are no hypotheses. -/
theorem cvX_zero_left (u : P) : cvX 0 u = 0 := by simp [cvX]

/-- The squared norm of `u : P` is the sum of the squares of its two coordinates: `‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2`. There are no hypotheses. -/
theorem cv_norm_sq (u : P) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

/-- The real inner product of `u : P` and `v : P` is their coordinate-wise dot product: `inner ℝ u v = u 0 * v 0 + u 1 * v 1`. There are no hypotheses. -/
theorem cv_inner (u v : P) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- The absolute value of the cross product `cvX u v` is at most the product of the norms of `u : P` and `v : P`: `|cvX u v| ≤ ‖u‖ * ‖v‖`. There are no hypotheses. -/
theorem cvX_le (u v : P) : |cvX u v| ≤ ‖u‖ * ‖v‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, cv_norm_sq, cv_norm_sq]
  simp only [cvX]
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]

/-- If `cvX u v ≠ 0` (hypothesis `h`), then the left argument is nonzero: `u ≠ 0`. A zero left argument would make the cross product zero. -/
theorem cvX_ne_left {u v : P} (h : cvX u v ≠ 0) : u ≠ 0 := by
  rintro rfl; exact h (cvX_zero_left v)
/-- If `cvX u v ≠ 0` (hypothesis `h`), then the right argument is nonzero: `v ≠ 0`. A zero right argument would make the cross product zero. -/
theorem cvX_ne_right {u v : P} (h : cvX u v ≠ 0) : v ≠ 0 := by
  rintro rfl; exact h (cvX_zero_right u)

/-- Two vectors `u : P` and `v : P` are equal when their coordinates agree: if `u 0 = v 0` (`h0`) and `u 1 = v 1` (`h1`), then `u = v`. -/
theorem cv_ext {u v : P} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext k; fin_cases k
  · exact h0
  · exact h1

/-- Coordinates of a vector in a basis. -/
theorem cv_coord {u v : P} (h : cvX u v ≠ 0) (y : P) :
    y = (cvX y v / cvX u v) • u + (cvX u y / cvX u v) • v := by
  have h' := h
  apply cv_ext <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
    simp only [cvX]; ring

/-- Two vectors that a third vector is parallel to. -/
theorem cvX_trans {u v w : P} (hu : u ≠ 0) (h1 : cvX u v = 0) (h2 : cvX u w = 0) :
    cvX v w = 0 := by
  have h0 : ‖u‖ ^ 2 * cvX v w = 0 := by
    rw [cv_norm_sq]; simp only [cvX] at *
    linear_combination (u 0 * v 0 + u 1 * v 1) * h2 - (u 0 * w 0 + u 1 * w 1) * h1
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h)) hu
  · exact h

/-- A vector parallel to `u ≠ 0` is a multiple of `u`. -/
theorem cv_par {u v : P} (hu : u ≠ 0) (h : cvX u v = 0) : ∃ c : ℝ, v = c • u := by
  have hn : (0:ℝ) < u 0 ^ 2 + u 1 ^ 2 := by
    rw [← cv_norm_sq]; have := norm_pos_iff.mpr hu; positivity
  refine ⟨(u 0 * v 0 + u 1 * v 1) / (u 0 ^ 2 + u 1 ^ 2), ?_⟩
  simp only [cvX] at h
  apply cv_ext <;> simp only [PiLp.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
  · linear_combination (-(u 1)) * h
  · linear_combination (u 0) * h

/-- A vector that is orthogonal, for the cross product, to two independent vectors is zero. -/
theorem cv_zero_of {u v w : P} (h : cvX u v ≠ 0) (h1 : cvX w u = 0) (h2 : cvX w v = 0) : w = 0 := by
  by_contra hw
  exact h (cvX_trans hw h1 h2)

/-- The signed area of three robots. -/
noncomputable def cvD {n : ℕ} (p : Fin n → P) (i j k : Fin n) : ℝ := cvX (p j - p i) (p k - p i)

/-- The signed area `cvD p j k i` is unchanged by cyclically rotating its indices: `cvD p j k i = cvD p i j k`, for `p : Fin n → P` and indices `i j k : Fin n`. There are no hypotheses. -/
theorem cvD_rot {n : ℕ} (p : Fin n → P) (i j k : Fin n) : cvD p j k i = cvD p i j k := by
  simp [cvD, cvX]; ring
/-- Swapping the last two indices negates the signed area: `cvD p i k j = -cvD p i j k`, for `p : Fin n → P` and indices `i j k : Fin n`. There are no hypotheses. -/
theorem cvD_swap {n : ℕ} (p : Fin n → P) (i j k : Fin n) : cvD p i k j = -cvD p i j k := by
  simp [cvD, cvX]; ring

/-- The absolute value of the signed area `cvD p i j k` is at most the product of the norms of the two sides from `i`: `|cvD p i j k| ≤ ‖p j - p i‖ * ‖p k - p i‖`, for `p : Fin n → P` and indices `i j k : Fin n`. There are no hypotheses. -/
theorem cvD_le {n : ℕ}
    (p : Fin n → P) (i j k : Fin n) : |cvD p i j k| ≤ ‖p j - p i‖ * ‖p k - p i‖ :=
  cvX_le _ _

/-- The displacement `y` of the robot `i` is small against every triangle of the configuration. -/
def cvSlack {n : ℕ} (p : Fin n → P) (i : Fin n) (y : P) : Prop :=
  ∀ j k, cvD p i j k ≠ 0 → 16 * ‖y‖ * ‖p j - p k‖ ≤ |cvD p i j k|

/-- The zero displacement satisfies `cvSlack p i 0` for every configuration `p : Fin n → P` and robot `i : Fin n`: the slack bound `16 * ‖0‖ * ‖p j - p k‖ ≤ |cvD p i j k|` holds for every pair `j k` with `cvD p i j k ≠ 0`. -/
theorem cvSlack_zero {n : ℕ} (p : Fin n → P) (i : Fin n) : cvSlack p i 0 := by
  intro j k _; simp

/-- Scaling a slack displacement down preserves slack: if `cvSlack p i y` (`h`) and `0 ≤ s` (`h0`) with `s ≤ 1` (`h1`), then `cvSlack p i (s • y)` holds. -/
theorem cvSlack_smul {n : ℕ}
    {p : Fin n → P} {i : Fin n} {y : P} (h : cvSlack p i y) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : cvSlack p i (s • y) := by
  intro j k hD
  have := h j k hD
  rw [norm_smul, Real.norm_of_nonneg h0]
  have h2 : 0 ≤ ‖y‖ * ‖p j - p k‖ := by positivity
  nlinarith

/-- A small displacement is short against the sides of a triangle at the robot. -/
theorem cvSlack_side {n : ℕ} {p : Fin n → P} {i : Fin n} {y : P} (h : cvSlack p i y) {j k : Fin n}
    (hD : cvD p i j k ≠ 0) : 16 * ‖y‖ ≤ ‖p j - p i‖ := by
  have h1 := h j k hD
  have h2 : |cvD p i j k| ≤ ‖p j - p i‖ * ‖p j - p k‖ := by
    have : cvD p i j k = cvX (p j - p i) (-(p j - p k)) := by simp [cvD, cvX]; ring
    rw [this, ← norm_neg (p j - p k)]; exact cvX_le _ _
  have h3 : 0 < ‖p j - p k‖ := by
    rcases (norm_nonneg (p j - p k)).eq_or_lt with h | h
    · rw [← h, mul_zero] at h2; exact absurd (abs_nonpos_iff.mp h2) hD
    · exact h
  exact le_of_mul_le_mul_right (h1.trans h2) h3

/-- **Small simultaneous displacements keep every triangle.** -/
theorem cvD_pert {n : ℕ} {p q : Fin n → P} (h : ∀ i, cvSlack p i (q i - p i)) (i j k : Fin n)
    (hD : cvD p i j k ≠ 0) : |cvD q i j k - cvD p i j k| ≤ |cvD p i j k| / 4 := by
  have hj : cvD p j k i ≠ 0 := by rwa [cvD_rot]
  have hk : cvD p k i j ≠ 0 := by rwa [cvD_rot, cvD_rot]
  have a1 := h i j k hD
  have b1 := h j k i hj
  have c1 := h k i j hk
  have a2 := cvSlack_side (h i) hD
  have b2 := cvSlack_side (h j) hj
  have c2 := cvSlack_side (h k) hk
  rw [cvD_rot] at b1
  rw [cvD_rot, cvD_rot] at c1
  set a := q i - p i with ha
  set b := q j - p j with hb
  set c := q k - p k with hc
  have e : cvD q i j k - cvD p i j k = cvX a (p j - p k) + cvX b (p k - p i) + cvX c (p i - p j) +
      cvX a b + cvX b c + cvX c a := by
    simp only [cvD, cvX, ha, hb, hc, PiLp.sub_apply]; ring
  have t1 := cvX_le a (p j - p k)
  have t2 := cvX_le b (p k - p i)
  have t3 := cvX_le c (p i - p j)
  have t4 := cvX_le a b
  have t5 := cvX_le b c
  have t6 := cvX_le c a
  have s1 : ‖a‖ * ‖b‖ ≤ ‖a‖ * ‖p j - p k‖ / 16 := by
    rw [norm_sub_rev (p j)]; nlinarith [norm_nonneg a]
  have s2 : ‖b‖ * ‖c‖ ≤ ‖b‖ * ‖p k - p i‖ / 16 := by
    rw [norm_sub_rev (p k)]; nlinarith [norm_nonneg b]
  have s3 : ‖c‖ * ‖a‖ ≤ ‖c‖ * ‖p i - p j‖ / 16 := by
    rw [norm_sub_rev (p i)]; nlinarith [norm_nonneg c]
  rw [e]
  have := abs_add_le (cvX a (p j - p k) + cvX b (p k - p i) + cvX c (p i - p j) +
      cvX a b + cvX b c) (cvX c a)
  have := abs_add_le (cvX a (p j - p k) + cvX b (p k - p i) + cvX c (p i - p j) +
      cvX a b) (cvX b c)
  have := abs_add_le (cvX a (p j - p k) + cvX b (p k - p i) + cvX c (p i - p j)) (cvX a b)
  have := abs_add_le (cvX a (p j - p k) + cvX b (p k - p i)) (cvX c (p i - p j))
  have := abs_add_le (cvX a (p j - p k)) (cvX b (p k - p i))
  have := abs_nonneg (cvD p i j k)
  linarith

/-- Small simultaneous displacements preserve non-degeneracy: if every displacement `q i - p i` is slack for `p` (`h : ∀ i, cvSlack p i (q i - p i)`) and `cvD p i j k ≠ 0` (`hD`), then `cvD q i j k ≠ 0`. -/
theorem cvD_pert_ne {n : ℕ} {p q : Fin n → P} (h : ∀ i, cvSlack p i (q i - p i)) {i j k : Fin n}
    (hD : cvD p i j k ≠ 0) : cvD q i j k ≠ 0 := by
  intro h0
  have := cvD_pert h i j k hD
  rw [h0, zero_sub, abs_neg] at this
  have := abs_pos.mpr hD
  linarith

/-! ## Sight -/

/-- Along every occupied direction a robot sees a robot, not further away. -/
theorem cv_first {n : ℕ} (q : Fin n → P) (i j : Fin n) (hj : q j ≠ q i) :
    ∃ (l : Fin n) (t : ℝ), SeesOpaque q i l ∧ 0 < t ∧ t ≤ 1 ∧ q l - q i = t • (q j - q i) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun l =>
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ q l - q i = t • (q j - q i)
  have hS : S.Nonempty := ⟨j, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                                 exact ⟨1, one_pos, le_rfl, by simp⟩⟩
  obtain ⟨l, hl, hmin⟩ := S.exists_min_image (fun l => ‖q l - q i‖) hS
  obtain ⟨t, h0, h1, ht⟩ := (Finset.mem_filter.mp hl).2
  refine ⟨l, t, ?_, h0, h1, ht⟩
  intro m _ _ hm
  rw [openSegment_eq_image'] at hm
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hm
  have e : q m - q i = (s * t) • (q j - q i) := by
    rw [← hs, add_sub_cancel_left, ht, smul_smul]
  have hmS : m ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s * t, by positivity, by nlinarith, e⟩
  have := hmin m hmS
  have hp : 0 < ‖q j - q i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hj)
  rw [e, ht, norm_smul, norm_smul, Real.norm_of_nonneg h0.le,
    Real.norm_of_nonneg (by positivity)] at this
  have : t ≤ s * t := le_of_mul_le_mul_right this hp
  nlinarith

/-- The robot `h` is a corner: a line through it has every other robot strictly on one side. -/
def cvCor {n : ℕ} (p : Fin n → P) (h : Fin n) : Prop := ∃ w : P, ∀ x, x ≠ h → 0 < cvX w (p x - p h)

/-- A corner hides nobody. -/
theorem cvCor.not_mem {n : ℕ}
    {p : Fin n → P} {h : Fin n} (hc : cvCor p h) {x y : Fin n} (hx : x ≠ h)
    (hy : y ≠ h) : p h ∉ openSegment ℝ (p x) (p y) := by
  obtain ⟨w, hw⟩ := hc
  rintro ⟨a, b, ha, hb, hab, he⟩
  have h1 := hw x hx
  have h2 := hw y hy
  have : a * cvX w (p x - p h) + b * cvX w (p y - p h) = 0 := by
    rw [← cvX_smul_right, ← cvX_smul_right, ← cvX_add_right]
    have : a • (p x - p h) + b • (p y - p h) = 0 := by
      have : a • (p x - p h) + b • (p y - p h) = (a • p x + b • p y) - (a + b) • p h := by module
      rw [this, he, hab, one_smul, sub_self]
    rw [this, cvX_zero_right]
  nlinarith [mul_pos ha h1, mul_pos hb h2]

/-- If `p k` lies in the open segment from `p i` to `p j` (hypothesis `h`), then the signed area `cvD p i j k` is zero: the three points are collinear. -/
theorem cv_open_D {n : ℕ} {p : Fin n → P} {i j k : Fin n} (h : p k ∈ openSegment ℝ (p i) (p j)) :
    cvD p i j k = 0 := by
  rw [openSegment_eq_image'] at h
  obtain ⟨t, _, ht⟩ := h
  rw [cvD, ← ht, add_sub_cancel_left, cvX_smul_right, cvX_self, mul_zero]

/-! ## The extreme directions at a corner -/

/-- `u` and `v` span a cone that holds every vector of `S`. -/
def cvCone (u v : P) (S : P → Prop) : Prop :=
  cvX u v ≠ 0 ∧ ∀ y, S y → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ y = a • u + b • v

/-- Given a finite index set `S`, vectors `g x` for `x ∈ S`, and a direction `w` with `cvX w (g x) > 0` for every `x ∈ S` (hypothesis `hw`), together with `x₀ ∈ S` (`hx`), `y₀ ∈ S` (`hy`) and `cvX (g x₀) (g y₀) ≠ 0` (`hxy`), there are extreme indices `k ∈ S` and `l ∈ S` such that `cvCone (g k) (g l)` holds for the vectors `g x` with `x ∈ S`: every such vector is a nonnegative combination of `g k` and `g l`. -/
theorem cv_extreme {ι : Type} (S : Finset ι) (g : ι → P) (w : P) (hw : ∀ x ∈ S, 0 < cvX w (g x))
    {x₀ y₀ : ι} (hx : x₀ ∈ S) (hy : y₀ ∈ S) (hxy : cvX (g x₀) (g y₀) ≠ 0) :
    ∃ k ∈ S, ∃ l ∈ S, cvCone (g k) (g l) (fun y => ∃ x ∈ S, y = g x) := by
  have hw0 : w ≠ 0 := by rintro rfl; have := hw x₀ hx; rw [cvX_zero_left] at this; exact lt_irrefl _ this
  set t : P := g x₀ with ht
  have hwt : 0 < cvX w t := hw x₀ hx
  obtain ⟨k, hk, hk'⟩ := S.exists_min_image (fun x => cvX t (g x) / cvX w (g x)) ⟨x₀, hx⟩
  obtain ⟨l, hl, hl'⟩ := S.exists_max_image (fun x => cvX t (g x) / cvX w (g x)) ⟨x₀, hx⟩
  have key : ∀ a b : P, cvX w a * cvX t b - cvX t a * cvX w b = cvX w t * cvX a b := by
    intro a b; simp only [cvX]; ring
  have hK : ∀ x ∈ S, 0 ≤ cvX (g k) (g x) := by
    intro x hx
    have h := hk' x hx
    rw [div_le_div_iff₀ (hw k hk) (hw x hx)] at h
    have := key (g k) (g x)
    have h2 : 0 ≤ cvX w t * cvX (g k) (g x) := by rw [← this]; linarith
    exact nonneg_of_mul_nonneg_right h2 hwt
  have hL : ∀ x ∈ S, 0 ≤ cvX (g x) (g l) := by
    intro x hx
    have h := hl' x hx
    rw [div_le_div_iff₀ (hw x hx) (hw l hl)] at h
    have := key (g x) (g l)
    have h2 : 0 ≤ cvX w t * cvX (g x) (g l) := by rw [← this]; linarith
    exact nonneg_of_mul_nonneg_right h2 hwt
  have hkl : 0 < cvX (g k) (g l) := by
    refine lt_of_le_of_ne (hK l hl) fun h0 => hxy ?_
    have hc : ∀ x ∈ S, cvX t (g x) / cvX w (g x) = cvX t (g k) / cvX w (g k) := by
      intro x hx
      apply le_antisymm _ (hk' x hx)
      refine (hl' x hx).trans (le_of_eq ?_)
      rw [div_eq_div_iff (hw l hl).ne' (hw k hk).ne']
      have := key (g k) (g l)
      rw [← h0, mul_zero] at this
      linarith
    have e1 := hc x₀ hx
    have e2 := hc y₀ hy
    rw [← e1, div_eq_div_iff (hw y₀ hy).ne' (hw x₀ hx).ne', ← ht, cvX_self, zero_mul] at e2
    exact (mul_eq_zero.mp e2).resolve_right hwt.ne'
  refine ⟨k, hk, l, hl, hkl.ne', ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, _, div_nonneg (hL x hx) hkl.le, div_nonneg (hK x hx) hkl.le, cv_coord hkl.ne' _⟩

/-- For every direction some corner is extreme. -/
theorem cv_support {n : ℕ}
    {p : Fin n → P} (hp : Function.Injective p) (i₀ : Fin n) {w : P} (hw : w ≠ 0) :
    ∃ h, cvCor p h ∧ ∀ x, 0 ≤ cvX w (p x - p h) := by
  classical
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_min_image (fun x => cvX w (p x)) ⟨i₀, Finset.mem_univ _⟩
  -- a direction independent of `w`
  let r : P := !₂[-(w 1), w 0]
  have hr : ∀ y : P, cvX w y = 0 → cvX r y = 0 → y = 0 := by
    intro y h1 h2
    have hn : (0:ℝ) < w 0 ^ 2 + w 1 ^ 2 := by
      rw [← cv_norm_sq]; have := norm_pos_iff.mpr hw; positivity
    simp only [cvX, r] at h1 h2
    simp at h2
    apply cv_ext
    · have : (w 0 ^ 2 + w 1 ^ 2) * y 0 = 0 := by linear_combination -(w 1) * h1 - (w 0) * h2
      simpa using (mul_eq_zero.mp this).resolve_left hn.ne'
    · have : (w 0 ^ 2 + w 1 ^ 2) * y 1 = 0 := by linear_combination (w 0) * h1 - (w 1) * h2
      simpa using (mul_eq_zero.mp this).resolve_left hn.ne'
  let M := Finset.univ.filter fun x => cvX w (p x) = cvX w (p m)
  obtain ⟨h, hh, hmin⟩ := M.exists_min_image (fun x => cvX r (p x)) ⟨m, by simp [M]⟩
  have hhm : cvX w (p h) = cvX w (p m) := (Finset.mem_filter.mp hh).2
  have hge : ∀ x, 0 ≤ cvX w (p x - p h) := by
    intro x; rw [cvX_sub_right, hhm]; have := hm x (Finset.mem_univ _); linarith
  refine ⟨h, ?_, hge⟩
  -- weight of the second direction
  have hfin : ∃ e : ℝ, 0 < e ∧ ∀ x, x ≠ h → 0 < cvX w (p x - p h) + e * cvX r (p x - p h) := by
    have h1 : ∀ x, ∃ e : ℝ, 0 < e ∧ ∀ e', 0 < e' → e' ≤ e → x ≠ h →
        0 < cvX w (p x - p h) + e' * cvX r (p x - p h) := by
      intro x
      rcases (hge x).eq_or_lt with h0 | h0
      · refine ⟨1, one_pos, fun e' he' _ hx => ?_⟩
        have hxM : x ∈ M := by
          simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [cvX_sub_right] at h0; linarith
        have h2 : 0 ≤ cvX r (p x - p h) := by rw [cvX_sub_right]; have := hmin x hxM; linarith
        have h3 : cvX r (p x - p h) ≠ 0 := fun h3 =>
          hx (hp (sub_eq_zero.mp (hr _ h0.symm h3)))
        rw [← h0, zero_add]
        exact mul_pos he' (lt_of_le_of_ne h2 h3.symm)
      · refine ⟨cvX w (p x - p h) / (|cvX r (p x - p h)| + 1), by positivity, fun e' he' hle _ => ?_⟩
        rw [le_div_iff₀ (by positivity)] at hle
        have := neg_abs_le (cvX r (p x - p h))
        nlinarith
    choose e he he' using h1
    obtain ⟨x, _, hx⟩ := Finset.univ.exists_min_image e ⟨i₀, Finset.mem_univ _⟩
    exact ⟨e x, he x, fun y hy => he' y _ (he x) (hx y (Finset.mem_univ _)) hy⟩
  obtain ⟨e, _, he⟩ := hfin
  refine ⟨w + e • r, fun x hx => ?_⟩
  rw [cvX_add_left, cvX_smul_left]
  exact he x hx

/-! ## The outward shift of the corners -/

/-- `d` points out of the hull at `h`. -/
def cvOut {n : ℕ} (p : Fin n → P) (h : Fin n) (d : P) : Prop :=
  ∀ w : P, w ≠ 0 → (∀ x, 0 ≤ cvX w (p x - p h)) → cvX w d < 0

/-- An admissible shift of the corner `h`: small, outward, and off every line from `h` to a robot
that is not a corner. -/
def cvShift {n : ℕ} (p : Fin n → P) (h : Fin n) (d : P) : Prop :=
  cvSlack p h d ∧ cvOut p h d ∧ ∀ i, i ≠ h → ¬ cvCor p i → cvX d (p i - p h) ≠ 0

/-- The configuration `q` has some of the corners of `p` on their way or shifted. -/
def cvMix {n : ℕ} (p q : Fin n → P) : Prop :=
  ∀ i, q i = p i ∨ (cvCor p i ∧ ∃ (d : P) (s : ℝ), cvShift p i d ∧ 0 < s ∧ s ≤ 1 ∧ q i = p i + s • d)

/-- The base configurations: distinct points, not on one line. -/
def cvBase {n : ℕ} (p : Fin n → P) : Prop := Function.Injective p ∧ ∃ i j k, cvD p i j k ≠ 0

/-- In a base configuration `p` (hypothesis `h`), any two distinct robots `i` and `j` (hypothesis `hij : i ≠ j`) lie in a nondegenerate triangle: there is some `k` with `cvD p i j k ≠ 0`. -/
theorem cvBase.third {n : ℕ} {p : Fin n → P} (h : cvBase p) {i j : Fin n} (hij : i ≠ j) :
    ∃ k, cvD p i j k ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hp, a, b, c, hD⟩ := h
  have hu : p j - p i ≠ 0 := sub_ne_zero.mpr fun e => hij (hp e.symm)
  apply hD
  have e : ∀ x y, cvX (p x - p i) (p y - p i) = 0 := fun x y => cvX_trans hu (hc x) (hc y)
  have : cvD p a b c = cvX (p b - p i) (p c - p i) - cvX (p a - p i) (p c - p i)
      - cvX (p b - p i) (p a - p i) := by simp only [cvD, cvX, PiLp.sub_apply]; ring
  rw [this, e, e, e]; simp

/-- A nonzero signed area `cvD q i j k` (hypothesis `h`) forces the second point to differ from the first: `q j ≠ q i`. -/
theorem cvD_inj {n : ℕ} {q : Fin n → P} {i j k : Fin n} (h : cvD q i j k ≠ 0) : q j ≠ q i := by
  intro e; rw [cvD, e, sub_self, cvX_zero_left] at h; exact h rfl

/-- Slack displacements preserve base configurations: if `p` is a base configuration (hypothesis `hp`) and every robot's displacement `q i - p i` is slack for `p` (hypothesis `h`), then `q` is also a base configuration, hence injective with a nondegenerate triangle. -/
theorem cvBase.pert_inj {n : ℕ}
    {p q : Fin n → P} (hp : cvBase p) (h : ∀ i, cvSlack p i (q i - p i)) :
    cvBase q := by
  refine ⟨fun i j e => ?_, ?_⟩
  · by_contra hij
    obtain ⟨k, hk⟩ := hp.third hij
    exact cvD_inj (cvD_pert_ne h hk) e.symm
  · obtain ⟨i, j, k, hD⟩ := hp.2
    exact ⟨i, j, k, cvD_pert_ne h hD⟩

/-- In a mixed configuration `q` of `p` (hypothesis `h`), every robot's displacement `q i - p i` is slack for `p`: a stationary robot has zero displacement and a shifted corner moves by a slack shift scaled by a factor in `(0, 1]`. -/
theorem cvMix.slack {n : ℕ}
    {p q : Fin n → P} (h : cvMix p q) (i : Fin n) : cvSlack p i (q i - p i) := by
  rcases h i with e | ⟨_, d, s, hd, h0, h1, e⟩
  · rw [e, sub_self]; exact cvSlack_zero p i
  · rw [e, add_sub_cancel_left]; exact cvSlack_smul hd.1 h0.le h1

/-! ## The shift from the local view -/

/-- `T` is the set of relative positions that the robot `i` sees. -/
def cvView {n : ℕ} (q : Fin n → P) (i : Fin n) (T : P → Prop) : Prop :=
  ∀ y, T y ↔ ∃ j, (j = i ∨ SeesOpaque q i j) ∧ y = q j - q i

/-- From the view `T` of robot `i` in configuration `q` (hypothesis `h`), a robot `j` with `q j ≠ q i` (hypothesis `hj`) is reached from a first seen relative position `y ∈ T` by scaling by a factor `c` with `1 ≤ c`: `q j - q i = c • y`, where `y` is the displacement to the nearest robot in that direction. -/
theorem cvView.first {n : ℕ}
    {q : Fin n → P} {i : Fin n} {T : P → Prop} (h : cvView q i T) (j : Fin n)
    (hj : q j ≠ q i) : ∃ (y : P) (c : ℝ), T y ∧ 1 ≤ c ∧ q j - q i = c • y := by
  obtain ⟨l, t, hl, h0, h1, e⟩ := cv_first q i j hj
  refine ⟨q l - q i, t⁻¹, (h _).mpr ⟨l, Or.inr hl, rfl⟩, (one_le_inv₀ h0).mpr h1, ?_⟩
  rw [e, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]

/-- `d` is small against every pair of directions of the view. -/
def cvSmall (T : P → Prop) (d : P) : Prop :=
  ∀ x y, T x → T y → cvX x y ≠ 0 → 64 * ‖d‖ * (‖x‖ + ‖y‖) ≤ |cvX x y|

/-- The shift that a corner chooses from its view `T`. -/
def cvShiftV (T : P → Prop) (d : P) : Prop :=
  cvSmall T d ∧ (∀ x, T x → x ≠ 0 → cvX d x ≠ 0) ∧ ∃ u v, T u ∧ T v ∧ cvX u v ≠ 0 ∧
    (∀ x y, T x → T y → |cvX x y| * (‖u‖ * ‖v‖) ≤ |cvX u v| * (‖x‖ * ‖y‖)) ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ d = -(a • u + b • v) ∧ a * ‖u‖ ≤ 4 * (b * ‖v‖) ∧
      b * ‖v‖ ≤ 4 * (a * ‖u‖)

/-- **Corners stay corners** when the others move a little and the corner itself moves outward. -/
theorem cvCor.pert {n : ℕ} {p q : Fin n → P} (hp : cvBase p) {h : Fin n} (hc : cvCor p h)
    (hs : ∀ i, i ≠ h → cvSlack p i (q i - p i))
    (ho : ∀ w : P, (∀ x, 0 ≤ cvX w (p x - p h)) → cvX w (q h - p h) ≤ 0) : cvCor q h := by
  classical
  obtain ⟨w, hw⟩ := hc
  have hx : ∃ x, x ≠ h := by
    obtain ⟨i, j, k, hD⟩ := hp.2
    by_contra hc; push Not at hc
    rw [hc i, hc j] at hD
    exact hD (by simp [cvD, cvX_zero_left])
  obtain ⟨x₀, hx₀⟩ := hx
  obtain ⟨y₀, hy₀⟩ := hp.third hx₀.symm
  have hy₀h : y₀ ≠ h := by
    rintro rfl; exact hy₀ (by simp [cvD, cvX_zero_right])
  obtain ⟨k, hk, l, hl, hkl, hcone⟩ := cv_extreme (Finset.univ.filter (· ≠ h)) (fun x => p x - p h) w
    (fun x hx => hw x (Finset.mem_filter.mp hx).2) (by simpa using hx₀) (by simpa using hy₀h) hy₀
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hl hcone
  set u := p k - p h with hu
  set v := p l - p h with hv
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr (cvX_ne_left hkl)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr (cvX_ne_right hkl)
  -- the bisecting functional
  let w₁ : P := cvX u v • ((1 / ‖u‖) • u - (1 / ‖v‖) • v)
  have hf : ∀ a b : ℝ, cvX w₁ (a • u + b • v) = cvX u v ^ 2 * (b / ‖u‖ + a / ‖v‖) := by
    intro a b
    simp only [w₁, cvX_smul_left, cvX_sub_left, cvX_add_right, cvX_smul_right, cvX_self]
    rw [cvX_swap u v]; ring
  have hn : ‖w₁‖ ≤ 2 * |cvX u v| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), one_div_mul_cancel hu0.ne', one_div_mul_cancel hv0.ne']
    norm_num
  have hpos : 0 < cvX u v ^ 2 := by positivity
  have hsup : ∀ x, 0 ≤ cvX w₁ (p x - p h) := by
    intro x
    by_cases hxh : x = h
    · rw [hxh, sub_self, cvX_zero_right]
    · obtain ⟨a, b, ha, hb, e⟩ := hcone _ ⟨x, hxh, rfl⟩
      rw [e, hf]; positivity
  refine ⟨w₁, fun x hxh => ?_⟩
  obtain ⟨a, b, ha, hb, e⟩ := hcone _ ⟨x, hxh, rfl⟩
  have e0 : cvX w₁ (q x - q h) = cvX w₁ (p x - p h) + cvX w₁ (q x - p x) - cvX w₁ (q h - p h) := by
    simp only [cvX, PiLp.sub_apply]; ring
  have h1 := ho w₁ hsup
  have h2 := cvX_le w₁ (q x - p x)
  have h2' := neg_abs_le (cvX w₁ (q x - p x))
  have hx0 : p x - p h ≠ 0 := by
    intro e; have := hw x hxh; rw [e, cvX_zero_right] at this; exact lt_irrefl _ this
  -- the displacement of `x` against the functional
  have h3 : 16 * ‖q x - p x‖ ≤ |cvX u v| * (b / ‖u‖ + a / ‖v‖) := by
    by_cases hb0 : b = 0
    · have ha0 : a ≠ 0 := by
        rintro rfl; rw [hb0] at e; simp at e; exact hx0 e
      have hD : cvD p h x l = a * cvX u v := by
        change cvX (p x - p h) v = _
        rw [e, cvX_add_left, cvX_smul_left, cvX_smul_left, cvX_self]; ring
      have hD' : cvD p x l h ≠ 0 := by rw [cvD_rot, hD]; exact mul_ne_zero ha0 hkl
      have := hs x hxh l h hD'
      rw [cvD_rot, hD, abs_mul, abs_of_nonneg ha] at this
      rw [hb0, zero_div, zero_add, ← mul_div_assoc, le_div_iff₀ hv0]
      linarith
    · have hD : cvD p h k x = b * cvX u v := by
        change cvX u (p x - p h) = _
        rw [e, cvX_add_right, cvX_smul_right, cvX_smul_right, cvX_self]; ring
      have hD' : cvD p x h k ≠ 0 := by rw [cvD_rot, cvD_rot, hD]; exact mul_ne_zero hb0 hkl
      have := hs x hxh h k hD'
      rw [cvD_rot, cvD_rot, hD, abs_mul, abs_of_nonneg hb, norm_sub_rev (p h)] at this
      have h4 : 16 * ‖q x - p x‖ ≤ |cvX u v| * (b / ‖u‖) := by
        rw [← mul_div_assoc, le_div_iff₀ hu0]; linarith
      have h5 : 0 ≤ |cvX u v| * (a / ‖v‖) := by positivity
      linarith
  have h4 : 0 < b / ‖u‖ + a / ‖v‖ := by
    rcases ha.eq_or_lt with ha | ha
    · rcases hb.eq_or_lt with hb | hb
      · rw [← ha, ← hb] at e; simp at e; exact absurd e hx0
      · positivity
    · positivity
  rw [e0, e, hf]
  have h5 : ‖w₁‖ * ‖q x - p x‖ ≤ cvX u v ^ 2 * (b / ‖u‖ + a / ‖v‖) / 8 := by
    rw [← sq_abs]
    calc ‖w₁‖ * ‖q x - p x‖ ≤ (2 * |cvX u v|) * ‖q x - p x‖ := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg (cvX u v)]
  have : 0 < cvX u v ^ 2 * (b / ‖u‖ + a / ‖v‖) := by positivity
  linarith

/-- In a mixed configuration `q` of `p` (hypothesis `hq`), if `w` has every robot on one side of `h` in `p`, that is `0 ≤ cvX w (p x - p h)` for all `x` (hypothesis `hw`), then the displacement of `h` is not on the same side in `q`: `cvX w (q h - p h) ≤ 0`. A stationary robot gives equality; a shifted corner moves outward. -/
theorem cvMix.out {n : ℕ} {p q : Fin n → P} (hq : cvMix p q) (h : Fin n) (w : P)
    (hw : ∀ x, 0 ≤ cvX w (p x - p h)) : cvX w (q h - p h) ≤ 0 := by
  rcases hq h with e | ⟨_, d, s, hd, h0, h1, e⟩
  · rw [e, sub_self, cvX_zero_right]
  · rw [e, add_sub_cancel_left, cvX_smul_right]
    by_cases hw0 : w = 0
    · rw [hw0, cvX_zero_left, mul_zero]
    · nlinarith [hd.2.1 w hw0 hw]

/-- Corners stay corners in a mixed configuration: if `p` is a base configuration (hypothesis `hp`), `q` is a mixed configuration of `p` (hypothesis `hq`) and `h` is a corner of `p` (hypothesis `hc`), then `h` is a corner of `q`. -/
theorem cvMix.cor {n : ℕ} {p q : Fin n → P} (hp : cvBase p) (hq : cvMix p q) {h : Fin n}
    (hc : cvCor p h) : cvCor q h :=
  hc.pert hp (fun i _ => hq.slack i) (hq.out h)

/-- A robot that is no corner of `p` is no corner of the mixed configuration. -/
theorem cvMix.not_cor {n : ℕ} {p q : Fin n → P} (hp : cvBase p) (hq : cvMix p q) {i : Fin n}
    (hc : ¬ cvCor p i) : ¬ cvCor q i := by
  rintro ⟨w, hw⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, c, hD⟩ := hp.2
    have : ∃ x, x ≠ i := by
      by_contra h; push Not at h; rw [h a, h b] at hD; exact hD (by simp [cvD, cvX_zero_left])
    obtain ⟨x, hx⟩ := this
    have := hw x hx; rw [cvX_zero_left] at this; exact lt_irrefl _ this
  have hqi : q i = p i := (hq i).resolve_right fun h => hc h.1
  obtain ⟨h, hh, hs⟩ := cv_support hp.1 i hw0
  have h1 := hw h (by rintro rfl; exact hc hh)
  have h2 := hq.out h w hs
  have h3 := hs i
  rw [hqi] at h1
  have : cvX w (q h - p i) = cvX w (q h - p h) - cvX w (p i - p h) := by
    rw [← cvX_sub_right]; congr 1; abel
  linarith

/-- In a mixed configuration no line of sight from a shifted corner to a robot that is no corner
passes through a third robot. -/
theorem cvMix.D_ne {n : ℕ} {p q : Fin n → P} (hp : cvBase p) (hq : cvMix p q) {h i j : Fin n}
    (hh : cvCor p h) (hi : ¬ cvCor p i) (hj : ¬ cvCor p j) (hij : i ≠ j) (hm : q h ≠ p h) :
    cvD q h i j ≠ 0 := by
  by_cases hD : cvD p h i j = 0
  · have hqi : q i = p i := (hq i).resolve_right fun h => hi h.1
    have hqj : q j = p j := (hq j).resolve_right fun h => hj h.1
    obtain ⟨_, d, s, hd, h0, _, e⟩ := (hq h).resolve_left hm
    have hih : i ≠ h := by rintro rfl; exact hi hh
    have hgen := hd.2.2 i hih hi
    have hu : p i - p h ≠ 0 := cvX_ne_right hgen
    obtain ⟨c, hc⟩ := cv_par hu hD
    have hc1 : c - 1 ≠ 0 := by
      intro h1
      rw [sub_eq_zero.mp h1, one_smul] at hc
      exact hij (hp.1 (sub_left_injective hc)).symm
    have : cvD q h i j = -(s * (c - 1)) * cvX d (p i - p h) := by
      have h1 : q j - q h = c • (p i - p h) - s • d := by rw [hqj, e, ← hc]; abel
      have h2 : q i - q h = (p i - p h) - s • d := by rw [hqi, e]; abel
      rw [cvD, h1, h2]
      simp only [cvX, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h0.ne' hc1)) hgen
  · exact cvD_pert_ne hq.slack hD

/-- A finite view `T` (hypothesis `hT`) containing two vectors `x₀` and `y₀` (hypotheses `hx` and `hy`) that are not parallel (hypothesis `hxy : cvX x₀ y₀ ≠ 0`) admits a shift: there is some `d` with `cvShiftV T d`. -/
theorem cvShiftV_exists (T : P → Prop) (hT : {y | T y}.Finite) {x₀ y₀ : P} (hx : T x₀) (hy : T y₀)
    (hxy : cvX x₀ y₀ ≠ 0) : ∃ d, cvShiftV T d := by
  classical
  let F := hT.toFinset
  have hF : ∀ y, y ∈ F ↔ T y := fun y => by simp [F]
  let G := (F ×ˢ F).filter fun z => cvX z.1 z.2 ≠ 0
  have hG : G.Nonempty := ⟨(x₀, y₀), by simp [G, hF, hx, hy, hxy]⟩
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := G.exists_max_image
    (fun z => |cvX z.1 z.2| / (‖z.1‖ * ‖z.2‖)) hG
  simp only [G, Finset.mem_filter, Finset.mem_product, hF] at huv
  obtain ⟨⟨hu, hv⟩, huv⟩ := huv
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr (cvX_ne_left huv)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr (cvX_ne_right huv)
  -- a direction off all lines of sight
  let e : ℝ → P := fun s => ((1 + s) / ‖u‖) • u + (1 / ‖v‖) • v
  have hbad : (⋃ x ∈ F.filter (· ≠ 0), {s : ℝ | cvX (e s) x = 0}).Finite := by
    apply Set.Finite.biUnion (Finset.finite_toSet _)
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
    apply Set.Subsingleton.finite
    intro s hs s' hs'
    simp only [Set.mem_ofPred_eq] at hs hs'
    by_contra hne
    have h1 : cvX u x = 0 := by
      have : cvX (e s) x - cvX (e s') x = (s - s') / ‖u‖ * cvX u x := by
        simp only [e, cvX_add_left, cvX_smul_left]; ring
      rw [hs, hs', sub_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left
        (div_ne_zero (sub_ne_zero.mpr hne) hu0.ne')
    have h2 : cvX v x = 0 := by
      simp only [e, cvX_add_left, cvX_smul_left, h1, mul_zero, zero_add] at hs
      exact (mul_eq_zero.mp hs).resolve_left (by positivity)
    exact hx0 (cv_zero_of huv (by rw [cvX_swap, h1, neg_zero]) (by rw [cvX_swap, h2, neg_zero]))
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finite hbad
  simp only [Set.mem_iUnion, not_exists] at hs
  -- the length
  have hlen : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ G, 64 * r * ‖e s‖ * (‖z.1‖ + ‖z.2‖) ≤ |cvX z.1 z.2| := by
    obtain ⟨z, hz, hmin⟩ := G.exists_min_image
      (fun z => |cvX z.1 z.2| / (64 * (‖e s‖ + 1) * (‖z.1‖ + ‖z.2‖ + 1))) hG
    refine ⟨|cvX z.1 z.2| / (64 * (‖e s‖ + 1) * (‖z.1‖ + ‖z.2‖ + 1)), ?_, fun y hy => ?_⟩
    · have := abs_pos.mpr (Finset.mem_filter.mp hz).2; positivity
    · have h := hmin y hy
      rw [le_div_iff₀ (by positivity)] at h
      refine le_trans ?_ h
      set r := |cvX z.1 z.2| / (64 * (‖e s‖ + 1) * (‖z.1‖ + ‖z.2‖ + 1))
      have hr : 0 ≤ r := by positivity
      have : ‖e s‖ * (‖y.1‖ + ‖y.2‖) ≤ (‖e s‖ + 1) * (‖y.1‖ + ‖y.2‖ + 1) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      nlinarith
  obtain ⟨r, hr, hr'⟩ := hlen
  have ed : -(r • e s) = -((r * ((1 + s) / ‖u‖)) • u + (r * (1 / ‖v‖)) • v) := by
    simp only [e, smul_add, smul_smul]
  have nu : r * ((1 + s) / ‖u‖) * ‖u‖ = r * (1 + s) := by field_simp
  have nv : r * (1 / ‖v‖) * ‖v‖ = r := by field_simp
  refine ⟨-(r • e s), ?_, ?_, u, v, hu, hv, huv, ?_, _, _, ?_, ?_, ed, ?_, ?_⟩
  · intro x y hx hy hxy
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hr.le, ← mul_assoc]
    exact hr' (x, y) (by simp [G, hF, hx, hy, hxy])
  · intro x hx hx0 h0
    rw [cvX_neg_left, cvX_smul_left, neg_eq_zero] at h0
    exact hs x (by simp [hF, hx, hx0]) ((mul_eq_zero.mp h0).resolve_left hr.ne')
  · intro x y hx hy
    by_cases hxy : cvX x y = 0
    · rw [hxy, abs_zero, zero_mul]; positivity
    · have h := hmax (x, y) (by simp [G, hF, hx, hy, hxy])
      simp only [] at h
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (cvX_ne_left hxy)
      have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr (cvX_ne_right hxy)
      rwa [div_le_div_iff₀ (by positivity) (by positivity)] at h
  · positivity
  · positivity
  · rw [nu, nv]; nlinarith
  · rw [nu, nv]; nlinarith

/-- The vectors behind `cvShiftV.shift`: the widest visible pair of directions was not on one line
before the displacement. -/
theorem cv_indep_aux {y₁ y₂ y₃ d₁ d₂ d₃ u v : P} (eu' : u = y₁ + d₁) (ev' : v = y₂ + d₂)
    (hy10 : 0 < ‖y₁‖) (hy20 : 0 < ‖y₂‖) (hk : cvX y₁ y₃ ≠ 0) (h1 : cvX y₁ y₂ = 0)
    (s1 : 16 * ‖d₁‖ * ‖y₃‖ ≤ |cvX y₁ y₃|) (s2 : 16 * ‖d₂‖ * ‖y₃‖ ≤ |cvX y₂ y₃|)
    (l2 : ‖y₃ + d₃‖ ≤ 17 / 16 * ‖y₃‖) (l1 : 3 / 4 * |cvX y₁ y₃| ≤ |cvX u (y₃ + d₃)|)
    (m' : |cvX u (y₃ + d₃)| * ‖v‖ ≤ |cvX u v| * ‖y₃ + d₃‖) : False := by
  have hy30 : 0 < ‖y₃‖ := norm_pos_iff.mpr (cvX_ne_right hk)
  obtain ⟨c, hc⟩ := cv_par (norm_pos_iff.mp hy10) h1
  have hrat : |cvX y₂ y₃| * ‖y₁‖ = |cvX y₁ y₃| * ‖y₂‖ := by
    rw [hc, cvX_smul_left, abs_mul, norm_smul, Real.norm_eq_abs]; ring
  have t0 : |cvX y₁ y₃| ≤ ‖y₁‖ * ‖y₃‖ := cvX_le _ _
  have t1 : 16 * ‖d₁‖ ≤ ‖y₁‖ := by
    refine le_of_mul_le_mul_right ?_ hy30; linarith
  have t2 : 16 * ‖d₂‖ ≤ ‖y₂‖ := by
    refine le_of_mul_le_mul_right ?_ hy30; have := cvX_le y₂ y₃; linarith
  have l3 : 15 / 16 * ‖y₂‖ ≤ ‖v‖ := by
    have := norm_sub_norm_le y₂ (-d₂)
    rw [sub_neg_eq_add, ← ev', norm_neg] at this; linarith
  have l4 : |cvX u v| ≤ ‖y₁‖ * ‖d₂‖ + ‖d₁‖ * ‖y₂‖ + ‖d₁‖ * ‖d₂‖ := by
    have : cvX u v = cvX y₁ d₂ + cvX d₁ y₂ + cvX d₁ d₂ := by
      rw [eu', ev', cvX_add_left, cvX_add_right, cvX_add_right, h1]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (cvX y₁ d₂) (cvX d₁ y₂)
    linarith [cvX_le y₁ d₂, cvX_le d₁ y₂, cvX_le d₁ d₂]
  set A := |cvX y₁ y₃| with hA
  have hApos : 0 < A := abs_pos.mpr hk
  have l5 : ‖d₁‖ * ‖d₂‖ ≤ ‖d₁‖ * ‖y₂‖ / 16 := by nlinarith [norm_nonneg d₁]
  have l6 : 16 * (‖y₁‖ * ‖d₂‖) * ‖y₃‖ ≤ A * ‖y₂‖ := by
    have := mul_le_mul_of_nonneg_right s2 hy10.le
    rw [hrat] at this; linarith
  have l7 : 16 * (‖d₁‖ * ‖y₂‖) * ‖y₃‖ ≤ A * ‖y₂‖ := by
    have := mul_le_mul_of_nonneg_right s1 hy20.le; linarith
  have l8 : |cvX u v| * ‖y₃‖ ≤ (33 / 256) * (A * ‖y₂‖) := by
    calc |cvX u v| * ‖y₃‖ ≤ (‖y₁‖ * ‖d₂‖ + ‖d₁‖ * ‖y₂‖ + ‖d₁‖ * ‖y₂‖ / 16) * ‖y₃‖ := by
          gcongr; linarith
      _ ≤ _ := by linarith
  have l9 : (3 / 4 * A) * (15 / 16 * ‖y₂‖) ≤ |cvX u v| * (17 / 16 * ‖y₃‖) := by
    calc (3 / 4 * A) * (15 / 16 * ‖y₂‖) ≤ |cvX u (y₃ + d₃)| * ‖v‖ := by gcongr
      _ ≤ _ := m'
      _ ≤ _ := by gcongr
  have : 0 < A * ‖y₂‖ := by positivity
  linarith

/-- The vectors behind `cvShiftV.shift`: a balanced combination of two displaced independent
directions points into the cone. -/
theorem cv_out_aux {y₁ y₂ d₁ d₂ u v d w : P} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (eu' : u = y₁ + d₁) (ev' : v = y₂ + d₂) (ed : d = -(a • u + b • v))
    (hab : a * ‖u‖ ≤ 4 * (b * ‖v‖)) (hba : b * ‖v‖ ≤ 4 * (a * ‖u‖)) (hw0 : w ≠ 0)
    (hDy : cvX y₁ y₂ ≠ 0) (s1 : 16 * ‖d₁‖ * ‖y₂‖ ≤ |cvX y₁ y₂|)
    (s2 : 16 * ‖d₂‖ * ‖y₁‖ ≤ |cvX y₁ y₂|) (hA0' : 0 ≤ cvX w y₁) (hB0' : 0 ≤ cvX w y₂) :
    cvX w d < 0 := by
  have hy10 : 0 < ‖y₁‖ := norm_pos_iff.mpr (cvX_ne_left hDy)
  have hy20 : 0 < ‖y₂‖ := norm_pos_iff.mpr (cvX_ne_right hDy)
  obtain ⟨A, hA⟩ : ∃ A, A = cvX w y₁ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = cvX w y₂ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ hA0'
  have hB0 : 0 ≤ B := hB ▸ hB0'
  have hid : cvX y₁ y₂ • w = B • y₁ - A • y₂ := by
    apply cv_ext <;> simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hA, hB, cvX] <;> ring
  have hwn : |cvX y₁ y₂| * ‖w‖ ≤ B * ‖y₁‖ + A * ‖y₂‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, hid]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hA0, Real.norm_of_nonneg hB0]
  have t0 := cvX_le y₁ y₂
  have t1 : 16 * ‖d₁‖ ≤ ‖y₁‖ := le_of_mul_le_mul_right (by linarith) hy20
  have t2 : 16 * ‖d₂‖ ≤ ‖y₂‖ := le_of_mul_le_mul_right (by linarith) hy10
  have hAB : 0 < A * ‖y₂‖ + B * ‖y₁‖ := by
    have : 0 < |cvX y₁ y₂| * ‖w‖ := mul_pos (abs_pos.mpr hDy) (norm_pos_iff.mpr hw0)
    linarith
  -- the functional on the two displaced directions
  have f1 : 16 * (‖w‖ * ‖d₁‖) * ‖y₂‖ ≤ B * ‖y₁‖ + A * ‖y₂‖ := by
    refine le_trans ?_ hwn
    have := mul_le_mul_of_nonneg_right s1 (norm_nonneg w); linarith
  have f2 : 16 * (‖w‖ * ‖d₂‖) * ‖y₁‖ ≤ B * ‖y₁‖ + A * ‖y₂‖ := by
    refine le_trans ?_ hwn
    have := mul_le_mul_of_nonneg_right s2 (norm_nonneg w); linarith
  have g1 : A - ‖w‖ * ‖d₁‖ ≤ cvX w u := by
    rw [eu', cvX_add_right, ← hA]; have := cvX_le w d₁; have := neg_abs_le (cvX w d₁); linarith
  have g2 : B - ‖w‖ * ‖d₂‖ ≤ cvX w v := by
    rw [ev', cvX_add_right, ← hB]; have := cvX_le w d₂; have := neg_abs_le (cvX w d₂); linarith
  have n1 : ‖u‖ ≤ 17 / 16 * ‖y₁‖ := by
    rw [eu']; refine (norm_add_le _ _).trans ?_; linarith
  have n2 : ‖v‖ ≤ 17 / 16 * ‖y₂‖ := by
    rw [ev']; refine (norm_add_le _ _).trans ?_; linarith
  have n3 : 15 / 16 * ‖y₁‖ ≤ ‖u‖ := by
    have := norm_sub_norm_le y₁ (-d₁)
    rw [sub_neg_eq_add, ← eu', norm_neg] at this; linarith
  have n4 : 15 / 16 * ‖y₂‖ ≤ ‖v‖ := by
    have := norm_sub_norm_le y₂ (-d₂)
    rw [sub_neg_eq_add, ← ev', norm_neg] at this; linarith
  have r1 : a * ‖y₁‖ ≤ 5 * (b * ‖y₂‖) := by
    have h1 : a * (15 / 16 * ‖y₁‖) ≤ a * ‖u‖ := by gcongr
    have h2 : b * ‖v‖ ≤ b * (17 / 16 * ‖y₂‖) := by gcongr
    have : 0 ≤ b * ‖y₂‖ := by positivity
    linarith
  have r2 : b * ‖y₂‖ ≤ 5 * (a * ‖y₁‖) := by
    have h1 : b * (15 / 16 * ‖y₂‖) ≤ b * ‖v‖ := by gcongr
    have h2 : a * ‖u‖ ≤ a * (17 / 16 * ‖y₁‖) := by gcongr
    have : 0 ≤ a * ‖y₁‖ := by positivity
    linarith
  -- everything multiplied by `‖y₁‖ * ‖y₂‖`
  have k1 : 16 * (a * (‖w‖ * ‖d₁‖)) * (‖y₁‖ * ‖y₂‖) ≤
      5 * (b * B) * (‖y₁‖ * ‖y₂‖) + (a * A) * (‖y₁‖ * ‖y₂‖) := by
    have h1 := mul_le_mul_of_nonneg_left f1 (mul_nonneg ha.le hy10.le)
    have h2 : (a * ‖y₁‖) * (B * ‖y₁‖) ≤ (5 * (b * ‖y₂‖)) * (B * ‖y₁‖) := by gcongr
    linarith
  have k2 : 16 * (b * (‖w‖ * ‖d₂‖)) * (‖y₁‖ * ‖y₂‖) ≤
      5 * (a * A) * (‖y₁‖ * ‖y₂‖) + (b * B) * (‖y₁‖ * ‖y₂‖) := by
    have h1 := mul_le_mul_of_nonneg_left f2 (mul_nonneg hb.le hy20.le)
    have h2 : (b * ‖y₂‖) * (A * ‖y₂‖) ≤ (5 * (a * ‖y₁‖)) * (A * ‖y₂‖) := by gcongr
    linarith
  have hyy : 0 < ‖y₁‖ * ‖y₂‖ := by positivity
  have k3 : 16 * (a * (‖w‖ * ‖d₁‖) + b * (‖w‖ * ‖d₂‖)) ≤ 6 * (a * A + b * B) := by
    refine le_of_mul_le_mul_right ?_ hyy; linarith
  have k4 : 0 < a * A + b * B := by
    rcases hA0.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add] at hAB
      have : 0 < B := pos_of_mul_pos_left hAB hy10.le
      rw [← h]; positivity
    · positivity
  rw [ed, cvX_neg_right, cvX_add_right, cvX_smul_right, cvX_smul_right]
  have h1 : a * (A - ‖w‖ * ‖d₁‖) ≤ a * cvX w u := by gcongr
  have h2 : b * (B - ‖w‖ * ‖d₂‖) ≤ b * cvX w v := by gcongr
  linarith

/-- A view-small displacement is slack in `p` when the robot itself has not moved: if every displacement `q i - p i` is slack for `p` (hypothesis `hs`), `q i = p i` (hypothesis `_hi`), `T` is the view of `i` in `q` (hypothesis `hT`) and `d` is small against every pair of directions of `T` (hypothesis `hd : cvSmall T d`), then `cvSlack p i d` holds. -/
theorem cvSmall.slack {n : ℕ} {p q : Fin n → P} (hs : ∀ i, cvSlack p i (q i - p i)) {i : Fin n}
    (_hi : q i = p i) {T : P → Prop} (hT : cvView q i T) {d : P} (hd : cvSmall T d) :
    cvSlack p i d := by
  intro j k hD
  have hDq := cvD_pert_ne hs hD
  have hle := cvD_pert hs i j k hD
  have hDq' : cvD q i k j ≠ 0 := by rw [cvD_swap]; exact neg_ne_zero.mpr hDq
  obtain ⟨x, a, hx, ha, ex⟩ := hT.first j (cvD_inj hDq)
  obtain ⟨y, b, hy, hb, ey⟩ := hT.first k (cvD_inj hDq')
  have hab : cvD q i j k = a * b * cvX x y := by
    rw [cvD, ex, ey, cvX_smul_left, cvX_smul_right]; ring
  have hxy : cvX x y ≠ 0 := by intro h; rw [hab, h, mul_zero] at hDq; exact hDq rfl
  have h1 := hd x y hx hy hxy
  have h2 : ‖q j - q k‖ ≤ a * b * (‖x‖ + ‖y‖) := by
    have : q j - q k = a • x - b • y := by rw [← ex, ← ey]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    have h3 : a * 1 ≤ a * b := by gcongr
    have h4 : 1 * b ≤ a * b := by gcongr
    nlinarith [norm_nonneg x, norm_nonneg y]
  have h3 : 64 * ‖d‖ * ‖q j - q k‖ ≤ |cvD q i j k| := by
    rw [hab, abs_mul, abs_of_nonneg (by positivity)]
    calc 64 * ‖d‖ * ‖q j - q k‖ ≤ 64 * ‖d‖ * (a * b * (‖x‖ + ‖y‖)) := by gcongr
      _ = a * b * (64 * ‖d‖ * (‖x‖ + ‖y‖)) := by ring
      _ ≤ _ := by gcongr
  have h4 : |cvD q i j k| ≤ 5 / 4 * |cvD p i j k| := by
    have := abs_sub_abs_le_abs_sub (cvD q i j k) (cvD p i j k); linarith
  have hj : cvD p j k i ≠ 0 := by rwa [cvD_rot]
  have hk : cvD p k j i ≠ 0 := by rw [cvD_swap, cvD_rot, cvD_rot]; exact neg_ne_zero.mpr hD
  have h5 := cvSlack_side (hs j) hj
  have h6 := cvSlack_side (hs k) hk
  have h7 : ‖p j - p k‖ ≤ ‖q j - q k‖ + ‖q j - p j‖ + ‖q k - p k‖ := by
    have : p j - p k = (q j - q k) - (q j - p j) + (q k - p k) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  rw [norm_sub_rev (p k)] at h5
  have h8 : ‖p j - p k‖ ≤ 2 * ‖q j - q k‖ := by linarith [norm_nonneg (p j - p k)]
  have h9 : ‖d‖ * ‖p j - p k‖ ≤ ‖d‖ * (2 * ‖q j - q k‖) := by gcongr
  linarith [abs_nonneg (cvD p i j k)]

/-- **The shift chosen from the view of a mixed configuration is admissible.** -/
theorem cvShiftV.shift {n : ℕ} {p q : Fin n → P} (hp : cvBase p) (hq : cvMix p q) {h : Fin n}
    (hh : cvCor p h) (hqh : q h = p h) {T : P → Prop} (hT : cvView q h T) {d : P}
    (hd : cvShiftV T d) : cvShift p h d := by
  obtain ⟨hsm, hgen, u, v, hu, hv, huv, hmax, a, b, ha, hb, ed, hab, hba⟩ := hd
  have hs := hq.slack
  have hgen' : ∀ i, i ≠ h → ¬ cvCor p i → cvX d (p i - p h) ≠ 0 := by
    intro i hih hi
    have hqi : q i = p i := (hq i).resolve_right fun h => hi h.1
    have hne : q i ≠ q h := by rw [hqi, hqh]; exact fun e => hih (hp.1 e)
    obtain ⟨y, c, hy, hc, e⟩ := hT.first i hne
    rw [hqi, hqh] at e
    rw [e, cvX_smul_right]
    have hy0 : y ≠ 0 := by
      rintro rfl; rw [smul_zero, ← hqi, ← hqh] at e; exact hne (sub_eq_zero.mp e)
    exact mul_ne_zero (by linarith) (hgen y hy hy0)
  refine ⟨hsm.slack hs hqh hT, ?_, hgen'⟩
  obtain ⟨x, _, eu⟩ := (hT u).mp hu
  obtain ⟨z, _, ev⟩ := (hT v).mp hv
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr (cvX_ne_left huv)
  have hxh : x ≠ h := by rintro rfl; rw [sub_self] at eu; exact cvX_ne_left huv eu
  have hzh : z ≠ h := by rintro rfl; rw [sub_self] at ev; exact cvX_ne_right huv ev
  have eu' : u = (p x - p h) + (q x - p x) := by rw [eu, hqh]; abel
  have ev' : v = (p z - p h) + (q z - p z) := by rw [ev, hqh]; abel
  have hy10 : 0 < ‖p x - p h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hxh (hp.1 e))
  have hy20 : 0 < ‖p z - p h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hzh (hp.1 e))
  -- the displacement of a robot against a triangle at `h`
  have sl : ∀ r t, cvD p h r t ≠ 0 →
      16 * ‖q r - p r‖ * ‖p t - p h‖ ≤ |cvX (p r - p h) (p t - p h)| := by
    intro r t hD
    have h1 := hs r h t (by rw [cvD_swap, cvD_rot]; exact neg_ne_zero.mpr hD)
    rw [cvD_swap, cvD_rot, abs_neg, norm_sub_rev (p h)] at h1
    exact h1
  have hD : cvD p h x z ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := hp.third hxh.symm
    have hk2 : cvD p h z k ≠ 0 := by
      intro h2
      exact hk (cvX_trans (norm_pos_iff.mp hy20) (by rw [cvX_swap]; exact neg_eq_zero.mpr h0) h2)
    have hk3 : cvD p h k x ≠ 0 := by rw [cvD_swap]; exact neg_ne_zero.mpr hk
    have hqk := cvD_pert hs h x k hk
    have hqk2 : cvD q h k x ≠ 0 := by rw [cvD_swap]; exact neg_ne_zero.mpr (cvD_pert_ne hs hk)
    have e3 : q k - q h = (p k - p h) + (q k - p k) := by rw [hqh]; abel
    have t3 : 16 * ‖q k - p k‖ ≤ ‖p k - p h‖ := by
      refine le_of_mul_le_mul_right ((sl k x hk3).trans (cvX_le _ _)) hy10
    obtain ⟨y, c', hy, hc', ey⟩ := hT.first k (cvD_inj hqk2)
    have m := hmax u y hu hy
    refine cv_indep_aux eu' ev' hy10 hy20 hk h0 (sl x k hk) (sl z k hk2) (d₃ := q k - p k) ?_ ?_ ?_
    · refine (norm_add_le _ _).trans ?_; linarith
    · rw [← e3, eu]
      have := abs_sub_abs_le_abs_sub (cvD p h x k) (cvD q h x k)
      rw [abs_sub_comm] at this
      change 3 / 4 * |cvD p h x k| ≤ |cvD q h x k|
      linarith
    · rw [← e3, ey, cvX_smul_right, abs_mul, norm_smul, Real.norm_eq_abs]
      have h1 : (|cvX u y| * ‖v‖) * ‖u‖ ≤ (|cvX u v| * ‖y‖) * ‖u‖ := by linarith
      have h2 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right h1 hu0) (abs_nonneg c')
      linarith
  have hD' : cvD p h z x ≠ 0 := by rw [cvD_swap]; exact neg_ne_zero.mpr hD
  intro w hw0 hw
  have s2 := sl z x hD'
  rw [cvX_swap, abs_neg] at s2
  exact cv_out_aux ha hb eu' ev' ed hab hba hw0 hD (sl x z hD) s2 (hw x) (hw z)

/-! ## The final arcs -/

/-- `k` and `l` are the neighbours of `h` on the polygon with the vertex set `H`. -/
def cvNb (H : P → Prop) (h k l : P) : Prop :=
  H h ∧ H k ∧ H l ∧ cvCone (k - h) (l - h) (fun y => ∃ m, H m ∧ y = m - h)

/-- The final point with the parameter `x` over the edge `h k`, near `h`. -/
noncomputable def cvU
    (t : ℝ) (h k l : P) (x : ℝ) : P := h + (x • (k - h) - (t * x * (1 - x)) • (l - h))

/-- The points that robots may occupy at the end. -/
def cvArc (H : P → Prop) (t : ℝ) (z : P) : Prop :=
  H z ∨ ∃ h k l x, cvNb H h k l ∧ 0 < x ∧ x ≤ t ∧ z = cvU t h k l x

/-- The parameter `t` is small enough for the polygon `H`. -/
def cvGood (H : P → Prop) (t : ℝ) : Prop :=
  0 < t ∧ t ≤ 1 / 4 ∧
  (∀ h k l, cvNb H h k l → ∀ m, H m → m ≠ h → 3 * t * (‖k - h‖ + ‖l - h‖) ≤ ‖m - h‖) ∧
  ∀ z, cvArc H t z → ∃ w : P, ∀ y, cvArc H t y → y ≠ z → 0 < cvX w (y - z)

/-- Every point of `H` is exposed. -/
def cvExp (H : P → Prop) : Prop := ∀ h, H h → ∃ w : P, ∀ m, H m → m ≠ h → 0 < cvX w (m - h)

/-- In a set `H` where every point is exposed (hypothesis `he : cvExp H`), two points `k` and `m` of `H` (hypotheses `hk` and `hm`), both distinct from `h ∈ H` (hypotheses `hh`, `hkh : k ≠ h` and `hmh : m ≠ h`), that lie on the same line through `h`, in the sense `cvX (k - h) (m - h) = 0` (hypothesis `h0`), must be the same point: `m = k`. -/
theorem cvExp.par {H : P → Prop} (he : cvExp H) {h k m : P} (hh : H h) (hk : H k) (hm : H m)
    (hkh : k ≠ h) (hmh : m ≠ h) (h0 : cvX (k - h) (m - h) = 0) : m = k := by
  by_contra hmk
  obtain ⟨w, hw⟩ := he h hh
  obtain ⟨w', hw'⟩ := he k hk
  obtain ⟨w'', hw''⟩ := he m hm
  obtain ⟨c, hc⟩ := cv_par (sub_ne_zero.mpr hkh) h0
  have h1 := hw k hk hkh
  have h2 := hw m hm hmh
  rw [hc, cvX_smul_right] at h2
  have hc0 : 0 < c := pos_of_mul_pos_left h2 h1.le
  have h3 := hw' h hh (Ne.symm hkh)
  have h4 := hw' m hm hmk
  have h5 := hw'' h hh (Ne.symm hmh)
  have h6 := hw'' k hk (Ne.symm hmk)
  have e1 : m - k = (1 - c) • (h - k) := by
    have : m - k = (m - h) - (k - h) := by abel
    rw [this, hc]; module
  have e2 : h - m = c • (h - k) := by
    have : h - m = -(m - h) := by abel
    rw [this, hc]; module
  have e3 : k - m = (c - 1) • (h - k) := by
    have : k - m = -(m - k) := by abel
    rw [this, e1]; module
  rw [e1, cvX_smul_right] at h4
  rw [e2, cvX_smul_right] at h5
  rw [e3, cvX_smul_right] at h6
  have h7 : 0 < 1 - c := pos_of_mul_pos_left h4 h3.le
  have h8 : 0 < cvX w'' (h - k) := pos_of_mul_pos_right h5 hc0.le
  have h9 : 0 < c - 1 := pos_of_mul_pos_left h6 h8.le
  linarith

/-- The neighbours are unique up to their order. -/
theorem cvNb.unique {H : P → Prop} (he : cvExp H) {h k l k' l' : P} (h1 : cvNb H h k l)
    (h2 : cvNb H h k' l') : (k' = k ∧ l' = l) ∨ (k' = l ∧ l' = k) := by
  obtain ⟨hh, hk, hl, hne, hc⟩ := h1
  obtain ⟨_, hk', hl', hne', hc'⟩ := h2
  have nk : k ≠ h := fun e => cvX_ne_left hne (sub_eq_zero.mpr e)
  have nl : l ≠ h := fun e => cvX_ne_right hne (sub_eq_zero.mpr e)
  have nk' : k' ≠ h := fun e => cvX_ne_left hne' (sub_eq_zero.mpr e)
  have nl' : l' ≠ h := fun e => cvX_ne_right hne' (sub_eq_zero.mpr e)
  obtain ⟨a, b, ha, hb, e1⟩ := hc _ ⟨k', hk', rfl⟩
  obtain ⟨c, d, hc0, hd, e2⟩ := hc _ ⟨l', hl', rfl⟩
  obtain ⟨a', b', ha', hb', e3⟩ := hc' _ ⟨k, hk, rfl⟩
  obtain ⟨c', d', hc0', hd', e4⟩ := hc' _ ⟨l, hl, rfl⟩
  set u := k - h
  set v := l - h
  -- `u` and `v` in the basis `u`, `v` through the other pair
  have z1 : a' * b + b' * d = 0 := by
    have : cvX u u = (a' * b + b' * d) * cvX u v := by
      nth_rewrite 2 [e3]; rw [e1, e2]
      simp only [cvX_add_right, cvX_smul_right, cvX_self]; ring
    rw [cvX_self] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hne
  have z2 : c' * a + d' * c = 0 := by
    have : cvX v v = (c' * a + d' * c) * cvX v u := by
      nth_rewrite 2 [e4]; rw [e1, e2]
      simp only [cvX_add_right, cvX_smul_right, cvX_self]; ring
    rw [cvX_self] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (by rw [cvX_swap]; exact neg_ne_zero.mpr hne)
  have p1 : 0 ≤ a' * b := by positivity
  have p2 : 0 ≤ b' * d := by positivity
  have p3 : 0 ≤ c' * a := by positivity
  have p4 : 0 ≤ d' * c := by positivity
  have q1 : a' = 0 ∨ b = 0 := mul_eq_zero.mp (by linarith)
  have q2 : b' = 0 ∨ d = 0 := mul_eq_zero.mp (by linarith)
  have q3 : c' = 0 ∨ a = 0 := mul_eq_zero.mp (by linarith)
  have q4 : d' = 0 ∨ c = 0 := mul_eq_zero.mp (by linarith)
  have par1 : b = 0 → k' = k := fun h0 =>
    he.par hh hk hk' nk nk' (by change cvX u _ = 0; rw [e1, h0]; simp [cvX_smul_right, cvX_self])
  have par2 : a = 0 → k' = l := fun h0 =>
    he.par hh hl hk' nl nk' (by change cvX v _ = 0; rw [e1, h0]; simp [cvX_smul_right, cvX_self])
  have par3 : c = 0 → l' = l := fun h0 =>
    he.par hh hl hl' nl nl' (by change cvX v _ = 0; rw [e2, h0]; simp [cvX_smul_right, cvX_self])
  have par4 : d = 0 → l' = k := fun h0 =>
    he.par hh hk hl' nk nl' (by change cvX u _ = 0; rw [e2, h0]; simp [cvX_smul_right, cvX_self])
  have hkl' : k' ≠ l' := by
    rintro rfl; exact hne' (cvX_self _)
  rcases q1 with h0 | h0
  · -- `k` is on the ray of `l'`
    have : k = l' := he.par hh hl' hk nl' nk (by
      change cvX _ u = 0; rw [e3, h0]; simp [cvX_smul_right, cvX_self])
    right
    refine ⟨?_, this.symm⟩
    rcases q3 with h1 | h1
    · have : l = l' := he.par hh hl' hl nl' nl (by
        change cvX _ v = 0; rw [e4, h1]; simp [cvX_smul_right, cvX_self])
      exact absurd (by rw [show u = v by simp only [u, v]; rw [this, ‹k = l'›]]; exact cvX_self v) hne
    · exact par2 h1
  · left
    refine ⟨par1 h0, ?_⟩
    rcases q4 with h1 | h1
    · have : l = k' := he.par hh hk' hl nk' nl (by
        change cvX _ v = 0; rw [e4, h1]; simp [cvX_smul_right, cvX_self])
      exact absurd (by rw [show u = v by simp only [u, v]; rw [this, par1 h0]]; exact cvX_self v) hne
    · exact par3 h1

/-- Finitely many smallness conditions can be met together. -/
theorem cv_small {ι : Type} (S : Finset ι) (A B : ι → ℝ) (hB : ∀ s ∈ S, 0 < B s) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ S, 1 / ((N : ℝ) + 4) * A s ≤ B s := by
  classical
  have h1 : ∀ s, ∃ N₀ : ℕ, s ∈ S → |A s| / B s ≤ N₀ := fun s =>
    (exists_nat_ge (|A s| / B s)).imp fun _ h _ => h
  choose f hf using h1
  refine ⟨S.sup f, fun N hN s hs => ?_⟩
  have h2 : (f s : ℝ) ≤ N := by exact_mod_cast (Finset.le_sup hs).trans hN
  have h3 := hf s hs
  rw [div_le_iff₀ (hB s hs)] at h3
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  have := le_abs_self (A s)
  nlinarith [hB s hs]

/-- If `0 < t` (`ht`), `t ≤ 1 / 4` (`ht4`), `0 < x` (`hx`) and `x ≤ t` (`hxt`), and the first- and second-order perturbations are small against `X + Y`, in the senses `t * (8 * (|X₁| + |Y₁|)) ≤ X + Y` (`h1`) and `t * (8 * (|X₂| + |Y₂|)) ≤ X + Y` (`h2`), with `0 < X + Y` (`h3`), then the perturbed sum stays positive: `0 < (X + (x * X₁ - t * x * (1 - x) * X₂)) + (Y + (x * Y₁ - t * x * (1 - x) * Y₂))`. -/
theorem cv_arc_corner {t X Y X₁ Y₁ X₂ Y₂ x : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hx : 0 < x)
    (hxt : x ≤ t) (h1 : t * (8 * (|X₁| + |Y₁|)) ≤ X + Y) (h2 : t * (8 * (|X₂| + |Y₂|)) ≤ X + Y)
    (h3 : 0 < X + Y) :
    0 < (X + (x * X₁ - t * x * (1 - x) * X₂)) + (Y + (x * Y₁ - t * x * (1 - x) * Y₂)) := by
  have a1 : -(t * (|X₁| + |Y₁|)) ≤ x * (X₁ + Y₁) := by
    have := neg_abs_le X₁; have := neg_abs_le Y₁
    have h5 : x * (|X₁| + |Y₁|) ≤ t * (|X₁| + |Y₁|) := by gcongr
    nlinarith
  have a2 : t * x * (1 - x) * (X₂ + Y₂) ≤ t * (|X₂| + |Y₂|) := by
    have := le_abs_self X₂; have := le_abs_self Y₂
    have h5 : x * (1 - x) ≤ 1 := by nlinarith
    have h6 : 0 ≤ x * (1 - x) := mul_nonneg hx.le (by linarith)
    have h7 : (x * (1 - x)) * (X₂ + Y₂) ≤ 1 * (|X₂| + |Y₂|) := by
      calc _ ≤ (x * (1 - x)) * (|X₂| + |Y₂|) := by gcongr
        _ ≤ _ := by gcongr
    nlinarith
  nlinarith

/-- If `0 < t` (`ht`), `t ≤ 1 / 4` (`ht4`), `0 < x` (`hx`) and `x ≤ t` (`hxt`), then the second-order term `t * x * (1 - x)` is nonnegative, at most `t * x`, and strictly smaller than `x`: `0 ≤ t * x * (1 - x) ∧ t * x * (1 - x) ≤ t * x ∧ t * x * (1 - x) < x`. -/
theorem cv_kap {t x : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hx : 0 < x) (hxt : x ≤ t) :
    0 ≤ t * x * (1 - x) ∧ t * x * (1 - x) ≤ t * x ∧ t * x * (1 - x) < x := by
  have h1 : 0 < t * x := mul_pos ht hx
  have h2 : 0 ≤ (1 / 4 - t) * x := mul_nonneg (sub_nonneg.2 ht4) hx.le
  have h3 : 0 < t * x * x := mul_pos h1 hx
  refine ⟨mul_nonneg h1.le (by linarith), by linarith, by linarith⟩

/-- If `0 ≤ c` (`h0`) and `c ≤ t` (`h`), then scaling by `c` changes `|a|` by at most the factor `t`: `|c * a| ≤ t * |a|`. There is no sign hypothesis on `t` or `a`. -/
theorem cv_abs_mul {c t a : ℝ} (h0 : 0 ≤ c) (h : c ≤ t) : |c * a| ≤ t * |a| := by
  rw [abs_mul, abs_of_nonneg h0]; gcongr

/-- The near-corner case of the arc positivity estimate. If `0 < t` (`ht`), `t ≤ 1 / 4` (`ht4`), `0 < x` (`hx`), `x ≤ t` (`hxt`), `0 < x₀` (`hx0`) and `x₀ ≤ t` (`hx0t`), and the perturbations are small against `1`, in the senses `t * (8 * (|X₁| + |Y₁|)) ≤ 1` (`h1`) and `t * (8 * (|X₂| + |Y₂|)) ≤ 1` (`h2`), with `0 ≤ Y₁` (`hY`), then `0 < t * (1 - 2 * x₀) * (1 + (x * X₁ - t * x * (1 - x) * X₂)) + (0 + (x * Y₁ - t * x * (1 - x) * Y₂)) + t * x₀ ^ 2`, where the unperturbed second coordinate is `0` and the first is `1`. -/
theorem cv_arc_near {t x x₀ X₁ Y₁ X₂ Y₂ : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hx : 0 < x)
    (hxt : x ≤ t) (hx0 : 0 < x₀) (hx0t : x₀ ≤ t) (h1 : t * (8 * (|X₁| + |Y₁|)) ≤ 1)
    (h2 : t * (8 * (|X₂| + |Y₂|)) ≤ 1) (hY : 0 ≤ Y₁) :
    0 < t * (1 - 2 * x₀) * (1 + (x * X₁ - t * x * (1 - x) * X₂)) +
      (0 + (x * Y₁ - t * x * (1 - x) * Y₂)) + t * x₀ ^ 2 := by
  obtain ⟨k0, k1, k2⟩ := cv_kap ht ht4 hx hxt
  have a1 := abs_le.mp (cv_abs_mul (a := X₁) hx.le hxt)
  have a2 := abs_le.mp (cv_abs_mul (a := X₂) k0 (k2.le.trans hxt))
  have a3 := abs_le.mp (cv_abs_mul (a := Y₂) k0 k1)
  have p1 : 0 ≤ t * |X₁| := by positivity
  have p2 : 0 ≤ t * |X₂| := by positivity
  have p3 : 0 ≤ t * |Y₁| := by positivity
  have p4 : 0 ≤ t * |Y₂| := by positivity
  have b1 : 3 / 4 ≤ 1 + (x * X₁ - t * x * (1 - x) * X₂) := by linarith [a1.1, a2.2]
  have b2 : t * x * |Y₂| ≤ t * (1 / 8) := by
    have : x * |Y₂| ≤ t * |Y₂| := by gcongr
    have : t * (x * |Y₂|) ≤ t * (1 / 8) := by gcongr; linarith
    linarith
  have b3 : 0 ≤ x * Y₁ := by positivity
  have b4 : t * (1 / 2) * (3 / 4) ≤ t * (1 - 2 * x₀) * (1 + (x * X₁ - t * x * (1 - x) * X₂)) := by
    have c0 : t * (1 / 2) ≤ t * (1 - 2 * x₀) := by gcongr; linarith
    exact mul_le_mul c0 b1 (by norm_num) (le_trans (by positivity) c0)
  have b5 : 0 ≤ t * x₀ ^ 2 := by positivity
  linarith [a3.2]

/-- The far case of the arc positivity estimate. If `0 < t` (`ht`), `t ≤ 1 / 4` (`ht4`), `0 < x` (`hx`), `x ≤ t` (`hxt`), `0 < x₀` (`hx0`) and `x₀ ≤ t` (`hx0t`), and the perturbations are small against `Y`, in the senses `t * (8 * (|X₁| + |Y₁|)) ≤ Y` (`h1`) and `t * (8 * (|X₂| + |Y₂|)) ≤ Y` (`h2`), with `0 ≤ X` (`hX`) and `0 ≤ Y` (`hY`), then `0 < t * (1 - 2 * x₀) * (X + (x * X₁ - t * x * (1 - x) * X₂)) + (Y + (x * Y₁ - t * x * (1 - x) * Y₂)) + t * x₀ ^ 2`. -/
theorem cv_arc_far {t x x₀ X Y X₁ Y₁ X₂ Y₂ : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hx : 0 < x)
    (hxt : x ≤ t) (hx0 : 0 < x₀) (hx0t : x₀ ≤ t) (h1 : t * (8 * (|X₁| + |Y₁|)) ≤ Y)
    (h2 : t * (8 * (|X₂| + |Y₂|)) ≤ Y) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 < t * (1 - 2 * x₀) * (X + (x * X₁ - t * x * (1 - x) * X₂)) +
      (Y + (x * Y₁ - t * x * (1 - x) * Y₂)) + t * x₀ ^ 2 := by
  obtain ⟨k0, k1, k2⟩ := cv_kap ht ht4 hx hxt
  have a1 := abs_le.mp (cv_abs_mul (a := X₁) hx.le hxt)
  have a2 := abs_le.mp (cv_abs_mul (a := X₂) k0 (k2.le.trans hxt))
  have a3 := abs_le.mp (cv_abs_mul (a := Y₂) k0 (k2.le.trans hxt))
  have a4 := abs_le.mp (cv_abs_mul (a := Y₁) hx.le hxt)
  have p1 : 0 ≤ t * |X₁| := by positivity
  have p2 : 0 ≤ t * |X₂| := by positivity
  have p3 : 0 ≤ t * |Y₁| := by positivity
  have p4 : 0 ≤ t * |Y₂| := by positivity
  have b1 : -(Y / 4) ≤ X + (x * X₁ - t * x * (1 - x) * X₂) := by linarith [a1.1, a2.2]
  have c0 : 0 ≤ t * (1 - 2 * x₀) := mul_nonneg ht.le (by linarith)
  have c1 : t * (1 - 2 * x₀) ≤ 1 := by nlinarith
  have b4 := mul_le_mul_of_nonneg_left b1 c0
  have b6 : t * (1 - 2 * x₀) * (Y / 4) ≤ 1 * (Y / 4) := by gcongr
  have b5 : 0 < t * x₀ ^ 2 := by positivity
  linarith [a3.2, a4.1]

/-- **For every polygon some parameter is small enough.** -/
theorem cvGood_exists (H : P → Prop) (hf : {y | H y}.Finite) (he : cvExp H)
    (hn : ∀ h, H h → ∃ k l, cvNb H h k l) : ∃ N : ℕ, cvGood H (1 / ((N : ℝ) + 4)) := by
  classical
  let F := hf.toFinset
  have hF : ∀ y, y ∈ F ↔ H y := fun y => by simp [F]
  let cX : P → P → P → P → ℝ := fun h k l y => cvX y (l - h) / cvX (k - h) (l - h)
  let cY : P → P → P → P → ℝ := fun h k l y => cvX (k - h) y / cvX (k - h) (l - h)
  -- the conditions
  let S := (F ×ˢ F ×ˢ F ×ˢ F ×ˢ F ×ˢ F).filter fun s => cvNb H s.1 s.2.1 s.2.2.1
  let A : P × P × P × P × P × P → ℝ := fun s =>
    8 * (|cX s.1 s.2.1 s.2.2.1 (s.2.2.2.1 - s.2.2.2.2.1)| +
      |cY s.1 s.2.1 s.2.2.1 (s.2.2.2.1 - s.2.2.2.2.1)|)
  obtain ⟨N₁, h1⟩ := cv_small S A (fun _ => 1) (fun _ _ => one_pos)
  obtain ⟨N₂, h2⟩ := cv_small (S.filter fun s => s.2.2.2.2.2 ≠ s.1 ∧ s.2.2.2.2.2 ≠ s.2.1) A
    (fun s => cY s.1 s.2.1 s.2.2.1 (s.2.2.2.2.2 - s.1)) (by
      rintro ⟨h, k, l, m₁, m₂, m⟩ hs
      simp only [S, Finset.mem_filter, Finset.mem_product, hF] at hs
      obtain ⟨⟨⟨_, hk, _, _, _, hm⟩, hnb⟩, hmh, hmk⟩ := hs
      obtain ⟨a, b, ha, hb, e⟩ := hnb.2.2.2.2 _ ⟨m, hm, rfl⟩
      have hne := hnb.2.2.2.1
      have : cY h k l (m - h) = b := by
        simp only [cY]; rw [e, cvX_add_right, cvX_smul_right, cvX_smul_right, cvX_self, mul_zero,
          zero_add, mul_div_assoc, div_self hne, mul_one]
      simp only []; rw [this]
      refine lt_of_le_of_ne hb fun h0 => hmk ?_
      refine he.par hnb.1 hk hm (fun e => cvX_ne_left hne (sub_eq_zero.mpr e)) hmh ?_
      rw [e, ← h0]; simp [cvX_smul_right, cvX_self])
  obtain ⟨N₃, h3⟩ := cv_small (S.filter fun s => s.2.2.2.2.2 ≠ s.1) A
    (fun s => cX s.1 s.2.1 s.2.2.1 (s.2.2.2.2.2 - s.1) + cY s.1 s.2.1 s.2.2.1 (s.2.2.2.2.2 - s.1))
    (by
      rintro ⟨h, k, l, m₁, m₂, m⟩ hs
      simp only [S, Finset.mem_filter, Finset.mem_product, hF] at hs
      obtain ⟨⟨⟨_, hk, _, _, _, hm⟩, hnb⟩, hmh⟩ := hs
      obtain ⟨a, b, ha, hb, e⟩ := hnb.2.2.2.2 _ ⟨m, hm, rfl⟩
      have hne := hnb.2.2.2.1
      have e1 : cY h k l (m - h) = b := by
        simp only [cY]; rw [e, cvX_add_right, cvX_smul_right, cvX_smul_right, cvX_self, mul_zero,
          zero_add, mul_div_assoc, div_self hne, mul_one]
      have e2 : cX h k l (m - h) = a := by
        simp only [cX]; rw [e, cvX_add_left, cvX_smul_left, cvX_smul_left, cvX_self, mul_zero,
          add_zero, mul_div_assoc, div_self hne, mul_one]
      simp only []; rw [e1, e2]
      rcases ha.eq_or_lt with h0 | h0
      · rcases hb.eq_or_lt with h1 | h1
        · rw [← h0, ← h1] at e; simp at e; exact absurd (sub_eq_zero.mp e) hmh
        · linarith
      · linarith)
  obtain ⟨N₄, h4⟩ := cv_small (S.filter fun s => s.2.2.2.2.2 ≠ s.1)
    (fun s => 3 * (‖s.2.1 - s.1‖ + ‖s.2.2.1 - s.1‖)) (fun s => ‖s.2.2.2.2.2 - s.1‖) (by
      rintro ⟨h, k, l, m₁, m₂, m⟩ hs
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hs).2))
  let N := N₁ + N₂ + N₃ + N₄
  refine ⟨N, ?_⟩
  replace h1 := h1 N (by omega)
  replace h2 := h2 N (by omega)
  replace h3 := h3 N (by omega)
  replace h4 := h4 N (by omega)
  have ht : (0:ℝ) < 1 / ((N : ℝ) + 4) := by positivity
  have ht4 : 1 / ((N : ℝ) + 4) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); have : (0:ℝ) ≤ N := by positivity
    linarith
  generalize 1 / ((N : ℝ) + 4) = t at *
  have memS : ∀ {h k l m₁ m₂ m}, cvNb H h k l → H m₁ → H m₂ → H m → (h, k, l, m₁, m₂, m) ∈ S := by
    intro h k l m₁ m₂ m hnb a b c
    simp only [S, Finset.mem_filter, Finset.mem_product, hF]
    exact ⟨⟨hnb.1, hnb.2.1, hnb.2.2.1, a, b, c⟩, hnb⟩
  refine ⟨ht, ht4, ?_, ?_⟩
  · intro h k l hnb m hm hmh
    have := h4 (h, k, l, m, m, m) (Finset.mem_filter.mpr ⟨memS hnb hm hm hm, hmh⟩)
    simp only [] at this; linarith
  -- coordinates are linear
  have cXa : ∀ h k l y z, cX h k l (y + z) = cX h k l y + cX h k l z := fun h k l y z => by
    simp only [cX, cvX_add_left, add_div]
  have cYa : ∀ h k l y z, cY h k l (y + z) = cY h k l y + cY h k l z := fun h k l y z => by
    simp only [cY, cvX_add_right, add_div]
  have cXm : ∀ h k l (c : ℝ) y, cX h k l (c • y) = c * cX h k l y := fun h k l c y => by
    simp only [cX, cvX_smul_left, mul_div_assoc]
  have cYm : ∀ h k l (c : ℝ) y, cY h k l (c • y) = c * cY h k l y := fun h k l c y => by
    simp only [cY, cvX_smul_right, mul_div_assoc]
  have cXs : ∀ h k l y z, cX h k l (y - z) = cX h k l y - cX h k l z := fun h k l y z => by
    simp only [cX, cvX_sub_left, sub_div]
  have cYs : ∀ h k l y z, cY h k l (y - z) = cY h k l y - cY h k l z := fun h k l y z => by
    simp only [cY, cvX_sub_right, sub_div]
  have cXu : ∀ h k l, cvNb H h k l → cX h k l (k - h) = 1 ∧ cY h k l (k - h) = 0 := fun h k l hn =>
    ⟨div_self hn.2.2.2.1, by simp only [cY, cvX_self, zero_div]⟩
  have cXv : ∀ h k l, cvNb H h k l → cX h k l (l - h) = 0 ∧ cY h k l (l - h) = 1 := fun h k l hn =>
    ⟨by simp only [cX, cvX_self, zero_div], div_self hn.2.2.2.1⟩
  have cpos : ∀ h k l, cvNb H h k l → ∀ m, H m → 0 ≤ cX h k l (m - h) ∧ 0 ≤ cY h k l (m - h) := by
    intro h k l hn m hm
    obtain ⟨a, b, ha, hb, e⟩ := hn.2.2.2.2 _ ⟨m, hm, rfl⟩
    rw [e, cXa, cYa, cXm, cXm, cYm, cYm, (cXu h k l hn).1, (cXu h k l hn).2, (cXv h k l hn).1,
      (cXv h k l hn).2]
    constructor <;> linarith
  -- the functional `c₁ X + c₂ Y`
  have fn : ∀ h k l, cvNb H h k l → ∀ c₁ c₂ : ℝ, ∃ w : P, ∀ y,
      cvX w y = c₁ * cX h k l y + c₂ * cY h k l y := by
    intro h k l hn c₁ c₂
    refine ⟨(c₂ / cvX (k - h) (l - h)) • (k - h) - (c₁ / cvX (k - h) (l - h)) • (l - h), fun y => ?_⟩
    simp only [cX, cY]
    generalize k - h = u
    generalize l - h = v
    simp only [cvX_sub_left, cvX_smul_left]
    rw [cvX_swap v y]; ring
  rintro z (hz | ⟨h, k, l, x₀, hn0, hx0, hx0t, rfl⟩)
  · -- a corner
    obtain ⟨k, l, hnb⟩ := hn z hz
    obtain ⟨w, hw⟩ := fn z k l hnb 1 1
    refine ⟨w, fun y hy hyz => ?_⟩
    rw [hw, one_mul, one_mul]
    rcases hy with hy | ⟨h', k', l', x, hn', hx, hxt, rfl⟩
    · have a := h3 (z, k, l, z, z, y) (Finset.mem_filter.mpr ⟨memS hnb hz hz hy, hyz⟩)
      simp only [A, sub_self] at a
      obtain ⟨p1, p2⟩ := cpos z k l hnb y hy
      rcases p1.eq_or_lt with q1 | q1
      · rcases p2.eq_or_lt with q2 | q2
        · exfalso
          apply hyz
          have := cv_coord hnb.2.2.2.1 (y - z)
          change y - z = cX z k l (y - z) • _ + cY z k l (y - z) • _ at this
          rw [← q1, ← q2, zero_smul, zero_smul, add_zero] at this
          exact sub_eq_zero.mp this
        · linarith
      · linarith
    · by_cases hhz : h' = z
      · subst hhz
        have e : cvU t h' k' l' x - h' = x • (k' - h') - (t * x * (1 - x)) • (l' - h') := by
          rw [cvU, add_sub_cancel_left]
        have hc : t * x * (1 - x) < x := (cv_kap ht ht4 hx hxt).2.2
        rw [e]
        rcases cvNb.unique he hnb hn' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rw [cXs, cYs, cXm, cXm, cYm, cYm, (cXu _ _ _ hnb).1, (cXu _ _ _ hnb).2,
            (cXv _ _ _ hnb).1, (cXv _ _ _ hnb).2] <;> linarith
      · have a1 := h3 (z, k, l, k', h', h') (Finset.mem_filter.mpr
          ⟨memS hnb hn'.2.1 hn'.1 hn'.1, hhz⟩)
        have a2 := h3 (z, k, l, l', h', h') (Finset.mem_filter.mpr
          ⟨memS hnb hn'.2.2.1 hn'.1 hn'.1, hhz⟩)
        have e : cvU t h' k' l' x - z = (h' - z) + (x • (k' - h') - (t * x * (1 - x)) • (l' - h')) := by
          rw [cvU]; abel
        rw [e, cXa, cYa, cXs z k l (x • (k' - h')), cYs z k l (x • (k' - h')), cXm, cXm, cYm, cYm]
        have a3 : 0 < cX z k l (h' - z) + cY z k l (h' - z) := by
          obtain ⟨p1, p2⟩ := cpos z k l hnb h' hn'.1
          rcases p1.eq_or_lt with q1 | q1
          · rcases p2.eq_or_lt with q2 | q2
            · exfalso
              apply hhz
              have := cv_coord hnb.2.2.2.1 (h' - z)
              change h' - z = cX z k l (h' - z) • _ + cY z k l (h' - z) • _ at this
              rw [← q1, ← q2, zero_smul, zero_smul, add_zero] at this
              exact sub_eq_zero.mp this
            · linarith
          · linarith
        exact cv_arc_corner ht ht4 hx hxt a1 a2 a3
  · -- a point of an arc
    obtain ⟨w, hw⟩ := fn h k l hn0 (t * (1 - 2 * x₀)) 1
    refine ⟨w, fun y hy hyz => ?_⟩
    have ez : cvU t h k l x₀ - h = x₀ • (k - h) - (t * x₀ * (1 - x₀)) • (l - h) := by
      rw [cvU, add_sub_cancel_left]
    have e0 : cvX w (y - cvU t h k l x₀) = cvX w (y - h) - cvX w (cvU t h k l x₀ - h) := by
      rw [← cvX_sub_right]; congr 1; abel
    rw [e0, hw, hw, one_mul, one_mul, ez, cXs h k l (x₀ • (k - h)), cYs h k l (x₀ • (k - h)), cXm, cXm, cYm, cYm, (cXu _ _ _ hn0).1,
      (cXu _ _ _ hn0).2, (cXv _ _ _ hn0).1, (cXv _ _ _ hn0).2]
    have hs : (0:ℝ) < 1 - 2 * x₀ := by linarith
    have hx2 : 0 < t * x₀ ^ 2 := by positivity
    rcases hy with hy | ⟨h', k', l', x, hn', hx, hxt, rfl⟩
    · obtain ⟨p1, p2⟩ := cpos h k l hn0 y hy
      have : 0 ≤ t * (1 - 2 * x₀) * cX h k l (y - h) := by positivity
      nlinarith
    · by_cases hh' : h' = h
      · subst hh'
        have e : cvU t h' k' l' x - h' = x • (k' - h') - (t * x * (1 - x)) • (l' - h') := by
          rw [cvU, add_sub_cancel_left]
        rw [e]
        rcases cvNb.unique he hn0 hn' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hne : x ≠ x₀ := by rintro rfl; exact hyz rfl
          rw [cXs, cYs, cXm, cXm, cYm, cYm, (cXu _ _ _ hn0).1, (cXu _ _ _ hn0).2,
            (cXv _ _ _ hn0).1, (cXv _ _ _ hn0).2]
          have : 0 < t * (x - x₀) ^ 2 := by
            have := sub_ne_zero.mpr hne; positivity
          nlinarith
        · rw [cXs, cYs, cXm, cXm, cYm, cYm, (cXu _ _ _ hn0).1, (cXu _ _ _ hn0).2,
            (cXv _ _ _ hn0).1, (cXv _ _ _ hn0).2]
          have h5 : t * (1 - 2 * x₀) * (t * x * (1 - x)) ≤ 1 * x := by
            have h6 : t * x * (1 - x) ≤ x := (cv_kap ht ht4 hx hxt).2.2.le
            have h7 : 0 ≤ t * x * (1 - x) := mul_nonneg (by positivity) (by linarith)
            have h8 : t * (1 - 2 * x₀) ≤ 1 := by nlinarith
            exact mul_le_mul h8 h6 h7 zero_le_one
          nlinarith
      · have e : cvU t h' k' l' x - h =
            (h' - h) + (x • (k' - h') - (t * x * (1 - x)) • (l' - h')) := by rw [cvU]; abel
        rw [e, cXa, cYa, cXs h k l (x • (k' - h')), cYs h k l (x • (k' - h')), cXm, cXm, cYm, cYm]
        obtain ⟨p1, p2⟩ := cpos h k l hn0 h' hn'.1
        have m1 := memS hn0 hn'.2.1 hn'.1 hn'.1
        have m2 := memS hn0 hn'.2.2.1 hn'.1 hn'.1
        obtain ⟨hk1, hk2⟩ := cpos h k l hn0 k' hn'.2.1
        by_cases hk' : h' = k
        · subst hk'
          have b1 := h1 _ m1
          have b2 := h1 _ m2
          have dY : cY h h' l (k' - h') = cY h h' l (k' - h) := by
            have : k' - h' = (k' - h) - (h' - h) := by abel
            rw [this, cYs, (cXu _ _ _ hn0).2, sub_zero]
          have := cv_arc_near ht ht4 hx hxt hx0 hx0t b1 b2 (by simp only []; rw [dY]; exact hk2)
          rw [(cXu _ _ _ hn0).1, (cXu _ _ _ hn0).2]
          simp only [] at this
          linarith
        · have b1 := h2 _ (Finset.mem_filter.mpr ⟨m1, hh', hk'⟩)
          have b2 := h2 _ (Finset.mem_filter.mpr ⟨m2, hh', hk'⟩)
          have := cv_arc_far ht ht4 hx hxt hx0 hx0t b1 b2 p1 p2
          simp only [] at this
          linarith

/-! ## Similarities -/

/-- A linear similarity with the ratio `c`. -/
structure cvSim (φ : P ≃ₗ[ℝ] P) (c : ℝ) : Prop where
  pos : 0 < c
  norm : ∀ v, ‖φ v‖ = c * ‖v‖
  cross : ∃ d : ℝ, |d| = c ^ 2 ∧ ∀ u v, cvX (φ u) (φ v) = d * cvX u v

theorem cvSim.symm {φ : P ≃ₗ[ℝ] P} {c : ℝ} (h : cvSim φ c) : cvSim φ.symm c⁻¹ := by
  have hc := h.pos
  refine ⟨inv_pos.mpr hc, fun v => ?_, ?_⟩
  · have := h.norm (φ.symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this, inv_mul_cancel_left₀ hc.ne']
  · obtain ⟨d, hd, hX⟩ := h.cross
    have hd0 : d ≠ 0 := by rintro rfl; rw [abs_zero] at hd; have := pow_pos hc 2; linarith
    refine ⟨d⁻¹, by rw [abs_inv, hd, inv_pow], fun u v => ?_⟩
    have := hX (φ.symm u) (φ.symm v)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
    rw [this, inv_mul_cancel_left₀ hd0]

/-- A linear similarity preserves non-degeneracy of the cross product: if `h : cvSim φ c`, then for arbitrary `u v : P`, `cvX (φ u) (φ v) ≠ 0 ↔ cvX u v ≠ 0`. This uses that `h.cross` scales `cvX` by a factor `d` with `|d| = c ^ 2` and `0 < c`, so `d ≠ 0`. -/
theorem cvSim.X_ne {φ : P ≃ₗ[ℝ] P} {c : ℝ} (h : cvSim φ c) {u v : P} :
    cvX (φ u) (φ v) ≠ 0 ↔ cvX u v ≠ 0 := by
  obtain ⟨d, hd, hX⟩ := h.cross
  have hd0 : d ≠ 0 := by rintro rfl; rw [abs_zero] at hd; have := pow_pos h.pos 2; linarith
  rw [hX]; simp [hd0]

/-- The frame of a robot, as a linear similarity. -/
theorem cv_loc (f : Frame) : ∃ (φ : P ≃ₗ[ℝ] P) (c : ℝ), cvSim φ c ∧ (∀ v, loc f v = φ v) ∧
    ∀ v, glo f v = φ.symm v := by
  have hs := f.scale_pos
  have ho := f.orthogonal
  have o1 := congrFun (congrFun ho 0) 0
  have o2 := congrFun (congrFun ho 0) 1
  have o3 := congrFun (congrFun ho 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at o1 o2 o3
  have hgl : ∀ v, glo f (loc f v) = v := by
    intro v
    simp only [glo, loc, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [Frame.rot_rot_transpose]
  have hlg : ∀ v, loc f (glo f v) = v := by
    intro v
    simp only [glo, loc, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [Frame.rot_transpose_rot]
  have l0 : ∀ v : P, loc f v 0 = f.scale * (f.R 0 0 * v 0 + f.R 0 1 * v 1) := fun v => by
    simp [loc, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have l1 : ∀ v : P, loc f v 1 = f.scale * (f.R 1 0 * v 0 + f.R 1 1 * v 1) := fun v => by
    simp [loc, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let φ : P ≃ₗ[ℝ] P :=
    { toFun := loc f
      invFun := glo f
      map_add' := fun u v => by
        apply cv_ext <;> simp only [PiLp.add_apply, l0, l1] <;> ring
      map_smul' := fun a u => by
        apply cv_ext <;> simp only [PiLp.smul_apply, l0, l1, smul_eq_mul, RingHom.id_apply] <;> ring
      left_inv := hgl
      right_inv := hlg }
  refine ⟨φ, f.scale, ⟨hs, fun v => ?_, f.scale ^ 2 * (f.R 0 0 * f.R 1 1 - f.R 0 1 * f.R 1 0), ?_,
    fun u v => ?_⟩, fun v => rfl, fun v => rfl⟩
  · change ‖loc f v‖ = _
    have : ‖loc f v‖ ^ 2 = (f.scale * ‖v‖) ^ 2 := by
      rw [cv_norm_sq, mul_pow, cv_norm_sq, l0, l1]
      linear_combination f.scale ^ 2 * (v 0 ^ 2 * o1 + 2 * v 0 * v 1 * o2 + v 1 ^ 2 * o3)
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this
  · have : (f.R 0 0 * f.R 1 1 - f.R 0 1 * f.R 1 0) ^ 2 = 1 := by
      linear_combination o1 * (f.R 0 1 * f.R 0 1 + f.R 1 1 * f.R 1 1) + o3 -
        (f.R 0 0 * f.R 0 1 + f.R 1 0 * f.R 1 1) * o2
    have h1 : |f.R 0 0 * f.R 1 1 - f.R 0 1 * f.R 1 0| = 1 := by
      rcases mul_self_eq_one_iff.mp ((sq _).symm.trans this) with h | h <;> rw [h] <;> simp
    rw [abs_mul, h1, mul_one, abs_of_nonneg (by positivity)]
  · change cvX (loc f u) (loc f v) = _
    simp only [cvX, l0, l1]; ring

/-! ## The configuration after the shift of the corners -/

/-- The base configuration of the second stage: `Cr` are the corners, every other robot is strictly
inside, and no line through a corner holds two other robots that are not corners. -/
structure cvS2 {n : ℕ} (p : Fin n → P) (Cr : Fin n → Prop) : Prop where
  base : cvBase p
  cor : ∀ h, Cr h → cvCor p h
  int : ∀ w : P, w ≠ 0 → ∀ j, ¬ Cr j → ∃ h, Cr h ∧ cvX w (p h - p j) < 0
  gen : ∀ h i j, Cr h → ¬ Cr i → ¬ Cr j → i ≠ j → cvD p h i j ≠ 0

/-- **After every corner has shifted**, the configuration is a base of the second stage. -/
theorem cvS2.of_shift {n : ℕ} {p q : Fin n → P} (hp : cvBase p)
    (hc : ∀ h, cvCor p h → ∃ d, cvShift p h d ∧ q h = p h + d)
    (hn : ∀ i, ¬ cvCor p i → q i = p i) : cvS2 q (cvCor p) := by
  have hm : cvMix p q := by
    intro i
    by_cases hi : cvCor p i
    · obtain ⟨d, hd, e⟩ := hc i hi
      exact Or.inr ⟨hi, d, 1, hd, one_pos, le_rfl, by rw [one_smul, e]⟩
    · exact Or.inl (hn i hi)
  refine ⟨hp.pert_inj hm.slack, fun h hh => hm.cor hp hh, ?_, ?_⟩
  · intro w hw j hj
    obtain ⟨h, hh, hs⟩ := cv_support hp.1 j hw
    obtain ⟨d, hd, e⟩ := hc h hh
    refine ⟨h, hh, ?_⟩
    have h1 := hd.2.1 w hw hs
    have h2 := hs j
    have : cvX w (q h - q j) = cvX w d - cvX w (p j - p h) := by
      rw [← cvX_sub_right, e, hn j hj]; congr 1; abel
    rw [this]; linarith
  · intro h i j hh hi hj hij
    refine hm.D_ne hp hh hi hj hij ?_
    obtain ⟨d, hd, e⟩ := hc h hh
    intro e'
    rw [e'] at e
    have hd0 : d = 0 := by simpa using e.symm
    exact cvX_ne_left (hd.2.2 i (by rintro rfl; exact hi hh) hi) hd0

/-- The positions of the corners. -/
def cvSet {n : ℕ} (p : Fin n → P) (Cr : Fin n → Prop) (y : P) : Prop := ∃ m, Cr m ∧ y = p m

/-- The corner-position set `{y | cvSet p Cr y}` is finite. By the definition of `cvSet`, each such `y` is `p m` for some `m : Fin n` with `Cr m`, so the set is a subset of the range of `p`. There are no hypotheses on `p` or `Cr`. -/
theorem cvSet_finite {n : ℕ} (p : Fin n → P) (Cr : Fin n → Prop) : {y | cvSet p Cr y}.Finite :=
  (Set.finite_range p).subset (by rintro y ⟨m, _, rfl⟩; exact ⟨m, rfl⟩)

/-- If `h : cvS2 p Cr`, then every corner position is exposed: `cvExp (cvSet p Cr)`. That is, for each `h` with `cvSet p Cr h` there is a vector `w : P` with `0 < cvX w (m - h)` for every `m` with `cvSet p Cr m` and `m ≠ h`; this is the `cor` field of `cvS2`, read through the definition of `cvSet`. -/
theorem cvS2.exp {n : ℕ}
    {p : Fin n → P} {Cr : Fin n → Prop} (h : cvS2 p Cr) : cvExp (cvSet p Cr) := by
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨w, hw⟩ := h.cor m hm
  refine ⟨w, ?_⟩
  rintro _ ⟨j, _, rfl⟩ hne
  exact hw j (by rintro rfl; exact hne rfl)

/-- Robots that are not corners are strictly inside the angle at a corner. -/
theorem cvS2.inside {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop} (h : cvS2 p Cr) {o k l : P}
    (hn : cvNb (cvSet p Cr) o k l) {i : Fin n} (hi : ¬ Cr i) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ p i - o = a • (k - o) + b • (l - o) := by
  obtain ⟨_, _, _, hne, hc⟩ := hn
  set u := k - o
  set v := l - o
  have hsq : 0 < cvX u v * cvX u v := mul_self_pos.mpr hne
  have key : ∀ w : P, w ≠ 0 → (∀ m, Cr m → 0 ≤ cvX w (p m - o)) → 0 < cvX w (p i - o) := by
    intro w hw hs
    obtain ⟨m, hm, hlt⟩ := h.int w hw i hi
    have h1 := hs m hm
    have : cvX w (p i - o) = cvX w (p m - o) - cvX w (p m - p i) := by
      rw [← cvX_sub_right]; congr 1; abel
    linarith
  have hu := key (cvX u v • u) (smul_ne_zero hne (cvX_ne_left hne)) (by
    intro m hm
    obtain ⟨a, b, ha, hb, e⟩ := hc _ ⟨p m, ⟨m, hm, rfl⟩, rfl⟩
    rw [e, cvX_smul_left, cvX_add_right, cvX_smul_right, cvX_smul_right, cvX_self]
    have := mul_nonneg hb hsq.le; linarith)
  have hv := key (-(cvX u v) • v) (smul_ne_zero (neg_ne_zero.mpr hne) (cvX_ne_right hne)) (by
    intro m hm
    obtain ⟨a, b, ha, hb, e⟩ := hc _ ⟨p m, ⟨m, hm, rfl⟩, rfl⟩
    rw [e, cvX_smul_left, cvX_add_right, cvX_smul_right, cvX_smul_right, cvX_self, cvX_swap u v]
    have := mul_nonneg ha hsq.le; linarith)
  rw [cvX_smul_left] at hu hv
  refine ⟨_, _, ?_, ?_, cv_coord hne _⟩
  · have : cvX (p i - o) v / cvX u v = (-(cvX u v) * cvX v (p i - o)) / (cvX u v * cvX u v) := by
      rw [cvX_swap v (p i - o)]; field_simp
    rw [this]; positivity
  · have : cvX u (p i - o) / cvX u v = (cvX u v * cvX u (p i - o)) / (cvX u v * cvX u v) := by
      field_simp
    rw [this]; positivity

/-- Every corner has neighbours. -/
theorem cvS2.nb {n : ℕ}
    {p : Fin n → P} {Cr : Fin n → Prop} (h : cvS2 p Cr) {m : Fin n} (hm : Cr m) :
    ∃ k l, cvNb (cvSet p Cr) (p m) k l := by
  classical
  obtain ⟨w, hw⟩ := h.cor m hm
  have hx : ∃ x, x ≠ m := by
    obtain ⟨i, j, k, hD⟩ := h.base.2
    by_contra hc; push Not at hc
    rw [hc i, hc j] at hD
    exact hD (by simp [cvD, cvX_zero_left])
  obtain ⟨x₀, hx₀⟩ := hx
  obtain ⟨y₀, hy₀⟩ := h.base.third hx₀.symm
  have hy₀h : y₀ ≠ m := by
    rintro rfl; exact hy₀ (by simp [cvD, cvX_zero_right])
  obtain ⟨k, hk, l, hl, hne, hcone⟩ := cv_extreme (Finset.univ.filter (· ≠ m)) (fun x => p x - p m) w
    (fun x hx => hw x (Finset.mem_filter.mp hx).2) (by simpa using hx₀) (by simpa using hy₀h) hy₀
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hl hcone
  have hsq : 0 < cvX (p k - p m) (p l - p m) * cvX (p k - p m) (p l - p m) :=
    mul_self_pos.mpr hne
  have cone : ∀ x, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ p x - p m = a • (p k - p m) + b • (p l - p m) := by
    intro x
    by_cases hx : x = m
    · exact ⟨0, 0, le_rfl, le_rfl, by rw [hx]; simp⟩
    · exact hcone _ ⟨x, hx, rfl⟩
  have key : ∀ w : P, w ≠ 0 → (∀ x, 0 ≤ cvX w (p x - p m)) → ∀ i, cvX w (p i - p m) = 0 → Cr i := by
    intro w hw hs i h0
    by_contra hi
    obtain ⟨j, _, hlt⟩ := h.int w hw i hi
    have h1 := hs j
    have : cvX w (p j - p i) = cvX w (p j - p m) - cvX w (p i - p m) := by
      rw [← cvX_sub_right]; congr 1; abel
    linarith
  have hkC : Cr k := by
    refine key (cvX (p k - p m) (p l - p m) • (p k - p m)) (smul_ne_zero hne (cvX_ne_left hne)) ?_ k
      (by rw [cvX_smul_left, cvX_self, mul_zero])
    intro x
    obtain ⟨a, b, ha, hb, e⟩ := cone x
    rw [e, cvX_smul_left, cvX_add_right, cvX_smul_right, cvX_smul_right, cvX_self]
    have := mul_nonneg hb hsq.le; linarith
  have hlC : Cr l := by
    refine key (-(cvX (p k - p m) (p l - p m)) • (p l - p m))
      (smul_ne_zero (neg_ne_zero.mpr hne) (cvX_ne_right hne)) ?_ l
      (by rw [cvX_smul_left, cvX_self, mul_zero])
    intro x
    obtain ⟨a, b, ha, hb, e⟩ := cone x
    rw [e, cvX_smul_left, cvX_add_right, cvX_smul_right, cvX_smul_right, cvX_self,
      cvX_swap (p k - p m)]
    have := mul_nonneg ha hsq.le; linarith
  exact ⟨p k, p l, ⟨m, hm, rfl⟩, ⟨k, hkC, rfl⟩, ⟨l, hlC, rfl⟩, hne, by
    rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩; exact cone x⟩

open Classical in
/-- The parameter of a polygon. -/
noncomputable def cvTau (H : P → Prop) : ℝ :=
  if h : ∃ N : ℕ, cvGood H (1 / ((N : ℝ) + 4)) then 1 / ((Nat.find h : ℝ) + 4) else 1

/-- `cvTau` depends only on which parameters `t` are good: if `cvGood H t ↔ cvGood H' t` for every `t` (`h`), then `cvTau H = cvTau H'`. In particular the two predicates agree at every value `1 / ((N : ℝ) + 4)`, so the least such `N` picked by `cvTau` is the same for `H` and `H'`. -/
theorem cvTau_congr {H H' : P → Prop} (h : ∀ t, cvGood H t ↔ cvGood H' t) : cvTau H = cvTau H' := by
  classical
  have : (fun N : ℕ => cvGood H (1 / ((N : ℝ) + 4))) = fun N : ℕ => cvGood H' (1 / ((N : ℝ) + 4)) :=
    funext fun N => propext (h _)
  have key : ∀ f g : ℕ → Prop, f = g → (if h : ∃ N, f N then 1 / ((Nat.find h : ℝ) + 4) else 1) =
      if h : ∃ N, g N then 1 / ((Nat.find h : ℝ) + 4) else 1 := by rintro f _ rfl; rfl
  exact key _ _ this

/-- If `h : cvS2 p Cr`, then the chosen parameter is good for the corner-position set: `cvGood (cvSet p Cr) (cvTau (cvSet p Cr))`. Here `cvGood` means `0 < cvTau (cvSet p Cr) ≤ 1 / 4`, the separation bound `3 * cvTau (cvSet p Cr) * (‖k - h‖ + ‖l - h‖) ≤ ‖m - h‖` for neighbours `k l` of `h` and every other corner `m`, and exposure of every point of `cvArc (cvSet p Cr) (cvTau (cvSet p Cr))`. -/
theorem cvS2.good {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop} (h : cvS2 p Cr) :
    cvGood (cvSet p Cr) (cvTau (cvSet p Cr)) := by
  classical
  have h1 := cvGood_exists _ (cvSet_finite p Cr) h.exp (by rintro _ ⟨m, hm, rfl⟩; exact h.nb hm)
  rw [cvTau, dite_eq_left h1]
  exact Nat.find_spec h1

/-! ## Change of frame -/

/-- The image of a set of points. -/
def cvMap (φ : P ≃ₗ[ℝ] P) (a : P) (H : P → Prop) (y : P) : Prop := ∃ x, H x ∧ y = φ x + a

/-- Membership in the image under `φ` followed by translation by `a` is tested at the image point itself: `cvMap φ a H (φ x + a) ↔ H x`. Recall `cvMap φ a H y` means `∃ x', H x' ∧ y = φ x' + a`; the forward direction uses injectivity of `φ`. -/
theorem cvMap_iff {φ : P ≃ₗ[ℝ] P} {a : P} {H : P → Prop} {x : P} : cvMap φ a H (φ x + a) ↔ H x := by
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [φ.injective (add_right_cancel e)]
  · exact fun h => ⟨x, h, rfl⟩

/-- Differences are preserved by the change of frame `φ` followed by translation by `a`: `φ x + a - (φ y + a) = φ (x - y)`. There are no hypotheses. -/
theorem cv_map_sub (φ : P ≃ₗ[ℝ] P) (a x y : P) : φ x + a - (φ y + a) = φ (x - y) := by
  rw [map_sub]; abel

theorem cvNb_map {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) {a : P} {H : P → Prop} {h k l : P} :
    cvNb (cvMap φ a H) (φ h + a) (φ k + a) (φ l + a) ↔ cvNb H h k l := by
  simp only [cvNb, cvMap_iff, cvCone, cv_map_sub, hφ.X_ne]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun hc => ?_, fun hc => ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨s, t, hs, ht, e⟩ := hc (φ (m - h)) ⟨φ m + a, cvMap_iff.mpr hm, by rw [cv_map_sub]⟩
    exact ⟨s, t, hs, ht, φ.injective (by rw [e, map_add, map_smul, map_smul])⟩
  · rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    obtain ⟨s, t, hs, ht, e⟩ := hc _ ⟨m, hm, rfl⟩
    exact ⟨s, t, hs, ht, by rw [cv_map_sub, e, map_add, map_smul, map_smul]⟩

theorem cvU_map (φ : P ≃ₗ[ℝ] P) (a : P) (t : ℝ) (h k l : P) (x : ℝ) :
    φ (cvU t h k l x) + a = cvU t (φ h + a) (φ k + a) (φ l + a) x := by
  simp only [cvU, cv_map_sub, map_add, map_sub, map_smul]; abel

theorem cvArc_map {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) {a : P} {H : P → Prop} {t : ℝ} {y : P} :
    cvArc (cvMap φ a H) t y ↔ ∃ z, cvArc H t z ∧ y = φ z + a := by
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨h, k, l, x, hn, h0, h1, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · obtain ⟨h, _, rfl⟩ := hn.1
      obtain ⟨k, _, rfl⟩ := hn.2.1
      obtain ⟨l, _, rfl⟩ := hn.2.2.1
      exact ⟨_, Or.inr ⟨h, k, l, x, (cvNb_map hφ).mp hn, h0, h1, rfl⟩, by rw [cvU_map]⟩
  · rintro ⟨z, hz | ⟨h, k, l, x, hn, h0, h1, rfl⟩, rfl⟩
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨_, _, _, x, (cvNb_map hφ).mpr hn, h0, h1, by rw [cvU_map]⟩

theorem cvGood.map {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) {a : P} {H : P → Prop} {t : ℝ}
    (hg : cvGood H t) : cvGood (cvMap φ a H) t := by
  obtain ⟨h0, h1, h2, h3⟩ := hg
  refine ⟨h0, h1, ?_, ?_⟩
  · rintro _ _ _ hn _ ⟨m, hm, rfl⟩ hne
    obtain ⟨h, _, rfl⟩ := hn.1
    obtain ⟨k, _, rfl⟩ := hn.2.1
    obtain ⟨l, _, rfl⟩ := hn.2.2.1
    have := h2 h k l ((cvNb_map hφ).mp hn) m hm (by rintro rfl; exact hne rfl)
    rw [cv_map_sub, cv_map_sub, cv_map_sub, hφ.norm, hφ.norm, hφ.norm]
    have := mul_le_mul_of_nonneg_left this hφ.pos.le
    linarith
  · intro z hz
    obtain ⟨z, hz', rfl⟩ := (cvArc_map hφ).mp hz
    obtain ⟨w, hw⟩ := h3 z hz'
    obtain ⟨d, hd, hX⟩ := hφ.cross
    have hd0 : d ≠ 0 := by rintro rfl; rw [abs_zero] at hd; have := pow_pos hφ.pos 2; linarith
    refine ⟨d • φ w, fun y hy hne => ?_⟩
    obtain ⟨y, hy', rfl⟩ := (cvArc_map hφ).mp hy
    rw [cv_map_sub, cvX_smul_left, hX, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hd0) (hw y hy' (by rintro rfl; exact hne rfl))

theorem cvMap_symm (φ : P ≃ₗ[ℝ] P) (a : P) (H : P → Prop) :
    cvMap φ.symm (-(φ.symm a)) (cvMap φ a H) = H := by
  funext y
  apply propext
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hx
  · exact fun h => ⟨φ y + a, ⟨y, h, rfl⟩, by simp⟩

theorem cvGood_map_iff {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) {a : P} {H : P → Prop} {t : ℝ} :
    cvGood (cvMap φ a H) t ↔ cvGood H t :=
  ⟨fun h => by have := h.map hφ.symm (a := -(φ.symm a)); rwa [cvMap_symm] at this, fun h => h.map hφ⟩

theorem cvD_map {n : ℕ} {φ : P ≃ₗ[ℝ] P} (a : P) (p : Fin n → P) {d : ℝ}
    (hX : ∀ u v, cvX (φ u) (φ v) = d * cvX u v) (i j k : Fin n) :
    cvD (fun x => φ (p x) + a) i j k = d * cvD p i j k := by
  simp only [cvD, cv_map_sub, hX]

theorem cvD_map_ne {n : ℕ}
    {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (a : P) (p : Fin n → P) (i j k : Fin n) :
    cvD (fun x => φ (p x) + a) i j k ≠ 0 ↔ cvD p i j k ≠ 0 := by
  simp only [cvD, cv_map_sub, hφ.X_ne]

theorem cvBase.map {n : ℕ}
    {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (a : P) {p : Fin n → P} (h : cvBase p) :
    cvBase (fun x => φ (p x) + a) := by
  refine ⟨fun i j e => h.1 (φ.injective (add_right_cancel e)), ?_⟩
  obtain ⟨i, j, k, hD⟩ := h.2
  exact ⟨i, j, k, (cvD_map_ne hφ a p i j k).mpr hD⟩

/-- Functionals and frames. -/
theorem cv_functional {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (w : P) :
    ∃ w' : P, (w ≠ 0 → w' ≠ 0) ∧ ∀ y, cvX w' (φ y) = cvX w y := by
  obtain ⟨d, hd, hX⟩ := hφ.cross
  have hd0 : d ≠ 0 := by rintro rfl; rw [abs_zero] at hd; have := pow_pos hφ.pos 2; linarith
  refine ⟨d⁻¹ • φ w, fun hw => smul_ne_zero (inv_ne_zero hd0) (by simpa using hw), fun y => ?_⟩
  rw [cvX_smul_left, hX, inv_mul_cancel_left₀ hd0]

theorem cvCor.map {n : ℕ}
    {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (a : P) {p : Fin n → P} {h : Fin n}
    (hc : cvCor p h) : cvCor (fun x => φ (p x) + a) h := by
  obtain ⟨w, hw⟩ := hc
  obtain ⟨w', _, h'⟩ := cv_functional hφ w
  exact ⟨w', fun x hx => by rw [cv_map_sub, h']; exact hw x hx⟩

theorem cv_map_back {n : ℕ} (φ : P ≃ₗ[ℝ] P) (a : P) (p : Fin n → P) :
    (fun x => φ.symm ((fun x => φ (p x) + a) x) + -(φ.symm a)) = p := by
  funext x; simp

theorem cvCor_map_iff {n : ℕ}
    {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (a : P) {p : Fin n → P} {h : Fin n} :
    cvCor (fun x => φ (p x) + a) h ↔ cvCor p h := by
  refine ⟨fun hc => ?_, fun hc => hc.map hφ a⟩
  have := hc.map hφ.symm (-(φ.symm a))
  rwa [cv_map_back] at this

theorem cvSlack.map {n : ℕ}
    {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (a : P) {p : Fin n → P} {i : Fin n}
    {y : P} (h : cvSlack p i y) : cvSlack (fun x => φ (p x) + a) i (φ y) := by
  intro j k hD
  have := h j k ((cvD_map_ne hφ a p i j k).mp hD)
  obtain ⟨d, hd, hX⟩ := hφ.cross
  rw [cvD_map a p hX, cv_map_sub, hφ.norm, hφ.norm, abs_mul, hd]
  have := mul_le_mul_of_nonneg_left this (sq_nonneg c)
  linarith

theorem cvShift.map {n : ℕ}
    {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (a : P) {p : Fin n → P} {h : Fin n}
    {d : P} (hd : cvShift p h d) : cvShift (fun x => φ (p x) + a) h (φ d) := by
  refine ⟨hd.1.map hφ a, fun w hw hs => ?_, fun i hih hi => ?_⟩
  · obtain ⟨w', hw', h'⟩ := cv_functional hφ.symm w
    have e : ∀ y, cvX w (φ y) = cvX w' y := fun y => by
      rw [← h' (φ y), LinearEquiv.symm_apply_apply]
    rw [e]
    exact hd.2.1 w' (hw' hw) fun x => by have := hs x; rwa [cv_map_sub, e] at this
  · rw [cv_map_sub, hφ.X_ne]
    exact hd.2.2 i hih fun hc => hi (hc.map hφ a)

theorem cvMix.map {n : ℕ} {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (a : P) {p q : Fin n → P}
    (h : cvMix p q) : cvMix (fun x => φ (p x) + a) (fun x => φ (q x) + a) := by
  intro i
  rcases h i with e | ⟨hc, d, s, hd, h0, h1, e⟩
  · exact Or.inl (by simp only []; rw [e])
  · refine Or.inr ⟨hc.map hφ a, φ d, s, hd.map hφ a, h0, h1, ?_⟩
    simp only []; rw [e, map_add, map_smul]; abel

theorem cv_sees_map {n : ℕ} (φ : P ≃ₗ[ℝ] P) (a : P) (q : Fin n → P) (i j : Fin n) :
    SeesOpaque (fun x => φ (q x) + a) i j ↔ SeesOpaque q i j := by
  have key : ∀ l, φ (q l) + a ∈ openSegment ℝ (φ (q i) + a) (φ (q j) + a) ↔
      q l ∈ openSegment ℝ (q i) (q j) := by
    intro l
    constructor
    · rintro ⟨s, t, hs, ht, hst, e⟩
      refine ⟨s, t, hs, ht, hst, φ.injective (add_right_cancel (b := a) ?_)⟩
      rw [← e, map_add, map_smul, map_smul]
      have : a = (s + t) • a := by rw [hst, one_smul]
      nth_rewrite 1 [this]; module
    · rintro ⟨s, t, hs, ht, hst, e⟩
      refine ⟨s, t, hs, ht, hst, ?_⟩
      rw [← e, map_add, map_smul, map_smul]
      have : a = (s + t) • a := by rw [hst, one_smul]
      nth_rewrite 3 [this]; module
  exact forall_congr' fun l => by simp only [key]

theorem cvS2.map {n : ℕ} {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (a : P) {p : Fin n → P}
    {Cr : Fin n → Prop} (h : cvS2 p Cr) : cvS2 (fun x => φ (p x) + a) Cr := by
  refine ⟨h.base.map hφ a, fun m hm => (h.cor m hm).map hφ a, fun w hw j hj => ?_,
    fun m i j hm hi hj hij => (cvD_map_ne hφ a p m i j).mpr (h.gen m i j hm hi hj hij)⟩
  obtain ⟨w', hw', h'⟩ := cv_functional hφ.symm w
  obtain ⟨m, hm, hlt⟩ := h.int w' (hw' hw) j hj
  refine ⟨m, hm, ?_⟩
  rw [cv_map_sub, ← h' (φ _), LinearEquiv.symm_apply_apply]; exact hlt

theorem cvSet_map {n : ℕ} (φ : P ≃ₗ[ℝ] P) (a : P) (p : Fin n → P) (Cr : Fin n → Prop) :
    cvSet (fun x => φ (p x) + a) Cr = cvMap φ a (cvSet p Cr) := by
  funext y
  apply propext
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨m, hm, rfl⟩

/-! ## What a robot computes when it leaves its first position -/

/-- The parameter of the final point, from the direction of the robot at its corner. -/
noncomputable def cvPar (t a b : ℝ) : ℝ := t * (1 + b / (a + b)) / 2

/-- The plan of a robot: its corner `h`, the neighbours `k` (over whose edge it leaves) and `l`, its
coordinates `a`, `b`, the parameter `x`, and the three stops `L`, `A`, `U`. -/
structure cvPlan (n : ℕ) where
  h : Fin n
  k : P
  l : P
  a : ℝ
  b : ℝ
  x : ℝ
  L : P
  A : P
  U : P

/-- The plan `D` of the robot `i` is correct. -/
structure cvPlanOK {n : ℕ}
    (p : Fin n → P) (Cr : Fin n → Prop) (i : Fin n) (D : cvPlan n) : Prop where
  hh : Cr D.h
  near : ∀ m, Cr m → ‖p D.h - p i‖ ≤ ‖p m - p i‖
  nb : cvNb (cvSet p Cr) (p D.h) D.k D.l
  e : p i - p D.h = D.a • (D.k - p D.h) + D.b • (D.l - p D.h)
  a0 : 0 < D.a
  b0 : 0 < D.b
  ba : D.b ≤ D.a
  x1 : cvPar (cvTau (cvSet p Cr)) D.a D.b < D.x
  x2 : D.x ≤ cvTau (cvSet p Cr)
  hL : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ D.L = p D.h + s • (p i - p D.h)
  sl : cvSlack p i (D.L - p i)
  hA : D.A = p D.h + (D.x / D.a) • (p i - p D.h)
  hU : D.U = cvU (cvTau (cvSet p Cr)) (p D.h) D.k D.l (cvPar (cvTau (cvSet p Cr)) D.a D.b)

/-- The plan `D` respects the robot `j`, which has the same corner. -/
def cvOrd {n : ℕ} (p : Fin n → P) (Cr : Fin n → Prop) (D : cvPlan n) (j : Fin n) : Prop :=
  ∀ a b : ℝ, p j - p D.h = a • (D.k - p D.h) + b • (D.l - p D.h) → D.b * a < b * D.a →
    D.x < cvPar (cvTau (cvSet p Cr)) a b

theorem cv_sig {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (h : b * a' < b' * a) : b / (a + b) < b' / (a' + b') := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem cvPar_lt {t a b a' b' : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') (h : b * a' < b' * a) : cvPar t a b < cvPar t a' b' := by
  have := cv_sig ha hb ha' hb' h
  unfold cvPar; gcongr

theorem cvPar_pos {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) : 0 < cvPar t a b := by
  unfold cvPar; positivity

theorem cvPar_lt_t {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) : cvPar t a b < t := by
  have : b / (a + b) < 1 := by rw [div_lt_one (by positivity)]; linarith
  unfold cvPar; nlinarith

theorem cv_coef {u v : P} (h : cvX u v ≠ 0) {a b a' b' : ℝ}
    (e : a • u + b • v = a' • u + b' • v) : a = a' ∧ b = b' := by
  have h1 := congrArg (fun y => cvX y v) e
  have h2 := congrArg (fun y => cvX u y) e
  simp only [cvX_add_left, cvX_add_right, cvX_smul_left, cvX_smul_right, cvX_self, mul_zero,
    add_zero, zero_add] at h1 h2
  exact ⟨mul_right_cancel₀ h h1, mul_right_cancel₀ h h2⟩

theorem cvPlanOK.t0 {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) : 0 < cvTau (cvSet p Cr) ∧ cvTau (cvSet p Cr) ≤ 1 / 4 :=
  ⟨S.good.1, S.good.2.1⟩

theorem cvPlanOK.x0 {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {i : Fin n} {D : cvPlan n} (hD : cvPlanOK p Cr i D) : 0 < D.x :=
  (cvPar_pos (cvPlanOK.t0 S).1 hD.a0 hD.b0).trans hD.x1

theorem cvPlanOK.eA {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {i : Fin n} {D : cvPlan n} (hD : cvPlanOK p Cr i D) :
    D.A - p D.h = D.x • (D.k - p D.h) + (D.x * D.b / D.a) • (D.l - p D.h) := by
  rw [hD.hA, add_sub_cancel_left, hD.e, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hD.a0.ne']
  congr 2; ring

theorem cvPlanOK.eU {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {i : Fin n} {D : cvPlan n} (hD : cvPlanOK p Cr i D) :
    D.U - p D.h = cvPar (cvTau (cvSet p Cr)) D.a D.b • (D.k - p D.h) +
      (-(cvTau (cvSet p Cr) * cvPar (cvTau (cvSet p Cr)) D.a D.b *
        (1 - cvPar (cvTau (cvSet p Cr)) D.a D.b))) • (D.l - p D.h) := by
  rw [hD.hU, cvU, add_sub_cancel_left, neg_smul, sub_eq_add_neg]

/-- Two robots with the same corner are on different rays. -/
theorem cvS2.ray {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {h i j : Fin n} (hh : Cr h) (hi : ¬ Cr i) (hj : ¬ Cr j)
    (hij : i ≠ j) {s t : ℝ} (_hs : s ≠ 0) (ht : t ≠ 0)
    (e : s • (p i - p h) = t • (p j - p h)) : False := by
  apply S.gen h i j hh hi hj hij
  have h1 : t * cvD p h i j = 0 := by
    rw [cvD, ← cvX_smul_right, ← e, cvX_smul_right, cvX_self, mul_zero]
  exact (mul_eq_zero.mp h1).resolve_left ht

/-! ### The arithmetic of two robots at one corner -/

theorem cv_ar_A_same {T t s xi ri xj rj Xj K : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hxi : 0 < xi) (hrj : 0 < rj) (hXj : 0 < Xj) (hXx : Xj < xj) (hK : 0 ≤ K)
    (hT : T = t * xi) (e1 : T = (1 - s) * xj + s * Xj)
    (e2 : t * (xi * ri) = (1 - s) * (xj * rj) + s * (-K)) (hne : ri ≠ rj)
    (ho : ri < rj → xi < Xj) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := ho h
    have h2 : Xj ≤ (1 - s) * xj + s * Xj := by nlinarith
    have h3 : t * xi ≤ xi := by nlinarith
    linarith
  · have hT0 : 0 < T := by rw [hT]; positivity
    have h1 : T * rj < T * ri := by gcongr
    have h2 : T * ri = t * (xi * ri) := by rw [hT]; ring
    have h3 : T * rj = (1 - s) * (xj * rj) + s * (Xj * rj) := by rw [e1]; ring
    have h4 : 0 ≤ s * (Xj * rj) := by positivity
    have h5 : 0 ≤ s * K := by positivity
    linarith

theorem cv_ar_A_opp {t s xi ri xj rj Xj K : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hxi : 0 < xi) (hri : ri ≤ 1) (hrj : rj ≤ 1) (hXj : 0 < Xj) (hXx : Xj < xj)
    (hK : 0 ≤ K) (e1 : t * xi = (1 - s) * (xj * rj) + s * (-K))
    (e2 : t * (xi * ri) = (1 - s) * xj + s * Xj) : s = 0 ∧ ri = 1 ∧ rj = 1 := by
  have h0 : t * (xi * ri) ≤ t * xi := by
    have : xi * ri ≤ xi := by nlinarith
    gcongr
  have h1 : (1 - s) * (xj * rj) ≤ (1 - s) * xj := by
    have h2 : xj * rj ≤ xj := by nlinarith
    have h3 : 0 ≤ 1 - s := by linarith
    gcongr
  have h2 : 0 ≤ s * K := by positivity
  have h3 : 0 ≤ s * Xj := by positivity
  have hs0 : s = 0 := by
    by_contra h
    have : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
    have : 0 < s * Xj := by positivity
    linarith
  subst hs0
  simp only [sub_zero, one_mul, zero_mul, add_zero] at *
  have hxj : 0 < xj := hXj.trans hXx
  refine ⟨trivial, ?_, ?_⟩
  · have : (t * xi) * ri = (t * xi) * 1 := by linarith
    exact mul_left_cancel₀ (by positivity) this
  · have : xj * rj = xj * 1 := by linarith
    exact mul_left_cancel₀ hxj.ne' this

theorem cv_ar_U_same {T t s xi ri rj Xi Xj : ℝ} (hT : 0 < T) (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hri : 0 < ri) (hXi : 0 < Xi) (hXi1 : Xi < 1) (hXx : Xi < xi) (hXj : 0 < Xj)
    (e1 : Xj = t * ((1 - s) * xi + s * Xi))
    (e2 : -(T * Xj * (1 - Xj)) = t * ((1 - s) * (xi * ri) + s * (-(T * Xi * (1 - Xi)))))
    (hne : ri ≠ rj) (ho : ri < rj → xi < Xj) (ho' : rj < ri → Xj < Xi) : False := by
  have hxi : 0 < xi := hXi.trans hXx
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := ho h
    have h2 : (1 - s) * xi + s * Xi ≤ xi := by nlinarith
    have h3 : 0 ≤ (1 - s) * xi + s * Xi := by
      have : 0 ≤ (1 - s) * xi := mul_nonneg (by linarith) hxi.le
      positivity
    have h4 : t * ((1 - s) * xi + s * Xi) ≤ 1 * ((1 - s) * xi + s * Xi) := by gcongr
    linarith
  · have h1 := ho' h
    have h2 : 0 ≤ t * ((1 - s) * (xi * ri)) :=
      mul_nonneg ht.le (mul_nonneg (by linarith) (by positivity))
    have h3 : t * (s * Xi) ≤ Xj := by
      have : 0 ≤ t * ((1 - s) * xi) := mul_nonneg ht.le (mul_nonneg (by linarith) hxi.le)
      rw [e1]; linarith
    have h4 : T * (1 - Xi) * (t * (s * Xi)) ≤ T * (1 - Xi) * Xj := by
      have : 0 < T * (1 - Xi) := mul_pos hT (by linarith)
      gcongr
    have h5 : T * Xj * (1 - Xi) < T * Xj * (1 - Xj) := by
      have : 0 < T * Xj := mul_pos hT hXj
      gcongr
    linarith

/-! ### No robot at the same corner is in the way -/

theorem cvPlanOK.swap_or {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {i j : Fin n} {D E : cvPlan n} (hD : cvPlanOK p Cr i D)
    (hE : cvPlanOK p Cr j E) (hh : E.h = D.h) : (E.k = D.k ∧ E.l = D.l) ∨ (E.k = D.l ∧ E.l = D.k) :=
  cvNb.unique S.exp hD.nb (by have := hE.nb; rwa [hh] at this)

theorem cvPlanOK.ratio_ne {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {i j : Fin n} (hi : ¬ Cr i) (hj : ¬ Cr j) (hij : i ≠ j)
    {D E : cvPlan n} (hD : cvPlanOK p Cr i D) (hE : cvPlanOK p Cr j E) (hh : E.h = D.h)
    (hk : E.k = D.k) (hl : E.l = D.l) : D.b / D.a ≠ E.b / E.a := by
  intro h
  rw [div_eq_div_iff hD.a0.ne' hE.a0.ne'] at h
  refine S.ray hD.hh hi hj hij hE.a0.ne' hD.a0.ne' ?_
  have e := hE.e
  rw [hh, hk, hl] at e
  rw [hD.e, e, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2
  · ring
  · linarith

/-- A robot that leaves its stop `A`, or has left it, does not hide the corner from a robot that
waits at its own stop. -/
theorem cvPlanOK.block_A {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {i j : Fin n} (hi : ¬ Cr i) (hj : ¬ Cr j) (hij : i ≠ j)
    {D E : cvPlan n} (hD : cvPlanOK p Cr i D) (hE : cvPlanOK p Cr j E) (hh : E.h = D.h)
    (ho : cvOrd p Cr D j) {z : P} (hz : z ∈ segment ℝ E.A E.U) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (e : z - p D.h = t • (D.A - p D.h)) : False := by
  obtain ⟨T0, T1⟩ := cvPlanOK.t0 S
  rw [segment_eq_image'] at hz
  obtain ⟨s, ⟨hs, hs1⟩, rfl⟩ := hz
  have e' : t • (D.A - p D.h) = (1 - s) • (E.A - p E.h) + s • (E.U - p E.h) := by
    rw [← e, hh]; module
  rw [hD.eA, hE.eA, hE.eU] at e'
  have hne := hD.nb.2.2.2.1
  have X0 := cvPar_pos T0 hE.a0 hE.b0
  have X1 := cvPar_lt_t T0 hE.a0 hE.b0
  have oE := hE.e
  have x0 := hD.x0 S
  have hEx := hE.x1
  have K0 : 0 ≤ cvTau (cvSet p Cr) * cvPar (cvTau (cvSet p Cr)) E.a E.b *
      (1 - cvPar (cvTau (cvSet p Cr)) E.a E.b) := mul_nonneg (by positivity) (by linarith)
  have r1 := hD.b0; have r2 := hD.a0; have r3 := hE.b0; have r4 := hE.a0
  rcases hD.swap_or S hE hh with ⟨hk, hl⟩ | ⟨hk, hl⟩
  · have hr := hD.ratio_ne S hi hj hij hE hh hk hl
    rw [hh, hk, hl] at e' oE
    have e2 : (t * D.x) • (D.k - p D.h) + (t * (D.x * D.b / D.a)) • (D.l - p D.h) =
        ((1 - s) * E.x + s * cvPar (cvTau (cvSet p Cr)) E.a E.b) • (D.k - p D.h) +
        ((1 - s) * (E.x * E.b / E.a) + s * (-(cvTau (cvSet p Cr) *
          cvPar (cvTau (cvSet p Cr)) E.a E.b * (1 - cvPar (cvTau (cvSet p Cr)) E.a E.b)))) •
          (D.l - p D.h) := by
      rw [mul_smul, mul_smul, ← smul_add, e']; module
    obtain ⟨c1, c2⟩ := cv_coef hne e2
    refine cv_ar_A_same (ri := D.b / D.a) (rj := E.b / E.a) ht ht1 hs hs1 x0 (by positivity) X0 hEx
      K0 rfl c1 (by simpa only [mul_div_assoc] using c2) hr fun h => ho _ _ oE ?_
    rwa [div_lt_div_iff₀ r2 r4] at h
  · rw [hh, hk, hl] at e' oE
    have e2 : (t * D.x) • (D.k - p D.h) + (t * (D.x * D.b / D.a)) • (D.l - p D.h) =
        ((1 - s) * (E.x * E.b / E.a) + s * (-(cvTau (cvSet p Cr) *
          cvPar (cvTau (cvSet p Cr)) E.a E.b * (1 - cvPar (cvTau (cvSet p Cr)) E.a E.b)))) •
          (D.k - p D.h) +
        ((1 - s) * E.x + s * cvPar (cvTau (cvSet p Cr)) E.a E.b) • (D.l - p D.h) := by
      rw [mul_smul, mul_smul, ← smul_add, e']; module
    obtain ⟨c1, c2⟩ := cv_coef hne e2
    obtain ⟨_, q1, q2⟩ := cv_ar_A_opp (ri := D.b / D.a) (rj := E.b / E.a) ht hs hs1 x0
      ((div_le_one r2).mpr hD.ba) ((div_le_one r4).mpr hE.ba) X0 hEx K0
      (by rw [← mul_div_assoc]; exact c1) (by rw [← mul_div_assoc]; exact c2)
    rw [div_eq_one_iff_eq r2.ne'] at q1
    rw [div_eq_one_iff_eq r4.ne'] at q2
    refine S.ray hD.hh hi hj hij hE.a0.ne' hD.a0.ne' ?_
    rw [hD.e, oE, q1, q2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    rw [mul_comm E.a D.a, add_comm]

/-- A robot at its final point hides the corner from nobody at the same corner. -/
theorem cvPlanOK.block_U {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {i j : Fin n} (hi : ¬ Cr i) (hj : ¬ Cr j) (hij : i ≠ j)
    {D E : cvPlan n} (hD : cvPlanOK p Cr i D) (hE : cvPlanOK p Cr j E) (hh : E.h = D.h)
    (ho : cvOrd p Cr D j) {z : P} (hz : z ∈ segment ℝ D.A D.U) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (e : E.U - p D.h = t • (z - p D.h)) : False := by
  obtain ⟨T0, T1⟩ := cvPlanOK.t0 S
  rw [segment_eq_image'] at hz
  obtain ⟨s, ⟨hs, hs1⟩, rfl⟩ := hz
  have e' : E.U - p E.h = t • ((1 - s) • (D.A - p D.h) + s • (D.U - p D.h)) := by
    rw [hh, e]; module
  rw [hD.eA, hE.eU, hD.eU] at e'
  have hne := hD.nb.2.2.2.1
  have X0 := cvPar_pos T0 hE.a0 hE.b0
  have X1 := cvPar_lt_t T0 hE.a0 hE.b0
  have Y0 := cvPar_pos T0 hD.a0 hD.b0
  have Y1 := cvPar_lt_t T0 hD.a0 hD.b0
  have oE := hE.e
  have x0 := hD.x0 S
  have hDx := hD.x1
  have r1 := hD.b0; have r2 := hD.a0; have r3 := hE.b0; have r4 := hE.a0
  rcases hD.swap_or S hE hh with ⟨hk, hl⟩ | ⟨hk, hl⟩
  · have hr := hD.ratio_ne S hi hj hij hE hh hk hl
    rw [hh, hk, hl] at e' oE
    have e2 : cvPar (cvTau (cvSet p Cr)) E.a E.b • (D.k - p D.h) + (-(cvTau (cvSet p Cr) *
          cvPar (cvTau (cvSet p Cr)) E.a E.b * (1 - cvPar (cvTau (cvSet p Cr)) E.a E.b))) •
          (D.l - p D.h) =
        (t * ((1 - s) * D.x + s * cvPar (cvTau (cvSet p Cr)) D.a D.b)) • (D.k - p D.h) +
        (t * ((1 - s) * (D.x * D.b / D.a) + s * (-(cvTau (cvSet p Cr) *
          cvPar (cvTau (cvSet p Cr)) D.a D.b * (1 - cvPar (cvTau (cvSet p Cr)) D.a D.b))))) •
          (D.l - p D.h) := by
      rw [e']; module
    obtain ⟨c1, c2⟩ := cv_coef hne e2
    refine cv_ar_U_same (ri := D.b / D.a) (rj := E.b / E.a) T0 ht ht1 hs hs1 (by positivity) Y0
      (by linarith) hDx X0 c1 (by rw [← mul_div_assoc]; exact c2) hr
      (fun h => ho _ _ oE ?_) (fun h => cvPar_lt T0 r4 r3 r2 r1 ?_)
    · rwa [div_lt_div_iff₀ r2 r4] at h
    · rwa [div_lt_div_iff₀ r4 r2] at h
  · rw [hh, hk, hl] at e'
    have e2 : (-(cvTau (cvSet p Cr) *
          cvPar (cvTau (cvSet p Cr)) E.a E.b * (1 - cvPar (cvTau (cvSet p Cr)) E.a E.b))) •
          (D.k - p D.h) + cvPar (cvTau (cvSet p Cr)) E.a E.b • (D.l - p D.h) =
        (t * ((1 - s) * D.x + s * cvPar (cvTau (cvSet p Cr)) D.a D.b)) • (D.k - p D.h) +
        (t * ((1 - s) * (D.x * D.b / D.a) + s * (-(cvTau (cvSet p Cr) *
          cvPar (cvTau (cvSet p Cr)) D.a D.b * (1 - cvPar (cvTau (cvSet p Cr)) D.a D.b))))) •
          (D.l - p D.h) := by
      rw [add_comm, e']; module
    obtain ⟨c1, -⟩ := cv_coef hne e2
    have h1 : 0 < cvTau (cvSet p Cr) * cvPar (cvTau (cvSet p Cr)) E.a E.b *
      (1 - cvPar (cvTau (cvSet p Cr)) E.a E.b) := mul_pos (by positivity) (by linarith)
    have h2 : 0 ≤ (1 - s) * D.x := mul_nonneg (by linarith) x0.le
    have h3 : 0 ≤ t * ((1 - s) * D.x + s * cvPar (cvTau (cvSet p Cr)) D.a D.b) := by positivity
    linarith

/-! ### Cells -/

/-- `y` is at least as near to the corner `h` as to every other corner. -/
def cvCell {n : ℕ} (p : Fin n → P) (Cr : Fin n → Prop) (h : Fin n) (y : P) : Prop :=
  ∀ m, Cr m → m ≠ h → 2 * inner ℝ (y - p h) (p m - p h) ≤ ‖p m - p h‖ ^ 2

/-- `y` is nearer to the corner `h` than to every other corner. -/
def cvCells {n : ℕ} (p : Fin n → P) (Cr : Fin n → Prop) (h : Fin n) (y : P) : Prop :=
  ∀ m, Cr m → m ≠ h → 2 * inner ℝ (y - p h) (p m - p h) < ‖p m - p h‖ ^ 2

theorem cvCells.cell {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {h : Fin n} {y : P} (hc : cvCells p Cr h y) : cvCell p Cr h y :=
  fun m hm hne => (hc m hm hne).le

theorem cv_dist_inner (y a b : P) :
    ‖b - y‖ ^ 2 - ‖a - y‖ ^ 2 = ‖b - a‖ ^ 2 - 2 * inner ℝ (y - a) (b - a) := by
  simp only [cv_norm_sq, cv_inner, PiLp.sub_apply]; ring

theorem cvCells_near {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {h m : Fin n} {y : P} (hc : cvCells p Cr h y) (hm : Cr m) (hne : m ≠ h) :
    ‖p h - y‖ < ‖p m - y‖ := by
  have := cv_dist_inner y (p h) (p m)
  have h1 := hc m hm hne
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

theorem cvCell_of_near {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {h : Fin n} {y : P} (hc : ∀ m, Cr m → ‖p h - y‖ ≤ ‖p m - y‖) :
    cvCell p Cr h y := by
  intro m hm _
  have := cv_dist_inner y (p h) (p m)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hc m hm) 2
  linarith

theorem cvCell.seg {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {h : Fin n} {y z w : P} (hy : cvCell p Cr h y) (hz : cvCell p Cr h z)
    (hw : w ∈ segment ℝ y z) : cvCell p Cr h w := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  intro m hm hne
  have h1 := mul_le_mul_of_nonneg_left (hy m hm hne) ha
  have h2 := mul_le_mul_of_nonneg_left (hz m hm hne) hb
  have e : a • y + b • z - p h = a • (y - p h) + b • (z - p h) := by
    have : p h = (a + b) • p h := by rw [hab, one_smul]
    nth_rewrite 1 [this]; module
  rw [e, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have : a * ‖p m - p h‖ ^ 2 + b * ‖p m - p h‖ ^ 2 = ‖p m - p h‖ ^ 2 := by rw [← add_mul, hab, one_mul]
  linarith

/-- A robot in the cell of another corner is not in the way. -/
theorem cvCell.clear {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {h h' : Fin n} {y z : P} (hh : Cr h) (hh' : Cr h') (hne : h' ≠ h)
    (hpne : p h' ≠ p h) (hz : cvCell p Cr h z) (hy : cvCell p Cr h' y) {t : ℝ} (h0 : 0 < t)
    (ht : t < 1 ∨ t ≤ 1 ∧ cvCells p Cr h z) (e : y - p h = t • (z - p h)) : False := by
  have h1 := hz h' hh' hne
  have h2 := hy h hh hne.symm
  have h3 : 0 < ‖p h' - p h‖ ^ 2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hpne); positivity
  have e1 : inner ℝ (y - p h') (p h - p h') = ‖p h' - p h‖ ^ 2 - inner ℝ (y - p h) (p h' - p h) := by
    simp only [cv_norm_sq, cv_inner, PiLp.sub_apply]; ring
  rw [e1, e, inner_smul_left, norm_sub_rev (p h)] at h2
  simp only [conj_trivial] at h2
  rcases ht with ht | ⟨ht, hs⟩
  · nlinarith
  · have := hs h' hh' hne
    nlinarith

theorem cvPlanOK.cell {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {i : Fin n} {D : cvPlan n} (hD : cvPlanOK p Cr i D) : cvCell p Cr D.h (p i) :=
  cvCell_of_near hD.near

/-- A point of the segment from the corner to a point of its cell is nearer to the corner. -/
theorem cvCell.scale {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {h : Fin n} {y z : P} (hz : cvCell p Cr h z) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s < 1) (e : y - p h = s • (z - p h)) : cvCells p Cr h y := by
  intro m hm hne
  have h2 := hz m hm hne
  have h3 : 0 < ‖p m - p h‖ ^ 2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hne (S.base.1 e)); positivity
  rw [e, inner_smul_left]; simp only [conj_trivial]
  nlinarith

theorem cv_cells_ball {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {h : Fin n} {k l y : P} (hn : cvNb (cvSet p Cr) (p h) k l)
    {a b : ℝ} (ha : |a| ≤ cvTau (cvSet p Cr)) (hb : |b| ≤ cvTau (cvSet p Cr))
    (e : y - p h = a • (k - p h) + b • (l - p h)) : cvCells p Cr h y := by
  intro m hm hne
  have hpm : p m ≠ p h := fun e => hne (S.base.1 e)
  have h1 := S.good.2.2.1 _ _ _ hn (p m) ⟨m, hm, rfl⟩ hpm
  have h2 : ‖y - p h‖ ≤ cvTau (cvSet p Cr) * (‖k - p h‖ + ‖l - p h‖) := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
    gcongr
  have h3 : 0 < ‖p m - p h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpm)
  have h4 := real_inner_le_norm (y - p h) (p m - p h)
  have h5 : ‖y - p h‖ * ‖p m - p h‖ ≤ (‖p m - p h‖ / 3) * ‖p m - p h‖ := by gcongr; linarith
  have h6 : 0 < ‖p m - p h‖ * ‖p m - p h‖ := by positivity
  rw [sq]; linarith

theorem cvPlanOK.cellL {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {i : Fin n} {D : cvPlan n} (hD : cvPlanOK p Cr i D) :
    cvCells p Cr D.h D.L := by
  obtain ⟨s, h0, h1, e⟩ := hD.hL
  exact hD.cell.scale S h0.le h1 (by rw [e, add_sub_cancel_left])

theorem cvPlanOK.cellA {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {i : Fin n} {D : cvPlan n} (hD : cvPlanOK p Cr i D) :
    cvCells p Cr D.h D.A := by
  have x0 := hD.x0 S
  have a0 := hD.a0; have b0 := hD.b0
  refine cv_cells_ball S hD.nb (by rw [abs_of_pos x0]; exact hD.x2) ?_ hD.eA
  rw [abs_of_pos (by positivity), div_le_iff₀ a0]
  have := hD.x2; have := hD.ba
  nlinarith

theorem cvPlanOK.cellU {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {i : Fin n} {D : cvPlan n} (hD : cvPlanOK p Cr i D) :
    cvCells p Cr D.h D.U := by
  obtain ⟨T0, T1⟩ := cvPlanOK.t0 S
  have X0 := cvPar_pos T0 hD.a0 hD.b0
  have X1 := cvPar_lt_t T0 hD.a0 hD.b0
  obtain ⟨k0, k1, k2⟩ := cv_kap T0 T1 X0 X1.le
  exact cv_cells_ball S hD.nb (by rw [abs_of_pos X0]; exact X1.le)
    (by rw [abs_neg, abs_of_nonneg k0]; linarith) hD.eU

/-! ### The final positions -/

theorem cvPlanOK.arc {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {i : Fin n} {D : cvPlan n} (hD : cvPlanOK p Cr i D) :
    cvArc (cvSet p Cr) (cvTau (cvSet p Cr)) D.U := by
  obtain ⟨T0, T1⟩ := cvPlanOK.t0 S
  exact Or.inr ⟨_, _, _, _, hD.nb, cvPar_pos T0 hD.a0 hD.b0, (cvPar_lt_t T0 hD.a0 hD.b0).le, hD.hU⟩

theorem cvPlanOK.U_ne {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {i : Fin n} {D : cvPlan n} (hD : cvPlanOK p Cr i D) :
    D.U ≠ p D.h := by
  intro e
  have h := hD.eU
  rw [e, sub_self] at h
  have h0 : (0:ℝ) • (D.k - p D.h) + (0:ℝ) • (D.l - p D.h) = 0 := by simp
  have := (cv_coef hD.nb.2.2.2.1 (h0.trans h)).1
  exact (cvPar_pos (cvPlanOK.t0 S).1 hD.a0 hD.b0).ne this

/-- **All final positions together are in strictly convex position.** -/
theorem cv_final {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) (D : Fin n → cvPlan n) (hD : ∀ i, ¬ Cr i → cvPlanOK p Cr i (D i))
    (ho : ∀ i j, ¬ Cr i → ¬ Cr j → i ≠ j → (D j).h = (D i).h → cvOrd p Cr (D i) j) (q : Fin n → P)
    (h1 : ∀ i, Cr i → q i = p i) (h2 : ∀ i, ¬ Cr i → q i = (D i).U) : ∀ i, cvCor q i := by
  have harc : ∀ i, cvArc (cvSet p Cr) (cvTau (cvSet p Cr)) (q i) := by
    intro i
    by_cases hi : Cr i
    · rw [h1 i hi]; exact Or.inl ⟨i, hi, rfl⟩
    · rw [h2 i hi]; exact (hD i hi).arc S
  have hcell : ∀ i, ¬ Cr i → ∀ m, Cr m → q i ≠ q m := by
    intro i hi m hm e
    rw [h2 i hi, h1 m hm] at e
    by_cases hmh : m = (D i).h
    · rw [hmh] at e; exact (hD i hi).U_ne S e
    · have := cvCells_near ((hD i hi).cellU S) hm hmh
      rw [e, sub_self, norm_zero] at this
      exact absurd this (not_lt.mpr (norm_nonneg _))
  have hinj : ∀ i j, i ≠ j → q i ≠ q j := by
    intro i j hij e
    by_cases hi : Cr i
    · by_cases hj : Cr j
      · rw [h1 i hi, h1 j hj] at e; exact hij (S.base.1 e)
      · exact hcell j hj i hi e.symm
    · by_cases hj : Cr j
      · exact hcell i hi j hj e
      · rw [h2 i hi, h2 j hj] at e
        by_cases hh : (D j).h = (D i).h
        · exact (hD i hi).block_U S hi hj hij (hD j hj) hh (ho i j hi hj hij hh)
            (right_mem_segment ℝ _ _) one_pos le_rfl (by rw [one_smul, e])
        · have a1 := cvCells_near ((hD i hi).cellU S) (hD j hj).hh hh
          have a2 := cvCells_near ((hD j hj).cellU S) (hD i hi).hh (Ne.symm hh)
          rw [e] at a1
          exact lt_asymm a1 a2
  intro i
  obtain ⟨w, hw⟩ := S.good.2.2.2 _ (harc i)
  exact ⟨w, fun x hx => hw _ (harc x) (hinj x i hx)⟩

theorem cv_convex {n : ℕ} {q : Fin n → P} (h : ∀ i, cvCor q i) : Convex n q := by
  refine ⟨fun i j e => ?_, ?_⟩
  · by_contra hij
    obtain ⟨w, hw⟩ := h i
    have := hw j (Ne.symm hij)
    rw [e, sub_self, cvX_zero_right] at this
    exact lt_irrefl _ this
  · intro s x hx
    by_contra hxs
    obtain ⟨w, hw⟩ := h x
    have hc : _root_.Convex ℝ {y : P | 0 < cvX w (y - q x)} := by
      intro y hy z hz a b ha hb hab
      simp only [Set.mem_ofPred_eq] at *
      have e : a • y + b • z - q x = a • (y - q x) + b • (z - q x) := by
        have : q x = (a + b) • q x := by rw [hab, one_smul]
        nth_rewrite 1 [this]; module
      rw [e, cvX_add_right, cvX_smul_right, cvX_smul_right]
      rcases ha.eq_or_lt with h0 | h0
      · rw [← h0, zero_add] at hab; rw [← h0, hab]; linarith
      · have := mul_pos h0 hy; have := mul_nonneg hb hz.le; linarith
    have hsub : q '' s ⊆ {y : P | 0 < cvX w (y - q x)} := by
      rintro _ ⟨j, hj, rfl⟩
      exact hw j (by rintro rfl; exact hxs hj)
    have := convexHull_min hsub hc hx
    simp only [Set.mem_ofPred_eq, sub_self, cvX_zero_right, lt_irrefl] at this

/-! ## A function that takes every value near every place -/

/-- `dec` takes every value on every open interval. -/
def cvDense (dec : ℝ → P) : Prop := ∀ (v : P) (a b : ℝ), a < b → ∃ x, a < x ∧ x < b ∧ dec x = v

theorem cvDense_exists : ∃ dec : ℝ → P, cvDense dec := by
  classical
  let Q : AddSubgroup ℝ := (algebraMap ℚ ℝ).toAddMonoidHom.range
  have hQ : Cardinal.mk Q ≤ Cardinal.aleph0 := by
    have : Countable Q := by
      have h : (Set.range (algebraMap ℚ ℝ)).Countable := Set.countable_range _
      exact h.to_subtype
    exact Cardinal.mk_le_aleph0
  have h1 : Cardinal.mk ℝ = Cardinal.mk (ℝ ⧸ Q) * Cardinal.mk Q := by
    rw [Cardinal.mk_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := Q)),
      Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  have h2 : Cardinal.mk ℝ ≤ Cardinal.mk (ℝ ⧸ Q) := by
    by_contra h
    rw [not_le] at h
    have hc : Cardinal.aleph0 < Cardinal.mk ℝ := by
      rw [Cardinal.mk_real]; exact Cardinal.aleph0_lt_continuum
    have : Cardinal.mk (ℝ ⧸ Q) * Cardinal.mk Q < Cardinal.mk ℝ :=
      Cardinal.mul_lt_of_lt hc.le h (hQ.trans_lt hc)
    exact absurd h1 this.ne'
  have h3 : Cardinal.mk P ≤ Cardinal.mk (ℝ ⧸ Q) := by
    refine le_trans ?_ h2
    have e : P ≃ ℝ × ℝ :=
      ⟨fun v => (v 0, v 1), fun x => WithLp.toLp 2 ![x.1, x.2],
        fun v => by ext i; fin_cases i <;> simp, fun x => by simp⟩
    rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real,
      Cardinal.continuum_mul_self]
  obtain ⟨g⟩ := h3
  refine ⟨fun x => Function.invFun g (QuotientAddGroup.mk x), fun v a b hab => ?_⟩
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (g v)
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show a - y < b - y by linarith)
  refine ⟨y + r, by linarith, by linarith, ?_⟩
  have : (QuotientAddGroup.mk (y + r) : ℝ ⧸ Q) = QuotientAddGroup.mk y := by
    rw [QuotientAddGroup.eq]
    exact ⟨-r, by simp⟩
  change Function.invFun g (QuotientAddGroup.mk (y + r) : ℝ ⧸ Q) = v
  rw [this, hy, Function.leftInverse_invFun g.injective]

/-! ## The plan is found from the view -/

/-- The first step `d` of a robot at the origin that sees the corners `H` and the robots `T`: its
new distance to the corner encodes the next stop, and so on. -/
def cvLd (dec : ℝ → P) (H T : P → Prop) (d : P) : Prop :=
  ∃ (h k l : P) (a b x s : ℝ), H h ∧ (∀ m, H m → ‖h‖ ≤ ‖m‖) ∧ cvNb H h k l ∧
    -h = a • (k - h) + b • (l - h) ∧ 0 < a ∧ 0 < b ∧ b ≤ a ∧ cvPar (cvTau H) a b < x ∧
    x ≤ cvTau H ∧ (∀ y, T y → ∀ a' b' : ℝ, 0 < a' → 0 < b' →
      y - h = a' • (k - h) + b' • (l - h) → b * a' < b' * a → x < cvPar (cvTau H) a' b') ∧
    0 < s ∧ s < 1 ∧ d = (1 - s) • h ∧ cvSmall T d ∧ dec ‖s • (-h)‖ = (x / a) • (-h) ∧
    dec ‖(x / a) • (-h)‖ = cvU (cvTau H) h k l (cvPar (cvTau H) a b) - h

theorem cvNb.swap {H : P → Prop} {h k l : P} (hn : cvNb H h k l) : cvNb H h l k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hn
  refine ⟨h1, h3, h2, by rw [cvX_swap]; exact neg_ne_zero.mpr h4, fun y hy => ?_⟩
  obtain ⟨a, b, ha, hb, e⟩ := h5 y hy
  exact ⟨b, a, hb, ha, by rw [e, add_comm]⟩

theorem cvSmall_ev (T : P → Prop) (hT : {y | T y}.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, ‖d‖ < ε → cvSmall T d := by
  have h : ∀ᶠ z in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ xy ∈ {y | T y} ×ˢ {y | T y},
      cvX xy.1 xy.2 ≠ 0 → 64 * z * (‖xy.1‖ + ‖xy.2‖) ≤ |cvX xy.1 xy.2| := by
    refine (Filter.eventually_all_finite (hT.prod hT)).2 fun xy _ => ?_
    by_cases h0 : cvX xy.1 xy.2 = 0
    · exact Filter.Eventually.of_forall fun z h => absurd h0 h
    · have h1 : Filter.Tendsto (fun z : ℝ => 64 * z * (‖xy.1‖ + ‖xy.2‖)) (nhds 0) (nhds 0) := by
        have : Continuous fun z : ℝ => 64 * z * (‖xy.1‖ + ‖xy.2‖) := by fun_prop
        simpa using this.tendsto 0
      have h2 := h1.eventually (eventually_le_nhds (abs_pos.mpr h0))
      exact (h2.filter_mono nhdsWithin_le_nhds).mono fun z hz _ => hz
  obtain ⟨ε, h0, hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨ε / 2, half_pos h0, fun d hd x y hx hy hxy => ?_⟩
  have h1 := hε (show ε / 2 ∈ Set.Ioo 0 ε from ⟨half_pos h0, half_lt_self h0⟩) (x, y) ⟨hx, hy⟩ hxy
  refine le_trans ?_ h1
  have := norm_nonneg x
  have := norm_nonneg y
  gcongr

theorem cvS2.exists_cor {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) {i : Fin n} (hi : ¬ Cr i) : ∃ h, Cr h := by
  obtain ⟨-, a, b, c, hD⟩ := S.base
  obtain ⟨h, hh, -⟩ := S.int _ (cvX_ne_left hD) i hi
  exact ⟨h, hh⟩

theorem cvLd_exists {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {dec : ℝ → P} (hdec : cvDense dec) (S : cvS2 p Cr) {i : Fin n} (hi : ¬ Cr i)
    (h0 : p i = 0) (T : P → Prop) (hT : {y | T y}.Finite) :
    ∃ d, cvLd dec (cvSet p Cr) T d := by
  classical
  obtain ⟨h₁, hh₁⟩ := S.exists_cor hi
  obtain ⟨h, hh, hmin⟩ := Finset.exists_min_image (Finset.univ.filter Cr) (fun m => ‖p m‖)
    ⟨h₁, by simpa using hh₁⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh hmin
  obtain ⟨k, l, a, b, hn, ha, hb, hba, he⟩ : ∃ (k l : P) (a b : ℝ), cvNb (cvSet p Cr) (p h) k l ∧
      0 < a ∧ 0 < b ∧ b ≤ a ∧ -(p h) = a • (k - p h) + b • (l - p h) := by
    obtain ⟨k, l, hn⟩ := S.nb hh
    obtain ⟨a, b, ha, hb, e⟩ := S.inside hn hi
    rw [h0, zero_sub] at e
    rcases le_total b a with hab | hab
    · exact ⟨k, l, a, b, hn, ha, hb, hab, e⟩
    · exact ⟨l, k, b, a, hn.swap, hb, ha, hab, by rw [e, add_comm]⟩
  obtain ⟨T0, T1⟩ := cvPlanOK.t0 S
  set τ := cvTau (cvSet p Cr) with hτ
  have hne := hn.2.2.2.1
  have hh0 : 0 < ‖p h‖ := by
    rw [norm_pos_iff]; intro e
    exact hi (by rw [S.base.1 (h0.trans e.symm)]; exact hh)
  -- the parameter `x`
  have hx : ∀ᶠ z in nhdsWithin (cvPar τ a b) (Set.Ioi (cvPar τ a b)), z < τ ∧ ∀ y ∈ {y | T y},
      ∀ a' b' : ℝ, 0 < a' → 0 < b' → y - p h = a' • (k - p h) + b' • (l - p h) →
        b * a' < b' * a → z < cvPar τ a' b' := by
    refine Filter.Eventually.and
      ((eventually_lt_nhds (cvPar_lt_t T0 ha hb)).filter_mono nhdsWithin_le_nhds)
      ((Filter.eventually_all_finite hT).2 fun y _ => ?_)
    by_cases hy : ∃ a' b' : ℝ, 0 < a' ∧ 0 < b' ∧ y - p h = a' • (k - p h) + b' • (l - p h) ∧
        b * a' < b' * a
    · obtain ⟨a₁, b₁, h1, h2, h3, h4⟩ := hy
      refine ((eventually_lt_nhds (cvPar_lt T0 ha hb h1 h2 h4)).filter_mono
        nhdsWithin_le_nhds).mono fun z hz a' b' _ _ e _ => ?_
      obtain ⟨e1, e2⟩ := cv_coef hne (h3.symm.trans e)
      rwa [← e1, ← e2]
    · exact Filter.Eventually.of_forall fun z a' b' h1 h2 h3 h4 =>
        absurd ⟨a', b', h1, h2, h3, h4⟩ hy
  obtain ⟨x₁, hx1, hx1'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hx
  have hx1 : cvPar τ a b < x₁ := hx1
  obtain ⟨r, r1, r2, r3⟩ := hdec (cvU τ (p h) k l (cvPar τ a b) - p h)
    (cvPar τ a b / a * ‖p h‖) (x₁ / a * ‖p h‖) (by gcongr)
  set x := r / ‖p h‖ * a with hxd
  have ex : x / a * ‖p h‖ = r := by rw [hxd]; field_simp
  have hxl : cvPar τ a b < x := by
    rw [← ex] at r1
    have := lt_of_mul_lt_mul_right r1 hh0.le
    exact (div_lt_div_iff_of_pos_right ha).mp this
  have hxr : x < x₁ := by
    rw [← ex] at r2
    have := lt_of_mul_lt_mul_right r2 hh0.le
    exact (div_lt_div_iff_of_pos_right ha).mp this
  obtain ⟨hx2, hx3⟩ := hx1' ⟨hxl, hxr⟩
  have hx0 : 0 < x := (cvPar_pos T0 ha hb).trans hxl
  -- the first step
  obtain ⟨ε, hε, hsm⟩ := cvSmall_ev T hT
  obtain ⟨r', q1, q2, q3⟩ := hdec ((x / a) • (-(p h))) (max 0 (‖p h‖ - ε)) ‖p h‖
    (max_lt hh0 (by linarith))
  have hr' : 0 < r' := (le_max_left _ _).trans_lt q1
  have hr'' : ‖p h‖ - ε < r' := (le_max_right _ _).trans_lt q1
  have hs1 : r' / ‖p h‖ < 1 := (div_lt_one hh0).mpr q2
  refine ⟨_, p h, k, l, a, b, x, r' / ‖p h‖, ⟨h, hh, rfl⟩, ?_, hn, he, ha, hb, hba, hxl, hx2.le, hx3,
    by positivity, hs1, rfl, hsm _ ?_, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩; exact hmin m hm
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), sub_mul, one_mul,
      div_mul_cancel₀ _ hh0.ne']; linarith
  · rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hh0.ne', q3]
  · rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity), ex, r3]

/-! ### Changing the frame of a plan -/

/-- The plan in another frame. -/
noncomputable def cvPlan.map {n : ℕ} (φ : P ≃ₗ[ℝ] P) (a : P) (D : cvPlan n) : cvPlan n :=
  ⟨D.h, φ D.k + a, φ D.l + a, D.a, D.b, D.x, φ D.L + a, φ D.A + a, φ D.U + a⟩

theorem cvTau_map {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (a : P) (H : P → Prop) :
    cvTau (cvMap φ a H) = cvTau H := cvTau_congr fun _ => cvGood_map_iff hφ

theorem cvPlanOK.map {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (a : P) {i : Fin n} {D : cvPlan n}
    (hD : cvPlanOK p Cr i D) : cvPlanOK (fun x => φ (p x) + a) Cr i (D.map φ a) := by
  have ht : cvTau (cvSet (fun x => φ (p x) + a) Cr) = cvTau (cvSet p Cr) := by
    rw [cvSet_map, cvTau_map hφ]
  constructor
  · exact hD.hh
  · intro m hm
    rw [cv_map_sub, cv_map_sub, hφ.norm, hφ.norm]
    exact mul_le_mul_of_nonneg_left (hD.near m hm) hφ.pos.le
  · rw [cvSet_map]; exact (cvNb_map hφ).mpr hD.nb
  · change φ (p i) + a - (φ (p D.h) + a) = D.a • (φ D.k + a - (φ (p D.h) + a)) +
      D.b • (φ D.l + a - (φ (p D.h) + a))
    rw [cv_map_sub, cv_map_sub, cv_map_sub, hD.e, map_add, map_smul, map_smul]
  · exact hD.a0
  · exact hD.b0
  · exact hD.ba
  · rw [ht]; exact hD.x1
  · rw [ht]; exact hD.x2
  · obtain ⟨s, h0, h1, e⟩ := hD.hL
    refine ⟨s, h0, h1, ?_⟩
    change φ D.L + a = φ (p D.h) + a + s • (φ (p i) + a - (φ (p D.h) + a))
    rw [cv_map_sub, e, map_add, map_smul]; abel
  · have := hD.sl.map hφ a
    change cvSlack _ i (φ _ + a - (φ _ + a))
    rwa [cv_map_sub]
  · change φ D.A + a = φ (p D.h) + a + (D.x / D.a) • (φ (p i) + a - (φ (p D.h) + a))
    rw [cv_map_sub, hD.hA, map_add, map_smul]; abel
  · rw [ht]
    change φ D.U + a = cvU _ (φ _ + a) (φ _ + a) (φ _ + a) _
    rw [← cvU_map, hD.hU]; rfl

theorem cvOrd.map {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hφ : cvSim φ c) (a : P) {j : Fin n} {D : cvPlan n}
    (h : cvOrd p Cr D j) : cvOrd (fun x => φ (p x) + a) Cr (D.map φ a) j := by
  intro α β e hr
  rw [cvSet_map, cvTau_map hφ]
  refine h α β (φ.injective ?_) hr
  change φ _ + a - (φ _ + a) = α • (φ _ + a - (φ _ + a)) + β • (φ _ + a - (φ _ + a)) at e
  rwa [cv_map_sub, cv_map_sub, cv_map_sub, ← map_smul, ← map_smul, ← map_add] at e

/-- The robot at the origin of its frame gets a correct plan. -/
theorem cvLd.plan {n : ℕ} {p : Fin n → P} {Cr : Fin n → Prop}
    {dec : ℝ → P} (S : cvS2 p Cr) {q : Fin n → P}
    (hs : ∀ i, cvSlack p i (q i - p i)) {i : Fin n} (hi : ¬ Cr i) (hpi : p i = 0) (hqi : q i = 0)
    {T : P → Prop} (hT : cvView q i T) {d : P} (hd : cvLd dec (cvSet p Cr) T d) :
    ∃ D : cvPlan n, cvPlanOK p Cr i D ∧ D.L = d ∧ dec ‖D.L - p D.h‖ = D.A - p D.h ∧
      dec ‖D.A - p D.h‖ = D.U - p D.h ∧
      ∀ j, ¬ Cr j → j ≠ i → (∃ t : ℝ, 0 < t ∧ q j = p D.h + t • (p j - p D.h)) →
        cvOrd p Cr D j := by
  obtain ⟨_, k, l, a, b, x, s, ⟨h, hh, rfl⟩, hmin, hn, he, ha, hb, hba, hx1, hx2, hx3, s0, s1, rfl, hsm,
    m1, m2⟩ := hd
  obtain ⟨T0, T1⟩ := cvPlanOK.t0 S
  refine ⟨⟨h, k, l, a, b, x, (1 - s) • p h, p h + (x / a) • (-(p h)),
    cvU (cvTau (cvSet p Cr)) (p h) k l (cvPar (cvTau (cvSet p Cr)) a b)⟩,
    ⟨hh, ?_, hn, ?_, ha, hb, hba, hx1, hx2, ⟨s, s0, s1, ?_⟩, ?_, ?_, rfl⟩, rfl, ?_, ?_, ?_⟩
  · intro m hm; simpa [hpi] using hmin _ ⟨m, hm, rfl⟩
  · simpa [hpi] using he
  · simp only [hpi]; module
  · simp only [hpi, sub_zero]
    exact cvSmall.slack hs (hqi.trans hpi.symm) hT hsm
  · simp only [hpi, zero_sub]
  · simp only
    rw [show (1 - s) • p h - p h = s • (-(p h)) by module, m1]; module
  · simp only
    rw [add_sub_cancel_left, m2]
  · rintro j hj hji ⟨t, t0, hq⟩ aj bj ej hr
    simp only at ej hr hq ⊢
    obtain ⟨a₁, b₁, ha1, hb1, e1⟩ := S.inside hn hj
    obtain ⟨rfl, rfl⟩ := cv_coef hn.2.2.2.1 (e1.symm.trans ej)
    have hqj : q j ≠ q i := by
      rw [hqi]; intro h0
      apply S.ray (i := i) (j := j) hh hi hj (Ne.symm hji) one_ne_zero t0.ne'
      rw [one_smul, hpi, zero_sub, eq_comm, ← sub_eq_zero, sub_neg_eq_add, add_comm, ← hq, h0]
    obtain ⟨y, c, hy, hc, e2⟩ := hT.first j hqj
    have hc0 : 0 < c := by linarith
    have hy' : y - p h = (c⁻¹ * t * a₁ + (1 - c⁻¹) * a) • (k - p h) +
        (c⁻¹ * t * b₁ + (1 - c⁻¹) * b) • (l - p h) := by
      have h1 : y = c⁻¹ • q j := by rw [← sub_zero (q j), ← hqi, e2, inv_smul_smul₀ hc0.ne']
      have h2 : y - p h = (c⁻¹ * t) • (p j - p h) + (1 - c⁻¹) • (-(p h)) := by
        rw [h1, hq]; module
      rw [h2, ej, he]; module
    have hc1 : 0 ≤ 1 - c⁻¹ := by
      have := inv_le_one_of_one_le₀ hc; linarith
    have hm : 0 < c⁻¹ * t := by positivity
    have hr' : 0 < b₁ * a - b * a₁ := by linarith
    have pa : 0 < c⁻¹ * t * a₁ + (1 - c⁻¹) * a := by positivity
    have pb : 0 < c⁻¹ * t * b₁ + (1 - c⁻¹) * b := by positivity
    have h3 := hx3 y hy _ _ pa pb hy' (by nlinarith [mul_pos hm hr'])
    refine h3.trans_le ?_
    rcases hc1.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul, add_zero, add_zero]
      unfold cvPar
      rw [← mul_add, mul_div_mul_left _ _ hm.ne']
    · exact (cvPar_lt T0 pa pb ha1 hb1 (by nlinarith [mul_pos h0 hr'])).le

/-! ## The levels of the robots and what they imply -/

open Classical in
/-- The target of the robot `i` at the level `m`. -/
noncomputable def cvTg {n : ℕ} (p₀ p : Fin n → P) (D : Fin n → cvPlan n) (i : Fin n) (m : ℕ) : P :=
  if cvCor p₀ i then (if m = 0 then p₀ i else p i)
  else if m ≤ 2 then p₀ i else if m = 3 then (D i).L else if m ≤ 5 then (D i).A else (D i).U

theorem cvTg_c0 {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {i : Fin n}
    (h : cvCor p₀ i) : cvTg p₀ p D i 0 = p₀ i := by simp [cvTg, h]
theorem cvTg_c {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {i : Fin n} {m : ℕ}
    (h : cvCor p₀ i) (hm : 1 ≤ m) : cvTg p₀ p D i m = p i := by
  simp [cvTg, h, show m ≠ 0 by omega]
theorem cvTg_n0 {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {i : Fin n} {m : ℕ}
    (h : ¬ cvCor p₀ i) (hm : m ≤ 2) : cvTg p₀ p D i m = p₀ i := by simp [cvTg, h, hm]
theorem cvTg_n3 {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {i : Fin n}
    (h : ¬ cvCor p₀ i) : cvTg p₀ p D i 3 = (D i).L := by simp [cvTg, h]
theorem cvTg_n4 {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {i : Fin n} {m : ℕ}
    (h : ¬ cvCor p₀ i) (hm : 4 ≤ m) (hm' : m ≤ 5) : cvTg p₀ p D i m = (D i).A := by
  simp [cvTg, h, show ¬ m ≤ 2 by omega, show m ≠ 3 by omega, hm']
theorem cvTg_n6 {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {i : Fin n} {m : ℕ}
    (h : ¬ cvCor p₀ i) (hm : 6 ≤ m) : cvTg p₀ p D i m = (D i).U := by
  simp [cvTg, h, show ¬ m ≤ 2 by omega, show m ≠ 3 by omega, show ¬ m ≤ 5 by omega]
theorem cvTg_zero {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {i : Fin n}
    : cvTg p₀ p D i 0 = p₀ i := by
  by_cases h : cvCor p₀ i
  · exact cvTg_c0 h
  · exact cvTg_n0 h (by omega)

/-- The levels `c` that the robots show and the levels `e` that they show or hold. -/
structure cvJ {n : ℕ} (p₀ : Fin n → P) (cl : Fin n → Fin n) (c e : Fin n → ℕ) : Prop where
  le : ∀ i, c i ≤ e i
  j1 : ∀ k j, cvCor p₀ k → ¬ cvCor p₀ j → c k ≤ 1 → SeesOpaque p₀ k j → e j ≤ 1
  j2 : ∀ h, cvCor p₀ h → 3 ≤ e h → ∀ i, 2 ≤ c i
  j3 : ∀ i, ¬ cvCor p₀ i → 3 ≤ e i → ∃ h, cvCor p₀ h ∧ 3 ≤ c h
  j4 : ∀ h, cvCor p₀ h → 4 ≤ e h → ∀ i, ¬ cvCor p₀ i → 3 ≤ c i
  j5 : ∀ i, ¬ cvCor p₀ i → 4 ≤ e i → 4 ≤ c (cl i)
  j6 : ∀ i, ¬ cvCor p₀ i → cvCor p₀ (cl i) → 5 ≤ e (cl i) → 5 ≤ c i
  j7 : ∀ i, ¬ cvCor p₀ i → 6 ≤ e i → 5 ≤ c (cl i)
  j8 : ∀ i, ¬ cvCor p₀ i → cvCor p₀ (cl i) → 6 ≤ e (cl i) → 7 ≤ c i
  j9 : ∀ i, 9 ≤ e i → ∀ j, 6 ≤ c j ∧ (¬ cvCor p₀ j → 7 ≤ c j)

/-- The final positions of the corners `p` and the plans `D` are correct. -/
structure cvGeo {n : ℕ} (p₀ p : Fin n → P) (D : Fin n → cvPlan n) (e : Fin n → ℕ) : Prop where
  base : cvBase p₀
  sh : ∀ i, cvCor p₀ i → 1 ≤ e i → cvShift p₀ i (p i - p₀ i)
  fx : ∀ i, ¬ cvCor p₀ i → p i = p₀ i
  pl : ∀ i, ¬ cvCor p₀ i → 3 ≤ e i → cvPlanOK p (cvCor p₀) i (D i)
  od : ∀ i j, ¬ cvCor p₀ i → ¬ cvCor p₀ j → i ≠ j → 3 ≤ e i → (e j ≤ 2 ∨ (D j).h = (D i).h) →
    cvOrd p (cvCor p₀) (D i) j

/-- Every robot is between its last target and its present one. -/
def cvPos {n : ℕ}
    (p₀ p : Fin n → P) (D : Fin n → cvPlan n) (c : Fin n → ℕ) (q : Fin n → P) : Prop :=
  ∀ i, q i ∈ segment ℝ (cvTg p₀ p D i (c i - 1)) (cvTg p₀ p D i (c i))

theorem cvJ.mono {n : ℕ}
    {p₀ : Fin n → P} {cl : Fin n → Fin n} {c c' e : Fin n → ℕ} (J : cvJ p₀ cl c e)
    (h : ∀ i, c i ≤ c' i) (h' : ∀ i, c' i ≤ e i) : cvJ p₀ cl c' e where
  le := h'
  j1 k j a b d := J.j1 k j a b ((h k).trans d)
  j2 k a b i := (J.j2 k a b i).trans (h i)
  j3 i a b := let ⟨k, x, y⟩ := J.j3 i a b; ⟨k, x, y.trans (h k)⟩
  j4 k a b i d := (J.j4 k a b i d).trans (h i)
  j5 i a b := (J.j5 i a b).trans (h _)
  j6 i a d b := (J.j6 i a d b).trans (h _)
  j7 i a b := (J.j7 i a b).trans (h _)
  j8 i a d b := (J.j8 i a d b).trans (h _)
  j9 i a j := ⟨(J.j9 i a j).1.trans (h j), fun b => ((J.j9 i a j).2 b).trans (h j)⟩

/-- The facts of one moment. -/
structure cvAll {n : ℕ}
    (p₀ p : Fin n → P) (D : Fin n → cvPlan n) (c e : Fin n → ℕ) (q : Fin n → P) :
    Prop where
  G : cvGeo p₀ p D e
  J : cvJ p₀ (fun i => (D i).h) c e
  Q : cvPos p₀ p D c q

theorem cvAll.s2 {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) (h : ∀ i, 1 ≤ e i) : cvS2 p (cvCor p₀) :=
  cvS2.of_shift A.G.base (fun k hk => ⟨_, A.G.sh k hk (h k), by abel⟩) A.G.fx

/-- A robot that has loaded its plan starts the second stage. -/
theorem cvAll.two {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n} (h : 3 ≤ e i) : ∀ j, 2 ≤ c j := by
  by_cases hi : cvCor p₀ i
  · exact A.J.j2 i hi h
  · obtain ⟨k, hk, h3⟩ := A.J.j3 i hi h
    exact A.J.j2 k hk (h3.trans (A.J.le k))

theorem cvAll.s2' {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) (h : ∀ j, 2 ≤ c j) : cvS2 p (cvCor p₀) :=
  A.s2 fun i => ((by omega : 1 ≤ 2).trans (h i)).trans (A.J.le i)

theorem cvAll.qc {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n} (hi : cvCor p₀ i) (h : 2 ≤ c i) :
    q i = p i := by
  have := A.Q i
  rwa [cvTg_c hi (by omega), cvTg_c hi (by omega), segment_same, Set.mem_singleton_iff] at this

theorem cvAll.q0 {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n} (h : c i = 0) : q i = p₀ i := by
  have := A.Q i
  rwa [h, cvTg_zero, segment_same, Set.mem_singleton_iff] at this

theorem cvAll.qn {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n} (hi : ¬ cvCor p₀ i) (h : c i ≤ 2) :
    q i = p i := by
  have := A.Q i
  rw [A.G.fx i hi]
  rwa [cvTg_n0 hi (by omega), cvTg_n0 hi (by omega), segment_same, Set.mem_singleton_iff] at this

theorem cvAll.mix {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) (h : ∀ i, ¬ cvCor p₀ i → c i ≤ 2) : cvMix p₀ q := by
  intro i
  by_cases hi : cvCor p₀ i
  · by_cases h0 : c i = 0
    · exact Or.inl (A.q0 h0)
    · have hs := A.G.sh i hi (by have := A.J.le i; omega)
      have hq := A.Q i
      by_cases h1 : c i = 1
      · rw [cvTg_c hi h1.ge, h1, cvTg_c0 hi, segment_eq_image'] at hq
        obtain ⟨s, ⟨s0, s1⟩, hs'⟩ := hq
        rcases s0.eq_or_lt with h | h
        · left; rw [← hs', ← h]; simp
        · exact Or.inr ⟨hi, _, s, hs, h, s1, hs'.symm⟩
      · exact Or.inr ⟨hi, _, 1, hs, one_pos, le_rfl, by
          rw [A.qc hi (by omega), one_smul, add_sub_cancel]⟩
  · left; rw [A.qn hi (h i hi), A.G.fx i hi]

theorem cvShift.ne {n : ℕ} {p : Fin n → P} {h : Fin n} {d : P} (hp : cvBase p) (hc : cvCor p h)
    (hd : cvShift p h d) : d ≠ 0 := by
  rintro rfl
  obtain ⟨w, hw⟩ := hc
  obtain ⟨hi, a, b, k, hD⟩ := hp
  obtain ⟨x, hx⟩ : ∃ x, x ≠ h := by
    by_contra hx
    push Not at hx
    exact cvD_inj hD (by rw [hx a, hx b])
  have hw0 : w ≠ 0 := by rintro rfl; simpa [cvX_zero_left] using hw x hx
  have := hd.2.1 w hw0 fun y => by
    by_cases hy : y = h
    · rw [hy, sub_self, cvX_zero_right]
    · exact (hw y hy).le
  rw [cvX_zero_right] at this
  exact lt_irrefl _ this

theorem cv_open_ne {n : ℕ} {q : Fin n → P}
    {i j l : Fin n} (hq : q l ∈ openSegment ℝ (q i) (q j)) (hD : cvD q i l j ≠ 0) :
    False := hD (by rw [cvD_swap, cv_open_D hq, neg_zero])

theorem cv_sees_symm {n : ℕ} {q : Fin n → P}
    {i j : Fin n} (h : SeesOpaque q i j) : SeesOpaque q j i := by
  intro l h1 h2 h3
  rw [openSegment_symm] at h3
  exact h l h2 h1 h3

/-- **The step `C1 → C2` of a corner.** -/
theorem cvAll.step2 {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n} (hi : cvCor p₀ i) (hci : c i = 2)
    (hv : ∀ j, SeesOpaque q i j → 2 ≤ c j) : ∀ j, 2 ≤ c j := by
  by_cases h3 : ∃ j, 3 ≤ e j
  · obtain ⟨j, hj⟩ := h3; exact A.two hj
  push Not at h3
  have hM : cvMix p₀ q := A.mix fun j _ => by have := A.J.le j; have := h3 j; omega
  have hqi : q i ≠ p₀ i := by
    rw [A.qc hi hci.ge]
    exact fun h => cvShift.ne A.G.base hi (A.G.sh i hi (by have := A.J.le i; omega))
      (sub_eq_zero.mpr h)
  have hN : ∀ j, ¬ cvCor p₀ j → 2 ≤ c j := by
    intro j hj
    apply hv
    intro l hli hlj hl
    by_cases hlc : cvCor p₀ l
    · exact (hM.cor A.G.base hlc).not_mem hli.symm hlj.symm hl
    · exact cv_open_ne hl (hM.D_ne A.G.base hi hlc hj hlj hqi)
  intro k
  by_cases hk : cvCor p₀ k
  swap
  · exact hN k hk
  by_contra hck
  by_cases hex : ∃ j, ¬ cvCor p₀ j
  · obtain ⟨j, hj⟩ := hex
    have hjk : j ≠ k := by rintro rfl; exact hj hk
    obtain ⟨l, t, hl, t0, t1, ht⟩ := cv_first p₀ k j fun h => hjk (A.G.base.1 h)
    have hlk : l ≠ k := by
      rintro rfl
      rw [sub_self, eq_comm, smul_eq_zero, sub_eq_zero] at ht
      rcases ht with h | h
      · exact t0.ne' h
      · exact hjk (A.G.base.1 h)
    have hlc : ¬ cvCor p₀ l := by
      intro hlc
      have hlj : l ≠ j := by rintro rfl; exact hj hlc
      have ht1 : t < 1 := lt_of_le_of_ne t1 (by
        rintro rfl; rw [one_smul, sub_left_inj] at ht; exact hlj (A.G.base.1 ht))
      refine hlc.not_mem hlk.symm hlj.symm (x := k) (y := j) ?_
      rw [openSegment_eq_image']
      exact ⟨t, ⟨t0, ht1⟩, by simp only; rw [← ht]; abel⟩
    have h1 := A.J.j1 k l hk hlc (by omega) hl
    have h2 := hN l hlc
    have := A.J.le l
    omega
  · push Not at hex
    refine hck (hv k fun l hli hlk hl => ?_)
    exact (hM.cor A.G.base (hex l)).not_mem hli.symm hlk.symm hl

/-- **The step `N → D` of another robot.** -/
theorem cvAll.stepN {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n} (hi : ¬ cvCor p₀ i) (hci : c i = 1)
    {k : Fin n} (hk : cvCor p₀ k) (hs : SeesOpaque p₀ k i) : SeesOpaque q i k := by
  have h3 : ∀ j, ¬ 3 ≤ e j := fun j hj => by have := A.two hj i; omega
  have hM : cvMix p₀ q := A.mix fun j _ => by have := A.J.le j; have := h3 j; omega
  have hq : ∀ j, ¬ cvCor p₀ j → q j = p₀ j := fun j hj => by
    rw [A.qn hj (by have := A.J.le j; have := h3 j; omega), A.G.fx j hj]
  intro l hli hlk hl
  by_cases hlc : cvCor p₀ l
  · exact (hM.cor A.G.base hlc).not_mem hli.symm hlk.symm hl
  · by_cases hqk : q k = p₀ k
    · rw [hq l hlc, hq i hi, hqk, openSegment_symm] at hl
      exact hs l hlk hli hl
    · rw [openSegment_symm] at hl
      exact cv_open_ne hl (hM.D_ne A.G.base hk hlc hi hli hqk)

/-- While the robots load, they stay close to their first places. -/
theorem cvAll.load {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) (h2 : ∀ j, 2 ≤ c j)
    (h4 : ∀ h, cvCor p₀ h → c h ≤ 3) (i : Fin n) : cvSlack p i (q i - p i) := by
  by_cases hi : cvCor p₀ i
  · rw [A.qc hi (h2 i), sub_self]; exact cvSlack_zero p i
  · by_cases h : c i ≤ 2
    · rw [A.qn hi h, sub_self]; exact cvSlack_zero p i
    · have he := A.J.le i
      have hp := A.G.pl i hi (by omega)
      have h3 : c i = 3 := by
        by_contra h5
        have h6 : 4 ≤ c (D i).h := A.J.j5 i hi (by omega)
        have := h4 _ hp.hh
        omega
      have := A.Q i
      rw [h3, cvTg_n3 hi, cvTg_n0 hi (by omega), ← A.G.fx i hi, segment_eq_image'] at this
      obtain ⟨s, ⟨s0, s1⟩, hs⟩ := this
      rw [← hs, add_sub_cancel_left]
      exact cvSlack_smul hp.sl s0 s1

/-- While the robots load, corners and other robots see each other. -/
theorem cvAll.load_sees {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) (h2 : ∀ j, 2 ≤ c j)
    (h4 : ∀ h, cvCor p₀ h → c h ≤ 3) {h i : Fin n} (hh : cvCor p₀ h) (hi : ¬ cvCor p₀ i) :
    SeesOpaque q h i := by
  have S := A.s2' h2
  have hs := A.load h2 h4
  intro l hlh hli hl
  by_cases hlc : cvCor p₀ l
  · refine (cvCor.pert S.base (S.cor l hlc) (fun i _ => hs i) fun w _ => ?_).not_mem
      hlh.symm hli.symm hl
    rw [A.qc hlc (h2 l), sub_self, cvX_zero_right]
  · exact cv_open_ne hl (cvD_pert_ne hs (S.gen h l i hh hlc hi hli))

/-! ### The later stages -/

theorem cvCells.seg {n : ℕ} {p : Fin n → P}
    {Cr : Fin n → Prop} {h : Fin n} {y z w : P} (hy : cvCells p Cr h y)
    (hz : cvCells p Cr h z) (hw : w ∈ segment ℝ y z) : cvCells p Cr h w := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  intro m hm hne
  have h1 := hy m hm hne
  have h2 := hz m hm hne
  have e : a • y + b • z - p h = a • (y - p h) + b • (z - p h) := by
    have : p h = (a + b) • p h := by rw [hab, one_smul]
    nth_rewrite 1 [this]; module
  rw [e, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  obtain rfl : b = 1 - a := by linarith
  rcases ha.eq_or_lt with h0 | h0
  · subst h0; linarith
  · nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left h2.le hb]

/-- A robot with a plan stays in the cell of its corner. -/
theorem cvAll.cell {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n} (hi : ¬ cvCor p₀ i) (h3 : 3 ≤ e i) :
    cvCell p (cvCor p₀) (D i).h (q i) := by
  have S := A.s2' (A.two h3)
  have hp := A.G.pl i hi h3
  have ht : ∀ m, cvCell p (cvCor p₀) (D i).h (cvTg p₀ p D i m) := by
    intro m
    by_cases h : m ≤ 2
    · rw [cvTg_n0 hi h, ← A.G.fx i hi]; exact hp.cell
    by_cases h : m = 3
    · rw [h, cvTg_n3 hi]; exact (hp.cellL S).cell
    by_cases h : m ≤ 5
    · rw [cvTg_n4 hi (by omega) h]; exact (hp.cellA S).cell
    · rw [cvTg_n6 hi (by omega)]; exact (hp.cellU S).cell
  exact (ht _).seg (ht _) (A.Q i)

/-- Up to its stop `A` a robot is on the ray from its corner through its first place. -/
theorem cvAll.onray {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n} (hi : ¬ cvCor p₀ i) (h3 : 3 ≤ e i)
    (h5 : c i ≤ 5) : ∃ t : ℝ, 0 < t ∧ q i - p (D i).h = t • (p i - p (D i).h) := by
  have S := A.s2' (A.two h3)
  have hp := A.G.pl i hi h3
  have ht : ∀ m, m ≤ 5 → ∃ t : ℝ, 0 < t ∧ cvTg p₀ p D i m = p (D i).h + t • (p i - p (D i).h) := by
    intro m hm
    by_cases h : m ≤ 2
    · exact ⟨1, one_pos, by rw [cvTg_n0 hi h, ← A.G.fx i hi]; module⟩
    by_cases h : m = 3
    · obtain ⟨s, s0, -, hs⟩ := hp.hL
      exact ⟨s, s0, by rw [h, cvTg_n3 hi, hs]⟩
    · exact ⟨_, div_pos (hp.x0 S) hp.a0, by rw [cvTg_n4 hi (by omega) hm, hp.hA]⟩
  obtain ⟨t₁, a1, b1⟩ := ht (c i - 1) (by omega)
  obtain ⟨t₂, a2, b2⟩ := ht (c i) h5
  have := A.Q i
  rw [b1, b2] at this
  obtain ⟨a, b, ha, hb, hab, h⟩ := this
  refine ⟨a * t₁ + b * t₂, ?_, ?_⟩
  · obtain rfl : b = 1 - a := by linarith
    rcases ha.eq_or_lt with h0 | h0
    · subst h0; simpa using a2
    · have := mul_pos h0 a1; have := mul_nonneg hb a2.le; linarith
  · rw [← h]
    obtain rfl : b = 1 - a := by linarith
    module

/-- A robot between the corner `h` and a point `z` of its cell belongs to `h`. -/
theorem cvAll.same {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) (h2 : ∀ j, 2 ≤ c j) {h l : Fin n} (hh : cvCor p₀ h)
    {z : P} (hz : cvCell p (cvCor p₀) h z) (hlh : l ≠ h) {t : ℝ} (t0 : 0 < t)
    (ht : t < 1 ∨ t ≤ 1 ∧ cvCells p (cvCor p₀) h z) (he : q l - p h = t • (z - p h)) :
    ¬ cvCor p₀ l ∧ (3 ≤ e l → (D l).h = h) := by
  have S := A.s2' h2
  have hlc : ¬ cvCor p₀ l := by
    intro hlc
    rw [A.qc hlc (h2 l)] at he
    refine cvCell.clear (h' := l) (y := p l) hh hlc hlh (fun h => hlh (S.base.1 h)) hz ?_ t0 ht he
    intro m _ _
    rw [sub_self, inner_zero_left, mul_zero]; positivity
  refine ⟨hlc, fun h3 => ?_⟩
  by_contra hne
  exact cvCell.clear hh (A.G.pl l hlc h3).hh hne (fun h => hne (S.base.1 h)) hz (A.cell hlc h3) t0 ht he

/-- While all robots of a corner are on their rays, the corner and its robots see each other. -/
theorem cvAll.ray_sees {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n} (hi : ¬ cvCor p₀ i) (h3 : 3 ≤ e i)
    (hci : c i ≤ 5) (h6 : ∀ j, ¬ cvCor p₀ j → (D j).h = (D i).h → c j ≤ 5) :
    SeesOpaque q (D i).h i := by
  have h2 := A.two h3
  have S := A.s2' h2
  have hh := (A.G.pl i hi h3).hh
  intro l hlh hli hl
  rw [A.qc hh (h2 _), openSegment_eq_image'] at hl
  obtain ⟨t, ⟨t0, t1⟩, hl⟩ := hl
  have he : q l - p (D i).h = t • (q i - p (D i).h) := by rw [← hl]; simp
  obtain ⟨hlc, hcl⟩ := A.same h2 hh (A.cell hi h3) hlh t0 (Or.inl t1) he
  obtain ⟨s, s0, hs⟩ := A.onray hi h3 hci
  rw [hs, smul_smul] at he
  by_cases hl3 : 3 ≤ e l
  · obtain ⟨r, r0, hr⟩ := A.onray hlc hl3 (h6 l hlc (hcl hl3))
    rw [hcl hl3, he] at hr
    exact S.ray hh hi hlc hli.symm (by positivity) r0.ne' hr
  · rw [A.qn hlc (by have := A.J.le l; omega)] at he
    exact S.ray hh hi hlc hli.symm (s := t * s) (t := 1) (by positivity) one_ne_zero
      (by rw [one_smul, he])

/-- A robot at its stop `A` sees its corner. -/
theorem cvAll.A_sees {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n} (hi : ¬ cvCor p₀ i) (h4 : 4 ≤ e i)
    (hq : q i = (D i).A) : SeesOpaque q (D i).h i := by
  have h2 := A.two (show 3 ≤ e i by omega)
  have S := A.s2' h2
  have hp := A.G.pl i hi (by omega)
  have hh := hp.hh
  have hN := A.J.j4 _ hh ((A.J.j5 i hi h4).trans (A.J.le _))
  intro l hlh hli hl
  rw [A.qc hh (h2 _), openSegment_eq_image'] at hl
  obtain ⟨t, ⟨t0, t1⟩, hl⟩ := hl
  have he : q l - p (D i).h = t • (q i - p (D i).h) := by rw [← hl]; simp
  obtain ⟨hlc, hcl⟩ := A.same h2 hh (A.cell hi (by omega)) hlh t0 (Or.inl t1) he
  have hl3 : 3 ≤ e l := (hN l hlc).trans (A.J.le l)
  rw [hq] at he
  by_cases h5 : c l ≤ 5
  · obtain ⟨r, r0, hr⟩ := A.onray hlc hl3 h5
    rw [hcl hl3, he, hp.hA, add_sub_cancel_left, smul_smul] at hr
    exact S.ray hh hi hlc hli.symm (mul_pos t0 (div_pos (hp.x0 S) hp.a0)).ne' r0.ne' hr
  · refine hp.block_A S hi hlc hli.symm (A.G.pl l hlc hl3) (hcl hl3)
      (A.G.od i l hi hlc hli.symm (by omega) (Or.inr (hcl hl3))) (z := q l) ?_ t0 t1.le he
    have := A.Q l
    rw [cvTg_n6 (m := c l) hlc (by omega)] at this
    by_cases h6 : c l = 6
    · rwa [h6, cvTg_n4 hlc (by omega) (by omega)] at this
    · rw [cvTg_n6 hlc (by omega), segment_same, Set.mem_singleton_iff] at this
      rw [this]; exact right_mem_segment ℝ _ _

/-- **The step `G2 → K` of a corner.** -/
theorem cvAll.step5 {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {h : Fin n} (hh : cvCor p₀ h) (hch : c h = 5)
    (hv : ∀ j, SeesOpaque q h j → ¬ cvCor p₀ j → 7 ≤ c j) :
    ∀ j, ¬ cvCor p₀ j → (D j).h = h → 7 ≤ c j := by
  rintro j hj rfl
  by_contra h7
  have heh := A.J.le (D j).h
  have hN := A.J.j4 _ hh (by omega)
  have h3 : ∀ j, ¬ cvCor p₀ j → 3 ≤ e j := fun j hj => (hN j hj).trans (A.J.le j)
  have h2 := A.two (h3 j hj)
  have S := A.s2' h2
  have hp := A.G.pl j hj (h3 j hj)
  have h5 : 5 ≤ c j := A.J.j6 j hj hh (by omega)
  have hqh := A.qc hh (h2 _)
  have hseg : q j ∈ segment ℝ (D j).A (D j).U := by
    have := A.Q j
    rw [cvTg_n4 hj (by omega) (by omega)] at this
    by_cases h6 : c j = 6
    · rwa [h6, cvTg_n6 hj le_rfl] at this
    · rw [cvTg_n4 hj (by omega) (by omega), segment_same, Set.mem_singleton_iff] at this
      rw [this]; exact left_mem_segment ℝ _ _
  have hcell := (hp.cellA S).seg (hp.cellU S) hseg
  have hne : q j ≠ q (D j).h := by
    intro h0
    by_cases h6 : c j ≤ 5
    · obtain ⟨t, t0, ht⟩ := A.onray hj (h3 j hj) h6
      rw [h0, hqh, sub_self, eq_comm, smul_eq_zero, sub_eq_zero] at ht
      rcases ht with h | h
      · exact t0.ne' h
      · exact hj (by rw [S.base.1 h]; exact hh)
    · obtain ⟨i, k, m, hD⟩ := S.base.2
      obtain ⟨T0, -⟩ := cvPlanOK.t0 S
      rw [segment_eq_image'] at hseg
      obtain ⟨s, ⟨s0, s1⟩, hs⟩ := hseg
      have h1 : (1 - s) • ((D j).A - p (D j).h) + s • ((D j).U - p (D j).h) = 0 := by
        rw [← sub_eq_zero.mpr (h0.trans hqh), ← hs]; module
      rw [hp.eA, hp.eU] at h1
      have h2 : ((1 - s) * (D j).x + s * cvPar (cvTau (cvSet p (cvCor p₀))) (D j).a (D j).b) •
          ((D j).k - p (D j).h) + ((1 - s) * ((D j).x * (D j).b / (D j).a) + s *
          (-(cvTau (cvSet p (cvCor p₀)) * cvPar (cvTau (cvSet p (cvCor p₀))) (D j).a (D j).b *
          (1 - cvPar (cvTau (cvSet p (cvCor p₀))) (D j).a (D j).b)))) • ((D j).l - p (D j).h) =
          (0:ℝ) • ((D j).k - p (D j).h) + (0:ℝ) • ((D j).l - p (D j).h) := by
        rw [zero_smul, zero_smul, add_zero, ← h1]; module
      have h3 := (cv_coef hp.nb.2.2.2.1 h2).1
      have h4 := cvPar_pos T0 hp.a0 hp.b0
      have h5 := hp.x1
      nlinarith
  obtain ⟨l, t, hl, t0, t1, ht⟩ := cv_first q (D j).h j hne
  rw [hqh] at ht
  have hlh : l ≠ (D j).h := by
    rintro rfl
    rw [hqh, sub_self, eq_comm, smul_eq_zero, sub_eq_zero] at ht
    rcases ht with h | h
    · exact t0.ne' h
    · exact hne (h.trans hqh.symm)
  obtain ⟨hlc, hcl⟩ := A.same h2 hh hcell.cell hlh t0 (Or.inr ⟨t1, hcell⟩) ht
  have h7l := hv l hl hlc
  have hlj : j ≠ l := by rintro rfl; exact h7 h7l
  have hql : q l = (D l).U := by
    have := A.Q l
    rwa [cvTg_n6 hlc (by omega), cvTg_n6 hlc (by omega), segment_same,
      Set.mem_singleton_iff] at this
  rw [hql] at ht
  exact hp.block_U S hj hlc hlj (A.G.pl l hlc (h3 l hlc)) (hcl (h3 l hlc))
    (A.G.od j l hj hlc hlj (h3 j hj) (Or.inr (hcl (h3 l hlc)))) hseg t0 t1 ht

open Classical in
/-- The final position of a robot. -/
noncomputable def cvFin {n : ℕ} (p₀ p : Fin n → P) (D : Fin n → cvPlan n) (i : Fin n) : P :=
  if cvCor p₀ i then p i else (D i).U

theorem cvAll.fin_cor {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) (h2 : ∀ j, 2 ≤ c j)
    (h3 : ∀ i, ¬ cvCor p₀ i → 3 ≤ e i) : ∀ i, cvCor (cvFin p₀ p D) i :=
  cv_final (A.s2' h2) D (fun i hi => A.G.pl i hi (h3 i hi))
    (fun i j hi hj hij hh => A.G.od i j hi hj hij (h3 i hi) (Or.inr hh)) _
    (fun _ hi => ite_eq_left hi) (fun _ hi => ite_eq_right hi)

theorem cvAll.q_fin {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n} (h2 : 2 ≤ c i)
    (h7 : ¬ cvCor p₀ i → 7 ≤ c i) : q i = cvFin p₀ p D i := by
  unfold cvFin
  split_ifs with hi
  · exact A.qc hi h2
  · have h := h7 hi
    have := A.Q i
    rwa [cvTg_n6 hi (by omega), cvTg_n6 hi (by omega), segment_same,
      Set.mem_singleton_iff] at this

/-- **The last step**: a finished robot that sees only finished robots. -/
theorem cvAll.stepb {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {c e : Fin n → ℕ} {q : Fin n → P}
    (A : cvAll p₀ p D c e q) {i : Fin n}
    (hv : ∀ j, j = i ∨ SeesOpaque q i j → 6 ≤ c j ∧ (¬ cvCor p₀ j → 7 ≤ c j)) :
    ∀ j, 6 ≤ c j ∧ (¬ cvCor p₀ j → 7 ≤ c j) := by
  have hci := hv i (Or.inl rfl)
  have hei := A.J.le i
  have h2 := A.two (show 3 ≤ e i by omega)
  have hN : ∀ j, ¬ cvCor p₀ j → 3 ≤ c j := by
    by_cases hi : cvCor p₀ i
    · exact A.J.j4 i hi (by omega)
    · exact A.J.j4 _ (A.G.pl i hi (by omega)).hh ((A.J.j5 i hi (by omega)).trans (A.J.le _))
  have h3 : ∀ j, ¬ cvCor p₀ j → 3 ≤ e j := fun j hj => (hN j hj).trans (A.J.le j)
  have hF := A.fin_cor h2 h3
  have hinj := (cv_convex hF).1
  have hC : ∀ k, cvCor p₀ k → 6 ≤ c k := by
    intro k hk
    by_contra hck
    have hki : k ≠ i := by rintro rfl; exact hck hci.1
    have ek : q k = cvFin p₀ p D k := A.q_fin (h2 k) fun h => absurd hk h
    have ei : q i = cvFin p₀ p D i := A.q_fin (h2 i) hci.2
    obtain ⟨l, t, hl, t0, t1, ht⟩ := cv_first q i k (by rw [ek, ei]; exact fun h => hki (hinj h))
    have hcl := hv l (Or.inr hl)
    have el : q l = cvFin p₀ p D l := A.q_fin (h2 l) hcl.2
    have hlk : l ≠ k := by rintro rfl; exact hck hcl.1
    rw [ek, ei, el] at ht
    have hli : l ≠ i := by
      rintro rfl
      rw [sub_self, eq_comm, smul_eq_zero, sub_eq_zero] at ht
      rcases ht with h | h
      · exact t0.ne' h
      · exact hki (hinj h)
    have ht1 : t < 1 := lt_of_le_of_ne t1 (by
      rintro rfl; rw [one_smul, sub_left_inj] at ht; exact hlk (hinj ht))
    refine (hF l).not_mem hli.symm hlk.symm (x := i) (y := k) ?_
    rw [openSegment_eq_image']
    exact ⟨t, ⟨t0, ht1⟩, by simp only; rw [← ht]; abel⟩
  intro j
  by_cases hj : cvCor p₀ j
  · exact ⟨hC j hj, fun h => absurd hj h⟩
  · have h7 := A.J.j8 j hj (A.G.pl j hj (h3 j hj)).hh ((hC _ (A.G.pl j hj (h3 j hj)).hh).trans (A.J.le _))
    exact ⟨by omega, fun _ => h7⟩

/-! ## The colours and the rule -/

/-- A colour: is the robot a corner, its level, and (at the level `0`) its part in the start from
a line. -/
abbrev CvCol := Bool × Fin 10 × Fin 6

/-- The level of a colour. -/
def cvLv (c : CvCol) : ℕ := c.2.1.val

/-- The colours of the level `0`: `0` is the first colour; from a line, `1` and `2` are a moving and
an arrived end, `3`, `4`, `5` a waiting, a moving and an arrived middle robot. -/
def cvZ (k : Fin 6) : CvCol := (false, 0, k)

/-- The colour of the level `m`. -/
def cvC (b : Bool) (m : Fin 10) : CvCol := (b, m, 0)

/-- The last colour. -/
def cvB : CvCol := (false, 9, 0)

/-- Some corner that is nearest among the visible corners has the level `m` at least. -/
def cvNear (V : Finset (P × CvCol)) (m : ℕ) (x : P × CvCol) : Prop :=
  x ∈ V ∧ x.2.1 = true ∧ m ≤ cvLv x.2 ∧ ∀ y ∈ V, y.2.1 = true → ‖x.1‖ ≤ ‖y.1‖

/-- All visible robots have finished. -/
def cvDone (V : Finset (P × CvCol)) : Prop :=
  ∀ x ∈ V, 6 ≤ cvLv x.2 ∧ (x.2.1 = false → 7 ≤ cvLv x.2)

/-- What a robot sees, without the colours. -/
def cvPts (V : Finset (P × CvCol)) (y : P) : Prop := ∃ x ∈ V, x.1 = y

/-- The corners that a robot sees. -/
def cvCrs (V : Finset (P × CvCol)) (y : P) : Prop := ∃ x ∈ V, x.2.1 = true ∧ x.1 = y

open Classical in
/-- An element with the property `Q`, or `0`. -/
noncomputable def cvPick (Q : P → Prop) : P := if h : ∃ d, Q d then h.choose else 0

theorem cvPick_spec {Q : P → Prop} (h : ∃ d, Q d) : Q (cvPick Q) := by
  unfold cvPick; rw [dite_eq_left h]; exact h.choose_spec

/-- The robot at the origin is a corner of what it sees. -/
def cvIsCor (V : Finset (P × CvCol)) : Prop := ∃ w : P, ∀ x ∈ V, x.1 ≠ 0 → 0 < cvX w x.1

open Classical in
/-- The start of the main part. -/
noncomputable def cvR0 (V : Finset (P × CvCol)) : CvCol × P :=
  if cvIsCor V then (cvC true 1, cvPick (cvShiftV (cvPts V))) else (cvC false 1, 0)

open Classical in
/-- The rule of a corner of the level `m`. -/
noncomputable def cvRc (m : ℕ) (V : Finset (P × CvCol)) : CvCol × P :=
  if m = 1 then (cvC true 2, 0)
  else if m = 2 then if ∀ x ∈ V, 2 ≤ cvLv x.2 then (cvC true 3, 0) else (cvC true 2, 0)
  else if m = 3 then
    if ∀ x ∈ V, x.2.1 = false → 3 ≤ cvLv x.2 then (cvC true 4, 0) else (cvC true 3, 0)
  else if m = 4 then
    if ∀ x ∈ V, x.2.1 = false → 5 ≤ cvLv x.2 then (cvC true 5, 0) else (cvC true 4, 0)
  else if m = 5 then
    if ∀ x ∈ V, x.2.1 = false → 7 ≤ cvLv x.2 then (cvC true 6, 0) else (cvC true 5, 0)
  else if cvDone V then (cvB, 0) else (cvC true 6, 0)

open Classical in
/-- The rule of another robot of the level `m`. -/
noncomputable def cvRn (dec : ℝ → P) (m : ℕ) (V : Finset (P × CvCol)) : CvCol × P :=
  if m = 1 then
    if ∀ x ∈ V, 1 ≤ cvLv x.2 ∧ (x.2.1 = true → 2 ≤ cvLv x.2) then (cvC false 2, 0)
    else (cvC false 1, 0)
  else if m = 2 then
    if ∃ x ∈ V, x.2.1 = true ∧ 3 ≤ cvLv x.2 then
      (cvC false 3, cvPick (cvLd dec (cvCrs V) (cvPts V))) else (cvC false 2, 0)
  else if m = 3 then
    if h : ∃ x, cvNear V 4 x then (cvC false 4, h.choose.1 + dec ‖h.choose.1‖) else (cvC false 3, 0)
  else if m = 4 then (cvC false 5, 0)
  else if m = 5 then
    if h : ∃ x, cvNear V 5 x then (cvC false 6, h.choose.1 + dec ‖h.choose.1‖) else (cvC false 5, 0)
  else if m = 6 then (cvC false 7, 0)
  else if m = 7 then if cvDone V then (cvB, 0) else (cvC false 7, 0)
  else (cvB, 0)

/-- What a robot sees lies on one line through it. -/
def cvFlat (V : Finset (P × CvCol)) : Prop := ∀ x ∈ V, ∀ y ∈ V, cvX x.1 y.1 = 0

/-- The team started on a line. -/
def cvLineV (V : Finset (P × CvCol)) : Prop :=
  (∃ x ∈ V, cvLv x.2 = 0 ∧ x.2 ≠ cvZ 0) ∨ (∀ x ∈ V, x.2 = cvZ 0) ∧ cvFlat V

/-- The robot at the origin is an end of the line. -/
def cvIsEnd (V : Finset (P × CvCol)) (w : P) : Prop :=
  (∃ x ∈ V, x.1 = w ∧ x.2 ≠ cvZ 1 ∧ x.2 ≠ cvZ 2) ∧ w ≠ 0 ∧ ∀ x ∈ V, x.1 ≠ 0 → 0 < inner ℝ w x.1

/-- A step across the line. -/
def cvAcross (V : Finset (P × CvCol)) (d : P) : Prop := d ≠ 0 ∧ ∀ x ∈ V, inner ℝ x.1 d = 0

open Classical in
/-- The rule of the level `0`. -/
noncomputable def cvRz (k : Fin 6) (V : Finset (P × CvCol)) : CvCol × P :=
  if k = 0 then
    if cvLineV V then
      if h : ∃ w, cvIsEnd V w then (cvZ 1, cvPick fun d => d ≠ 0 ∧ inner ℝ h.choose d = 0)
      else (cvZ 3, 0)
    else cvR0 V
  else if k = 1 then (cvZ 2, 0)
  else if k = 2 then
    if ∀ x ∈ V, x.2 ≠ cvZ 0 ∧ x.2 ≠ cvZ 3 ∧ x.2 ≠ cvZ 4 then cvR0 V else (cvZ 2, 0)
  else if k = 3 then
    if ∃ x ∈ V, ∃ y ∈ V, x.1 ≠ y.1 ∧ x.2 = cvZ 2 ∧ y.2 = cvZ 2 then
      if (∀ x ∈ V, x.1 ≠ 0 → x.2 = cvZ 2) ∧ cvFlat V then (cvZ 4, cvPick (cvAcross V))
      else (cvZ 4, 0)
    else (cvZ 3, 0)
  else if k = 4 then (cvZ 5, 0)
  else if ∀ x ∈ V, x.2 ≠ cvZ 0 ∧ x.2 ≠ cvZ 1 ∧ x.2 ≠ cvZ 2 ∧ x.2 ≠ cvZ 3 ∧ x.2 ≠ cvZ 4 then cvR0 V
  else (cvZ 5, 0)

/-- **The rule.** -/
noncomputable def cvRule (dec : ℝ → P) : Rule CvCol := fun c V =>
  if cvLv c = 0 then cvRz c.2.2 V
  else if c.1 = true then cvRc (cvLv c) V else cvRn dec (cvLv c) V

@[simp] theorem cvLv_Z (k : Fin 6) : cvLv (cvZ k) = 0 := rfl
@[simp] theorem cvLv_C (b : Bool) (m : Fin 10) : cvLv (cvC b m) = m.val := rfl
@[simp] theorem cvLv_B : cvLv cvB = 9 := rfl

/-! ### Views -/

theorem cv_all_view {n : ℕ} {Q : P × CvCol → Prop} (f : Frame) (q : Config n) (col : Fin n → CvCol)
    (i : Fin n) : (∀ x ∈ lview f q col i, Q x) ↔
      ∀ j, j = i ∨ SeesOpaque q i j → Q (loc f (q j - q i), col j) := by
  classical
  unfold lview
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j hj; exact h _ ⟨j, hj, rfl⟩
  · rintro h _ ⟨j, hj, rfl⟩; exact h j hj

theorem cv_ex_view {n : ℕ} {Q : P × CvCol → Prop} (f : Frame) (q : Config n) (col : Fin n → CvCol)
    (i : Fin n) : (∃ x ∈ lview f q col i, Q x) ↔
      ∃ j, (j = i ∨ SeesOpaque q i j) ∧ Q (loc f (q j - q i), col j) := by
  classical
  unfold lview
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨_, ⟨j, hj, rfl⟩, h⟩

theorem cv_mem_view {n : ℕ} (f : Frame) (q : Config n) (col : Fin n → CvCol) (i : Fin n)
    (x : P × CvCol) : x ∈ lview f q col i ↔
      ∃ j, (j = i ∨ SeesOpaque q i j) ∧ x = (loc f (q j - q i), col j) := by
  classical
  unfold lview
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩

/-- The team in the frame of the robot `i`, with this robot at the origin. -/
noncomputable def cvQ {n : ℕ}
    (φ : P ≃ₗ[ℝ] P) (o : P) (q : Fin n → P) : Fin n → P := fun x => φ (q x) + -(φ o)

theorem cvQ_apply {n : ℕ} (φ : P ≃ₗ[ℝ] P) (o : P) (q : Fin n → P) (j : Fin n) :
    cvQ φ o q j = φ (q j - o) := by simp [cvQ, sub_eq_add_neg]

theorem cv_view {n : ℕ} {f : Frame} {φ : P ≃ₗ[ℝ] P} (hφ : ∀ v, loc f v = φ v) (q : Config n)
    (col : Fin n → CvCol) (i : Fin n) : cvView (cvQ φ (q i) q) i (cvPts (lview f q col i)) := by
  intro y
  unfold cvPts
  rw [cv_ex_view]
  simp only [cvQ_apply, sub_self, map_zero, sub_zero, hφ]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj.imp_right (cv_sees_map φ _ q i j).mpr, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj.imp_right (cv_sees_map φ _ q i j).mp, rfl⟩

theorem cvPts_finite (V : Finset (P × CvCol)) : {y | cvPts V y}.Finite :=
  (V.finite_toSet.image Prod.fst).subset fun _ ⟨x, hx, e⟩ => ⟨x, hx, e⟩

theorem cvView.zero {n : ℕ} {q : Fin n → P} {i : Fin n} {T : P → Prop} (h : cvView q i T) : T 0 :=
  (h 0).mpr ⟨i, Or.inl rfl, (sub_self _).symm⟩

/-- A robot recognises from its view whether it is a corner. -/
theorem cvIsCor_iff {n : ℕ} {f : Frame} {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hs : cvSim φ c)
    (hφ : ∀ v, loc f v = φ v) (q : Config n) (hq : Function.Injective q) (col : Fin n → CvCol)
    (i : Fin n) : cvIsCor (lview f q col i) ↔ cvCor q i := by
  have hv := cv_view hφ q col i
  rw [← cvCor_map_iff (p := q) hs (-(φ (q i)))]
  change _ ↔ cvCor (cvQ φ (q i) q) i
  have h0 : cvQ φ (q i) q i = 0 := by rw [cvQ_apply, sub_self, map_zero]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, fun x hx => ?_⟩
    have hne : cvQ φ (q i) q x ≠ cvQ φ (q i) q i := by
      rw [cvQ_apply, cvQ_apply, sub_self]
      exact fun h => hx (hq (sub_eq_zero.mp (φ.injective h)))
    obtain ⟨y, a, ⟨z, hz, rfl⟩, ha, e⟩ := hv.first x hne
    rw [e, cvX_smul_right]
    refine mul_pos (by linarith) (hw z hz fun h => hne ?_)
    rw [h, smul_zero, sub_eq_zero] at e; exact e
  · rintro ⟨w, hw⟩
    refine ⟨w, fun x hx hx0 => ?_⟩
    obtain ⟨j, hj, e⟩ := (hv x.1).mp ⟨x, hx, rfl⟩
    rw [e]
    exact hw j (by rintro rfl; exact hx0 (by rw [e, sub_self]))

/-- **A corner finds its shift.** -/
theorem cv_shift_ok {n : ℕ} {f : Frame} {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hs : cvSim φ c)
    (hφ : ∀ v, loc f v = φ v) {p₀ q : Fin n → P} (hp : cvBase p₀) (hM : cvMix p₀ q)
    (col : Fin n → CvCol) {i : Fin n} (hi : cvCor p₀ i) (hq : q i = p₀ i) :
    cvShift p₀ i (φ.symm (cvPick (cvShiftV (cvPts (lview f q col i))))) := by
  have hv := cv_view hφ q col i
  have hp' : cvBase (cvQ φ (q i) p₀) := hp.map hs _
  have hM' : cvMix (cvQ φ (q i) p₀) (cvQ φ (q i) q) := hM.map hs _
  have hi' : cvCor (cvQ φ (q i) p₀) i := hi.map hs _
  have hq0 : cvQ φ (q i) q i = 0 := by rw [cvQ_apply, sub_self, map_zero]
  have hq' : cvQ φ (q i) q i = cvQ φ (q i) p₀ i := by rw [cvQ_apply, cvQ_apply, hq]
  -- the view is not flat
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
    obtain ⟨-, a, b, k, hD⟩ := hp
    by_contra h
    push Not at h
    exact cvD_inj hD (by rw [h a, h b])
  have hQ : cvBase (cvQ φ (q i) q) := hp'.pert_inj hM'.slack
  obtain ⟨k, hk⟩ := hQ.third (Ne.symm hj)
  obtain ⟨y₁, c₁, h1, h2, h3⟩ := hv.first j (cvD_inj hk)
  obtain ⟨y₂, c₂, h4, h5, h6⟩ := hv.first k fun h => hk (by rw [cvD, h, sub_self, cvX_zero_right])
  have hy : cvX y₁ y₂ ≠ 0 := by
    intro h
    apply hk
    rw [cvD, h3, h6, cvX_smul_left, cvX_smul_right, h, mul_zero, mul_zero]
  have hd := cvPick_spec (cvShiftV_exists _ (cvPts_finite _) h1 h4 hy)
  have := (cvShiftV.shift hp' hM' hi' hq' hv hd).map hs.symm (-(φ.symm (-(φ (q i)))))
  unfold cvQ at this
  rwa [cv_map_back] at this

/-- **A robot finds its plan.** -/
theorem cv_plan_ok {n : ℕ} {dec : ℝ → P} (hdec : cvDense dec) {f : Frame} {φ : P ≃ₗ[ℝ] P} {c : ℝ}
    (hs : cvSim φ c) (hφ : ∀ v, loc f v = φ v) {p q : Fin n → P} {Cr : Fin n → Prop}
    (S : cvS2 p Cr) (hsl : ∀ i, cvSlack p i (q i - p i)) (col : Fin n → CvCol) {i : Fin n}
    (hi : ¬ Cr i) (hqi : q i = p i) (hqc : ∀ h, Cr h → q h = p h)
    (hsee : ∀ h, Cr h → SeesOpaque q i h) (hcol : ∀ h, (col h).1 = true ↔ Cr h) :
    ∃ D : cvPlan n, cvPlanOK p Cr i D ∧
      D.L = q i + φ.symm (cvPick (cvLd dec (cvCrs (lview f q col i)) (cvPts (lview f q col i)))) ∧
      dec ‖φ (D.L - p D.h)‖ = φ (D.A - p D.h) ∧ dec ‖φ (D.A - p D.h)‖ = φ (D.U - p D.h) ∧
      ∀ j, ¬ Cr j → j ≠ i → (∃ t : ℝ, 0 < t ∧ q j = p D.h + t • (p j - p D.h)) →
        cvOrd p Cr D j := by
  have hv := cv_view hφ q col i
  have S' : cvS2 (cvQ φ (q i) p) Cr := S.map hs _
  have hcr : cvCrs (lview f q col i) = cvSet (cvQ φ (q i) p) Cr := by
    funext y
    apply propext
    unfold cvCrs cvSet
    rw [cv_ex_view]
    constructor
    · rintro ⟨j, -, h1, h2⟩
      exact ⟨j, (hcol j).mp h1, by rw [cvQ_apply, ← h2, hφ, hqc j ((hcol j).mp h1)]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, Or.inr (hsee j hj), (hcol j).mpr hj, by rw [cvQ_apply, hφ, hqc j hj]⟩
  have hsl' : ∀ j, cvSlack (cvQ φ (q i) p) j (cvQ φ (q i) q j - cvQ φ (q i) p j) := by
    intro j
    have := (hsl j).map hs (-(φ (q i)))
    rw [cvQ_apply, cvQ_apply, ← map_sub, sub_sub_sub_cancel_right]
    exact this
  have hp0 : cvQ φ (q i) p i = 0 := by rw [cvQ_apply, hqi, sub_self, map_zero]
  have hq0 : cvQ φ (q i) q i = 0 := by rw [cvQ_apply, sub_self, map_zero]
  have hd := cvPick_spec (cvLd_exists hdec S' hi hp0 _ (cvPts_finite (lview f q col i)))
  rw [hcr]
  obtain ⟨D, h1, h2, h3, h4, h5⟩ := hd.plan S' hsl' hi hp0 hq0 hv
  have hb : (fun x => φ.symm (cvQ φ (q i) p x) + -(φ.symm (-(φ (q i))))) = p :=
    cv_map_back φ (-(φ (q i))) p
  have hb' : -(φ.symm (-(φ (q i)))) = q i := by simp
  rw [hb'] at hb
  have hh : ∀ x, φ (p x) = cvQ φ (q i) p x + φ (q i) := fun x => by rw [cvQ_apply]; simp
  refine ⟨D.map φ.symm (q i), ?_, ?_, ?_, ?_, ?_⟩
  · have := h1.map hs.symm (q i); rwa [hb] at this
  · change φ.symm D.L + q i = _; rw [h2, add_comm]
  · change dec ‖φ (φ.symm D.L + q i - p D.h)‖ = φ (φ.symm D.A + q i - p D.h)
    rw [map_sub, map_sub, map_add, map_add, φ.apply_symm_apply, φ.apply_symm_apply, hh,
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, h3]
  · change dec ‖φ (φ.symm D.A + q i - p D.h)‖ = φ (φ.symm D.U + q i - p D.h)
    rw [map_sub, map_sub, map_add, map_add, φ.apply_symm_apply, φ.apply_symm_apply, hh,
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, h4]
  · rintro j hj hji ⟨t, t0, ht⟩
    have := (h5 j hj hji ⟨t, t0, ?_⟩).map hs.symm (q i)
    · rwa [hb] at this
    · change q j = p D.h + t • (p j - p D.h) at ht
      rw [cvQ_apply, cvQ_apply, cvQ_apply, ht, ← map_sub, ← map_smul, ← map_add]
      congr 1
      rw [sub_sub_sub_cancel_right]; abel

/-- **The nearest visible corner is the robot's own corner.** -/
theorem cv_near_ok {n : ℕ} {dec : ℝ → P} {f : Frame} {φ : P ≃ₗ[ℝ] P} {c : ℝ} (hs : cvSim φ c)
    (hφ : ∀ v, loc f v = φ v) {p q : Fin n → P} {Cr : Fin n → Prop} (col : Fin n → CvCol)
    {i h : Fin n} (hh : Cr h) (hqc : ∀ h, Cr h → q h = p h) (hsee : SeesOpaque q i h)
    (hcell : cvCells p Cr h (q i)) (hcol : ∀ h, (col h).1 = true ↔ Cr h) {m : ℕ} :
    ((∃ x, cvNear (lview f q col i) m x) ↔ m ≤ cvLv (col h)) ∧
    ∀ x, cvNear (lview f q col i) m x → ∀ v, dec ‖φ (q i - p h)‖ = φ (v - p h) →
      q i + φ.symm (x.1 + dec ‖x.1‖) = v := by
  have key : ∀ x, cvNear (lview f q col i) m x → x = (φ (p h - q i), col h) := by
    rintro x ⟨h1, h2, h3, h4⟩
    obtain ⟨j, hj, rfl⟩ := (cv_mem_view f q col i x).mp h1
    have hjc := (hcol j).mp h2
    by_cases hjh : j = h
    · rw [hjh, hφ, hqc h hh]
    · exfalso
      have h5 := h4 (loc f (q h - q i), col h) ((cv_mem_view f q col i _).mpr
        ⟨h, Or.inr hsee, rfl⟩) ((hcol h).mpr hh)
      simp only [hφ, hs.norm, hqc h hh, hqc j hjc] at h5
      have := cvCells_near hcell hjc hjh
      exact absurd (lt_of_mul_lt_mul_left (lt_of_le_of_lt h5
        (mul_lt_mul_of_pos_left this hs.pos)) hs.pos.le) (lt_irrefl _)
  refine ⟨⟨fun ⟨x, hx⟩ => ?_, fun hm => ⟨(φ (p h - q i), col h), ?_, (hcol h).mpr hh, hm, ?_⟩⟩, ?_⟩
  · have := hx.2.2.1; rwa [key x hx] at this
  · rw [cv_mem_view]; exact ⟨h, Or.inr hsee, by rw [hφ, hqc h hh]⟩
  · rw [cv_all_view]
    intro j _ hj
    have hjc := (hcol j).mp hj
    simp only [hφ, hs.norm, hqc j hjc]
    refine mul_le_mul_of_nonneg_left ?_ hs.pos.le
    by_cases hjh : j = h
    · rw [hjh]
    · exact (cvCells_near hcell hjc hjh).le
  · intro x hx v hd
    rw [key x hx]
    simp only
    rw [← neg_sub (q i), map_neg, norm_neg, hd, ← map_neg, ← map_add, φ.symm_apply_apply]
    abel

/-! ## The invariant of the main part -/

/-- The colour that a robot shows or holds. -/
def cvEff {n : ℕ} (s : ASt n CvCol) (i : Fin n) : CvCol :=
  match s.ph i with
  | .pend c _ => c
  | _ => s.col i

/-- The colour `c` fits the robot `i`. -/
def cvFlag {n : ℕ} (p₀ : Fin n → P) (i : Fin n) (c : CvCol) : Prop :=
  (∃ k, c = cvZ k) ∨ (1 ≤ cvLv c ∧ cvLv c ≤ 7 ∧ (c.1 = true ↔ cvCor p₀ i) ∧
    (cvCor p₀ i → cvLv c ≤ 6)) ∨ c = cvB

/-- The colours of the level `0` in the main part: the team started off a line, or on a line. -/
def cvStart {n : ℕ} (s : ASt n CvCol) : Prop :=
  (∀ i, (∀ k, s.col i = cvZ k → k = 0) ∧ ∀ k, cvEff s i = cvZ k → k = 0) ∨
  (∀ i, (∀ k, s.col i = cvZ k → k = 2 ∨ k = 5) ∧ ∀ k, cvEff s i = cvZ k → k = 2 ∨ k = 5)

/-- **The invariant of the main part.** -/
structure cvMain {n : ℕ} (dec : ℝ → P) (f : Fin n → Frame) (p₀ p : Fin n → P) (D : Fin n → cvPlan n)
    (s : ASt n CvCol) : Prop where
  all : cvAll p₀ p D (fun i => cvLv (s.col i)) (fun i => cvLv (cvEff s i)) s.pos
  mem : ∀ i, ¬ cvCor p₀ i → 3 ≤ cvLv (cvEff s i) →
    dec ‖loc (f i) ((D i).L - p (D i).h)‖ = loc (f i) ((D i).A - p (D i).h) ∧
    dec ‖loc (f i) ((D i).A - p (D i).h)‖ = loc (f i) ((D i).U - p (D i).h)
  flag : ∀ i, cvFlag p₀ i (s.col i) ∧ cvFlag p₀ i (cvEff s i)
  start : cvStart s
  idle : ∀ i, s.ph i = .idle → s.pos i = cvTg p₀ p D i (cvLv (s.col i))
  pend : ∀ i c y, s.ph i = .pend c y → s.pos i = cvTg p₀ p D i (cvLv (s.col i)) ∧
    y = cvTg p₀ p D i (cvLv c) ∧ (cvLv c = cvLv (s.col i) ∨ cvLv c = cvLv (s.col i) + 1 ∨
      (cvLv c = 9 ∧ 6 ≤ cvLv (s.col i) ∧ (¬ cvCor p₀ i → 7 ≤ cvLv (s.col i))))
  move : ∀ i y, s.ph i = .move y → y = cvTg p₀ p D i (cvLv (s.col i))

theorem cvEff_idle {n : ℕ}
    {s : ASt n CvCol} {i : Fin n} (h : s.ph i = .idle) : cvEff s i = s.col i := by
  simp [cvEff, h]
theorem cvEff_move {n : ℕ} {s : ASt n CvCol} {i : Fin n} {y : P} (h : s.ph i = .move y) :
    cvEff s i = s.col i := by simp [cvEff, h]
theorem cvEff_pend {n : ℕ}
    {s : ASt n CvCol} {i : Fin n} {c : CvCol} {y : P} (h : s.ph i = .pend c y) :
    cvEff s i = c := by simp [cvEff, h]
theorem cvEff_congr {n : ℕ} {s s' : ASt n CvCol} {i : Fin n} (h : s'.ph i = s.ph i)
    (h' : s'.col i = s.col i) : cvEff s' i = cvEff s i := by simp [cvEff, h, h']

/-- The levels after a *Look*. -/
theorem cvJ.look {n : ℕ}
    {p₀ : Fin n → P} {cl cl' : Fin n → Fin n} {c e e' : Fin n → ℕ} (J : cvJ p₀ cl c e)
    (i : Fin n) (he : ∀ j, j ≠ i → e' j = e j) (hcl : ∀ j, j ≠ i → cl' j = cl j) (hv : c i ≤ e' i)
    (h1 : ∀ k, cvCor p₀ k → ¬ cvCor p₀ i → c k ≤ 1 → SeesOpaque p₀ k i → e' i ≤ 1)
    (h2 : cvCor p₀ i → 3 ≤ e' i → ∀ j, 2 ≤ c j)
    (h3 : ¬ cvCor p₀ i → 3 ≤ e' i → ∃ h, cvCor p₀ h ∧ 3 ≤ c h)
    (h4 : cvCor p₀ i → 4 ≤ e' i → ∀ j, ¬ cvCor p₀ j → 3 ≤ c j)
    (h5 : ¬ cvCor p₀ i → 4 ≤ e' i → 4 ≤ c (cl' i))
    (h6 : cvCor p₀ i → 5 ≤ e' i → ∀ j, ¬ cvCor p₀ j → cl j = i → 5 ≤ c j)
    (h7 : ¬ cvCor p₀ i → 6 ≤ e' i → 5 ≤ c (cl' i))
    (h8 : cvCor p₀ i → 6 ≤ e' i → ∀ j, ¬ cvCor p₀ j → cl j = i → 7 ≤ c j)
    (h9 : 9 ≤ e' i → ∀ j, 6 ≤ c j ∧ (¬ cvCor p₀ j → 7 ≤ c j))
    (h0 : cl' i = cl i ∨ (cvCor p₀ (cl' i) → ¬ cvCor p₀ i → e (cl' i) ≤ 4)) :
    cvJ p₀ cl' c e' := by
  have hne : ∀ {a b : Fin n}, cvCor p₀ a → ¬ cvCor p₀ b → a ≠ b := by
    rintro a b h1 h2 rfl; exact h2 h1
  constructor
  · intro j; by_cases h : j = i
    · rw [h]; exact hv
    · rw [he j h]; exact J.le j
  · intro k j a b d x; by_cases h : j = i
    · subst h; exact h1 k a b d x
    · rw [he j h]; exact J.j1 k j a b d x
  · intro j a b; by_cases h : j = i
    · subst h; exact h2 a b
    · rw [he j h] at b; exact J.j2 j a b
  · intro j a b; by_cases h : j = i
    · subst h; exact h3 a b
    · rw [he j h] at b; exact J.j3 j a b
  · intro j a b; by_cases h : j = i
    · subst h; exact h4 a b
    · rw [he j h] at b; exact J.j4 j a b
  · intro j a b; by_cases h : j = i
    · subst h; exact h5 a b
    · rw [he j h] at b; rw [hcl j h]; exact J.j5 j a b
  · intro j a d b; by_cases h : j = i
    · subst h
      rw [he _ (hne d a)] at b
      rcases h0 with h0 | h0
      · rw [h0] at b d; exact J.j6 j a d b
      · have := h0 d a; omega
    · rw [hcl j h] at b d
      by_cases h' : cl j = i
      · rw [h'] at b d; exact h6 d b j a h'
      · rw [he _ h'] at b; exact J.j6 j a d b
  · intro j a b; by_cases h : j = i
    · subst h; exact h7 a b
    · rw [he j h] at b; rw [hcl j h]; exact J.j7 j a b
  · intro j a d b; by_cases h : j = i
    · subst h
      rw [he _ (hne d a)] at b
      rcases h0 with h0 | h0
      · rw [h0] at b d; exact J.j8 j a d b
      · have := h0 d a; omega
    · rw [hcl j h] at b d
      by_cases h' : cl j = i
      · rw [h'] at b d; exact h8 d b j a h'
      · rw [he _ h'] at b; exact J.j8 j a d b
  · intro j b; by_cases h : j = i
    · subst h; exact h9 b
    · rw [he j h] at b; exact J.j9 j b

theorem cvTg_congr {n : ℕ} {p₀ p : Fin n → P} {D : Fin n → cvPlan n}
    {p' : Fin n → P} {D' : Fin n → cvPlan n} {j : Fin n} (h1 : p' j = p j)
    (h2 : D' j = D j) (m : ℕ) : cvTg p₀ p' D' j m = cvTg p₀ p D j m := by
  unfold cvTg; rw [h1, h2]

/-- **A *Look* keeps the invariant**, if its answer is right. -/
theorem cvMain.look_core {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (M : cvMain dec f p₀ p D s) {i : Fin n} (hi : s.ph i = .idle)
    {c' : CvCol} {y : P} {p' : Fin n → P} {D' : Fin n → cvPlan n}
    (hp : ∀ j, j ≠ i → p' j = p j) (hD : ∀ j, j ≠ i → D' j = D j)
    (ht : ∀ m, m ≤ cvLv (s.col i) → cvTg p₀ p' D' i m = cvTg p₀ p D i m)
    (hG : ∀ e' : Fin n → ℕ, e' i = cvLv c' → (∀ j, j ≠ i → e' j = cvLv (cvEff s j)) →
      cvGeo p₀ p' D' e' ∧ cvJ p₀ (fun j => (D' j).h) (fun j => cvLv (s.col j)) e')
    (hmem : ¬ cvCor p₀ i → 3 ≤ cvLv c' →
      dec ‖loc (f i) ((D' i).L - p' (D' i).h)‖ = loc (f i) ((D' i).A - p' (D' i).h) ∧
      dec ‖loc (f i) ((D' i).A - p' (D' i).h)‖ = loc (f i) ((D' i).U - p' (D' i).h))
    (hmem' : ∀ j, j ≠ i → ¬ cvCor p₀ j → 3 ≤ cvLv (cvEff s j) → p' (D j).h = p (D j).h)
    (hf : cvFlag p₀ i c') (hz : ∀ k, c' = cvZ k → s.col i = cvZ k)
    (hy : y = cvTg p₀ p' D' i (cvLv c'))
    (hc : cvLv c' = cvLv (s.col i) ∨ cvLv c' = cvLv (s.col i) + 1 ∨
      (cvLv c' = 9 ∧ 6 ≤ cvLv (s.col i) ∧ (¬ cvCor p₀ i → 7 ≤ cvLv (s.col i)))) :
    cvMain dec f p₀ p' D' ⟨s.pos, s.col, Function.update s.ph i (.pend c' y)⟩ := by
  have e1 : cvEff ⟨s.pos, s.col, Function.update s.ph i (.pend c' y)⟩ i = c' :=
    cvEff_pend (y := y) (by simp)
  have e2 : ∀ j, j ≠ i → cvEff ⟨s.pos, s.col, Function.update s.ph i (.pend c' y)⟩ j =
      cvEff s j := fun j hj => cvEff_congr (by simp [hj]) rfl
  have htg : ∀ j m, m ≤ cvLv (s.col j) → cvTg p₀ p' D' j m = cvTg p₀ p D j m := by
    intro j m hm
    by_cases hj : j = i
    · subst hj; exact ht m hm
    · exact cvTg_congr (hp j hj) (hD j hj) m
  obtain ⟨G, J⟩ := hG
    (fun j => cvLv (cvEff ⟨s.pos, s.col, Function.update s.ph i (.pend c' y)⟩ j))
    (by simp only [e1]) (fun j hj => by simp only [e2 j hj])
  refine ⟨⟨G, J, fun j => ?_⟩, fun j hj h3 => ?_, fun j => ?_, ?_, fun j hj => ?_,
    fun j c x hj => ?_, fun j x hj => ?_⟩
  · rw [htg j _ (Nat.sub_le _ _), htg j _ le_rfl]; exact M.all.Q j
  · by_cases h : j = i
    · subst h; rw [e1] at h3; exact hmem hj h3
    · rw [e2 j h] at h3; rw [hD j h, hmem' j h hj h3]; exact M.mem j hj h3
  · by_cases h : j = i
    · subst h; rw [e1]; exact ⟨(M.flag j).1, hf⟩
    · rw [e2 j h]; exact M.flag j
  · rcases M.start with h | h
    · refine Or.inl fun j => ⟨(h j).1, fun k hk => ?_⟩
      by_cases h' : j = i
      · subst h'; rw [e1] at hk; exact (h j).1 k (hz k hk)
      · rw [e2 j h'] at hk; exact (h j).2 k hk
    · refine Or.inr fun j => ⟨(h j).1, fun k hk => ?_⟩
      by_cases h' : j = i
      · subst h'; rw [e1] at hk; exact (h j).1 k (hz k hk)
      · rw [e2 j h'] at hk; exact (h j).2 k hk
  · have h' : j ≠ i := by rintro rfl; simp at hj
    rw [htg j _ le_rfl]; exact M.idle j (by simpa [h'] using hj)
  · by_cases h' : j = i
    · subst h'
      simp only [Function.update_self, APh.pend.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact ⟨by rw [htg j _ le_rfl]; exact M.idle j hi, hy, hc⟩
    · have := M.pend j c x (by simpa [h'] using hj)
      rw [htg j _ le_rfl, cvTg_congr (hp j h') (hD j h')]; exact this
  · have h' : j ≠ i := by rintro rfl; simp at hj
    rw [htg j _ le_rfl]; exact M.move j x (by simpa [h'] using hj)

/-- The other events keep the invariant. -/
theorem cvMain.other {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (M : cvMain dec f p₀ p D s) (R : Rule CvCol) (ev : Ev n P)
    (h : ∀ i, ev = .look i → s.ph i ≠ .idle) : cvMain dec f p₀ p D (s.next R f ev) := by
  classical
  cases ev with
  | idle => exact M
  | look i =>
    have : s.next R f (.look i) = s := by
      have := h i rfl
      unfold ASt.next
      split <;> simp_all
    rw [this]; exact M
  | compute i =>
    cases hi : s.ph i with
    | idle => simpa [ASt.next, hi] using M
    | move y => simpa [ASt.next, hi] using M
    | pend c y =>
      have hs : s.next R f (.compute i) =
          ⟨s.pos, Function.update s.col i c, Function.update s.ph i (.move y)⟩ := by
        simp [ASt.next, hi]
      rw [hs]
      obtain ⟨a1, a2, a3⟩ := M.pend i c y hi
      have ee : ∀ j, cvEff ⟨s.pos, Function.update s.col i c, Function.update s.ph i (.move y)⟩ j =
          cvEff s j := by
        intro j
        by_cases h' : j = i
        · subst h'; rw [cvEff_move (y := y) (by simp), cvEff_pend hi]; simp
        · exact cvEff_congr (by simp [h']) (by simp [h'])
      have hle : cvLv (s.col i) ≤ cvLv c := by have := M.all.J.le i; rwa [cvEff_pend hi] at this
      refine ⟨⟨by simpa only [ee] using M.all.G, ?_, fun j => ?_⟩, by simpa only [ee] using M.mem,
        fun j => ?_, ?_, fun j hj => ?_, fun j c' x hj => ?_, fun j x hj => ?_⟩
      · simp only [ee]
        refine M.all.J.mono (fun j => ?_) (fun j => ?_)
        · by_cases h' : j = i
          · subst h'; simpa using hle
          · simp [h']
        · by_cases h' : j = i
          · subst h'; simp [cvEff_pend hi]
          · simpa [h'] using M.all.J.le j
      · by_cases h' : j = i
        · subst h'
          simp only [Function.update_self, a1]
          rcases a3 with h3 | h3 | ⟨h3, h4, h5⟩
          · rw [← h3]; exact right_mem_segment ℝ _ _
          · rw [h3, Nat.add_sub_cancel]; exact left_mem_segment ℝ _ _
          · have : cvTg p₀ p D j (cvLv (s.col j)) = cvTg p₀ p D j (cvLv c) := by
              by_cases hj : cvCor p₀ j
              · rw [cvTg_c hj (by omega), cvTg_c hj (by omega)]
              · rw [cvTg_n6 hj h4, cvTg_n6 hj (by omega)]
            rw [this]; exact right_mem_segment ℝ _ _
        · simpa [h'] using M.all.Q j
      · rw [ee]
        by_cases h' : j = i
        · subst h'
          have := (M.flag j).2
          exact ⟨by simpa [cvEff_pend hi] using this, this⟩
        · simpa [h'] using M.flag j
      · rcases M.start with hS | hS
        · refine Or.inl fun j => ⟨fun k hk => ?_, fun k hk => (hS j).2 k (by rwa [ee] at hk)⟩
          by_cases h' : j = i
          · subst h'; exact (hS j).2 k (by rw [cvEff_pend hi]; simpa using hk)
          · exact (hS j).1 k (by simpa [h'] using hk)
        · refine Or.inr fun j => ⟨fun k hk => ?_, fun k hk => (hS j).2 k (by rwa [ee] at hk)⟩
          by_cases h' : j = i
          · subst h'; exact (hS j).2 k (by rw [cvEff_pend hi]; simpa using hk)
          · exact (hS j).1 k (by simpa [h'] using hk)
      · have h' : j ≠ i := by rintro rfl; simp at hj
        simpa [h'] using M.idle j (by simpa [h'] using hj)
      · have h' : j ≠ i := by rintro rfl; simp at hj
        simpa [h'] using M.pend j c' x (by simpa [h'] using hj)
      · by_cases h' : j = i
        · subst h'; simp only [Function.update_self, APh.move.injEq] at hj ⊢; rw [← hj, a2]
        · simpa [h'] using M.move j x (by simpa [h'] using hj)
  | progress i z =>
    cases hi : s.ph i with
    | idle => simpa [ASt.next, hi] using M
    | pend c y => simpa [ASt.next, hi] using M
    | move y =>
      by_cases hz : z ∈ segment ℝ (s.pos i) y
      swap
      · simpa [ASt.next, hi, hz] using M
      have hs : s.next R f (.progress i z) = ⟨Function.update s.pos i z, s.col, s.ph⟩ := by
        simp [ASt.next, hi, hz]
      rw [hs]
      refine ⟨⟨M.all.G, M.all.J, fun j => ?_⟩, M.mem, M.flag, M.start, fun j hj => ?_,
        fun j c x hj => ?_, M.move⟩
      · by_cases h' : j = i
        · subst h'
          simp only [Function.update_self]
          rw [M.move j y hi] at hz
          exact (convex_segment _ _).segment_subset (M.all.Q j) (right_mem_segment ℝ _ _) hz
        · simpa [h'] using M.all.Q j
      · have h' : j ≠ i := by rintro rfl; simp [hi] at hj
        simpa [h'] using M.idle j hj
      · have h' : j ≠ i := by rintro rfl; simp [hi] at hj
        simpa [h'] using M.pend j c x hj
  | arrive i =>
    cases hi : s.ph i with
    | idle => simpa [ASt.next, hi] using M
    | pend c y => simpa [ASt.next, hi] using M
    | move y =>
      have hs : s.next R f (.arrive i) =
          ⟨Function.update s.pos i y, s.col, Function.update s.ph i .idle⟩ := by
        simp [ASt.next, hi]
      rw [hs]
      have hy := M.move i y hi
      have ee : ∀ j, cvEff ⟨Function.update s.pos i y, s.col, Function.update s.ph i .idle⟩ j =
          cvEff s j := by
        intro j
        by_cases h' : j = i
        · subst h'; rw [cvEff_idle (by simp), cvEff_move hi]
        · exact cvEff_congr (by simp [h']) rfl
      refine ⟨⟨by simpa only [ee] using M.all.G, by simpa only [ee] using M.all.J, fun j => ?_⟩,
        by simpa only [ee] using M.mem, by simpa only [ee] using M.flag, ?_, fun j hj => ?_,
        fun j c x hj => ?_, fun j x hj => ?_⟩
      · by_cases h' : j = i
        · subst h'; simp only [Function.update_self]; rw [hy]; exact right_mem_segment ℝ _ _
        · simpa [h'] using M.all.Q j
      · have := M.start; unfold cvStart at this ⊢; simpa only [ee] using this
      · by_cases h' : j = i
        · subst h'; simpa using hy
        · simpa [h'] using M.idle j (by simpa [h'] using hj)
      · have h' : j ≠ i := by rintro rfl; simp at hj
        simpa [h'] using M.pend j c x (by simpa [h'] using hj)
      · have h' : j ≠ i := by rintro rfl; simp at hj
        exact M.move j x (by simpa [h'] using hj)

theorem cvLv_le (c : CvCol) : cvLv c ≤ 9 := by unfold cvLv; omega

/-- The robot `i` may go on to its next level. -/
def cvRdy {n : ℕ} (p₀ : Fin n → P) (col : Fin n → CvCol) (i : Fin n) : Prop :=
  (cvLv (col i) = 0 ∧ (col i ≠ cvZ 5 ∨ ∀ j, col j ≠ cvZ 2)) ∨
  (cvCor p₀ i ∧ (cvLv (col i) = 1 ∨ (cvLv (col i) = 2 ∧ ∀ j, 2 ≤ cvLv (col j)) ∨
    (cvLv (col i) = 3 ∧ ∀ j, ¬ cvCor p₀ j → 3 ≤ cvLv (col j)) ∨
    (cvLv (col i) = 4 ∧ ∀ j, ¬ cvCor p₀ j → 5 ≤ cvLv (col j)) ∨
    (cvLv (col i) = 5 ∧ ∀ j, ¬ cvCor p₀ j → 7 ≤ cvLv (col j)) ∨
    (cvLv (col i) = 6 ∧ ∀ j, 6 ≤ cvLv (col j) ∧ (¬ cvCor p₀ j → 7 ≤ cvLv (col j))))) ∨
  (¬ cvCor p₀ i ∧ ((cvLv (col i) = 1 ∧ ∀ j, 1 ≤ cvLv (col j) ∧ (cvCor p₀ j → 2 ≤ cvLv (col j))) ∨
    (cvLv (col i) = 2 ∧ ∀ j, 2 ≤ cvLv (col j) ∧ (cvCor p₀ j → 3 ≤ cvLv (col j))) ∨
    (cvLv (col i) = 3 ∧ ∀ j, cvCor p₀ j → 4 ≤ cvLv (col j)) ∨ cvLv (col i) = 4 ∨
    (cvLv (col i) = 5 ∧ ∀ j, cvCor p₀ j → 5 ≤ cvLv (col j)) ∨ cvLv (col i) = 6 ∨
    (cvLv (col i) = 7 ∧ ∀ j, 6 ≤ cvLv (col j) ∧ (¬ cvCor p₀ j → 7 ≤ cvLv (col j)))))

theorem cvMain.flagN {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (M : cvMain dec f p₀ p D s) {j : Fin n} (hj : ¬ cvCor p₀ j) :
    (s.col j).1 = false := by
  rcases (M.flag j).1 with ⟨k, h⟩ | ⟨-, -, h, -⟩ | h
  · rw [h]; rfl
  · by_contra h'; exact hj (h.mp (by simpa using h'))
  · rw [h]; rfl

theorem cvMain.flagC {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (M : cvMain dec f p₀ p D s) {j : Fin n} (hj : (s.col j).1 = true) :
    cvCor p₀ j := by
  by_contra h; rw [M.flagN h] at hj; exact Bool.noConfusion hj

theorem cvMain.flagT {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (M : cvMain dec f p₀ p D s) {j : Fin n} (hj : cvCor p₀ j)
    (h1 : 1 ≤ cvLv (s.col j)) (h9 : cvLv (s.col j) ≠ 9) : (s.col j).1 = true := by
  rcases (M.flag j).1 with ⟨k, h⟩ | ⟨-, -, h, -⟩ | h
  · rw [h, cvLv_Z] at h1; omega
  · exact h.mpr hj
  · rw [h, cvLv_B] at h9; omega

theorem cvMain.flagF {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (M : cvMain dec f p₀ p D s) {j : Fin n} (hj : (s.col j).1 = false)
    (h1 : 1 ≤ cvLv (s.col j)) : ¬ cvCor p₀ j ∨ cvLv (s.col j) = 9 := by
  by_contra h
  push Not at h
  rw [M.flagT h.1 h1 h.2] at hj; exact Bool.noConfusion hj

/-- A *Look* that changes neither the final positions nor the plans. -/
theorem cvMain.keep {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (M : cvMain dec f p₀ p D s) {i : Fin n} (hi : s.ph i = .idle)
    {c' : CvCol} {y : P} (v : ℕ) (hv : cvLv c' = v)
    (hf : cvFlag p₀ i c') (hz : ∀ k, c' = cvZ k → s.col i = cvZ k)
    (hy : y = cvTg p₀ p D i v)
    (hc : v = cvLv (s.col i) ∨ v = cvLv (s.col i) + 1 ∨
      (v = 9 ∧ 6 ≤ cvLv (s.col i) ∧ (¬ cvCor p₀ i → 7 ≤ cvLv (s.col i))))
    (g1 : cvCor p₀ i → 1 ≤ v → 1 ≤ cvLv (s.col i)) (g2 : ¬ cvCor p₀ i → 3 ≤ v → 3 ≤ cvLv (s.col i))
    (h1 : ∀ k, cvCor p₀ k → ¬ cvCor p₀ i → cvLv (s.col k) ≤ 1 → SeesOpaque p₀ k i → v ≤ 1)
    (h2 : cvCor p₀ i → 3 ≤ v → ∀ j, 2 ≤ cvLv (s.col j))
    (h4 : cvCor p₀ i → 4 ≤ v → ∀ j, ¬ cvCor p₀ j → 3 ≤ cvLv (s.col j))
    (h5 : ¬ cvCor p₀ i → 4 ≤ v → 4 ≤ cvLv (s.col (D i).h))
    (h6 : cvCor p₀ i → 5 ≤ v → ∀ j, ¬ cvCor p₀ j → (D j).h = i → 5 ≤ cvLv (s.col j))
    (h7 : ¬ cvCor p₀ i → 6 ≤ v → 5 ≤ cvLv (s.col (D i).h))
    (h8 : cvCor p₀ i → 6 ≤ v → ∀ j, ¬ cvCor p₀ j → (D j).h = i → 7 ≤ cvLv (s.col j))
    (h9 : 9 ≤ v → ∀ j, 6 ≤ cvLv (s.col j) ∧ (¬ cvCor p₀ j → 7 ≤ cvLv (s.col j))) :
    cvMain dec f p₀ p D ⟨s.pos, s.col, Function.update s.ph i (.pend c' y)⟩ := by
  subst hv
  have hei : cvEff s i = s.col i := cvEff_idle hi
  refine M.look_core hi (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun e' he he' => ⟨?_, ?_⟩)
    (fun a b => M.mem i a (by rw [hei]; exact g2 a b)) (fun _ _ _ _ => rfl) hf hz hy hc
  · have G := M.all.G
    have hle : ∀ j, cvLv (cvEff s j) ≤ e' j := by
      intro j; by_cases h : j = i
      · subst h; rw [he, hei]; have := cvLv_le (s.col j); omega
      · rw [he' j h]
    refine ⟨G.base, fun j a b => ?_, G.fx, fun j a b => ?_, fun j k a b d x x' => ?_⟩
    · by_cases h : j = i
      · subst h; rw [he] at b; exact G.sh j a (by simp only [hei]; exact g1 a b)
      · rw [he' j h] at b; exact G.sh j a b
    · by_cases h : j = i
      · subst h; rw [he] at b; exact G.pl j a (by simp only [hei]; exact g2 a b)
      · rw [he' j h] at b; exact G.pl j a b
    · refine G.od j k a b d ?_ (x'.imp_left (hle k).trans)
      by_cases h : j = i
      · subst h; rw [he] at x; simp only [hei]; exact g2 a x
      · rw [he' j h] at x; exact x
  · rw [← he] at h1 h2 h4 h5 h6 h7 h8 h9
    refine M.all.J.look i he' (fun _ _ => rfl) ?_ h1 h2 (fun a b => ?_) h4 h5 h6 h7 h8 h9
      (Or.inl rfl)
    · rw [he]; have := cvLv_le (s.col i); omega
    · exact M.all.J.j3 i a (by simp only [hei]; exact g2 a (by rwa [he] at b))

theorem cv_goal {n : ℕ} {f : Fin n → Frame} {s : ASt n CvCol}
    (R : Rule CvCol) {i : Fin n} (hi : s.ph i = .idle) :
    s.next R f (.look i) = ⟨s.pos, s.col, Function.update s.ph i
      (.pend (out R (f i) s i).1 (s.pos i + glo (f i) (out R (f i) s i).2))⟩ := by
  simp [ASt.next, hi]

/-- The *Look* of a corner. -/
theorem cvMain.lookC {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (M : cvMain dec f p₀ p D s) {i : Fin n} (hi : s.ph i = .idle)
    (hC : cvCor p₀ i) (h1 : 1 ≤ cvLv (s.col i)) (h6 : cvLv (s.col i) ≤ 6) :
    cvMain dec f p₀ p D (s.next (cvRule dec) f (.look i)) ∧
      (cvRdy p₀ s.col i → cvLv (s.col i) < cvLv (out (cvRule dec) (f i) s i).1) := by
  rw [cv_goal _ hi]
  have hT := M.flagT hC h1 (by omega)
  set V := lview (f i) s.pos s.col i with hV
  have hR : out (cvRule dec) (f i) s i = cvRc (cvLv (s.col i)) V := by
    simp [out, cvRule, hT, show cvLv (s.col i) ≠ 0 by omega, hV]
  have hei : cvEff s i = s.col i := cvEff_idle hi
  have hpos : ∀ m, 1 ≤ m → s.pos i + glo (f i) 0 = cvTg p₀ p D i m := fun m hm => by
    rw [glo_zero, add_zero, M.idle i hi, cvTg_c hC h1, cvTg_c hC hm]
  have hfl : ∀ m : Fin 10, 1 ≤ m.val → m.val ≤ 6 → cvFlag p₀ i (cvC true m) := fun m a b =>
    Or.inr (Or.inl ⟨a, by rw [cvLv_C]; omega, by simp [cvC, hC], fun _ => b⟩)
  have hzz : ∀ (m : Fin 10), 1 ≤ m.val → ∀ k, cvC true m = cvZ k → s.col i = cvZ k := by
    intro m hm k h; have := congrArg Prod.fst h; exact Bool.noConfusion this
  have hTF : ¬ ¬ cvCor p₀ i := not_not.mpr hC
  have hstay : ∀ m : Fin 10, m.val = cvLv (s.col i) →
      cvMain dec f p₀ p D ⟨s.pos, s.col, Function.update s.ph i
        (.pend (cvC true m) (s.pos i + glo (f i) 0))⟩ := by
    intro m hm
    have J := M.all.J
    refine M.keep hi m.val rfl (hfl m (by omega) (by omega)) (hzz m (by omega))
      (hpos _ (by omega)) (Or.inl hm) (fun _ _ => h1) (fun h => absurd hC h)
      (fun _ _ h => absurd hC h) (fun a b => ?_) (fun a b => ?_) (fun h => absurd hC h)
      (fun a b j hj h => ?_) (fun h => absurd hC h) (fun a b j hj h => ?_) (fun a => by omega)
    · exact J.j2 i hC (by simp only [hei]; omega)
    · exact J.j4 i hC (by simp only [hei]; omega)
    · exact J.j6 j hj (by simpa only [h] using hC) (by simp only [h, hei]; omega)
    · exact J.j8 j hj (by simpa only [h] using hC) (by simp only [h, hei]; omega)
  rw [hR]
  have hcase : cvLv (s.col i) = 1 ∨ cvLv (s.col i) = 2 ∨ cvLv (s.col i) = 3 ∨ cvLv (s.col i) = 4 ∨
    cvLv (s.col i) = 5 ∨ cvLv (s.col i) = 6 := by omega
  have hrd : ∀ m, cvLv (s.col i) = m → cvRdy p₀ s.col i →
      ((m = 1 ∨ (m = 2 ∧ ∀ j, 2 ≤ cvLv (s.col j)) ∨
      (m = 3 ∧ ∀ j, ¬ cvCor p₀ j → 3 ≤ cvLv (s.col j)) ∨
      (m = 4 ∧ ∀ j, ¬ cvCor p₀ j → 5 ≤ cvLv (s.col j)) ∨
      (m = 5 ∧ ∀ j, ¬ cvCor p₀ j → 7 ≤ cvLv (s.col j)) ∨
      (m = 6 ∧ ∀ j, 6 ≤ cvLv (s.col j) ∧ (¬ cvCor p₀ j → 7 ≤ cvLv (s.col j))))) := by
    rintro m rfl (h | h | h)
    · omega
    · exact h.2
    · exact absurd hC h.1
  have hsee : ∀ j, ¬ cvCor p₀ j → (s.col j).1 = false := fun j hj => M.flagN hj
  -- conditions on the visible robots that are no corners
  have hcond : ∀ t : ℕ, 3 ≤ cvLv (s.col i) → t ≤ 9 → (∀ j, ¬ cvCor p₀ j → t ≤ cvLv (s.col j)) →
      ∀ x ∈ V, x.2.1 = false → t ≤ cvLv x.2 := by
    intro t h3 ht h
    rw [hV, cv_all_view]
    intro j _ hj
    have := M.all.J.j2 i hC (by simp only [hei]; omega) j
    rcases M.flagF hj (by omega) with h' | h'
    · exact h j h'
    · simp only; omega
  rcases hcase with h | h | h | h | h | h
  · simp only [h, cvRc, ite_true]
    refine ⟨M.keep hi 2 rfl (hfl 2 (by decide) (by decide)) (hzz 2 (by decide)) (hpos 2 (by omega))
      (Or.inr (Or.inl (by omega))) (fun _ _ => h1) (fun h => absurd hC h)
      (fun _ _ h => absurd hC h) ?_ ?_ (fun h => absurd hC h) ?_ (fun h => absurd hC h) ?_ ?_, ?_⟩
    all_goals first | (intros; omega) | (intros; simp)
  · have hs := hstay 2 h.symm
    simp only [h, cvRc, ite_true, show (2:ℕ) ≠ 1 by omega, ite_false]
    split_ifs with hc
    · rw [hV, cv_all_view] at hc
      have h2 := M.all.step2 hC h fun j hj => hc j (Or.inr hj)
      refine ⟨M.keep hi 3 rfl (hfl 3 (by decide) (by decide)) (hzz 3 (by decide))
        (hpos 3 (by omega)) (Or.inr (Or.inl (by omega))) (fun _ _ => h1) (fun h => absurd hC h)
        (fun _ _ h => absurd hC h) (fun _ _ => h2) ?_ (fun h => absurd hC h) ?_
        (fun h => absurd hC h) ?_ ?_, ?_⟩
      all_goals first | (intros; omega) | (intros; simp)
    · refine ⟨hs, fun hr => absurd ?_ hc⟩
      have := hrd _ h hr
      simp at this
      rw [hV, cv_all_view]; exact fun j _ => this j
  · have hs := hstay 3 h.symm
    simp only [h, cvRc, ite_true, show (3:ℕ) ≠ 1 by omega, show (3:ℕ) ≠ 2 by omega, ite_false]
    split_ifs with hc
    · rw [hV, cv_all_view] at hc
      have h2 := M.all.J.j2 i hC (by simp only [hei]; omega)
      have h3 : ∀ j, ¬ cvCor p₀ j → 3 ≤ cvLv (s.col j) := by
        by_cases h4 : ∃ k, cvCor p₀ k ∧ 4 ≤ cvLv (s.col k)
        · obtain ⟨k, hk, h4⟩ := h4
          exact M.all.J.j4 k hk (h4.trans (M.all.J.le k))
        · push Not at h4
          intro j hj
          exact hc j (Or.inr (M.all.load_sees h2 (fun k hk => by
            have := h4 k hk; omega) hC hj)) (hsee j hj)
      refine ⟨M.keep hi 4 rfl (hfl 4 (by decide) (by decide)) (hzz 4 (by decide))
        (hpos 4 (by omega)) (Or.inr (Or.inl (by omega))) (fun _ _ => h1) (fun h => absurd hC h)
        (fun _ _ h => absurd hC h) (fun _ _ => h2) (fun _ _ => h3) (fun h => absurd hC h) ?_
        (fun h => absurd hC h) ?_ ?_, ?_⟩
      all_goals first | (intros; omega) | (intros; simp)
    · refine ⟨hs, fun hr => absurd ?_ hc⟩
      have := hrd _ h hr
      simp at this
      exact hcond 3 (by omega) (by omega) this
  · have hs := hstay 4 h.symm
    simp only [h, cvRc, ite_true, show (4:ℕ) ≠ 1 by omega, show (4:ℕ) ≠ 2 by omega,
      show (4:ℕ) ≠ 3 by omega, ite_false]
    split_ifs with hc
    · rw [hV, cv_all_view] at hc
      have h2 := M.all.J.j2 i hC (by simp only [hei]; omega)
      have h3 := M.all.J.j4 i hC (by simp only [hei]; omega)
      have h5 : ∀ j, ¬ cvCor p₀ j → (D j).h = i → 5 ≤ cvLv (s.col j) := by
        intro j hj hji
        have h3j := h3 j hj
        by_contra h5
        have := M.all.ray_sees hj (h3j.trans (M.all.J.le j)) (by omega)
          fun k hk hkj => by
            by_contra h6
            have := M.all.J.j7 k hk ((by omega : 6 ≤ cvLv (s.col k)).trans (M.all.J.le k))
            simp only [hkj, hji] at this
            omega
        rw [hji] at this
        exact h5 (hc j (Or.inr this) (hsee j hj))
      refine ⟨M.keep hi 5 rfl (hfl 5 (by decide) (by decide)) (hzz 5 (by decide))
        (hpos 5 (by omega)) (Or.inr (Or.inl (by omega))) (fun _ _ => h1) (fun h => absurd hC h)
        (fun _ _ h => absurd hC h) (fun _ _ => h2) (fun _ _ => h3) (fun h => absurd hC h)
        (fun _ _ => h5) (fun h => absurd hC h) ?_ ?_, ?_⟩
      all_goals first | (intros; omega) | (intros; simp)
    · refine ⟨hs, fun hr => absurd ?_ hc⟩
      have := hrd _ h hr
      simp at this
      exact hcond 5 (by omega) (by omega) this
  · have hs := hstay 5 h.symm
    simp only [h, cvRc, ite_true, show (5:ℕ) ≠ 1 by omega, show (5:ℕ) ≠ 2 by omega,
      show (5:ℕ) ≠ 3 by omega, show (5:ℕ) ≠ 4 by omega, ite_false]
    split_ifs with hc
    · rw [hV, cv_all_view] at hc
      have h2 := M.all.J.j2 i hC (by simp only [hei]; omega)
      have h3 := M.all.J.j4 i hC (by simp only [hei]; omega)
      have h7 := M.all.step5 hC h fun j hj hjn => hc j (Or.inr hj) (hsee j hjn)
      refine ⟨M.keep hi 6 rfl (hfl 6 (by decide) (by decide)) (hzz 6 (by decide))
        (hpos 6 (by omega)) (Or.inr (Or.inl (by omega))) (fun _ _ => h1) (fun h => absurd hC h)
        (fun _ _ h => absurd hC h) (fun _ _ => h2) (fun _ _ => h3) (fun h => absurd hC h)
        (fun _ _ j a b => (by omega : 5 ≤ 7).trans (h7 j a b)) (fun h => absurd hC h)
        (fun _ _ => h7) ?_, ?_⟩
      all_goals first | (intros; omega) | (intros; simp)
    · refine ⟨hs, fun hr => absurd ?_ hc⟩
      have := hrd _ h hr
      simp at this
      exact hcond 7 (by omega) (by omega) this
  · have hs := hstay 6 h.symm
    simp only [h, cvRc, show (6:ℕ) ≠ 1 by omega, show (6:ℕ) ≠ 2 by omega,
      show (6:ℕ) ≠ 3 by omega, show (6:ℕ) ≠ 4 by omega, show (6:ℕ) ≠ 5 by omega, ite_false]
    split_ifs with hc
    · rw [hV, cvDone, cv_all_view] at hc
      have h9 := M.all.stepb (i := i) fun j hj => ⟨(hc j hj).1, fun h => (hc j hj).2 (hsee j h)⟩
      refine ⟨M.keep hi 9 rfl (Or.inr (Or.inr rfl)) ?_ (hpos 9 (by omega))
        (Or.inr (Or.inr ⟨rfl, by omega, fun h => absurd hC h⟩)) (fun _ _ => h1)
        (fun h => absurd hC h) (fun _ _ h => absurd hC h) ?_ ?_ (fun h => absurd hC h) ?_
        (fun h => absurd hC h) ?_ (fun _ => h9), ?_⟩
      · intro k h; have := congrArg cvLv h; simp at this
      · intro _ _ j; have := (h9 j).1; omega
      · intro _ _ j _; have := (h9 j).1; omega
      · intro _ _ j _ _; have := (h9 j).1; omega
      · intro _ _ j a _; exact (h9 j).2 a
      · intros; simp
    · refine ⟨hs, fun hr => absurd ?_ hc⟩
      have := hrd _ h hr
      simp at this
      unfold cvDone
      rw [hV, cv_all_view]
      intro j _
      refine ⟨(this j).1, fun hj => ?_⟩
      have h6 := (this j).1
      rcases M.flagF hj (by omega) with h' | h'
      · exact (this j).2 h'
      · simp only; omega

theorem cvMain.no9 {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (M : cvMain dec f p₀ p D s) {i : Fin n} (h6 : cvLv (s.col i) ≤ 5) (j : Fin n) :
    cvLv (s.col j) ≠ 9 := by
  intro h
  have := (M.all.J.j9 j (h.symm.le.trans (M.all.J.le j)) i).1
  omega

/-- The step in which a robot loads its plan. -/
theorem cvMain.load {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (hdec : cvDense dec) (M : cvMain dec f p₀ p D s) {i : Fin n}
    (hi : s.ph i = .idle) (hN : ¬ cvCor p₀ i) (h : cvLv (s.col i) = 2)
    (hc : ∃ j, (j = i ∨ SeesOpaque s.pos i j) ∧ (s.col j).1 = true ∧ 3 ≤ cvLv (s.col j)) :
    ∃ D', cvMain dec f p₀ p D' ⟨s.pos, s.col, Function.update s.ph i (.pend (cvC false 3)
      (s.pos i + glo (f i) (cvPick (cvLd dec (cvCrs (lview (f i) s.pos s.col i))
        (cvPts (lview (f i) s.pos s.col i))))))⟩ := by
  classical
  obtain ⟨φ, cc, hs, hφ, hg⟩ := cv_loc (f i)
  have hei : cvEff s i = s.col i := cvEff_idle hi
  have J := M.all.J
  have G := M.all.G
  obtain ⟨k, -, hk1, hk3⟩ := hc
  have hkc := M.flagC hk1
  have h2 := M.all.two (hk3.trans (J.le k))
  have h4 : ∀ h, cvCor p₀ h → cvLv (cvEff s h) ≤ 3 := by
    intro k hk; by_contra h'
    have := J.j4 k hk (by omega) i hN; omega
  have h4' : ∀ h, cvCor p₀ h → cvLv (s.col h) ≤ 3 := fun k hk => (J.le k).trans (h4 k hk)
  have h5 : ∀ j, ¬ cvCor p₀ j → cvLv (cvEff s j) ≤ 3 := by
    intro j hj; by_contra h'
    have a := J.j5 j hj (by omega)
    have := h4' _ (G.pl j hj (by omega)).hh
    omega
  have S := M.all.s2' h2
  obtain ⟨D₁, d1, d2, d3, d4, d5⟩ := cv_plan_ok hdec hs hφ S (M.all.load h2 h4') s.col hN
    (M.all.qn hN h.le) (fun h hh => M.all.qc hh (h2 h))
    (fun h hh => cv_sees_symm (M.all.load_sees h2 h4' hh hN))
    (fun j => ⟨M.flagC, fun hj => M.flagT hj (by have := h2 j; omega) (M.no9 (i := i) (by omega) j)⟩)
  have hDi : Function.update D i D₁ i = D₁ := by simp
  have hDj : ∀ j, j ≠ i → Function.update D i D₁ j = D j := fun j hj => by simp [hj]
  refine ⟨Function.update D i D₁, M.look_core hi (fun _ _ => rfl) hDj (fun m hm => ?_)
    (fun e' he he' => ⟨?_, ?_⟩) (fun _ _ => ?_) (fun _ _ _ _ => rfl)
    (Or.inr (Or.inl ⟨by simp, by simp, by simp [cvC, hN], fun h => absurd h hN⟩)) ?_ ?_
    (Or.inr (Or.inl (by simp [h])))⟩
  · rw [cvTg_n0 hN (by omega), cvTg_n0 hN (by omega)]
  · have he3 : e' i = 3 := he
    refine ⟨G.base, fun j a b => ?_, G.fx, fun j a b => ?_, fun j m a b d x x' => ?_⟩
    · have hj : j ≠ i := by rintro rfl; exact hN a
      rw [he' j hj] at b; exact G.sh j a b
    · by_cases hj : j = i
      · subst hj; rw [hDi]; exact d1
      · rw [he' j hj] at b; rw [hDj j hj]; exact G.pl j a b
    · by_cases hj : j = i
      · subst hj
        rw [hDi] at x' ⊢
        have hm : m ≠ j := Ne.symm d
        rw [he' m hm, hDj m hm] at x'
        refine d5 m b hm ?_
        by_cases hm2 : cvLv (cvEff s m) ≤ 2
        · exact ⟨1, one_pos, by rw [M.all.qn b ((J.le m).trans hm2)]; module⟩
        · obtain ⟨t, t0, ht⟩ := M.all.onray b (by omega)
            ((J.le m).trans ((h5 m b).trans (by omega)))
          rcases x' with x' | x'
          · exact absurd x' hm2
          · rw [x'] at ht
            exact ⟨t, t0, by rw [← ht]; abel⟩
      · rw [he' j hj] at x
        rw [hDj j hj] at x' ⊢
        by_cases hm : m = i
        · subst hm
          exact G.od j m a b d x (Or.inl (by simp only [hei]; omega))
        · rw [he' m hm, hDj m hm] at x'
          exact G.od j m a b d x x'
  · have he3 : e' i = 3 := he
    refine J.look i he' (fun j hj => by simp only [hDj j hj]) (by omega) ?_ (fun a => absurd a hN)
      (fun _ _ => ⟨k, hkc, hk3⟩) (fun a => absurd a hN) (fun _ _ => by omega)
      (fun a => absurd a hN) (fun _ _ => by omega) (fun a => absurd a hN) (fun _ => by omega) ?_
    · intro k _ _ hk _; have := h2 k; omega
    · exact Or.inr fun a _ => (h4 _ a).trans (by omega)
  · rw [hDi, hφ, hφ, hφ]; exact ⟨d3, d4⟩
  · intro k h; have := congrArg cvLv h; simp at this
  · rw [cvLv_C]
    change _ = cvTg p₀ p _ i 3
    rw [cvTg_n3 hN, hDi, d2, hg]

/-- The *Look* of a robot that is no corner. -/
theorem cvMain.lookN {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (hdec : cvDense dec) (M : cvMain dec f p₀ p D s) {i : Fin n}
    (hi : s.ph i = .idle) (hN : ¬ cvCor p₀ i) (h1 : 1 ≤ cvLv (s.col i)) (h7 : cvLv (s.col i) ≤ 7) :
    (∃ D', cvMain dec f p₀ p D' (s.next (cvRule dec) f (.look i))) ∧
      (cvRdy p₀ s.col i → cvLv (s.col i) < cvLv (out (cvRule dec) (f i) s i).1) := by
  rw [cv_goal _ hi]
  have hT := M.flagN hN
  have hR : out (cvRule dec) (f i) s i = cvRn dec (cvLv (s.col i)) (lview (f i) s.pos s.col i) := by
    simp [out, cvRule, hT, show cvLv (s.col i) ≠ 0 by omega]
  have hei : cvEff s i = s.col i := cvEff_idle hi
  have J := M.all.J
  have hfl : ∀ m : Fin 10, 1 ≤ m.val → m.val ≤ 7 → cvFlag p₀ i (cvC false m) := fun m a b =>
    Or.inr (Or.inl ⟨a, by rw [cvLv_C]; omega, by simp [cvC, hN], fun h => absurd h hN⟩)
  have hzz : ∀ (m : Fin 10), 1 ≤ m.val → ∀ k, cvC false m = cvZ k → s.col i = cvZ k := by
    intro m hm k h; have := congrArg cvLv h; simp at this; subst this; simp at hm
  have hidle := M.idle i hi
  have hgo : ∀ m : Fin 10, m.val = cvLv (s.col i) ∨ (m.val = cvLv (s.col i) + 1 ∧ m.val ≠ 3) →
      1 ≤ m.val → m.val ≤ 7 → ∀ y, y = cvTg p₀ p D i m.val →
      (m.val = 2 → cvLv (s.col i) = 1 → ∀ k, cvCor p₀ k → cvLv (s.col k) ≤ 1 →
        SeesOpaque p₀ k i → False) →
      (m.val = 4 → cvLv (s.col i) = 3 → 4 ≤ cvLv (s.col (D i).h)) →
      (m.val = 6 → cvLv (s.col i) = 5 → 5 ≤ cvLv (s.col (D i).h)) →
      cvMain dec f p₀ p D ⟨s.pos, s.col, Function.update s.ph i (.pend (cvC false m) y)⟩ := by
    intro m hm m1 m7 y hy a2 a4 a6
    refine M.keep hi m.val rfl (hfl m m1 m7) (hzz m m1) hy (by omega) (fun a => absurd a hN)
      (fun _ _ => by omega) ?_ (fun a => absurd a hN) (fun a => absurd a hN) ?_
      (fun a => absurd a hN) ?_ (fun a => absurd a hN) (fun _ => by omega)
    · intro k hk _ hk1 hks
      by_contra h
      by_cases h2 : 2 ≤ cvLv (s.col i)
      · have := J.j1 k i hk hN hk1 hks
        simp only [hei] at this; omega
      · exact a2 (by omega) (by omega) k hk hk1 hks
    · intro _ h4
      by_cases h : 4 ≤ cvLv (s.col i)
      · exact J.j5 i hN (by simp only [hei]; exact h)
      · exact a4 (by omega) (by omega)
    · intro _ h4
      by_cases h : 6 ≤ cvLv (s.col i)
      · exact J.j7 i hN (by simp only [hei]; exact h)
      · exact a6 (by omega) (by omega)
  have hstay : ∀ m : Fin 10, m.val = cvLv (s.col i) →
      cvMain dec f p₀ p D ⟨s.pos, s.col, Function.update s.ph i
        (.pend (cvC false m) (s.pos i + glo (f i) 0))⟩ := by
    intro m hm
    exact hgo m (Or.inl hm) (by omega) (by omega) _ (by rw [glo_zero, add_zero, hidle, hm])
      (by omega) (by omega) (by omega)
  rw [hR]
  have hrd : ∀ m, cvLv (s.col i) = m → cvRdy p₀ s.col i →
      ((m = 1 ∧ ∀ j, 1 ≤ cvLv (s.col j) ∧ (cvCor p₀ j → 2 ≤ cvLv (s.col j))) ∨
      (m = 2 ∧ ∀ j, 2 ≤ cvLv (s.col j) ∧ (cvCor p₀ j → 3 ≤ cvLv (s.col j))) ∨
      (m = 3 ∧ ∀ j, cvCor p₀ j → 4 ≤ cvLv (s.col j)) ∨ m = 4 ∨
      (m = 5 ∧ ∀ j, cvCor p₀ j → 5 ≤ cvLv (s.col j)) ∨ m = 6 ∨
      (m = 7 ∧ ∀ j, 6 ≤ cvLv (s.col j) ∧ (¬ cvCor p₀ j → 7 ≤ cvLv (s.col j)))) := by
    rintro m rfl (h | h | h)
    · omega
    · exact absurd h.1 hN
    · exact h.2
  -- the robot sees its corner
  have hnear : 3 ≤ cvLv (s.col i) → cvLv (s.col i) ≤ 5 → s.pos i = (D i).L ∨ s.pos i = (D i).A →
      SeesOpaque s.pos i (D i).h → ∀ m, ((∃ x, cvNear (lview (f i) s.pos s.col i) m x) ↔
        m ≤ cvLv (s.col (D i).h)) ∧ ∀ x, cvNear (lview (f i) s.pos s.col i) m x →
        ∀ v, dec ‖loc (f i) (s.pos i - p (D i).h)‖ = loc (f i) (v - p (D i).h) →
          s.pos i + glo (f i) (x.1 + dec ‖x.1‖) = v := by
    intro h3 h5 hp hsee m
    obtain ⟨φ, cc, hs, hφ, hg⟩ := cv_loc (f i)
    have h2 := M.all.two (i := i) (by simp only [hei]; exact h3)
    have hpl := M.all.G.pl i hN (by simp only [hei]; exact h3)
    have S := M.all.s2' h2
    have hcell : cvCells p (cvCor p₀) (D i).h (s.pos i) := by
      rcases hp with hp | hp
      · rw [hp]; exact hpl.cellL S
      · rw [hp]; exact hpl.cellA S
    have := cv_near_ok (dec := dec) hs hφ s.col hpl.hh (fun h hh => M.all.qc hh (h2 h)) hsee hcell
      (fun j => ⟨M.flagC, fun hj => M.flagT hj (by have := h2 j; omega) (M.no9 h5 j)⟩) (m := m)
    simpa only [hφ, hg] using this
  have hcase : cvLv (s.col i) = 1 ∨ cvLv (s.col i) = 2 ∨ cvLv (s.col i) = 3 ∨ cvLv (s.col i) = 4 ∨
    cvLv (s.col i) = 5 ∨ cvLv (s.col i) = 6 ∨ cvLv (s.col i) = 7 := by omega
  rcases hcase with h | h | h | h | h | h | h
  · have hs := hstay 1 h.symm
    simp only [h, cvRn, ite_true]
    split_ifs with hc
    · rw [cv_all_view] at hc
      refine ⟨⟨D, hgo 2 (Or.inr ⟨by rw [h]; rfl, by decide⟩) (by decide) (by decide) _ ?_ ?_
        (fun a => absurd a (by decide)) (fun a => absurd a (by decide))⟩, fun _ => by simp⟩
      · change _ = cvTg p₀ p D i 2
        rw [glo_zero, add_zero, hidle, h, cvTg_n0 hN (by omega), cvTg_n0 hN (by omega)]
      · intro _ _ k hk hk1 hks
        have := hc k (Or.inr (M.all.stepN hN h hk hks))
        simp only at this
        rcases Nat.lt_or_ge (cvLv (s.col k)) 1 with h0 | h0
        · omega
        · have := this.2 (M.flagT hk h0 (by omega)); omega
    · refine ⟨⟨D, hs⟩, fun hr => absurd ?_ hc⟩
      have := hrd _ h hr
      simp at this
      rw [cv_all_view]
      exact fun j _ => ⟨(this j).1, fun hj => (this j).2 (M.flagC hj)⟩
  · have hs := hstay 2 h.symm
    simp only [h, cvRn, ite_true, show (2:ℕ) ≠ 1 by omega, ite_false]
    split_ifs with hc
    · rw [cv_ex_view] at hc
      exact ⟨M.load hdec hi hN h hc, fun _ => by simp⟩
    · refine ⟨⟨D, hs⟩, fun hr => absurd ?_ hc⟩
      have := hrd _ h hr
      simp at this
      rw [cv_ex_view]
      have h2 := fun j => (this j).1
      obtain ⟨k, hk⟩ := (M.all.s2' h2).exists_cor hN
      have h4 : ∀ h, cvCor p₀ h → cvLv (s.col h) ≤ 3 := by
        intro k hk; by_contra h'
        have := J.j4 k hk ((by omega : 4 ≤ cvLv (s.col k)).trans (J.le k)) i hN; omega
      have h3 := (this k).2 hk
      exact ⟨k, Or.inr (cv_sees_symm (M.all.load_sees h2 h4 hk hN)),
        M.flagT hk (by omega) (M.no9 (i := i) (by omega) k), h3⟩
  · have hs := hstay 3 h.symm
    have hq : s.pos i = (D i).L := by rw [hidle, h, cvTg_n3 hN]
    have h3e : 3 ≤ cvLv (cvEff s i) := by rw [hei]; omega
    have hsee := cv_sees_symm (M.all.ray_sees hN h3e (by omega) fun j hj hji => by
      by_contra h6
      have a := J.j7 j hj ((by omega : 6 ≤ cvLv (s.col j)).trans (J.le j))
      simp only [hji] at a
      have := J.j6 i hN (M.all.G.pl i hN h3e).hh (a.trans (J.le _))
      omega)
    obtain ⟨n1, n2⟩ := hnear (by omega) (by omega) (Or.inl hq) hsee 4
    simp only [h, cvRn, ite_true, show (3:ℕ) ≠ 1 by omega, show (3:ℕ) ≠ 2 by omega, ite_false]
    split_ifs with hc
    · refine ⟨⟨D, hgo 4 (Or.inr ⟨by rw [h]; rfl, by decide⟩) (by decide) (by decide) _ ?_
        (fun a => absurd a (by decide)) (fun _ _ => n1.mp hc) (fun a => absurd a (by decide))⟩,
        fun _ => by simp⟩
      change _ = cvTg p₀ p D i 4
      rw [cvTg_n4 hN (by omega) (by omega)]
      exact n2 _ hc.choose_spec _ (by rw [hq]; exact (M.mem i hN h3e).1)
    · refine ⟨⟨D, hs⟩, fun hr => absurd ?_ hc⟩
      have := hrd _ h hr
      simp at this
      exact n1.mpr (this _ (M.all.G.pl i hN h3e).hh)
  · simp only [h, cvRn, ite_true, show (4:ℕ) ≠ 1 by omega, show (4:ℕ) ≠ 2 by omega,
      show (4:ℕ) ≠ 3 by omega, ite_false]
    refine ⟨⟨D, hgo 5 (Or.inr ⟨by rw [h]; rfl, by decide⟩) (by decide) (by decide) _ ?_
      (fun a => absurd a (by decide)) (fun a => absurd a (by decide))
      (fun a => absurd a (by decide))⟩, fun _ => by simp⟩
    change _ = cvTg p₀ p D i 5
    rw [glo_zero, add_zero, hidle, h, cvTg_n4 hN (by omega) (by omega),
      cvTg_n4 hN (by omega) (by omega)]
  · have hs := hstay 5 h.symm
    have hq : s.pos i = (D i).A := by rw [hidle, h, cvTg_n4 hN (by omega) (by omega)]
    have h3e : 3 ≤ cvLv (cvEff s i) := by rw [hei]; omega
    have hsee := cv_sees_symm (M.all.A_sees hN (by simp only [hei]; omega) hq)
    obtain ⟨n1, n2⟩ := hnear (by omega) (by omega) (Or.inr hq) hsee 5
    simp only [h, cvRn, ite_true, show (5:ℕ) ≠ 1 by omega, show (5:ℕ) ≠ 2 by omega,
      show (5:ℕ) ≠ 3 by omega, show (5:ℕ) ≠ 4 by omega, ite_false]
    split_ifs with hc
    · refine ⟨⟨D, hgo 6 (Or.inr ⟨by rw [h]; rfl, by decide⟩) (by decide) (by decide) _ ?_
        (fun a => absurd a (by decide)) (fun a => absurd a (by decide)) (fun _ _ => n1.mp hc)⟩,
        fun _ => by simp⟩
      change _ = cvTg p₀ p D i 6
      rw [cvTg_n6 hN (by omega)]
      exact n2 _ hc.choose_spec _ (by rw [hq]; exact (M.mem i hN h3e).2)
    · refine ⟨⟨D, hs⟩, fun hr => absurd ?_ hc⟩
      have := hrd _ h hr
      simp at this
      exact n1.mpr (this _ (M.all.G.pl i hN h3e).hh)
  · simp only [h, cvRn, ite_true, show (6:ℕ) ≠ 1 by omega, show (6:ℕ) ≠ 2 by omega,
      show (6:ℕ) ≠ 3 by omega, show (6:ℕ) ≠ 4 by omega, show (6:ℕ) ≠ 5 by omega, ite_false]
    refine ⟨⟨D, hgo 7 (Or.inr ⟨by rw [h]; rfl, by decide⟩) (by decide) (by decide) _ ?_
      (fun a => absurd a (by decide)) (fun a => absurd a (by decide))
      (fun a => absurd a (by decide))⟩, fun _ => by simp⟩
    change _ = cvTg p₀ p D i 7
    rw [glo_zero, add_zero, hidle, h, cvTg_n6 hN (by omega), cvTg_n6 hN (by omega)]
  · have hs := hstay 7 h.symm
    simp only [h, cvRn, ite_true, show (7:ℕ) ≠ 1 by omega, show (7:ℕ) ≠ 2 by omega,
      show (7:ℕ) ≠ 3 by omega, show (7:ℕ) ≠ 4 by omega, show (7:ℕ) ≠ 5 by omega,
      show (7:ℕ) ≠ 6 by omega, ite_false]
    split_ifs with hc
    · rw [cvDone, cv_all_view] at hc
      have h9 := M.all.stepb (i := i) fun j hj =>
        ⟨(hc j hj).1, fun h => (hc j hj).2 (M.flagN h)⟩
      refine ⟨⟨D, M.keep hi 9 rfl (Or.inr (Or.inr rfl)) ?_ ?_
        (Or.inr (Or.inr ⟨rfl, by omega, fun _ => h.ge⟩)) (fun a => absurd a hN)
        (fun _ _ => by omega) ?_ (fun a => absurd a hN) (fun a => absurd a hN) ?_
        (fun a => absurd a hN) ?_ (fun a => absurd a hN) (fun _ => h9)⟩, fun _ => by simp⟩
      · intro k h; have := congrArg cvLv h; simp at this
      · rw [glo_zero, add_zero, hidle, h, cvTg_n6 hN (by omega), cvTg_n6 hN (by omega)]
      · intro k _ _ hk _; have := (h9 k).1; omega
      · intro _ _; have := (h9 (D i).h).1; omega
      · intro _ _; have := (h9 (D i).h).1; omega
    · refine ⟨⟨D, hs⟩, fun hr => absurd ?_ hc⟩
      have := hrd _ h hr
      simp at this
      unfold cvDone
      rw [cv_all_view]
      intro j _
      refine ⟨(this j).1, fun hj => ?_⟩
      have h6 := (this j).1
      rcases M.flagF hj (by omega) with h' | h'
      · exact (this j).2 h'
      · simp only; omega

/-- The step in which a robot starts the main part. -/
theorem cvMain.begin {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (M : cvMain dec f p₀ p D s) {i : Fin n} (hi : s.ph i = .idle)
    (h : cvLv (s.col i) = 0) : ∃ p', cvMain dec f p₀ p' D ⟨s.pos, s.col, Function.update s.ph i
      (.pend (cvR0 (lview (f i) s.pos s.col i)).1
        (s.pos i + glo (f i) (cvR0 (lview (f i) s.pos s.col i)).2))⟩ ∧
      cvLv (cvR0 (lview (f i) s.pos s.col i)).1 = 1 := by
  classical
  obtain ⟨φ, cc, hs, hφ, hg⟩ := cv_loc (f i)
  have hei : cvEff s i = s.col i := cvEff_idle hi
  have J := M.all.J
  have G := M.all.G
  have h3 : ∀ j, ¬ 3 ≤ cvLv (cvEff s j) := fun j hj => by have := M.all.two hj i; omega
  have hM : cvMix p₀ s.pos := M.all.mix fun j _ => by have := J.le j; have := h3 j; omega
  have hinj : Function.Injective s.pos := (G.base.pert_inj hM.slack).1
  have hq := M.all.q0 h
  have hzz : ∀ (b : Bool), ∀ k, cvC b 1 = cvZ k → s.col i = cvZ k := by
    intro b k h; have := congrArg cvLv h; simp at this
  by_cases hC : cvCor p₀ i
  · have hV : cvIsCor (lview (f i) s.pos s.col i) :=
      (cvIsCor_iff hs hφ s.pos hinj s.col i).mpr (hM.cor G.base hC)
    have hd := cv_shift_ok hs hφ G.base hM s.col hC hq
    rw [cvR0, ite_eq_left hV]
    set d := cvPick (cvShiftV (cvPts (lview (f i) s.pos s.col i)))
    have hpi : Function.update p i (p₀ i + φ.symm d) i = p₀ i + φ.symm d := by simp
    have hpj : ∀ j, j ≠ i → Function.update p i (p₀ i + φ.symm d) j = p j :=
      fun j hj => by simp [hj]
    refine ⟨Function.update p i (p₀ i + φ.symm d), M.look_core hi hpj (fun _ _ => rfl)
      (fun m hm => ?_) (fun e' he he' => ⟨?_, ?_⟩) (fun a => absurd hC a)
      (fun j _ _ a => absurd a (h3 j)) (Or.inr (Or.inl ⟨by simp, by simp, by simp [cvC, hC],
        fun _ => by simp⟩)) (hzz _) ?_ (Or.inr (Or.inl (by simp [h]))), by simp⟩
    · obtain rfl : m = 0 := by omega
      rw [cvTg_zero, cvTg_zero]
    · have he3 : e' i = 1 := he
      have hno : ∀ j, ¬ 3 ≤ e' j := by
        intro j; by_cases hj : j = i
        · subst hj; omega
        · rw [he' j hj]; exact h3 j
      refine ⟨G.base, fun j a b => ?_, fun j a => ?_, fun j a b => absurd b (hno j),
        fun j m a b d x x' => absurd x (hno j)⟩
      · by_cases hj : j = i
        · subst hj; rw [hpi, add_sub_cancel_left]; exact hd
        · rw [he' j hj] at b; rw [hpj j hj]; exact G.sh j a b
      · rw [hpj j (by rintro rfl; exact a hC)]; exact G.fx j a
    · have he3 : e' i = 1 := he
      refine J.look i he' (fun _ _ => rfl) (by omega) (fun _ _ a => absurd hC a) (fun _ => by omega)
        (fun a => absurd hC a) (fun _ => by omega) (fun a => absurd hC a) (fun _ => by omega)
        (fun a => absurd hC a) (fun _ => by omega) (by omega) (Or.inl rfl)
    · change _ = cvTg p₀ _ D i 1
      rw [cvTg_c hC le_rfl, hpi, hq, hg]
  · have hV : ¬ cvIsCor (lview (f i) s.pos s.col i) := fun h =>
      hM.not_cor G.base hC ((cvIsCor_iff hs hφ s.pos hinj s.col i).mp h)
    rw [cvR0, ite_eq_right hV]
    refine ⟨p, M.keep hi 1 rfl (Or.inr (Or.inl ⟨by simp, by simp, by simp [cvC, hC],
      fun a => absurd a hC⟩)) (hzz _) ?_ (Or.inr (Or.inl (by omega))) (fun a => absurd a hC)
      (fun _ => by omega) (fun _ _ _ _ _ => le_rfl) (fun a => absurd a hC) (fun a => absurd a hC)
      (fun _ => by omega) (fun a => absurd a hC) (fun _ => by omega) (fun a => absurd a hC)
      (by omega), by simp⟩
    rw [glo_zero, add_zero, hq, cvTg_n0 hC (by omega)]

/-- What the first robots of a team off a line see. -/
theorem cvMain.notLine {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (M : cvMain dec f p₀ p D s) {i : Fin n} (h : s.col i = cvZ 0) :
    ¬ cvLineV (lview (f i) s.pos s.col i) := by
  obtain ⟨φ, cc, hs, hφ, hg⟩ := cv_loc (f i)
  have hst : ∀ j k, s.col j = cvZ k → k = 0 := by
    rcases M.start with hS | hS
    · exact fun j => (hS j).1
    · have := (hS i).1 0 h; simp at this
  have h3 : ∀ j, ¬ 3 ≤ cvLv (cvEff s j) := fun j hj => by
    have := M.all.two hj i; simp only [h, cvLv_Z] at this; omega
  have hM : cvMix p₀ s.pos := M.all.mix fun j _ => by
    have := M.all.J.le j; have := h3 j; omega
  have hB : cvBase s.pos := M.all.G.base.pert_inj hM.slack
  rintro (hl | ⟨-, hl⟩)
  · rw [cv_ex_view] at hl
    obtain ⟨j, -, h1, h2⟩ := hl
    rcases (M.flag j).1 with ⟨k, hk⟩ | ⟨hk, -⟩ | hk
    · exact h2 (by rw [hk, hst j k hk])
    · simp only at h1; omega
    · simp only [hk, cvLv_B] at h1; omega
  · have hv := cv_view hφ s.pos s.col i
    have hQ : cvBase (cvQ φ (s.pos i) s.pos) := hB.map hs _
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      obtain ⟨-, a, b, k, hD⟩ := hB
      by_contra h
      push Not at h
      exact cvD_inj hD (by rw [h a, h b])
    obtain ⟨k, hk⟩ := hQ.third (Ne.symm hj)
    obtain ⟨y₁, c₁, ⟨x₁, hx1, rfl⟩, -, h3⟩ := hv.first j (cvD_inj hk)
    obtain ⟨y₂, c₂, ⟨x₂, hx2, rfl⟩, -, h6⟩ := hv.first k fun h => hk (by
      rw [cvD, h, sub_self, cvX_zero_right])
    apply hk
    rw [cvD, h3, h6, cvX_smul_left, cvX_smul_right, hl x₁ hx1 x₂ hx2, mul_zero, mul_zero]

/-- **A *Look* of the main part.** -/
theorem cvMain.look {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p : Fin n → P} {D : Fin n → cvPlan n} {s : ASt n CvCol}
    (hdec : cvDense dec) (M : cvMain dec f p₀ p D s) {i : Fin n}
    (hi : s.ph i = .idle) :
    (∃ p' D', cvMain dec f p₀ p' D' (s.next (cvRule dec) f (.look i))) ∧
      (cvRdy p₀ s.col i → cvLv (s.col i) < cvLv (out (cvRule dec) (f i) s i).1) := by
  rcases (M.flag i).1 with ⟨k, hk⟩ | ⟨h1, h2, -, h3⟩ | hk
  · have h0 : cvLv (s.col i) = 0 := by rw [hk]; rfl
    have hR : out (cvRule dec) (f i) s i = cvRz k (lview (f i) s.pos s.col i) := by
      unfold out cvRule; rw [ite_eq_left h0, hk]; rfl
    obtain ⟨p', hM, hl⟩ := M.begin hi h0
    have hbeg : out (cvRule dec) (f i) s i = cvR0 (lview (f i) s.pos s.col i) →
        (∃ p' D', cvMain dec f p₀ p' D' (s.next (cvRule dec) f (.look i))) ∧
        (cvRdy p₀ s.col i → cvLv (s.col i) < cvLv (out (cvRule dec) (f i) s i).1) := by
      intro h
      rw [cv_goal _ hi, h, hl, h0]
      exact ⟨⟨p', D, hM⟩, fun _ => one_pos⟩
    have hk3 : k = 0 ∨ k = 2 ∨ k = 5 := by
      rcases M.start with hS | hS
      · exact Or.inl ((hS i).1 k hk)
      · exact Or.inr ((hS i).1 k hk)
    rcases hk3 with rfl | rfl | rfl
    · apply hbeg
      rw [hR, cvRz, ite_eq_left rfl, ite_eq_right (M.notLine hk)]
    · apply hbeg
      have hS : ∀ j k, s.col j = cvZ k → k = 2 ∨ k = 5 := by
        rcases M.start with hS | hS
        · have := (hS i).1 2 hk; simp at this
        · exact fun j => (hS j).1
      rw [hR, cvRz, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left]
      rw [cv_all_view]
      intro j _
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> · have := hS j _ h; simp at this
    · have hS : ∀ j k, s.col j = cvZ k → k = 2 ∨ k = 5 := by
        rcases M.start with hS | hS
        · have := (hS i).1 5 hk; simp at this
        · exact fun j => (hS j).1
      by_cases hc : ∀ x ∈ lview (f i) s.pos s.col i, x.2 ≠ cvZ 0 ∧ x.2 ≠ cvZ 1 ∧ x.2 ≠ cvZ 2 ∧
          x.2 ≠ cvZ 3 ∧ x.2 ≠ cvZ 4
      · apply hbeg
        rw [hR, cvRz, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left hc]
      · have he : out (cvRule dec) (f i) s i = (cvZ 5, 0) := by
          rw [hR, cvRz, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right hc]
        rw [cv_goal _ hi, he]
        refine ⟨⟨p, D, M.keep hi 0 rfl (Or.inl ⟨5, rfl⟩) (fun k h => by rw [hk]; exact h) ?_
          (Or.inl h0.symm) (fun _ => by omega) (fun _ => by omega) (fun _ _ _ _ _ => by omega) (fun _ => by omega)
          (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
          (fun _ => by omega) (by omega)⟩, fun hr => absurd ?_ hc⟩
        · rw [glo_zero, add_zero, M.all.q0 h0, cvTg_zero]
        · have hr' : ∀ j, s.col j ≠ cvZ 2 := by
            rcases hr with h | h | h
            · rcases h.2 with h | h
              · exact absurd hk h
              · exact h
            · omega
            · omega
          rw [cv_all_view]
          intro j _
          refine ⟨fun h => ?_, fun h => ?_, hr' j, fun h => ?_, fun h => ?_⟩ <;>
            · have := hS j _ h; simp at this
  · by_cases hC : cvCor p₀ i
    · obtain ⟨a, b⟩ := M.lookC hi hC h1 (h3 hC)
      exact ⟨⟨p, D, a⟩, b⟩
    · obtain ⟨⟨D', a⟩, b⟩ := M.lookN hdec hi hC h1 h2
      exact ⟨⟨p, D', a⟩, b⟩
  · have h9 : cvLv (s.col i) = 9 := by rw [hk]; rfl
    have he : out (cvRule dec) (f i) s i = (cvB, 0) := by
      unfold out cvRule; rw [ite_eq_right (by omega), hk]; rfl
    have h9' := M.all.J.j9 i (by simp only [cvEff_idle hi]; omega)
    rw [cv_goal _ hi, he]
    refine ⟨⟨p, D, M.keep hi 9 rfl (Or.inr (Or.inr rfl)) (fun k h => by rw [hk]; exact h) ?_
      (Or.inl h9.symm) (fun _ => by omega) (fun _ _ => by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun _ => h9')⟩, ?_⟩
    · rw [glo_zero, add_zero, M.idle i hi, h9]
    · intro k _ _ h _; have := (h9' k).1; omega
    · intro _ _ j; have := (h9' j).1; omega
    · intro _ _ j _; have := (h9' j).1; omega
    · intro _ _; have := (h9' (D i).h).1; omega
    · intro _ _ j _ _; have := (h9' j).1; omega
    · intro _ _; have := (h9' (D i).h).1; omega
    · intro _ _ j a _; exact (h9' j).2 a
    · rintro (h | h | h) <;> omega

/-! ## The run of the main part -/

theorem cv_eff_look {n : ℕ} {f : Fin n → Frame}
    {R : Rule CvCol} {s : ASt n CvCol} {i : Fin n} (hi : s.ph i = .idle) :
    cvEff (s.next R f (.look i)) i = (out R (f i) s i).1 := by
  rw [cv_goal _ hi]
  exact cvEff_pend (y := s.pos i + glo (f i) (out R (f i) s i).2) (by simp)

/-- The main part has started from the places `p₀`. -/
def cvM {n : ℕ} (dec : ℝ → P) (f : Fin n → Frame) (p₀ : Fin n → P) (s : ASt n CvCol) : Prop :=
  ∃ p D, cvMain dec f p₀ p D s

theorem cvM.next {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P}
    (hdec : cvDense dec) {s : ASt n CvCol} (h : cvM dec f p₀ s) (e : Ev n P) :
    cvM dec f p₀ (s.next (cvRule dec) f e) := by
  obtain ⟨p, D, M⟩ := h
  by_cases h : ∃ i, e = .look i ∧ s.ph i = .idle
  · obtain ⟨i, rfl, hi⟩ := h
    exact (M.look hdec hi).1
  · push Not at h
    exact ⟨p, D, M.other _ e h⟩

theorem cvM.le {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P}
    {s : ASt n CvCol} (h : cvM dec f p₀ s) (i : Fin n) :
    cvLv (s.col i) ≤ cvLv (cvEff s i) := by
  obtain ⟨p, D, M⟩ := h; exact M.all.J.le i

/-- One event raises the levels. -/
theorem cvM.mono {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P}
    (hdec : cvDense dec) {s : ASt n CvCol} (h : cvM dec f p₀ s) (e : Ev n P)
    (i : Fin n) : cvLv (s.col i) ≤ cvLv ((s.next (cvRule dec) f e).col i) ∧
      cvLv (cvEff s i) ≤ cvLv (cvEff (s.next (cvRule dec) f e) i) := by
  have h' := (h.next hdec e).le i
  rcases next_robot (cvRule dec) f s e i with ⟨a, b, -⟩ | ⟨-, a, b, -, c⟩ | ⟨c, y, a, b, -, d⟩ |
    ⟨y, a, b, -, d⟩
  · rw [cvEff_congr b a, a]; exact ⟨le_rfl, le_rfl⟩
  · rw [b] at h' ⊢; rw [cvEff_idle a]; exact ⟨le_rfl, h'⟩
  · rw [b, cvEff_move d, b, cvEff_pend a]
    have := h.le i; rw [cvEff_pend a] at this; exact ⟨this, le_rfl⟩
  · rw [b, cvEff_idle d, b, cvEff_move a]; exact ⟨le_rfl, le_rfl⟩

/-- A robot of the level `0` never goes back to the colour of an end. -/
theorem cvM.no2 {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P}
    (hdec : cvDense dec) {s : ASt n CvCol} (h : cvM dec f p₀ s) {i : Fin n}
    (hi : s.ph i = .idle) : (out (cvRule dec) (f i) s i).1 ≠ cvZ 2 := by
  intro h0
  have h1 := (h.next hdec (.look i)).le i
  obtain ⟨p, D, M⟩ := h
  have h2 := (M.look hdec hi).2
  rw [cv_eff_look hi, h0, cv_goal _ hi] at h1
  simp only [cvLv_Z] at h1
  have h3 : cvLv (s.col i) = 0 := by omega
  by_cases h5 : s.col i = cvZ 5
  · unfold out cvRule at h0
    rw [ite_eq_left h3, h5] at h0
    change (cvRz 5 _).1 = _ at h0
    rw [cvRz, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide)] at h0
    split_ifs at h0
    · obtain ⟨p', -, hl⟩ := M.begin hi h3
      rw [h0] at hl; simp at hl
    · simp [cvZ] at h0
  · have := h2 (Or.inl ⟨h3, Or.inl h5⟩)
    rw [h0] at this; simp at this

theorem cvM.run {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P} {s₀ : ASt n CvCol} {ev : ℕ → Ev n P}
    (hdec : cvDense dec) {T : ℕ} (h : cvM dec f p₀ (arun (cvRule dec) f s₀ ev T)) :
    ∀ t, T ≤ t → cvM dec f p₀ (arun (cvRule dec) f s₀ ev t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact ih.next hdec _

theorem cvM.mono_run {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P} {s₀ : ASt n CvCol} {ev : ℕ → Ev n P}
    (hdec : cvDense dec) {T : ℕ} (h : cvM dec f p₀ (arun (cvRule dec) f s₀ ev T))
    (i : Fin n) : ∀ t, T ≤ t →
      cvLv ((arun (cvRule dec) f s₀ ev T).col i) ≤ cvLv ((arun (cvRule dec) f s₀ ev t).col i) ∧
      cvLv (cvEff (arun (cvRule dec) f s₀ ev T) i) ≤
        cvLv (cvEff (arun (cvRule dec) f s₀ ev t) i) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ t ht ih =>
    have := (h.run hdec t ht).mono hdec (ev t) i
    exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩

/-- **One epoch raises a level.** -/
theorem cvM.stage {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P} {s₀ : ASt n CvCol} {ev : ℕ → Ev n P}
    (hdec : cvDense dec) {S U : ℕ} (h : cvM dec f p₀ (arun (cvRule dec) f s₀ ev S))
    (hE : AEpoch (arun (cvRule dec) f s₀ ev) ev S U) (i : Fin n) (m : ℕ)
    (hr : ∀ t, S ≤ t → cvLv ((arun (cvRule dec) f s₀ ev t).col i) < m →
      cvRdy p₀ (arun (cvRule dec) f s₀ ev t).col i ∧
        m ≤ cvLv ((arun (cvRule dec) f s₀ ev t).col i) + 1) :
    m ≤ cvLv ((arun (cvRule dec) f s₀ ev U).col i) := by
  obtain ⟨-, hE⟩ := hE
  obtain ⟨a, b, sa, ab, bu, ⟨ha, ha'⟩, ⟨hb, y, hb'⟩⟩ := hE i
  have hMa := h.run hdec a sa
  by_cases hm : cvLv ((arun (cvRule dec) f s₀ ev a).col i) < m
  · obtain ⟨h1, h2⟩ := hr a sa hm
    have hab : a + 1 ≤ b := by
      rcases ab.eq_or_lt with h | h
      · rw [h, hb] at ha; simp at ha
      · exact h
    have h3 : m ≤ cvLv (cvEff (arun (cvRule dec) f s₀ ev (a + 1)) i) := by
      obtain ⟨p, D, M⟩ := hMa
      have := (M.look hdec ha').2 h1
      change m ≤ cvLv (cvEff ((arun (cvRule dec) f s₀ ev a).next (cvRule dec) f (ev a)) i)
      rw [ha, cv_eff_look ha']
      omega
    have h4 := ((h.run hdec (a + 1) (by omega)).mono_run hdec i b hab).2
    rw [cvEff_move hb'] at h4
    have h5 := ((h.run hdec b (by omega)).mono_run hdec i U bu.le).1
    omega
  · have h5 := (hMa.mono_run hdec i U (by omega)).1
    omega

/-- After one epoch no robot shows the colour of an end of the line. -/
theorem cvM.gone2 {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P} {s₀ : ASt n CvCol} {ev : ℕ → Ev n P}
    (hdec : cvDense dec) {S U : ℕ} (h : cvM dec f p₀ (arun (cvRule dec) f s₀ ev S))
    (hE : AEpoch (arun (cvRule dec) f s₀ ev) ev S U) (i : Fin n) :
    ∀ t, U ≤ t → (arun (cvRule dec) f s₀ ev t).col i ≠ cvZ 2 := by
  obtain ⟨-, hE⟩ := hE
  obtain ⟨a, b, sa, ab, bu, ⟨ha, ha'⟩, ⟨hb, y, hb'⟩⟩ := hE i
  have hab : a + 1 ≤ b := by
    rcases ab.eq_or_lt with h | h
    · rw [h, hb] at ha; simp at ha
    · exact h
  have h1 : ∀ t, a + 1 ≤ t → cvEff (arun (cvRule dec) f s₀ ev t) i ≠ cvZ 2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      change cvEff ((arun (cvRule dec) f s₀ ev a).next (cvRule dec) f (ev a)) i ≠ _
      rw [ha, cv_eff_look ha']
      exact (h.run hdec a sa).no2 hdec ha'
    | succ t ht ih =>
      change cvEff ((arun (cvRule dec) f s₀ ev t).next (cvRule dec) f (ev t)) i ≠ _
      rcases next_robot (cvRule dec) f (arun (cvRule dec) f s₀ ev t) (ev t) i with
        ⟨a, b, -⟩ | ⟨-, a, b, -, c⟩ | ⟨c, y, a, b, -, d⟩ | ⟨y, a, b, -, d⟩
      · rw [cvEff_congr b a]; exact ih
      · rw [cvEff_pend c]; exact (h.run hdec t (by omega)).no2 hdec a
      · rw [cvEff_move d, b]; rwa [cvEff_pend a] at ih
      · rw [cvEff_idle d, b]; rwa [cvEff_move a] at ih
  intro t ht
  have hbt : b ≤ t := by omega
  clear ht
  induction t, hbt using Nat.le_induction with
  | base => have := h1 b hab; rwa [cvEff_move hb'] at this
  | succ t ht ih =>
    change ((arun (cvRule dec) f s₀ ev t).next (cvRule dec) f (ev t)).col i ≠ _
    rcases next_robot (cvRule dec) f (arun (cvRule dec) f s₀ ev t) (ev t) i with
      ⟨a, b, -⟩ | ⟨-, a, b, -, c⟩ | ⟨c, y, a, b, -, d⟩ | ⟨y, a, b, -, d⟩
    · rw [a]; exact ih
    · rw [b]; exact ih
    · have := h1 t (by omega); rw [cvEff_pend a] at this; rw [b]; exact this
    · rw [b]; exact ih

theorem cvM.nine {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P}
    {s : ASt n CvCol} (h : cvM dec f p₀ s) {i : Fin n}
    (h1 : 7 ≤ cvLv (s.col i)) (h2 : ¬ cvCor p₀ i → 8 ≤ cvLv (s.col i)) : s.col i = cvB := by
  obtain ⟨p, D, M⟩ := h
  rcases (M.flag i).1 with ⟨k, hk⟩ | ⟨-, h7, -, h3⟩ | hk
  · rw [hk, cvLv_Z] at h1; omega
  · by_cases hC : cvCor p₀ i
    · have := h3 hC; omega
    · have := h2 hC; omega
  · exact hk

/-- **The main part ends after 14 epochs.** -/
theorem cvM.reach {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P} {s₀ : ASt n CvCol} {ev : ℕ → Ev n P}
    (hdec : cvDense dec) {S U : ℕ} (h : cvM dec f p₀ (arun (cvRule dec) f s₀ ev S))
    (hE : AEpochs (arun (cvRule dec) f s₀ ev) ev 14 S U) (i : Fin n) :
    (arun (cvRule dec) f s₀ ev U).col i = cvB := by
  set L : ℕ → Fin n → ℕ := fun t i => cvLv ((arun (cvRule dec) f s₀ ev t).col i) with hL
  have hm : ∀ {a t : ℕ}, S ≤ a → a ≤ t → ∀ j, L a j ≤ L t j := fun ha hat j =>
    ((h.run hdec _ ha).mono_run hdec j _ hat).1
  obtain ⟨u1, e1, u2, e2, u3, e3, u4, e4, u5, e5, u6, e6, u7, e7, u8, e8, u9, e9, u10, e10,
    u11, e11, u12, e12, u13, e13, u14, e14, e15⟩ := hE
  have o15 : u14 ≤ U := e15
  have o1 := e1.1; have o2 := e2.1; have o3 := e3.1; have o4 := e4.1; have o5 := e5.1
  have o6 := e6.1; have o7 := e7.1; have o8 := e8.1; have o9 := e9.1; have o10 := e10.1
  have o11 := e11.1; have o12 := e12.1; have o13 := e13.1; have o14 := e14.1
  have hr := fun {t} (ht : S ≤ t) => h.run hdec t ht
  have a1 := h.gone2 hdec e1
  have a2 : ∀ j, 1 ≤ L u2 j := fun j => (hr (by omega)).stage hdec e2 j 1 fun t ht hlt =>
    ⟨Or.inl ⟨by omega, Or.inr fun k => a1 k t (by omega)⟩, by omega⟩
  have b2 : ∀ t, u2 ≤ t → ∀ j, 1 ≤ L t j := fun t ht j => (a2 j).trans (hm (by omega) ht j)
  have a3 : ∀ j, cvCor p₀ j → 2 ≤ L u3 j := fun j hj =>
    (hr (by omega)).stage hdec e3 j 2 fun t ht hlt => by
      have := b2 t (by omega) j
      exact ⟨Or.inr (Or.inl ⟨hj, Or.inl (by simp only [hL] at *; omega)⟩),
        by simp only [hL] at *; omega⟩
  have b3 : ∀ t, u3 ≤ t → ∀ j, cvCor p₀ j → 2 ≤ L t j :=
    fun t ht j hj => (a3 j hj).trans (hm (by omega) ht j)
  have a4 : ∀ j, 2 ≤ L u4 j := fun j => by
    by_cases hj : cvCor p₀ j
    · exact b3 _ o4 j hj
    · exact (hr (by omega)).stage hdec e4 j 2 fun t ht hlt => by
        have := b2 t (by omega) j
        exact ⟨Or.inr (Or.inr ⟨hj, Or.inl ⟨by simp only [hL] at *; omega,
          fun k => ⟨b2 t (by omega) k, b3 t (by omega) k⟩⟩⟩), by simp only [hL] at *; omega⟩
  have b4 : ∀ t, u4 ≤ t → ∀ j, 2 ≤ L t j := fun t ht j => (a4 j).trans (hm (by omega) ht j)
  have a5 : ∀ j, cvCor p₀ j → 3 ≤ L u5 j := fun j hj =>
    (hr (by omega)).stage hdec e5 j 3 fun t ht hlt => by
      have := b4 t (by omega) j
      exact ⟨Or.inr (Or.inl ⟨hj, Or.inr (Or.inl ⟨by simp only [hL] at *; omega,
        b4 t (by omega)⟩)⟩), by simp only [hL] at *; omega⟩
  have b5 : ∀ t, u5 ≤ t → ∀ j, cvCor p₀ j → 3 ≤ L t j :=
    fun t ht j hj => (a5 j hj).trans (hm (by omega) ht j)
  have a6 : ∀ j, ¬ cvCor p₀ j → 3 ≤ L u6 j := fun j hj =>
    (hr (by omega)).stage hdec e6 j 3 fun t ht hlt => by
      have := b4 t (by omega) j
      exact ⟨Or.inr (Or.inr ⟨hj, Or.inr (Or.inl ⟨by simp only [hL] at *; omega,
        fun k => ⟨b4 t (by omega) k, b5 t (by omega) k⟩⟩)⟩), by simp only [hL] at *; omega⟩
  have b6 : ∀ t, u6 ≤ t → ∀ j, ¬ cvCor p₀ j → 3 ≤ L t j :=
    fun t ht j hj => (a6 j hj).trans (hm (by omega) ht j)
  have a7 : ∀ j, cvCor p₀ j → 4 ≤ L u7 j := fun j hj =>
    (hr (by omega)).stage hdec e7 j 4 fun t ht hlt => by
      have := b5 t (by omega) j hj
      exact ⟨Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inl ⟨by simp only [hL] at *; omega,
        b6 t (by omega)⟩))⟩), by simp only [hL] at *; omega⟩
  have b7 : ∀ t, u7 ≤ t → ∀ j, cvCor p₀ j → 4 ≤ L t j :=
    fun t ht j hj => (a7 j hj).trans (hm (by omega) ht j)
  have a8 : ∀ j, ¬ cvCor p₀ j → 4 ≤ L u8 j := fun j hj =>
    (hr (by omega)).stage hdec e8 j 4 fun t ht hlt => by
      have := b6 t (by omega) j hj
      exact ⟨Or.inr (Or.inr ⟨hj, Or.inr (Or.inr (Or.inl ⟨by simp only [hL] at *; omega,
        b7 t (by omega)⟩))⟩), by simp only [hL] at *; omega⟩
  have b8 : ∀ t, u8 ≤ t → ∀ j, ¬ cvCor p₀ j → 4 ≤ L t j :=
    fun t ht j hj => (a8 j hj).trans (hm (by omega) ht j)
  have a9 : ∀ j, ¬ cvCor p₀ j → 5 ≤ L u9 j := fun j hj =>
    (hr (by omega)).stage hdec e9 j 5 fun t ht hlt => by
      have := b8 t (by omega) j hj
      exact ⟨Or.inr (Or.inr ⟨hj, Or.inr (Or.inr (Or.inr (Or.inl
        (by simp only [hL] at *; omega))))⟩), by simp only [hL] at *; omega⟩
  have b9 : ∀ t, u9 ≤ t → ∀ j, ¬ cvCor p₀ j → 5 ≤ L t j :=
    fun t ht j hj => (a9 j hj).trans (hm (by omega) ht j)
  have a10 : ∀ j, cvCor p₀ j → 5 ≤ L u10 j := fun j hj =>
    (hr (by omega)).stage hdec e10 j 5 fun t ht hlt => by
      have := b7 t (by omega) j hj
      exact ⟨Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [hL] at *; omega,
        b9 t (by omega)⟩)))⟩), by simp only [hL] at *; omega⟩
  have b10 : ∀ t, u10 ≤ t → ∀ j, cvCor p₀ j → 5 ≤ L t j :=
    fun t ht j hj => (a10 j hj).trans (hm (by omega) ht j)
  have a11 : ∀ j, ¬ cvCor p₀ j → 6 ≤ L u11 j := fun j hj =>
    (hr (by omega)).stage hdec e11 j 6 fun t ht hlt => by
      have := b9 t (by omega) j hj
      exact ⟨Or.inr (Or.inr ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp only [hL] at *; omega, b10 t (by omega)⟩))))⟩), by simp only [hL] at *; omega⟩
  have b11 : ∀ t, u11 ≤ t → ∀ j, ¬ cvCor p₀ j → 6 ≤ L t j :=
    fun t ht j hj => (a11 j hj).trans (hm (by omega) ht j)
  have a12 : ∀ j, ¬ cvCor p₀ j → 7 ≤ L u12 j := fun j hj =>
    (hr (by omega)).stage hdec e12 j 7 fun t ht hlt => by
      have := b11 t (by omega) j hj
      exact ⟨Or.inr (Or.inr ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simp only [hL] at *; omega))))))⟩), by simp only [hL] at *; omega⟩
  have b12 : ∀ t, u12 ≤ t → ∀ j, ¬ cvCor p₀ j → 7 ≤ L t j :=
    fun t ht j hj => (a12 j hj).trans (hm (by omega) ht j)
  have a13 : ∀ j, cvCor p₀ j → 6 ≤ L u13 j := fun j hj =>
    (hr (by omega)).stage hdec e13 j 6 fun t ht hlt => by
      have := b10 t (by omega) j hj
      exact ⟨Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp only [hL] at *; omega, b12 t (by omega)⟩))))⟩), by simp only [hL] at *; omega⟩
  have b13 : ∀ t, u13 ≤ t → ∀ j, 6 ≤ L t j ∧ (¬ cvCor p₀ j → 7 ≤ L t j) := by
    intro t ht j
    refine ⟨?_, b12 t (by omega) j⟩
    by_cases hj : cvCor p₀ j
    · exact (a13 j hj).trans (hm (by omega) ht j)
    · have := b12 t (by omega) j hj; omega
  have hU := hr (t := U) (by omega)
  by_cases hj : cvCor p₀ i
  · refine hU.nine (le_trans ((hr (by omega)).stage hdec e14 i 7 fun t ht hlt => ?_)
      (hm (by omega) e15 i)) (fun a => absurd hj a)
    have := (b13 t (by omega) i).1
    exact ⟨Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by simp only [hL] at *; omega, b13 t (by omega)⟩))))⟩), by simp only [hL] at *; omega⟩
  · have h8 : 8 ≤ L U i := le_trans ((hr (by omega)).stage hdec e14 i 8 fun t ht hlt => by
      have := (b13 t (by omega) i).2 hj
      exact ⟨Or.inr (Or.inr ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by simp only [hL] at *; omega, b13 t (by omega)⟩)))))⟩), by simp only [hL] at *; omega⟩)
      (hm (by omega) e15 i)
    exact hU.nine ((by omega : 7 ≤ 8).trans h8) fun _ => h8

/-- **The end of the main part.** -/
theorem cvM.exit {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P}
    {s : ASt n CvCol} (h : cvM dec f p₀ s) {i : Fin n} (hi : s.col i = cvB)
    (hs : ∀ j, SeesOpaque s.pos i j → s.col j = cvB) : Quiet cvB s ∧ Convex n s.pos := by
  obtain ⟨p, D, M⟩ := h
  have J := M.all.J
  have h9 := J.j9 i (by have := J.le i; simp only [hi, cvLv_B] at this; exact this)
  have h2 : ∀ j, 2 ≤ cvLv (s.col j) := fun j => by have := (h9 j).1; omega
  have h3 : ∀ j, ¬ cvCor p₀ j → 3 ≤ cvLv (cvEff s j) := fun j hj => by
    have := (h9 j).1; have := J.le j; omega
  have hq : s.pos = cvFin p₀ p D := funext fun j => M.all.q_fin (h2 j) (h9 j).2
  have hF := M.all.fin_cor h2 h3
  rw [← hq] at hF
  have hall : ∀ j, s.col j = cvB := by
    intro j
    by_cases hj : j = i
    · rw [hj]; exact hi
    · exact hs j fun l hl hl' h => (hF l).not_mem hl.symm hl'.symm h
  refine ⟨fun j => ⟨hall j, ?_⟩, cv_convex hF⟩
  cases hj : s.ph j with
  | idle => exact Or.inl rfl
  | pend c y =>
    refine Or.inr (Or.inl ?_)
    obtain ⟨a1, a2, a3⟩ := M.pend j c y hj
    rw [hall j, cvLv_B] at a1 a3
    have hc9 : cvLv c = 9 := by have := cvLv_le c; omega
    have hc : c = cvB := by
      have := (M.flag j).2
      rw [cvEff_pend hj] at this
      rcases this with ⟨k, hk⟩ | ⟨-, h7, -⟩ | hk
      · rw [hk, cvLv_Z] at hc9; omega
      · omega
      · exact hk
    rw [a2, a1, hc9, hc]
  | move y =>
    refine Or.inr (Or.inr ?_)
    have h1 := M.move j y hj
    have h2 := M.all.Q j
    simp only [hall j, cvLv_B] at h1 h2
    have : cvTg p₀ p D j (9 - 1) = cvTg p₀ p D j 9 := by
      by_cases hC : cvCor p₀ j
      · rw [cvTg_c hC (by omega), cvTg_c hC (by omega)]
      · rw [cvTg_n6 hC (by omega), cvTg_n6 hC (by omega)]
    rw [this, segment_same, Set.mem_singleton_iff] at h2
    rw [h1, h2]

/-! ## The start from a line -/

theorem cvSim.inner {φ : P ≃ₗ[ℝ] P} {c : ℝ} (h : cvSim φ c) (u v : P) :
    inner ℝ (φ u) (φ v) = c ^ 2 * inner ℝ u v := by
  have h1 := norm_add_sq_real (φ u) (φ v)
  have h2 := norm_add_sq_real u v
  rw [← map_add, h.norm, h.norm, h.norm, mul_pow, mul_pow, mul_pow, h2] at h1
  linarith

theorem cv_perp {u v : P} (hu : u ≠ 0) (hv : v ≠ 0) (h : inner ℝ u v = 0) : cvX u v ≠ 0 := by
  intro h'
  apply hv
  rw [cv_inner] at h
  unfold cvX at h'
  have hn : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    rw [← cv_norm_sq]; have := norm_pos_iff.mpr hu; positivity
  refine cv_ext ?_ ?_
  · have : (u 0 ^ 2 + u 1 ^ 2) * v 0 = 0 := by linear_combination u 0 * h - u 1 * h'
    simpa [hn.ne'] using this
  · have : (u 0 ^ 2 + u 1 ^ 2) * v 1 = 0 := by linear_combination u 1 * h + u 0 * h'
    simpa [hn.ne'] using this

theorem cv_perp_exists (w : P) : ∃ d : P, d ≠ 0 ∧ inner ℝ w d = 0 := by
  by_cases hw : w = 0
  · refine ⟨WithLp.toLp 2 ![1, 0], fun h => ?_, by rw [hw, inner_zero_left]⟩
    have := congrFun (congrArg WithLp.ofLp h) 0; simp at this
  · refine ⟨WithLp.toLp 2 ![-(w 1), w 0], fun h => hw (cv_ext ?_ ?_), ?_⟩
    · have := congrFun (congrArg WithLp.ofLp h) 1; simpa using this
    · have := congrFun (congrArg WithLp.ofLp h) 0; simpa using this
    · rw [cv_inner]; simp; ring

/-- The team is on a line with the direction `u` and the ends `a` and `b`. -/
structure cvLn {n : ℕ} (p₀ : Fin n → P) (u : P) (a b : Fin n) : Prop where
  inj : Function.Injective p₀
  u0 : u ≠ 0
  par : ∀ i j, cvX u (p₀ i - p₀ j) = 0
  lo : ∀ j, j ≠ a → inner ℝ u (p₀ a) < inner ℝ u (p₀ j)
  hi : ∀ j, j ≠ b → inner ℝ u (p₀ j) < inner ℝ u (p₀ b)
  mid : ∃ m, m ≠ a ∧ m ≠ b

theorem cvLn.symm {n : ℕ} {p₀ : Fin n → P} {u : P} {a b : Fin n} (h : cvLn p₀ u a b) :
    cvLn p₀ (-u) b a := by
  refine ⟨h.inj, neg_ne_zero.mpr h.u0, fun i j => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [cvX_neg_left, h.par, neg_zero]
  · rw [inner_neg_left, inner_neg_left]; exact neg_lt_neg (h.hi j hj)
  · rw [inner_neg_left, inner_neg_left]; exact neg_lt_neg (h.lo j hj)
  · obtain ⟨m, h1, h2⟩ := h.mid; exact ⟨m, h2, h1⟩

theorem cvLn.ab {n : ℕ} {p₀ : Fin n → P} {u : P} {a b : Fin n} (h : cvLn p₀ u a b) : a ≠ b := by
  rintro rfl
  obtain ⟨m, h1, -⟩ := h.mid
  exact lt_asymm (h.lo m h1) (h.hi m h1)

theorem cvLn_exists {n : ℕ} (hn : 3 ≤ n) {p₀ : Fin n → P} (hi : Function.Injective p₀)
    (hb : ¬ cvBase p₀) : ∃ u a b, cvLn p₀ u a b := by
  have h0 : ∀ i j k, cvD p₀ i j k = 0 := by
    intro i j k; by_contra h; exact hb ⟨hi, i, j, k, h⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by simp [i₀, i₁]
  set u := p₀ i₁ - p₀ i₀ with hu
  have hu0 : u ≠ 0 := sub_ne_zero.mpr fun h => hne (hi h)
  have hp : ∀ i, cvX u (p₀ i - p₀ i₀) = 0 := fun i => h0 i₀ i₁ i
  have hpar : ∀ i j, cvX u (p₀ i - p₀ j) = 0 := fun i j => by
    rw [← sub_sub_sub_cancel_right _ _ (p₀ i₀), cvX_sub_right, hp, hp, sub_zero]
  have hX : ∀ i j, inner ℝ u (p₀ i) = inner ℝ u (p₀ j) → i = j := by
    intro i j h
    by_contra hij
    exact cv_perp hu0 (sub_ne_zero.mpr fun h => hij (hi h))
      (by rw [inner_sub_right, h, sub_self]) (hpar i j)
  have hne' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image _ (fun i => inner ℝ u (p₀ i)) hne'
  obtain ⟨b, -, hb'⟩ := Finset.exists_max_image _ (fun i => inner ℝ u (p₀ i)) hne'
  refine ⟨u, a, b, hi, hu0, hpar, fun j hj => lt_of_le_of_ne (ha j (Finset.mem_univ _))
    fun h => hj (hX _ _ h).symm, fun j hj => lt_of_le_of_ne (hb' j (Finset.mem_univ _))
    fun h => hj (hX _ _ h), ?_⟩
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin n)).card ≤ ({a, b} : Finset (Fin n)).card :=
    Finset.card_le_card fun m _ => by
      by_cases hm : m = a
      · simp [hm]
      · simp [h m hm]
  have h2 := Finset.card_le_two (a := a) (b := b)
  simp at this
  omega

/-- The place where the robot `i` is at rest in the colour `k`. -/
noncomputable def cvT {n : ℕ}
    (p₀ p₁ : Fin n → P) (i : Fin n) (k : Fin 6) : P := if k = 0 ∨ k = 3 then p₀ i else p₁ i

/-- The place from which the robot `i` comes in the colour `k`. -/
noncomputable def cvO {n : ℕ} (p₀ p₁ : Fin n → P) (i : Fin n) (k : Fin 6) : P :=
  if k = 0 ∨ k = 3 ∨ k = 1 ∨ k = 4 then p₀ i else p₁ i

/-- The next colour of a robot is `k'`. -/
def cvNx (k k' : Fin 6) : Prop :=
  k' = k ∨ (k = 0 ∧ k' = 1) ∨ (k = 0 ∧ k' = 3) ∨ (k = 1 ∧ k' = 2) ∨ (k = 3 ∧ k' = 4) ∨
    (k = 4 ∧ k' = 5)

/-- **The invariant of the start from a line.** The robots move from `p₀` to `p₁`. -/
structure cvLI {n : ℕ} (p₀ p₁ : Fin n → P) (u : P) (a b : Fin n) (s : ASt n CvCol) : Prop where
  ln : cvLn p₀ u a b
  cz : ∀ i, ∃ k k', s.col i = cvZ k ∧ cvEff s i = cvZ k' ∧ cvNx k k'
  re : ∀ i k, s.col i = cvZ k ∨ cvEff s i = cvZ k → i = a ∨ i = b → k = 0 ∨ k = 1 ∨ k = 2
  rm : ∀ i k, s.col i = cvZ k ∨ cvEff s i = cvZ k → i ≠ a → i ≠ b →
    k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 5
  ge : ∀ i k, cvEff s i = cvZ k → i = a ∨ i = b → k ≠ 0 →
    inner ℝ u (p₁ i - p₀ i) = 0 ∧ p₁ i ≠ p₀ i
  gm : ∀ i k, cvEff s i = cvZ k → i ≠ a → i ≠ b → k = 4 ∨ k = 5 →
    s.col a = cvZ 2 ∧ s.col b = cvZ 2 ∧ ((∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ i) → p₁ i = p₀ i) ∧
    ((∀ j, j = a ∨ j = b ∨ j = i) → cvD p₁ i a b ≠ 0 ∧
      (p₁ i = p₀ i ∨ cvX (p₁ a - p₀ i) (p₁ b - p₀ i) = 0))
  pos : ∀ i k, s.col i = cvZ k → s.pos i ∈ segment ℝ (cvO p₀ p₁ i k) (cvT p₀ p₁ i k)
  idle : ∀ i k, s.ph i = .idle → s.col i = cvZ k → s.pos i = cvT p₀ p₁ i k
  pend : ∀ i c y k k', s.ph i = .pend c y → s.col i = cvZ k → c = cvZ k' →
    s.pos i = cvT p₀ p₁ i k ∧ y = cvT p₀ p₁ i k'
  move : ∀ i y k, s.ph i = .move y → s.col i = cvZ k → y = cvT p₀ p₁ i k

theorem cvZ_inj {k k' : Fin 6} (h : cvZ k = cvZ k') : k = k' := by
  have := congrArg (fun c : CvCol => c.2.2) h; exact this

theorem cvD_swap3 {n : ℕ}
    {p : Fin n → P} {i j k : Fin n} (h : cvD p i j k ≠ 0) : cvD p i k j ≠ 0 := by
  rw [cvD_swap]; exact neg_ne_zero.mpr h

theorem cvLI.symm {n : ℕ} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) : cvLI p₀ p₁ (-u) b a s := by
  refine ⟨h.ln.symm, h.cz, fun i k h1 h2 => h.re i k h1 h2.symm, fun i k h1 h2 h3 => h.rm i k h1 h3 h2,
    fun i k h1 h2 h3 => ?_, fun i k h1 h2 h3 h4 => ?_, h.pos, h.idle, h.pend, h.move⟩
  · obtain ⟨x, y⟩ := h.ge i k h1 h2.symm h3
    exact ⟨by rw [inner_neg_left, x, neg_zero], y⟩
  · obtain ⟨x1, x2, x3, x4⟩ := h.gm i k h1 h3 h2 h4
    refine ⟨x2, x1, fun ⟨j, y1, y2, y3⟩ => x3 ⟨j, y2, y1, y3⟩, fun hj => ?_⟩
    obtain ⟨z1, z2⟩ := x4 fun j => by rcases hj j with h | h | h <;> simp [h]
    exact ⟨cvD_swap3 z1, z2.imp_right fun h => by rw [cvX_swap, h, neg_zero]⟩

theorem cvLI.p0 {n : ℕ} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} {k : Fin 6} (hk : s.col i = cvZ k)
    (h0 : k = 0 ∨ k = 3) : s.pos i = p₀ i := by
  have := h.pos i k hk
  rcases h0 with rfl | rfl <;> simpa [cvO, cvT] using this

theorem cvLI.p1 {n : ℕ} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} {k : Fin 6} (hk : s.col i = cvZ k)
    (h0 : k = 2 ∨ k = 5) : s.pos i = p₁ i := by
  have := h.pos i k hk
  rcases h0 with rfl | rfl <;> simpa [cvO, cvT] using this

theorem cvLI.seg {n : ℕ} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) (i : Fin n) :
    ∃ r : ℝ, s.pos i = p₀ i + r • (p₁ i - p₀ i) := by
  obtain ⟨k, k', hk, -⟩ := h.cz i
  have := h.pos i k hk
  unfold cvO cvT at this
  split_ifs at this with h1 h2 h2
  · rw [segment_same, Set.mem_singleton_iff] at this; exact ⟨0, by rw [this]; simp⟩
  · rw [segment_eq_image'] at this
    obtain ⟨r, -, h⟩ := this; exact ⟨r, h.symm⟩
  · exact absurd (h2.elim Or.inl fun h => Or.inr (Or.inl h)) h1
  · rw [segment_same, Set.mem_singleton_iff] at this; exact ⟨1, by rw [this]; module⟩

/-- An end keeps its place along the line. -/
theorem cvLI.x_end {n : ℕ} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} (hi : i = a ∨ i = b) :
    inner ℝ u (s.pos i) = inner ℝ u (p₀ i) := by
  obtain ⟨k, k', hk, hk', hn⟩ := h.cz i
  by_cases h0 : k = 0
  · rw [h.p0 hk (Or.inl h0)]
  · have : k' ≠ 0 := by
      have := h.re i k (Or.inl hk) hi
      revert h0 hn this; unfold cvNx; clear hk hk'; revert k k'; decide
    obtain ⟨r, hr⟩ := h.seg i
    rw [hr, inner_add_right, inner_smul_right, (h.ge i k' hk' hi this).1, mul_zero, add_zero]

/-- A middle robot is at its first place, or it is the only one. -/
theorem cvLI.mid0 {n : ℕ} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} (h1 : i ≠ a) (h2 : i ≠ b)
    (h3 : (∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ i) ∨ s.col a ≠ cvZ 2) : s.pos i = p₀ i := by
  obtain ⟨k, k', hk, hk', hn⟩ := h.cz i
  by_cases h0 : k = 0 ∨ k = 3
  · exact h.p0 hk h0
  · have : k' = 4 ∨ k' = 5 := by
      have := h.rm i k (Or.inl hk) h1 h2
      revert h0 hn this; unfold cvNx; clear hk hk'; revert k k'; decide
    obtain ⟨x1, -, x3, -⟩ := h.gm i k' hk' h1 h2 this
    obtain ⟨r, hr⟩ := h.seg i
    rcases h3 with h3 | h3
    · rw [hr, x3 h3]; simp
    · exact absurd x1 h3

/-- An end that has arrived is off the line. -/
theorem cvLI.off {n : ℕ} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} (hi : i = a ∨ i = b)
    (hk : s.col i = cvZ 2) (j : Fin n) : cvX u (s.pos i - p₀ j) ≠ 0 := by
  obtain ⟨k, k', hk1, hk', hn⟩ := h.cz i
  obtain rfl := cvZ_inj (hk1.symm.trans hk)
  obtain rfl : k' = 2 := by revert hn; unfold cvNx; clear hk'; revert k'; decide
  obtain ⟨x, y⟩ := h.ge i 2 hk' hi (by decide)
  rw [h.p1 hk (Or.inl rfl), ← sub_add_sub_cancel _ (p₀ i), cvX_add_right, h.ln.par, add_zero]
  exact cv_perp h.ln.u0 (sub_ne_zero.mpr y) x

theorem cv_open_eq {x y z : P} (h : z ∈ openSegment ℝ x y) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = x + t • (y - x) := by
  rw [openSegment_eq_image'] at h
  obtain ⟨t, ⟨h0, h1⟩, h⟩ := h
  exact ⟨t, h0, h1, h.symm⟩

/-- **An end that has arrived sees all middle robots.** -/
theorem cvLI.sees_a {n : ℕ} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) (ha : s.col a = cvZ 2) {m : Fin n} (h1 : m ≠ a)
    (h2 : m ≠ b) : SeesOpaque s.pos a m := by
  intro l hla hlm hl
  by_cases hlb : l = b
  · subst hlb
    by_cases hm : s.pos m = p₀ m
    · obtain ⟨t, t0, t1, ht⟩ := cv_open_eq hl
      have := congrArg (inner ℝ u) ht
      rw [inner_add_right, inner_smul_right, inner_sub_right, h.x_end (Or.inr rfl),
        h.x_end (Or.inl rfl), hm] at this
      have a1 := h.ln.lo m h1
      have a2 := h.ln.hi m h2
      nlinarith
    · have hlone : ¬ ∃ j, j ≠ a ∧ j ≠ l ∧ j ≠ m := fun hj => hm (h.mid0 h1 h2 (Or.inl hj))
      push Not at hlone
      obtain ⟨k, k', hk, hk', hn⟩ := h.cz m
      have h45 : k' = 4 ∨ k' = 5 := by
        have h0 : ¬ (k = 0 ∨ k = 3) := fun h0 => hm (h.p0 hk h0)
        have := h.rm m k (Or.inl hk) h1 h2
        revert h0 hn this; unfold cvNx; clear hk hk'; revert k k'; decide
      obtain ⟨-, x2, -, x4⟩ := h.gm m k' hk' h1 h2 h45
      obtain ⟨z1, z2⟩ := x4 fun j => by
        by_cases q1 : j = a
        · exact Or.inl q1
        by_cases q2 : j = l
        · exact Or.inr (Or.inl q2)
        · exact Or.inr (Or.inr (hlone j q1 q2))
      obtain ⟨r, hr⟩ := h.seg m
      have hr0 : r ≠ 0 := by rintro rfl; exact hm (by rw [hr]; simp)
      have z3 := z2.resolve_left fun e => hm (by rw [hr, e]; simp)
      have h0 := cv_open_D hl
      rw [← cvD_rot, ← cvD_rot] at h0
      apply z1
      unfold cvD at h0 ⊢
      rw [h.p1 ha (Or.inl rfl), h.p1 x2 (Or.inl rfl), hr] at h0
      have e1 : cvX (p₁ a - p₀ m) (p₁ l - p₁ m) - cvX (p₁ m - p₀ m) (p₁ l - p₀ m) =
          cvX (p₁ a - p₁ m) (p₁ l - p₁ m) := by
        simp only [cvX, PiLp.sub_apply]; ring
      have e2 : r * cvX (p₁ a - p₁ m) (p₁ l - p₁ m) = 0 := by
        simp only [cvX, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 z3 ⊢
        first
          | linear_combination h0 - (1 - r) * z3
          | linear_combination -h0 - (1 - r) * z3
      exact (mul_eq_zero.mp e2).resolve_left hr0
  · have q1 : s.pos l = p₀ l := h.mid0 hla hlb (Or.inl ⟨m, h1, h2, Ne.symm hlm⟩)
    have q2 : s.pos m = p₀ m := h.mid0 h1 h2 (Or.inl ⟨l, hla, hlb, hlm⟩)
    obtain ⟨t, t0, t1, ht⟩ := cv_open_eq hl
    rw [q1, q2] at ht
    have := h.off (Or.inl rfl) ha m
    apply this
    have e : (1 - t) • (s.pos a - p₀ m) = p₀ l - p₀ m := by rw [ht]; module
    have e' := congrArg (cvX u) e
    rw [cvX_smul_right, h.ln.par] at e'
    exact (mul_eq_zero.mp e').resolve_left (by linarith)

/-- **A *Look* keeps the invariant**, if its answer is right. -/
theorem cvLI.look_core {n : ℕ} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} (hi : s.ph i = .idle) {k k' : Fin 6}
    (hk : s.col i = cvZ k) (hn : cvNx k k') {y : P} {p₁' : Fin n → P}
    (hp : ∀ j, j ≠ i → p₁' j = p₁ j) (hpi : k = 0 ∨ k = 3 ∨ p₁' i = p₁ i)
    (hre : i = a ∨ i = b → k' = 0 ∨ k' = 1 ∨ k' = 2)
    (hrm : i ≠ a → i ≠ b → k' = 0 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5)
    (hge : i = a ∨ i = b → k' ≠ 0 → inner ℝ u (p₁' i - p₀ i) = 0 ∧ p₁' i ≠ p₀ i)
    (hgm : i ≠ a → i ≠ b → k' = 4 ∨ k' = 5 →
      s.col a = cvZ 2 ∧ s.col b = cvZ 2 ∧ ((∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ i) → p₁' i = p₀ i) ∧
      ((∀ j, j = a ∨ j = b ∨ j = i) → cvD p₁' i a b ≠ 0 ∧
        (p₁' i = p₀ i ∨ cvX (p₁' a - p₀ i) (p₁' b - p₀ i) = 0)))
    (hy : y = cvT p₀ p₁' i k') :
    cvLI p₀ p₁' u a b ⟨s.pos, s.col, Function.update s.ph i (.pend (cvZ k') y)⟩ := by
  have e1 : cvEff ⟨s.pos, s.col, Function.update s.ph i (.pend (cvZ k') y)⟩ i = cvZ k' :=
    cvEff_pend (y := y) (by simp)
  have e2 : ∀ j, j ≠ i → cvEff ⟨s.pos, s.col, Function.update s.ph i (.pend (cvZ k') y)⟩ j =
      cvEff s j := fun j hj => cvEff_congr (by simp [hj]) rfl
  have hT : ∀ j l, s.col j = cvZ l → cvT p₀ p₁' j l = cvT p₀ p₁ j l ∧
      cvO p₀ p₁' j l = cvO p₀ p₁ j l := by
    intro j l hl
    by_cases hj : j = i
    · subst hj
      obtain rfl := cvZ_inj (hl.symm.trans hk)
      rcases hpi with rfl | rfl | hpi
      · simp [cvT, cvO]
      · simp [cvT, cvO]
      · simp [cvT, cvO, hpi]
    · simp [cvT, cvO, hp j hj]
  refine ⟨h.ln, fun j => ?_, fun j l hl => ?_, fun j l hl => ?_, fun j l hl hj hl0 => ?_,
    fun j l hl h1 h2 h3 => ?_, fun j l hl => ?_, fun j l hj hl => ?_, fun j c x l l' hj hl hc => ?_,
    fun j x l hj hl => ?_⟩
  · by_cases hj : j = i
    · subst hj; exact ⟨k, k', hk, e1, hn⟩
    · rw [e2 j hj]; exact h.cz j
  · by_cases hj : j = i
    · subst hj; rw [e1] at hl
      rcases hl with hl | hl
      · exact h.re j l (Or.inl hl)
      · rw [← cvZ_inj hl]; exact hre
    · rw [e2 j hj] at hl; exact h.re j l hl
  · by_cases hj : j = i
    · subst hj; rw [e1] at hl
      rcases hl with hl | hl
      · exact h.rm j l (Or.inl hl)
      · rw [← cvZ_inj hl]; exact hrm
    · rw [e2 j hj] at hl; exact h.rm j l hl
  · by_cases h' : j = i
    · subst h'; rw [e1] at hl; exact hge hj (by rw [cvZ_inj hl]; exact hl0)
    · rw [e2 j h'] at hl; rw [hp j h']; exact h.ge j l hl hj hl0
  · by_cases h' : j = i
    · subst h'; rw [e1] at hl; exact hgm h1 h2 (by rw [cvZ_inj hl]; exact h3)
    · rw [e2 j h'] at hl
      obtain ⟨x1, x2, x3, x4⟩ := h.gm j l hl h1 h2 h3
      have pa : p₁' a = p₁ a := by
        by_cases q : a = i
        · subst q
          obtain rfl := cvZ_inj (x1.symm.trans hk)
          exact (hpi.resolve_left (by decide)).resolve_left (by decide)
        · exact hp a q
      have pb : p₁' b = p₁ b := by
        by_cases q : b = i
        · subst q
          obtain rfl := cvZ_inj (x2.symm.trans hk)
          exact (hpi.resolve_left (by decide)).resolve_left (by decide)
        · exact hp b q
      refine ⟨x1, x2, fun x => by rw [hp j h']; exact x3 x, fun x => ?_⟩
      have := x4 x
      unfold cvD at this ⊢
      rw [pa, pb, hp j h']; exact this
  · rw [(hT j l hl).1, (hT j l hl).2]; exact h.pos j l hl
  · have h' : j ≠ i := by rintro rfl; simp at hj
    rw [(hT j l hl).1]; exact h.idle j l (by simpa [h'] using hj) hl
  · by_cases h' : j = i
    · subst h'
      simp only [Function.update_self, APh.pend.injEq] at hj
      obtain ⟨hj, rfl⟩ := hj
      obtain rfl := cvZ_inj (hj.trans hc)
      exact ⟨by rw [(hT j l hl).1]; exact h.idle j l hi hl, hy⟩
    · have := h.pend j c x l l' (by simpa [h'] using hj) hl hc
      rw [(hT j l hl).1]
      simp only [cvT, hp j h'] at this ⊢; exact this
  · have h' : j ≠ i := by rintro rfl; simp at hj
    rw [(hT j l hl).1]; exact h.move j x l (by simpa [h'] using hj) hl

/-- The other events keep the invariant. -/
theorem cvLI.other {n : ℕ} {f : Fin n → Frame} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) (R : Rule CvCol) (ev : Ev n P)
    (hl : ∀ i, ev = .look i → s.ph i ≠ .idle) : cvLI p₀ p₁ u a b (s.next R f ev) := by
  classical
  cases ev with
  | idle => exact h
  | look i =>
    have : s.next R f (.look i) = s := by
      have := hl i rfl
      unfold ASt.next
      split <;> simp_all
    rw [this]; exact h
  | compute i =>
    cases hi : s.ph i with
    | idle => simpa [ASt.next, hi] using h
    | move y => simpa [ASt.next, hi] using h
    | pend c y =>
      have hs : s.next R f (.compute i) =
          ⟨s.pos, Function.update s.col i c, Function.update s.ph i (.move y)⟩ := by
        simp [ASt.next, hi]
      rw [hs]
      have ee : ∀ j, cvEff ⟨s.pos, Function.update s.col i c, Function.update s.ph i (.move y)⟩ j =
          cvEff s j := by
        intro j
        by_cases h' : j = i
        · subst h'; rw [cvEff_move (y := y) (by simp), cvEff_pend hi]; simp
        · exact cvEff_congr (by simp [h']) (by simp [h'])
      obtain ⟨k, k', hk, hk', hn⟩ := h.cz i
      have hc : c = cvZ k' := by rw [← hk', cvEff_pend hi]
      obtain ⟨a1, a2⟩ := h.pend i c y k k' hi hk hc
      have c2 : ∀ x, s.col x = cvZ 2 → Function.update s.col i c x = cvZ 2 := by
        intro x hx
        by_cases q : x = i
        · subst q
          obtain rfl := cvZ_inj (hx.symm.trans hk)
          rw [Function.update_self, hc]
          congr 1
          revert hn; unfold cvNx; clear hc hk' a2; revert k'; decide
        · simpa [q] using hx
      refine ⟨h.ln, fun j => ?_, fun j l hl => ?_, fun j l hl => ?_, fun j l hl => ?_,
        fun j l hl h1 h2 h3 => ?_, fun j l hl => ?_, fun j l hj hl => ?_,
        fun j c x l l' hj hl hc => ?_, fun j x l hj hl => ?_⟩
      · rw [ee]
        by_cases h' : j = i
        · subst h'; exact ⟨k', k', by simpa using hc, hk', Or.inl rfl⟩
        · simpa [h'] using h.cz j
      · rw [ee] at hl
        by_cases h' : j = i
        · subst h'
          exact h.re j l (Or.inr (hl.elim (fun x => by
            rw [cvEff_pend hi]; simpa using x) id))
        · exact h.re j l (by simpa [h'] using hl)
      · rw [ee] at hl
        by_cases h' : j = i
        · subst h'
          exact h.rm j l (Or.inr (hl.elim (fun x => by
            rw [cvEff_pend hi]; simpa using x) id))
        · exact h.rm j l (by simpa [h'] using hl)
      · rw [ee] at hl; exact h.ge j l hl
      · rw [ee] at hl
        obtain ⟨x1, x2, x3⟩ := h.gm j l hl h1 h2 h3
        exact ⟨c2 a x1, c2 b x2, x3⟩
      · by_cases h' : j = i
        · subst h'
          simp only [Function.update_self] at hl
          obtain rfl := cvZ_inj (hl.symm.trans hc)
          simp only [a1]
          rcases hn with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact right_mem_segment ℝ _ _
          all_goals simp [cvO, cvT, left_mem_segment]
        · exact h.pos j l (by simpa [h'] using hl)
      · have h' : j ≠ i := by rintro rfl; simp at hj
        exact h.idle j l (by simpa [h'] using hj) (by simpa [h'] using hl)
      · have h' : j ≠ i := by rintro rfl; simp at hj
        exact h.pend j c x l l' (by simpa [h'] using hj) (by simpa [h'] using hl) hc
      · by_cases h' : j = i
        · subst h'
          simp only [Function.update_self, APh.move.injEq] at hj hl
          obtain rfl := cvZ_inj (hl.symm.trans hc)
          rw [← hj, a2]
        · exact h.move j x l (by simpa [h'] using hj) (by simpa [h'] using hl)
  | progress i z =>
    cases hi : s.ph i with
    | idle => simpa [ASt.next, hi] using h
    | pend c y => simpa [ASt.next, hi] using h
    | move y =>
      by_cases hz : z ∈ segment ℝ (s.pos i) y
      swap
      · simpa [ASt.next, hi, hz] using h
      have hs : s.next R f (.progress i z) = ⟨Function.update s.pos i z, s.col, s.ph⟩ := by
        simp [ASt.next, hi, hz]
      rw [hs]
      refine ⟨h.ln, h.cz, h.re, h.rm, h.ge, h.gm, fun j l hl => ?_, fun j l hj hl => ?_,
        fun j c x l l' hj hl hc => ?_, h.move⟩
      · by_cases h' : j = i
        · subst h'
          simp only [Function.update_self]
          rw [h.move j y l hi hl] at hz
          exact (convex_segment _ _).segment_subset (h.pos j l hl) (right_mem_segment ℝ _ _) hz
        · simpa [h'] using h.pos j l hl
      · have h' : j ≠ i := by rintro rfl; simp [hi] at hj
        simpa [h'] using h.idle j l hj hl
      · have h' : j ≠ i := by rintro rfl; simp [hi] at hj
        simpa [h'] using h.pend j c x l l' hj hl hc
  | arrive i =>
    cases hi : s.ph i with
    | idle => simpa [ASt.next, hi] using h
    | pend c y => simpa [ASt.next, hi] using h
    | move y =>
      have hs : s.next R f (.arrive i) =
          ⟨Function.update s.pos i y, s.col, Function.update s.ph i .idle⟩ := by
        simp [ASt.next, hi]
      rw [hs]
      have ee : ∀ j, cvEff ⟨Function.update s.pos i y, s.col, Function.update s.ph i .idle⟩ j =
          cvEff s j := by
        intro j
        by_cases h' : j = i
        · subst h'; rw [cvEff_idle (by simp), cvEff_move hi]
        · exact cvEff_congr (by simp [h']) rfl
      refine ⟨h.ln, by simpa only [ee] using h.cz, by simpa only [ee] using h.re,
        by simpa only [ee] using h.rm, by simpa only [ee] using h.ge, by simpa only [ee] using h.gm,
        fun j l hl => ?_, fun j l hj hl => ?_, fun j c x l l' hj hl hc => ?_, fun j x l hj hl => ?_⟩
      · by_cases h' : j = i
        · subst h'; simp only [Function.update_self]; rw [h.move j y l hi hl]
          exact right_mem_segment ℝ _ _
        · simpa [h'] using h.pos j l hl
      · by_cases h' : j = i
        · subst h'; simpa using h.move j y l hi hl
        · simpa [h'] using h.idle j l (by simpa [h'] using hj) hl
      · have h' : j ≠ i := by rintro rfl; simp at hj
        simpa [h'] using h.pend j c x l l' (by simpa [h'] using hj) hl hc
      · have h' : j ≠ i := by rintro rfl; simp at hj
        exact h.move j x l (by simpa [h'] using hj) hl

/-- **The main part starts**, from any places that are at rest and not on one line. -/
theorem cvM_start {n : ℕ} {f : Fin n → Frame} {s : ASt n CvCol}
    {dec : ℝ → P} (hq : cvBase s.pos) (hS : cvStart s)
    (hz : ∀ i, ∃ k k', s.col i = cvZ k ∧ cvEff s i = cvZ k')
    (h1 : ∀ i c y, s.ph i = .pend c y → y = s.pos i) (h2 : ∀ i y, s.ph i = .move y → y = s.pos i) :
    cvM dec f s.pos s := by
  have l0 : ∀ i, cvLv (s.col i) = 0 := fun i => by
    obtain ⟨k, k', h, -⟩ := hz i; rw [h]; rfl
  have l1 : ∀ i, cvLv (cvEff s i) = 0 := fun i => by
    obtain ⟨k, k', -, h⟩ := hz i; rw [h]; rfl
  refine ⟨s.pos, fun i => ⟨i, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨⟨⟨hq, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, hS, ?_,
    ?_, ?_⟩⟩
  · intro i _ h; simp only [l1] at h; omega
  · intro i _; rfl
  · intro i _ h; simp only [l1] at h; omega
  · intro i j _ _ _ h; simp only [l1] at h; omega
  · constructor
    · intro i; simp only [l0, l1]; exact le_rfl
    · intro _ i _ _ _ _; simp only [l1]; omega
    · intro i _ h; simp only [l1] at h; omega
    · intro i _ h; simp only [l1] at h; omega
    · intro i _ h; simp only [l1] at h; omega
    · intro i _ h; simp only [l1] at h; omega
    · intro i _ _ h; simp only [l1] at h; omega
    · intro i _ h; simp only [l1] at h; omega
    · intro i _ _ h; simp only [l1] at h; omega
    · intro i h; simp only [l1] at h; omega
  · intro i; simp only [l0]; rw [cvTg_zero]; exact right_mem_segment ℝ _ _
  · intro i _ h; rw [l1] at h; omega
  · intro i
    obtain ⟨k, k', a, b⟩ := hz i
    exact ⟨Or.inl ⟨k, a⟩, Or.inl ⟨k', b⟩⟩
  · intro i _; rw [l0, cvTg_zero]
  · intro i c y h
    have : cvLv c = 0 := by have := l1 i; rwa [cvEff_pend h] at this
    rw [l0, this, cvTg_zero]; exact ⟨rfl, h1 i c y h, Or.inl rfl⟩
  · intro i y h; rw [l0, cvTg_zero]; exact h2 i y h

/-- When all middle robots have arrived, the main part has started. -/
theorem cvLI.start {n : ℕ} {f : Fin n → Frame} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    {dec : ℝ → P} (h : cvLI p₀ p₁ u a b s)
    (h5 : ∀ m, m ≠ a → m ≠ b → s.col m = cvZ 5) : cvM dec f s.pos s := by
  obtain ⟨m, m1, m2⟩ := h.ln.mid
  have hfin : ∀ k', cvNx 5 k' → k' = 5 := by unfold cvNx; decide
  have hfin2 : ∀ k', cvNx 2 k' → k' = 2 := by unfold cvNx; decide
  have e5 : ∀ m, m ≠ a → m ≠ b → cvEff s m = cvZ 5 := by
    intro m m1 m2
    obtain ⟨k, k', hk, hk', hn⟩ := h.cz m
    obtain rfl := cvZ_inj (hk.symm.trans (h5 m m1 m2))
    rw [hk', hfin k' hn]
  obtain ⟨ha, hb, hgm⟩ := h.gm m 5 (e5 m m1 m2) m1 m2 (Or.inr rfl)
  have hc : ∀ i, ∃ k, s.col i = cvZ k ∧ cvEff s i = cvZ k ∧ (k = 2 ∨ k = 5) := by
    intro i
    by_cases i1 : i = a ∨ i = b
    · have h2 : s.col i = cvZ 2 := by rcases i1 with rfl | rfl <;> assumption
      obtain ⟨k, k', hk, hk', hn⟩ := h.cz i
      obtain rfl := cvZ_inj (hk.symm.trans h2)
      exact ⟨2, h2, by rw [hk', hfin2 k' hn], Or.inl rfl⟩
    · push Not at i1
      exact ⟨5, h5 i i1.1 i1.2, e5 i i1.1 i1.2, Or.inr rfl⟩
  have hq1 : ∀ i, s.pos i = p₁ i := fun i => by
    obtain ⟨k, hk, -, hk'⟩ := hc i; exact h.p1 hk hk'
  have hT : ∀ i k, (k = 2 ∨ k = 5) → cvT p₀ p₁ i k = p₁ i := by
    rintro i k (rfl | rfl) <;> simp [cvT]
  refine cvM_start ?_ (Or.inr fun i => ?_) (fun i => ?_) (fun i c y hy => ?_) (fun i y hy => ?_)
  · -- the places are distinct and not on one line
    have hXe : ∀ i, i = a ∨ i = b → inner ℝ u (s.pos i) = inner ℝ u (p₀ i) :=
      fun i hi => h.x_end hi
    have hab : inner ℝ u (p₀ a) < inner ℝ u (p₀ b) := h.ln.lo b h.ln.ab.symm
    by_cases hlone : ∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ m
    · obtain ⟨j, j1, j2, j3⟩ := hlone
      have hm0 : ∀ i, i ≠ a → i ≠ b → s.pos i = p₀ i := by
        intro i i1 i2
        refine h.mid0 i1 i2 (Or.inl ?_)
        by_cases hi : i = m
        · exact ⟨j, j1, j2, by rw [hi]; exact j3⟩
        · exact ⟨m, m1, m2, Ne.symm hi⟩
      have hX : ∀ i, inner ℝ u (s.pos i) = inner ℝ u (p₀ i) := by
        intro i
        by_cases i1 : i = a ∨ i = b
        · exact hXe i i1
        · push Not at i1; rw [hm0 i i1.1 i1.2]
      refine ⟨fun x y hxy => ?_, a, m, j, fun h0 => ?_⟩
      · by_contra hne
        have := congrArg (inner ℝ u) hxy
        rw [hX, hX] at this
        exact cv_perp h.ln.u0 (sub_ne_zero.mpr fun e => hne (h.ln.inj e))
          (by rw [inner_sub_right, this, sub_self]) (h.ln.par x y)
      · -- `a` would be on the line
        have h1 : cvX (p₀ m - p₀ j) (s.pos a - p₀ m) = 0 := by
          unfold cvD at h0
          rw [hm0 m m1 m2, hm0 j j1 j2] at h0
          simp only [cvX, PiLp.sub_apply] at h0 ⊢
          linarith
        have h2 : cvX (p₀ m - p₀ j) u = 0 := by rw [cvX_swap, h.ln.par, neg_zero]
        exact h.off (Or.inl rfl) ha m
          (cvX_trans (sub_ne_zero.mpr fun e => j3 (h.ln.inj e).symm) h2 h1)
    · push Not at hlone
      have hall : ∀ j, j = a ∨ j = b ∨ j = m := fun j => by
        by_cases q1 : j = a
        · exact Or.inl q1
        by_cases q2 : j = b
        · exact Or.inr (Or.inl q2)
        · exact Or.inr (Or.inr (hlone j q1 q2))
      have hD : cvD s.pos m a b ≠ 0 := by
        have := (hgm.2 hall).1
        unfold cvD at this ⊢; rwa [hq1, hq1, hq1]
      refine ⟨?_, m, a, b, hD⟩
      have n1 : s.pos a ≠ s.pos m := cvD_inj hD
      have n2 : s.pos b ≠ s.pos m := cvD_inj (cvD_swap3 hD)
      have n3 : s.pos a ≠ s.pos b := fun e => by
        have := congrArg (inner ℝ u) e
        rw [hXe a (Or.inl rfl), hXe b (Or.inr rfl)] at this
        exact hab.ne this
      intro x y hxy
      rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl <;>
        first | rfl | exact absurd hxy n1 | exact absurd hxy n2 | exact absurd hxy n3 |
          exact absurd hxy.symm n1 | exact absurd hxy.symm n2 | exact absurd hxy.symm n3
  · obtain ⟨k, hk, hk', h2⟩ := hc i
    exact ⟨fun l hl => by rw [← cvZ_inj (hk.symm.trans hl)]; exact h2,
      fun l hl => by rw [← cvZ_inj (hk'.symm.trans hl)]; exact h2⟩
  · obtain ⟨k, hk, hk', -⟩ := hc i; exact ⟨k, k, hk, hk'⟩
  · obtain ⟨k, hk, hk', h2⟩ := hc i
    have := (h.pend i c y k k hy hk (by rw [← hk', cvEff_pend hy])).2
    rw [this, hT i k h2, hq1]
  · obtain ⟨k, hk, hk', h2⟩ := hc i
    rw [h.move i y k hy hk, hT i k h2, hq1]

theorem cv_out0 {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {s : ASt n CvCol}
    {i : Fin n} {k : Fin 6} (hk : s.col i = cvZ k) :
    out (cvRule dec) (f i) s i = cvRz k (lview (f i) s.pos s.col i) := by
  unfold out cvRule
  rw [ite_eq_left (by rw [hk]; rfl), hk]; rfl

theorem cvZ_ne {n : ℕ} {s : ASt n CvCol}
    {i : Fin n} {k k' : Fin 6} (h : s.col i = cvZ k) (hk : k ≠ k') : s.col i ≠ cvZ k' :=
  fun e => hk (cvZ_inj (h.symm.trans e))

/-- While a robot has not begun, all robots but the ends are at their first places. -/
theorem cvLI.pos0 {n : ℕ} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i j : Fin n} (hi : s.col i = cvZ 0)
    (h1 : s.col j ≠ cvZ 1) (h2 : s.col j ≠ cvZ 2) : s.pos j = p₀ j := by
  obtain ⟨k, k', hk, -⟩ := h.cz j
  by_cases hj : j = a ∨ j = b
  · rcases h.re j k (Or.inl hk) hj with rfl | rfl | rfl
    · exact h.p0 hk (Or.inl rfl)
    · exact absurd hk h1
    · exact absurd hk h2
  · push Not at hj
    by_cases hji : j = i
    · rw [hji]; exact h.p0 hi (Or.inl rfl)
    · have hi2 := cvZ_ne hi (show (0 : Fin 6) ≠ 2 by decide)
      by_cases h3 : i = a
      · exact h.mid0 hj.1 hj.2 (Or.inr (by rwa [← h3]))
      by_cases h4 : i = b
      · exact h.symm.mid0 hj.2 hj.1 (Or.inr (by rwa [← h4]))
      · exact h.mid0 hj.1 hj.2 (Or.inl ⟨i, h3, h4, Ne.symm hji⟩)

/-- A robot at the start of a line notices the line. -/
theorem cvLI.lineV {n : ℕ} {f : Fin n → Frame} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} (_hi : s.col i = cvZ 0) :
    cvLineV (lview (f i) s.pos s.col i) := by
  obtain ⟨φ, cc, hs, hφ, hg⟩ := cv_loc (f i)
  by_cases hall : ∀ j, (j = i ∨ SeesOpaque s.pos i j) → s.col j = cvZ 0
  · refine Or.inr ⟨(cv_all_view (Q := fun x => x.2 = cvZ 0) _ _ _ _).mpr hall, ?_⟩
    have hq : ∀ j, (j = i ∨ SeesOpaque s.pos i j) → s.pos j = p₀ j := fun j hj =>
      h.p0 (hall j hj) (Or.inl rfl)
    intro x hx y hy
    obtain ⟨j, hj, rfl⟩ := (cv_mem_view _ _ _ _ _).mp hx
    obtain ⟨m, hm, rfl⟩ := (cv_mem_view _ _ _ _ _).mp hy
    obtain ⟨d, -, hd⟩ := hs.cross
    simp only [hφ, hd]
    rw [hq j hj, hq m hm, hq i (Or.inl rfl),
      cvX_trans h.ln.u0 (h.ln.par j i) (h.ln.par m i), mul_zero]
  · push Not at hall
    obtain ⟨j, hj, hj0⟩ := hall
    obtain ⟨k, k', hk, -⟩ := h.cz j
    exact Or.inl ((cv_ex_view (Q := fun x => cvLv x.2 = 0 ∧ x.2 ≠ cvZ 0) _ _ _ _).mpr
      ⟨j, hj, by simp only [hk, cvLv_Z], hj0⟩)

/-- What a robot can take for the direction of the line is the direction of the line. -/
theorem cvLI.dir {n : ℕ} {f : Fin n → Frame} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} (hi : s.col i = cvZ 0)
    {φ : P ≃ₗ[ℝ] P} (hφ : ∀ v, loc (f i) v = φ v) {w : P}
    (hw : cvIsEnd (lview (f i) s.pos s.col i) w) : ∃ r : ℝ, r ≠ 0 ∧ w = φ (r • u) := by
  obtain ⟨h1, h2, -⟩ := hw
  rw [cv_ex_view] at h1
  obtain ⟨j, -, rfl, h3, h4⟩ := h1
  have e : s.pos j - s.pos i = p₀ j - p₀ i := by
    rw [h.pos0 hi h3 h4, h.p0 hi (Or.inl rfl)]
  obtain ⟨r, hr⟩ := cv_par h.ln.u0 (h.ln.par j i)
  refine ⟨r, ?_, by simp only [hφ]; rw [e, hr]⟩
  rintro rfl
  apply h2
  simp only [hφ]; rw [e, hr, zero_smul, map_zero]

/-- The first *Look* of the end `a`. -/
theorem cvLI.look0a {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) (hi : s.ph a = .idle) (hk : s.col a = cvZ 0) :
    ∃ p₁' k', cvLI p₀ p₁' u a b (s.next (cvRule dec) f (.look a)) ∧ k' ≠ 0 ∧
      (out (cvRule dec) (f a) s a).1 = cvZ k' := by
  classical
  obtain ⟨φ, cc, hs, hφ, hg⟩ := cv_loc (f a)
  have hqa := h.p0 hk (Or.inl rfl)
  have hE : ∃ w, cvIsEnd (lview (f a) s.pos s.col a) w := by
    obtain ⟨m, m1, m2⟩ := h.ln.mid
    have a2 := cvZ_ne hk (show (0 : Fin 6) ≠ 2 by decide)
    have hqm := h.mid0 m1 m2 (Or.inr a2)
    have hXm := h.ln.lo m m1
    obtain ⟨l, t, hl, t0, t1, ht⟩ := cv_first s.pos a m fun e => by
      rw [hqm, hqa] at e; exact m1 (h.ln.inj e)
    have hXl : inner ℝ u (s.pos l) - inner ℝ u (p₀ a) =
        t * (inner ℝ u (p₀ m) - inner ℝ u (p₀ a)) := by
      have := congrArg (inner ℝ u) ht
      rwa [inner_smul_right, inner_sub_right, inner_sub_right, hqa, hqm] at this
    have hla : l ≠ a := by
      rintro rfl; rw [hqa, sub_self] at hXl
      have := mul_pos t0 (sub_pos.mpr hXm); linarith
    have hlb : l ≠ b := by
      rintro rfl; rw [h.x_end (Or.inr rfl)] at hXl
      have := h.ln.hi m m2; nlinarith
    have hql := h.mid0 hla hlb (Or.inr a2)
    have hv0 : p₀ l - p₀ a ≠ 0 := sub_ne_zero.mpr fun e => hla (h.ln.inj e)
    obtain ⟨r, hr⟩ := cv_par h.ln.u0 (h.ln.par l a)
    have huu : 0 < inner ℝ u u := real_inner_self_pos.mpr h.ln.u0
    have hr0 : 0 < r := by
      have := congrArg (inner ℝ u) hr
      rw [inner_sub_right, inner_smul_right] at this
      have h1 := h.ln.lo l hla
      by_contra hr0
      push Not at hr0
      nlinarith
    refine ⟨φ (p₀ l - p₀ a), (cv_ex_view (Q := fun x => x.1 = φ (p₀ l - p₀ a) ∧ x.2 ≠ cvZ 1 ∧
      x.2 ≠ cvZ 2) _ _ _ _).mpr ⟨l, Or.inr hl, by simp only [hφ]; rw [hql, hqa], ?_, ?_⟩,
      fun e => hv0 (φ.map_eq_zero_iff.mp e), ?_⟩
    · intro e
      have := h.rm l 1 (Or.inl e) hla hlb; revert this; decide
    · intro e
      have := h.rm l 2 (Or.inl e) hla hlb; revert this; decide
    · rw [cv_all_view (Q := fun x => x.1 ≠ 0 → 0 < inner ℝ (φ (p₀ l - p₀ a)) x.1)]
      intro j _ hj0
      simp only [hφ] at hj0 ⊢
      have hja : j ≠ a := by rintro rfl; exact hj0 (by rw [sub_self, map_zero])
      rw [hs.inner, hr, inner_smul_left, inner_sub_right, hqa]
      have hX : inner ℝ u (s.pos j) = inner ℝ u (p₀ j) := by
        by_cases hjb : j = b
        · exact h.x_end (Or.inr hjb)
        · rw [h.mid0 hja hjb (Or.inr a2)]
      rw [hX]
      have h1 := h.ln.lo j hja
      have := hs.pos
      simp only [conj_trivial]
      have h2 : 0 < inner ℝ u (p₀ j) - inner ℝ u (p₀ a) := by linarith
      positivity
  have ho : out (cvRule dec) (f a) s a =
      (cvZ 1, cvPick fun d => d ≠ 0 ∧ inner ℝ hE.choose d = 0) := by
    rw [cv_out0 hk, cvRz, ite_eq_left rfl, ite_eq_left (h.lineV hk), dite_eq_left hE]
  obtain ⟨d0, d1⟩ := cvPick_spec (cv_perp_exists hE.choose)
  obtain ⟨r, r0, hr⟩ := h.dir hk hφ hE.choose_spec
  set d := cvPick fun d => d ≠ 0 ∧ inner ℝ hE.choose d = 0
  have hd : inner ℝ u (φ.symm d) = 0 := by
    rw [hr, ← φ.apply_symm_apply d, hs.inner, inner_smul_left] at d1
    simp only [conj_trivial] at d1
    have := hs.pos
    rcases mul_eq_zero.mp d1 with h | h
    · exact absurd h (by positivity)
    · exact (mul_eq_zero.mp h).resolve_left r0
  have hd0 : φ.symm d ≠ 0 := fun e => d0 (φ.symm.map_eq_zero_iff.mp e)
  rw [cv_goal _ hi, ho]
  refine ⟨Function.update p₁ a (p₀ a + φ.symm d), 1, h.look_core hi hk (by unfold cvNx; decide)
    (fun j hj => by simp [hj]) (Or.inl rfl) (fun _ => by decide) (fun h => absurd rfl h)
    (fun _ _ => ?_) (fun h => absurd rfl h) ?_, by decide, rfl⟩
  · simp only [Function.update_self, add_sub_cancel_left]
    exact ⟨hd, fun e => hd0 (by simpa using e)⟩
  · simp only [cvT, hqa, hg, Function.update_self]; simp

/-- The first *Look* of a middle robot. -/
theorem cvLI.look0m {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} (ia : i ≠ a) (ib : i ≠ b)
    (hi : s.ph i = .idle) (hk : s.col i = cvZ 0) :
    ∃ p₁' k', cvLI p₀ p₁' u a b (s.next (cvRule dec) f (.look i)) ∧ k' ≠ 0 ∧
      (out (cvRule dec) (f i) s i).1 = cvZ k' := by
  obtain ⟨φ, cc, hs, hφ, hg⟩ := cv_loc (f i)
  have hqi := h.p0 hk (Or.inl rfl)
  have hE : ¬ ∃ w, cvIsEnd (lview (f i) s.pos s.col i) w := by
    rintro ⟨w, hw⟩
    obtain ⟨r, r0, rfl⟩ := h.dir hk hφ hw
    -- on both sides there is a visible robot
    have side : ∀ e, e = a ∨ e = b → ∃ x : ℝ, 0 < x ∧
        0 < r * (x * (inner ℝ u (p₀ e) - inner ℝ u (p₀ i))) := by
      intro e he
      have hXe := h.x_end he
      have hne : s.pos e ≠ s.pos i := fun h' => by
        have := congrArg (inner ℝ u) h'
        rw [hXe, hqi] at this
        rcases he with rfl | rfl
        · exact (h.ln.lo i ia).ne this
        · exact (h.ln.hi i ib).ne this.symm
      obtain ⟨l, t, hl, t0, t1, ht⟩ := cv_first s.pos i e hne
      have hl0 : s.pos l - s.pos i ≠ 0 := by
        rw [ht]; exact smul_ne_zero t0.ne' (sub_ne_zero.mpr hne)
      have := hw.2.2 (loc (f i) (s.pos l - s.pos i), s.col l)
        ((cv_mem_view _ _ _ _ _).mpr ⟨l, Or.inr hl, rfl⟩)
        (by simp only [hφ]; exact fun e => hl0 (φ.map_eq_zero_iff.mp e))
      simp only [hφ] at this
      rw [hs.inner, ht, inner_smul_left, inner_smul_right, inner_sub_right, hXe, hqi] at this
      simp only [conj_trivial] at this
      exact ⟨t, t0, pos_of_mul_pos_right this (by have := hs.pos; positivity)⟩
    obtain ⟨x, x0, hx⟩ := side a (Or.inl rfl)
    obtain ⟨y, y0, hy⟩ := side b (Or.inr rfl)
    have h1 := h.ln.lo i ia
    have h2 := h.ln.hi i ib
    rcases lt_or_gt_of_ne r0 with hr | hr
    · have : 0 < y * (inner ℝ u (p₀ b) - inner ℝ u (p₀ i)) := mul_pos y0 (by linarith)
      nlinarith
    · have : 0 < x * (inner ℝ u (p₀ i) - inner ℝ u (p₀ a)) := mul_pos x0 (by linarith)
      nlinarith
  have ho : out (cvRule dec) (f i) s i = (cvZ 3, 0) := by
    rw [cv_out0 hk, cvRz, ite_eq_left rfl, ite_eq_left (h.lineV hk), dite_eq_right hE]
  rw [cv_goal _ hi, ho]
  refine ⟨p₁, 3, h.look_core hi hk (by unfold cvNx; decide) (fun _ _ => rfl) (Or.inl rfl)
    (fun h => (h.elim ia ib).elim) (fun _ _ => by decide) (fun h => (h.elim ia ib).elim)
    (fun _ _ h => absurd h (by decide)) ?_, by decide, rfl⟩
  rw [glo_zero, add_zero, hqi]; simp [cvT]

/-- The first *Look*. -/
theorem cvLI.look0 {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} (hi : s.ph i = .idle)
    (hk : s.col i = cvZ 0) :
    ∃ p₁' k', cvLI p₀ p₁' u a b (s.next (cvRule dec) f (.look i)) ∧ k' ≠ 0 ∧
      (out (cvRule dec) (f i) s i).1 = cvZ k' := by
  by_cases ia : i = a
  · subst ia; exact h.look0a hi hk
  by_cases ib : i = b
  · subst ib
    obtain ⟨p', k', h1, h2⟩ := h.symm.look0a (dec := dec) (f := f) hi hk
    exact ⟨p', k', by have := h1.symm; rwa [neg_neg] at this, h2⟩
  · exact h.look0m ia ib hi hk

/-- The *Look* in which a middle robot waits for the ends, and leaves their line if it is alone. -/
theorem cvLI.look3 {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} (ia : i ≠ a) (ib : i ≠ b)
    (hi : s.ph i = .idle) (hk : s.col i = cvZ 3) :
    ∃ p₁' k', cvLI p₀ p₁' u a b (s.next (cvRule dec) f (.look i)) ∧
      (s.col a = cvZ 2 → s.col b = cvZ 2 → k' = 4) ∧ (k' = 3 ∨ k' = 4) ∧
      (out (cvRule dec) (f i) s i).1 = cvZ k' := by
  classical
  obtain ⟨φ, cc, hs, hφ, hg⟩ := cv_loc (f i)
  have hqi := h.p0 hk (Or.inr rfl)
  set V := lview (f i) s.pos s.col i with hV
  by_cases hc : ∃ x ∈ V, ∃ y ∈ V, x.1 ≠ y.1 ∧ x.2 = cvZ 2 ∧ y.2 = cvZ 2
  swap
  · have ho : out (cvRule dec) (f i) s i = (cvZ 3, 0) := by
      rw [cv_out0 hk, cvRz, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl, ite_eq_right hc]
    rw [cv_goal _ hi, ho]
    refine ⟨p₁, 3, h.look_core hi hk (Or.inl rfl) (fun _ _ => rfl) (Or.inr (Or.inl rfl))
      (fun h => (h.elim ia ib).elim) (fun _ _ => by decide) (fun h => (h.elim ia ib).elim)
      (fun _ _ h => absurd h (by decide)) ?_, fun ha hb => absurd ?_ hc, Or.inl rfl, rfl⟩
    · rw [glo_zero, add_zero, hqi]; simp [cvT]
    · refine ⟨_, (cv_mem_view _ _ _ _ _).mpr ⟨a, Or.inr (cv_sees_symm (h.sees_a ha ia ib)), rfl⟩,
        _, (cv_mem_view _ _ _ _ _).mpr ⟨b, Or.inr (cv_sees_symm (h.symm.sees_a hb ib ia)), rfl⟩,
        fun e => ?_, ha, hb⟩
      simp only [hφ] at e
      have := congrArg (inner ℝ u) (sub_left_injective (φ.injective e))
      rw [h.x_end (Or.inl rfl), h.x_end (Or.inr rfl)] at this
      exact (h.ln.lo b h.ln.ab.symm).ne this
  · -- both ends have arrived
    have hab : s.col a = cvZ 2 ∧ s.col b = cvZ 2 := by
      obtain ⟨x, hx, y, hy, hxy, hx2, hy2⟩ := hc
      obtain ⟨j, -, rfl⟩ := (cv_mem_view _ _ _ _ _).mp hx
      obtain ⟨m, -, rfl⟩ := (cv_mem_view _ _ _ _ _).mp hy
      simp only at hx2 hy2 hxy
      have end2 : ∀ j, s.col j = cvZ 2 → j = a ∨ j = b := by
        intro j hj; by_contra h'; push Not at h'
        have := h.rm j 2 (Or.inl hj) h'.1 h'.2; revert this; decide
      have hjm : j ≠ m := by rintro rfl; exact hxy rfl
      rcases end2 j hx2 with rfl | rfl <;> rcases end2 m hy2 with rfl | rfl
      · exact absurd rfl hjm
      · exact ⟨hx2, hy2⟩
      · exact ⟨hy2, hx2⟩
      · exact absurd rfl hjm
    obtain ⟨ha, hb⟩ := hab
    have va := cv_sees_symm (h.sees_a ha ia ib)
    have vb := cv_sees_symm (h.symm.sees_a hb ib ia)
    have qa := h.p1 ha (Or.inl rfl)
    have qb := h.p1 hb (Or.inl rfl)
    obtain ⟨d', hd', hX⟩ := hs.cross
    have hd0 : d' ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hd'; have := hs.pos; have : 0 < cc ^ 2 := by positivity
      linarith
    have hne : p₁ a ≠ p₁ b := fun e => by
      have := congrArg (inner ℝ u) e
      rw [← qa, ← qb, h.x_end (Or.inl rfl), h.x_end (Or.inr rfl)] at this
      exact (h.ln.lo b h.ln.ab.symm).ne this
    have hai : p₁ a ≠ p₀ i := fun e => by
      apply h.off (Or.inl rfl) ha i; rw [qa, e, sub_self, cvX_zero_right]
    by_cases hc2 : (∀ x ∈ V, x.1 ≠ 0 → x.2 = cvZ 2) ∧ cvFlat V
    · have ho : out (cvRule dec) (f i) s i = (cvZ 4, cvPick (cvAcross V)) := by
        rw [cv_out0 hk, cvRz, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl, ite_eq_left hc, ite_eq_left hc2]
      obtain ⟨hc3, hfl⟩ := hc2
      have ma := (cv_mem_view (f i) s.pos s.col i _).mpr ⟨a, Or.inr va, rfl⟩
      have mb := (cv_mem_view (f i) s.pos s.col i _).mpr ⟨b, Or.inr vb, rfl⟩
      have hlone : ¬ ∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ i := by
        rintro ⟨m, m1, m2, m3⟩
        have qm := h.mid0 m1 m2 (Or.inl ⟨i, ia, ib, Ne.symm m3⟩)
        have hne : s.pos m ≠ s.pos i := by rw [qm, hqi]; exact fun e => m3 (h.ln.inj e)
        obtain ⟨l, t, hl, t0, t1, ht⟩ := cv_first s.pos i m hne
        have hl2 := hc3 _ ((cv_mem_view (f i) s.pos s.col i _).mpr ⟨l, Or.inr hl, rfl⟩) (by
          simp only [hφ]; rw [ht]
          exact fun e => smul_ne_zero t0.ne' (sub_ne_zero.mpr hne) (φ.map_eq_zero_iff.mp e))
        simp only at hl2
        have hle : l = a ∨ l = b := by
          by_contra h'; push Not at h'
          have := h.rm l 2 (Or.inl hl2) h'.1 h'.2; revert this; decide
        apply h.off hle hl2 i
        rw [← hqi, ht, cvX_smul_right, qm, hqi, h.ln.par, mul_zero]
      have hflat : cvX (p₁ a - p₀ i) (p₁ b - p₀ i) = 0 := by
        have := hfl _ ma _ mb
        simp only [hφ, hX, qa, qb, hqi] at this
        exact (mul_eq_zero.mp this).resolve_left hd0
      have hex : ∃ d, cvAcross V d := by
        obtain ⟨d, d0, d1⟩ := cv_perp_exists (φ (p₁ a - p₀ i))
        refine ⟨d, d0, fun x hx => ?_⟩
        have := hfl _ ma x hx
        simp only [hφ, qa, hqi] at this
        obtain ⟨r, hr⟩ := cv_par (fun e => sub_ne_zero.mpr hai (φ.map_eq_zero_iff.mp e)) this
        rw [hr, inner_smul_left, d1, mul_zero]
      obtain ⟨d0, d1⟩ := cvPick_spec hex
      set d := cvPick (cvAcross V)
      have hv0 : φ.symm d ≠ 0 := fun e => d0 (φ.symm.map_eq_zero_iff.mp e)
      have hin : ∀ x ∈ V, ∀ v, x.1 = φ v → inner ℝ v (φ.symm d) = 0 := by
        intro x hx v hv
        have := d1 x hx
        rw [hv, ← φ.apply_symm_apply d, hs.inner] at this
        have := hs.pos
        exact (mul_eq_zero.mp ‹_›).resolve_left (by positivity)
      have ia' := hin _ ma _ (hφ _)
      have ib' := hin _ mb _ (hφ _)
      have hcr : cvX (p₁ b - p₁ a) (φ.symm d) ≠ 0 := by
        refine cv_perp (sub_ne_zero.mpr hne.symm) hv0 ?_
        rw [← sub_sub_sub_cancel_right _ _ (s.pos i), inner_sub_left, ← qb, ← qa, ib', ia', sub_zero]
      rw [cv_goal _ hi, ho]
      refine ⟨Function.update p₁ i (p₀ i + φ.symm d), 4, h.look_core hi hk
        (by unfold cvNx; decide) (fun j hj => by simp [hj]) (Or.inr (Or.inl rfl))
        (fun h => (h.elim ia ib).elim) (fun _ _ => by decide) (fun h => (h.elim ia ib).elim)
        (fun _ _ _ => ⟨ha, hb, fun x => absurd x hlone, fun _ => ?_⟩) ?_, fun _ _ => rfl,
        Or.inr rfl, rfl⟩
      · have e1 : Function.update p₁ i (p₀ i + φ.symm d) a = p₁ a := by simp [Ne.symm ia]
        have e2 : Function.update p₁ i (p₀ i + φ.symm d) b = p₁ b := by simp [Ne.symm ib]
        rw [e1, e2]
        refine ⟨?_, Or.inr hflat⟩
        unfold cvD
        rw [e1, e2, Function.update_self]
        have : cvX (p₁ a - (p₀ i + φ.symm d)) (p₁ b - (p₀ i + φ.symm d)) =
            cvX (p₁ a - p₀ i) (p₁ b - p₀ i) + cvX (p₁ b - p₁ a) (φ.symm d) := by
          simp only [cvX, PiLp.sub_apply, PiLp.add_apply]; ring
        rw [this, hflat, zero_add]; exact hcr
      · rw [hg, hqi]; simp [cvT]
    · have ho : out (cvRule dec) (f i) s i = (cvZ 4, 0) := by
        rw [cv_out0 hk, cvRz, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl, ite_eq_left hc, ite_eq_right hc2]
      rw [cv_goal _ hi, ho]
      refine ⟨Function.update p₁ i (p₀ i), 4, h.look_core hi hk
        (by unfold cvNx; decide) (fun j hj => by simp [hj]) (Or.inr (Or.inl rfl))
        (fun h => (h.elim ia ib).elim) (fun _ _ => by decide) (fun h => (h.elim ia ib).elim)
        (fun _ _ _ => ⟨ha, hb, fun _ => by simp, fun hall => ⟨?_, Or.inl (by simp)⟩⟩) ?_,
        fun _ _ => rfl, Or.inr rfl, rfl⟩
      · unfold cvD
        rw [Function.update_self, Function.update_of_ne (Ne.symm ia),
          Function.update_of_ne (Ne.symm ib)]
        intro h0
        apply hc2
        have h0' : cvX (p₁ b - p₀ i) (p₁ a - p₀ i) = 0 := by rw [cvX_swap, h0, neg_zero]
        constructor
        · intro x hx hx0
          obtain ⟨j, -, rfl⟩ := (cv_mem_view _ _ _ _ _).mp hx
          rcases hall j with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact absurd (by simp only [hφ]; rw [sub_self, map_zero]) hx0
        · intro x hx y hy
          obtain ⟨j, -, rfl⟩ := (cv_mem_view _ _ _ _ _).mp hx
          obtain ⟨m, -, rfl⟩ := (cv_mem_view _ _ _ _ _).mp hy
          simp only [hφ, hX]
          rcases hall j with rfl | rfl | rfl <;> rcases hall m with rfl | rfl | rfl <;>
            simp [qa, qb, hqi, h0, h0', cvX_self, cvX_zero_left, cvX_zero_right]
      · rw [glo_zero, add_zero, hqi]; simp [cvT]

/-- How far a robot is in the start from a line. -/
def cvRk (c : CvCol) : ℕ :=
  if c.2.2 = 0 then 0 else if c.2.2 = 1 ∨ c.2.2 = 3 then 1 else if c.2.2 = 5 then 3 else 2

theorem cvNx.rk {k k' : Fin 6} (h : cvNx k k') : cvRk (cvZ k) ≤ cvRk (cvZ k') := by
  revert h; unfold cvNx cvRk cvZ; revert k k'; decide

/-- **A *Look* in the start from a line**: either all has arrived and the main part has started, or
the invariant holds on. -/
theorem cvLI.look {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ p₁ : Fin n → P} {u : P} {a b : Fin n} {s : ASt n CvCol}
    (h : cvLI p₀ p₁ u a b s) {i : Fin n} (hi : s.ph i = .idle) :
    cvM dec f s.pos s ∨ ((∃ p₁', cvLI p₀ p₁' u a b (s.next (cvRule dec) f (.look i))) ∧
      (cvRk (s.col i) < 1 → 1 ≤ cvRk (out (cvRule dec) (f i) s i).1) ∧
      (i = a ∨ i = b → cvRk (s.col i) = 1 → 2 ≤ cvRk (out (cvRule dec) (f i) s i).1) ∧
      (i ≠ a → i ≠ b → cvRk (s.col i) = 1 → s.col a = cvZ 2 → s.col b = cvZ 2 →
        2 ≤ cvRk (out (cvRule dec) (f i) s i).1) ∧
      (i ≠ a → i ≠ b → cvRk (s.col i) = 2 → 3 ≤ cvRk (out (cvRule dec) (f i) s i).1)) := by
  obtain ⟨k, k₂, hk, -⟩ := h.cz i
  have hq := h.idle i k hi hk
  have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
    clear hk hq; revert k; decide
  rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl
  · right
    obtain ⟨p₁', k', h1, h2, h3⟩ := h.look0 (dec := dec) (f := f) hi hk
    have r0 : cvRk (s.col i) = 0 := by rw [hk]; rfl
    refine ⟨⟨p₁', h1⟩, fun _ => ?_, by omega, by omega, by omega⟩
    rw [h3]; clear h3 h1; revert k'; unfold cvRk cvZ; decide
  · right
    have he : i = a ∨ i = b := by
      by_contra h'; push Not at h'
      have := h.rm i 1 (Or.inl hk) h'.1 h'.2; revert this; decide
    have ho : out (cvRule dec) (f i) s i = (cvZ 2, 0) := by
      rw [cv_out0 hk, cvRz, ite_eq_right (by decide), ite_eq_left rfl]
    have r0 : cvRk (s.col i) = 1 := by rw [hk]; rfl
    obtain ⟨k₃, k₄, e1, e2, e3⟩ := h.cz i
    refine ⟨⟨p₁, ?_⟩, by omega, fun _ _ => by rw [ho]; decide, fun a b => (he.elim a b).elim,
      fun a b => (he.elim a b).elim⟩
    rw [cv_goal _ hi, ho]
    refine h.look_core hi hk (by unfold cvNx; decide) (fun _ _ => rfl) (Or.inr (Or.inr rfl))
      (fun _ => by decide) (fun a b => (he.elim a b).elim) (fun _ _ => ?_)
      (fun a b => (he.elim a b).elim) ?_
    · exact h.ge i 1 (by rw [cvEff_idle hi]; exact hk) he (by decide)
    · rw [glo_zero, add_zero, hq]; simp [cvT]
  · have he : i = a ∨ i = b := by
      by_contra h'; push Not at h'
      have := h.rm i 2 (Or.inl hk) h'.1 h'.2; revert this; decide
    have r0 : cvRk (s.col i) = 2 := by rw [hk]; rfl
    by_cases hc : ∀ x ∈ lview (f i) s.pos s.col i, x.2 ≠ cvZ 0 ∧ x.2 ≠ cvZ 3 ∧ x.2 ≠ cvZ 4
    · left
      rw [cv_all_view (Q := fun x => x.2 ≠ cvZ 0 ∧ x.2 ≠ cvZ 3 ∧ x.2 ≠ cvZ 4)] at hc
      refine h.start fun m m1 m2 => ?_
      have hs : SeesOpaque s.pos i m := by
        rcases he with rfl | rfl
        · exact h.sees_a hk m1 m2
        · exact h.symm.sees_a hk m2 m1
      obtain ⟨x0, x3, x4⟩ := hc m (Or.inr hs)
      obtain ⟨l, l', hl, -⟩ := h.cz m
      rcases h.rm m l (Or.inl hl) m1 m2 with rfl | rfl | rfl | rfl
      · exact absurd hl x0
      · exact absurd hl x3
      · exact absurd hl x4
      · exact hl
    · right
      have ho : out (cvRule dec) (f i) s i = (cvZ 2, 0) := by
        rw [cv_out0 hk, cvRz, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hc]
      refine ⟨⟨p₁, ?_⟩, by omega, by omega, by omega, fun a b => (he.elim a b).elim⟩
      rw [cv_goal _ hi, ho]
      refine h.look_core hi hk (Or.inl rfl) (fun _ _ => rfl) (Or.inr (Or.inr rfl))
        (fun _ => by decide) (fun a b => (he.elim a b).elim) (fun _ _ => ?_)
        (fun a b => (he.elim a b).elim) ?_
      · exact h.ge i 2 (by rw [cvEff_idle hi]; exact hk) he (by decide)
      · rw [glo_zero, add_zero, hq]
  · right
    have he : i ≠ a ∧ i ≠ b := by
      by_contra h'
      have := h.re i 3 (Or.inl hk) (by tauto); revert this; decide
    have r0 : cvRk (s.col i) = 1 := by rw [hk]; rfl
    obtain ⟨p₁', k', h1, h2, h3, h4⟩ := h.look3 (dec := dec) (f := f) he.1 he.2 hi hk
    refine ⟨⟨p₁', h1⟩, by omega, fun h => (h.elim he.1 he.2).elim, fun _ _ _ ha hb => ?_, by omega⟩
    rw [h4, h2 ha hb]; decide
  · right
    have he : i ≠ a ∧ i ≠ b := by
      by_contra h'
      have := h.re i 4 (Or.inl hk) (by tauto); revert this; decide
    have ho : out (cvRule dec) (f i) s i = (cvZ 5, 0) := by
      rw [cv_out0 hk, cvRz, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left rfl]
    have r0 : cvRk (s.col i) = 2 := by rw [hk]; rfl
    refine ⟨⟨p₁, ?_⟩, by omega, by omega, by omega, fun _ _ _ => by rw [ho]; decide⟩
    rw [cv_goal _ hi, ho]
    refine h.look_core hi hk (by unfold cvNx; decide) (fun _ _ => rfl) (Or.inr (Or.inr rfl))
      (fun h => (h.elim he.1 he.2).elim) (fun _ _ => by decide)
      (fun h => (h.elim he.1 he.2).elim) (fun _ _ _ => ?_) ?_
    · exact h.gm i 4 (by rw [cvEff_idle hi]; exact hk) he.1 he.2 (Or.inl rfl)
    · rw [glo_zero, add_zero, hq]; simp [cvT]
  · right
    have he : i ≠ a ∧ i ≠ b := by
      by_contra h'
      have := h.re i 5 (Or.inl hk) (by tauto); revert this; decide
    have hgm := h.gm i 5 (by rw [cvEff_idle hi]; exact hk) he.1 he.2 (Or.inr rfl)
    have ho : out (cvRule dec) (f i) s i = (cvZ 5, 0) := by
      rw [cv_out0 hk, cvRz, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right]
      intro hc
      exact (hc _ ((cv_mem_view _ _ _ _ _).mpr
        ⟨a, Or.inr (cv_sees_symm (h.sees_a hgm.1 he.1 he.2)), rfl⟩)).2.2.1 hgm.1
    have r0 : cvRk (s.col i) = 3 := by rw [hk]; rfl
    refine ⟨⟨p₁, ?_⟩, by omega, by omega, by omega, by omega⟩
    rw [cv_goal _ hi, ho]
    refine h.look_core hi hk (Or.inl rfl) (fun _ _ => rfl) (Or.inr (Or.inr rfl))
      (fun h => (h.elim he.1 he.2).elim) (fun _ _ => by decide)
      (fun h => (h.elim he.1 he.2).elim) (fun _ _ _ => hgm) ?_
    rw [glo_zero, add_zero, hq]

/-- The run is in its start from a line, or in the main part. -/
def cvI {n : ℕ} (dec : ℝ → P) (f : Fin n → Frame) (p₀ : Fin n → P) (u : P) (a b : Fin n)
    (s : ASt n CvCol) : Prop := (∃ p₁, cvLI p₀ p₁ u a b s) ∨ ∃ q, cvM dec f q s

theorem cvI.next {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P} {u : P} {a b : Fin n}
    (hdec : cvDense dec) {s : ASt n CvCol} (h : cvI dec f p₀ u a b s) (e : Ev n P) :
    cvI dec f p₀ u a b (s.next (cvRule dec) f e) := by
  rcases h with ⟨p₁, h⟩ | ⟨q, h⟩
  · by_cases hl : ∃ i, e = .look i ∧ s.ph i = .idle
    · obtain ⟨i, rfl, hi⟩ := hl
      rcases h.look (dec := dec) (f := f) hi with h' | ⟨h', -⟩
      · exact Or.inr ⟨_, h'.next hdec _⟩
      · exact Or.inl h'
    · push Not at hl
      exact Or.inl ⟨p₁, h.other _ e hl⟩
  · exact Or.inr ⟨q, h.next hdec e⟩

theorem cvLI.rk {n : ℕ} {p₀ : Fin n → P} {u : P} {a b : Fin n}
    {p₁ : Fin n → P} {s : ASt n CvCol} (h : cvLI p₀ p₁ u a b s) (i : Fin n) :
    cvRk (s.col i) ≤ cvRk (cvEff s i) := by
  obtain ⟨k, k', h1, h2, h3⟩ := h.cz i
  rw [h1, h2]; exact h3.rk

theorem cvLI.rk_step {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P} {u : P} {a b : Fin n}
    {p₁ p₁' : Fin n → P} {s : ASt n CvCol} (h : cvLI p₀ p₁ u a b s) {e : Ev n P}
    (h' : cvLI p₀ p₁' u a b (s.next (cvRule dec) f e)) (i : Fin n) :
    cvRk (s.col i) ≤ cvRk ((s.next (cvRule dec) f e).col i) ∧
      cvRk (cvEff s i) ≤ cvRk (cvEff (s.next (cvRule dec) f e) i) := by
  have h1 := h'.rk i
  rcases next_robot (cvRule dec) f s e i with ⟨a, b, -⟩ | ⟨-, a, b, -, c⟩ | ⟨c, y, a, b, -, d⟩ |
    ⟨y, a, b, -, d⟩
  · rw [cvEff_congr b a, a]; exact ⟨le_rfl, le_rfl⟩
  · rw [b] at h1 ⊢; rw [cvEff_idle a]; exact ⟨le_rfl, h1⟩
  · rw [b, cvEff_move d, b, cvEff_pend a]
    have := h.rk i; rw [cvEff_pend a] at this; exact ⟨this, le_rfl⟩
  · rw [b, cvEff_idle d, b, cvEff_move a]; exact ⟨le_rfl, le_rfl⟩

/-- **From a line, the main part starts within four epochs.** -/
theorem cv_line_run {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame} {p₀ : Fin n → P} {u : P} {a b : Fin n} {s₀ : ASt n CvCol} {ev : ℕ → Ev n P}
    (hdec : cvDense dec) {S U : ℕ}
    (h : ∀ t, cvI dec f p₀ u a b (arun (cvRule dec) f s₀ ev t))
    (hE : AEpochs (arun (cvRule dec) f s₀ ev) ev 4 S U) :
    ∃ q, cvM dec f q (arun (cvRule dec) f s₀ ev U) := by
  by_contra hno
  have hL : ∀ t, t ≤ U → ∃ p₁, cvLI p₀ p₁ u a b (arun (cvRule dec) f s₀ ev t) := by
    intro t ht
    rcases h t with h' | ⟨q, h'⟩
    · exact h'
    · exact absurd ⟨q, h'.run hdec U ht⟩ hno
  set L : ℕ → Fin n → ℕ := fun t i => cvRk ((arun (cvRule dec) f s₀ ev t).col i) with hLd
  have mono : ∀ i x t, x ≤ t → t ≤ U → L x i ≤ L t i ∧
      cvRk (cvEff (arun (cvRule dec) f s₀ ev x) i) ≤
        cvRk (cvEff (arun (cvRule dec) f s₀ ev t) i) := by
    intro i x t hxt
    induction t, hxt using Nat.le_induction with
    | base => exact fun _ => ⟨le_rfl, le_rfl⟩
    | succ t ht ih =>
      intro hU
      obtain ⟨p₁, h1⟩ := hL t (by omega)
      obtain ⟨p₂, h2⟩ := hL (t + 1) hU
      have := h1.rk_step (f := f) (dec := dec) (e := ev t) h2 i
      have ih := ih (by omega)
      exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩
  have stage : ∀ x y, y ≤ U → AEpoch (arun (cvRule dec) f s₀ ev) ev x y → ∀ i m,
      (∀ t, x ≤ t → t < y → (arun (cvRule dec) f s₀ ev t).ph i = .idle → L t i < m →
        m ≤ cvRk (out (cvRule dec) (f i) (arun (cvRule dec) f s₀ ev t) i).1) → m ≤ L y i := by
    intro x y hy hE i m hr
    obtain ⟨-, hE⟩ := hE
    obtain ⟨c, d, sc, cd, dy, ⟨hc, hc'⟩, ⟨hd, z, hd'⟩⟩ := hE i
    by_cases hm : L c i < m
    · have h1 := hr c sc (by omega) hc' hm
      have hcd : c + 1 ≤ d := by
        rcases cd.eq_or_lt with h | h
        · rw [h, hd] at hc; simp at hc
        · exact h
      have h2 : m ≤ cvRk (cvEff (arun (cvRule dec) f s₀ ev (c + 1)) i) := by
        change m ≤ cvRk (cvEff ((arun (cvRule dec) f s₀ ev c).next (cvRule dec) f (ev c)) i)
        rw [hc, cv_eff_look hc']; exact h1
      have h3 := (mono i (c + 1) d hcd (by omega)).2
      rw [cvEff_move hd'] at h3
      have h4 := (mono i d y dy.le hy).1
      simp only [hLd] at h4 ⊢
      omega
    · have := (mono i c y (by omega) hy).1; omega
  -- no *Look* starts the main part
  have hlook : ∀ t, t ≤ U → ∀ i, (arun (cvRule dec) f s₀ ev t).ph i = .idle →
      (cvRk ((arun (cvRule dec) f s₀ ev t).col i) < 1 →
        1 ≤ cvRk (out (cvRule dec) (f i) (arun (cvRule dec) f s₀ ev t) i).1) ∧
      (i = a ∨ i = b → cvRk ((arun (cvRule dec) f s₀ ev t).col i) = 1 →
        2 ≤ cvRk (out (cvRule dec) (f i) (arun (cvRule dec) f s₀ ev t) i).1) ∧
      (i ≠ a → i ≠ b → cvRk ((arun (cvRule dec) f s₀ ev t).col i) = 1 →
        (arun (cvRule dec) f s₀ ev t).col a = cvZ 2 → (arun (cvRule dec) f s₀ ev t).col b = cvZ 2 →
        2 ≤ cvRk (out (cvRule dec) (f i) (arun (cvRule dec) f s₀ ev t) i).1) ∧
      (i ≠ a → i ≠ b → cvRk ((arun (cvRule dec) f s₀ ev t).col i) = 2 →
        3 ≤ cvRk (out (cvRule dec) (f i) (arun (cvRule dec) f s₀ ev t) i).1) :=
    fun t ht i hi => by
      obtain ⟨p₁, h1⟩ := hL t ht
      exact ((h1.look (dec := dec) (f := f) hi).resolve_left
        fun h' => hno ⟨_, h'.run hdec U ht⟩).2
  obtain ⟨u1, e1, u2, e2, u3, e3, u4, e4, e5⟩ := hE
  have o5 : u4 ≤ U := e5
  have o1 := e1.1; have o2 := e2.1; have o3 := e3.1; have o4 := e4.1
  have a1 : ∀ i, 1 ≤ L u1 i := fun i => stage S u1 (by omega) e1 i 1 fun t _ ht hi hm =>
    (hlook t (by omega) i hi).1 hm
  have a2 : ∀ i, i = a ∨ i = b → 2 ≤ L u2 i := fun i hi =>
    stage u1 u2 (by omega) e2 i 2 fun t h1 ht hid hm => by
      have := (mono i u1 t h1 (by omega)).1
      have := a1 i
      exact (hlook t (by omega) i hid).2.1 hi (by simp only [hLd] at *; omega)
  have b2 : ∀ t, u2 ≤ t → t ≤ U → ∀ i, i = a ∨ i = b →
      (arun (cvRule dec) f s₀ ev t).col i = cvZ 2 := by
    intro t h1 h2 i hi
    have h3 := (a2 i hi).trans (mono i u2 t h1 h2).1
    obtain ⟨p₁, h4⟩ := hL t h2
    obtain ⟨k, k', hk, -⟩ := h4.cz i
    simp only [hLd, hk] at h3
    rcases h4.re i k (Or.inl hk) hi with rfl | rfl | rfl
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact hk
  have a3 : ∀ i, i ≠ a → i ≠ b → 2 ≤ L u3 i := fun i i1 i2 =>
    stage u2 u3 (by omega) e3 i 2 fun t h1 ht hid hm => by
      have := (mono i u1 t (by omega) (by omega)).1
      have := a1 i
      exact (hlook t (by omega) i hid).2.2.1 i1 i2 (by simp only [hLd] at *; omega)
        (b2 t h1 (by omega) a (Or.inl rfl)) (b2 t h1 (by omega) b (Or.inr rfl))
  have a4 : ∀ i, i ≠ a → i ≠ b → 3 ≤ L u4 i := fun i i1 i2 =>
    stage u3 u4 (by omega) e4 i 3 fun t h1 ht hid hm => by
      have := (mono i u3 t (by omega) (by omega)).1
      have := a3 i i1 i2
      exact (hlook t (by omega) i hid).2.2.2 i1 i2 (by simp only [hLd] at *; omega)
  obtain ⟨p₁, h4⟩ := hL U le_rfl
  refine hno ⟨_, h4.start fun m m1 m2 => ?_⟩
  have h3 := (a4 m m1 m2).trans (mono m u4 U o5 le_rfl).1
  obtain ⟨k, k', hk, -⟩ := h4.cz m
  simp only [hLd, hk] at h3
  rcases h4.rm m k (Or.inl hk) m1 m2 with rfl | rfl | rfl | rfl
  · exact absurd h3 (by decide)
  · exact absurd h3 (by decide)
  · exact absurd h3 (by decide)
  · exact hk

/-- The invariant holds at the start. -/
theorem cvI_start {n : ℕ} {dec : ℝ → P} {f : Fin n → Frame}
    (hn : 3 ≤ n) {s : ASt n CvCol} (hq : Quiet (cvZ 0) s)
    (hd : Function.Injective s.pos) :
    (∃ q, cvM dec f q s) ∨ ∃ p₀ u a b, cvI dec f p₀ u a b s := by
  have he : ∀ i, cvEff s i = cvZ 0 := by
    intro i
    obtain ⟨h1, h2 | h2 | h2⟩ := hq i
    · rw [cvEff_idle h2, h1]
    · rw [cvEff_pend h2]
    · rw [cvEff_move h2, h1]
  by_cases hb : cvBase s.pos
  · left
    refine ⟨_, cvM_start hb (Or.inl fun i => ⟨fun k hk => ?_, fun k hk => ?_⟩)
      (fun i => ⟨0, 0, (hq i).1, he i⟩) (fun i c y hy => ?_) (fun i y hy => ?_)⟩
    · exact (cvZ_inj ((hq i).1.symm.trans hk)).symm
    · exact (cvZ_inj ((he i).symm.trans hk)).symm
    · rcases (hq i).2 with h | h | h <;> rw [h] at hy <;> simp at hy
      exact hy.2.symm
    · rcases (hq i).2 with h | h | h <;> rw [h] at hy <;> simp at hy
      exact hy.symm
  · right
    obtain ⟨u, a, b, hl⟩ := cvLn_exists hn hd hb
    have k0 : ∀ i k, s.col i = cvZ k ∨ cvEff s i = cvZ k → k = 0 := by
      rintro i k (h | h)
      · exact (cvZ_inj ((hq i).1.symm.trans h)).symm
      · exact (cvZ_inj ((he i).symm.trans h)).symm
    refine ⟨s.pos, u, a, b, Or.inl ⟨s.pos, hl, fun i => ⟨0, 0, (hq i).1, he i, Or.inl rfl⟩,
      fun i k h _ => Or.inl (k0 i k h), fun i k h _ _ => Or.inl (k0 i k h),
      fun i k h _ h0 => absurd (k0 i k (Or.inr h)) h0, fun i k h _ _ h4 => ?_, fun i k _ => ?_,
      fun i k _ _ => ?_, fun i c y k k' hy _ _ => ?_, fun i y k hy _ => ?_⟩⟩
    · rw [k0 i k (Or.inr h)] at h4; exact absurd h4 (by decide)
    · simp [cvO, cvT]
    · simp [cvT]
    · refine ⟨by simp [cvT], ?_⟩
      rcases (hq i).2 with h | h | h <;> rw [h] at hy <;> simp at hy
      simp [cvT, hy.2]
    · rcases (hq i).2 with h | h | h <;> rw [h] at hy <;> simp at hy
      simp [cvT, hy]

/-- **Complete visibility** in constantly many epochs with constantly many colours, under ASYNC. -/
theorem cv_phase :
    Solvable Distinct Convex := by
  obtain ⟨dec, hdec⟩ := cvDense_exists
  refine ⟨CvCol, inferInstance, cvRule dec, cvZ 0, cvB, 4 + 14, by decide, fun V => ?_, ?_, ?_⟩
  · unfold cvRule; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
  · intro n hn f s₀ ev hq hd t i hi hs
    have hM : ∃ q, cvM dec f q (arun (cvRule dec) f s₀ ev t) := by
      rcases cvI_start (dec := dec) (f := f) hn hq hd with ⟨q, h⟩ | ⟨p₀, u, a, b, h⟩
      · exact ⟨q, cvM.run (T := 0) hdec h t (Nat.zero_le t)⟩
      · have h' : cvI dec f p₀ u a b (arun (cvRule dec) f s₀ ev t) := by
          clear hi hs
          induction t with
          | zero => exact h
          | succ t ih => exact ih.next hdec _
        rcases h' with ⟨p₁, h'⟩ | h'
        · obtain ⟨k, k', hk, -⟩ := h'.cz i
          have := congrArg cvLv (hk.symm.trans hi); simp at this
        · exact h'
    obtain ⟨q, hM⟩ := hM
    exact hM.exit hi hs
  · intro n hn f s₀ ev hq hd s T hE i
    obtain ⟨m, h1, h2⟩ := AEpochs.split hE
    have hM : ∃ q, cvM dec f q (arun (cvRule dec) f s₀ ev m) := by
      rcases cvI_start (dec := dec) (f := f) hn hq hd with ⟨q, h⟩ | ⟨p₀, u, a, b, h⟩
      · exact ⟨q, cvM.run (T := 0) hdec h m (Nat.zero_le m)⟩
      · refine cv_line_run (p₀ := p₀) (u := u) (a := a) (b := b) hdec (fun t => ?_) h1
        induction t with
        | zero => exact h
        | succ t ih => exact ih.next hdec _
    obtain ⟨q, hM⟩ := hM
    exact hM.reach hdec h2 i

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant
