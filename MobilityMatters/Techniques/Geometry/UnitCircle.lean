module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Certifying coverage and speed on the unit circle

To prove coverage, use `exists_angle` to replace an arbitrary boundary point
by an angle in `[0, 2π]`. To bound speed along an arc, use `dist_circlePoint_le`
with the two angles. The bound holds for unwrapped angles across the origin of
the parametrization. For exact chord calculations use `dist_circlePoint_sq`.
-/

@[expose] public section

namespace MobilityMatters.Techniques.Geometry.UnitCircle

/-- The point of the unit circle at angle `θ`: the boundary of the disk, with the
arc distance between two points given by the difference of their angles. -/
noncomputable def circlePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then Real.cos θ else Real.sin θ)

@[simp] theorem circlePoint_zero (θ : ℝ) : circlePoint θ 0 = Real.cos θ := by
  rfl

@[simp] theorem circlePoint_one (θ : ℝ) : circlePoint θ 1 = Real.sin θ := by
  rfl

/-- The point of the unit circle at angle `θ` is on the boundary of the disk. -/
theorem circlePoint_mem_sphere (θ : ℝ) : circlePoint θ ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
  have h : ‖circlePoint θ‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [circlePoint, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq θ]
  exact h

/-- The squared distance between two points of the unit circle is
`2 - 2 cos (a - b)`: the chord across the arc of angle `a - b`. -/
theorem dist_circlePoint_sq (a b : ℝ) :
    dist (circlePoint a) (circlePoint b) ^ 2 = 2 - 2 * Real.cos (a - b) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  simp only [circlePoint_zero, circlePoint_one, sq_abs]
  have h1 := Real.cos_sq_add_sin_sq a
  have h2 := Real.cos_sq_add_sin_sq b
  have h3 := Real.cos_sub a b
  nlinarith

/-- **The chord between two points of the boundary is at most the arc between them**:
a robot that walks along the boundary at unit speed from the angle `a` to the angle
`b` has travelled `|a - b|`. -/
theorem dist_circlePoint_le (a b : ℝ) : dist (circlePoint a) (circlePoint b) ≤ |a - b| := by
  have hsq : dist (circlePoint a) (circlePoint b) ^ 2 ≤ (a - b) ^ 2 := by
    rw [dist_circlePoint_sq]
    have hhalf : 2 - 2 * Real.cos (a - b) = 4 * Real.sin ((a - b) / 2) ^ 2 := by
      have h := Real.sin_sq ((a - b) / 2)
      have hcos := Real.cos_two_mul ((a - b) / 2)
      have h2 : 2 * ((a - b) / 2) = a - b := by ring
      rw [h2] at hcos
      nlinarith
    rw [hhalf]
    have h := Real.sin_sq_le_sq (x := (a - b) / 2)
    nlinarith
  have hsq' : dist (circlePoint a) (circlePoint b) ^ 2 ≤ |a - b| ^ 2 := by
    rw [sq_abs]; exact hsq
  exact (sq_le_sq₀ (dist_nonneg (x := circlePoint a) (y := circlePoint b))
    (abs_nonneg (a - b))).mp hsq'

/-- Every angle has a representative in `[0, 2π]`, with the same sine and cosine. -/
theorem exists_angle_in_range (θ : ℝ) :
    ∃ θ' : ℝ, 0 ≤ θ' ∧ θ' ≤ 2 * Real.pi ∧ Real.cos θ' = Real.cos θ ∧ Real.sin θ' = Real.sin θ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set m := ⌊θ / (2 * Real.pi)⌋ with hm
  have hfloor : (m : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
  have hfloor2 : θ / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (m : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hpi).mp hfloor
  have h2 : θ < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi).mp hfloor2
  refine ⟨θ - (2 * Real.pi) * m, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [mul_comm (2 * Real.pi) m, Real.cos_sub_int_mul_two_pi θ m]
  · rw [mul_comm (2 * Real.pi) m, Real.sin_sub_int_mul_two_pi θ m]

/-- **Every point of the boundary is at some angle in `[0, 2π]`**: the boundary of the
disk is the circle of circumference `2π`. -/
theorem exists_angle (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ Metric.sphere 0 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧ circlePoint θ = p := by
  have hsum : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    have hdist : dist p (0 : EuclideanSpace ℝ (Fin 2)) = 1 := Metric.mem_sphere.mp hp
    have hnorm : ‖p‖ ^ 2 = 1 := by
      have h : dist p (0 : EuclideanSpace ℝ (Fin 2)) = ‖p‖ := by
        rw [dist_eq_norm, sub_zero]
      rw [← h, hdist]
      norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm
    exact hnorm
  have hx2 : p 0 ^ 2 ≤ 1 := by
    have hsq := sq_nonneg (p 1)
    linarith
  have hxle : p 0 ≤ 1 := by
    by_contra h
    have hx : 1 < p 0 := lt_of_not_ge h
    have : 1 < p 0 ^ 2 := by nlinarith [sq_nonneg (p 0 - 1)]
    linarith
  have hxge : -1 ≤ p 0 := by
    by_contra h
    have hx : p 0 < -1 := lt_of_not_ge h
    have : 1 < p 0 ^ 2 := by nlinarith [sq_nonneg (p 0 + 1)]
    linarith
  obtain ⟨θ, hcos⟩ : ∃ θ : ℝ, Real.cos θ = p 0 :=
    ⟨Real.arccos (p 0), Real.cos_arccos hxge hxle⟩
  have hsin : Real.sin θ ^ 2 = p 1 ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq θ
    rw [hcos] at h1
    linarith
  have hsplit : Real.sin θ = p 1 ∨ Real.sin θ = -p 1 := by
    have hz : (Real.sin θ - p 1) * (Real.sin θ + p 1) = 0 := by nlinarith [hsin]
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith
    · right; linarith
  have hexists : ∃ θ₀ : ℝ, Real.cos θ₀ = p 0 ∧ Real.sin θ₀ = p 1 := by
    rcases hsplit with h | h
    · exact ⟨θ, hcos, h⟩
    · refine ⟨-θ, ?_, ?_⟩
      · simpa using hcos
      · rw [Real.sin_neg]; linarith
  obtain ⟨θ₀, hθ₀cos, hθ₀sin⟩ := hexists
  obtain ⟨θ₁, hθ₁0, hθ₁1, hθ₁cos, hθ₁sin⟩ := exists_angle_in_range θ₀
  refine ⟨θ₁, hθ₁0, hθ₁1, ?_⟩
  have hfun : (fun i : Fin 2 => if i = 0 then Real.cos θ₁ else Real.sin θ₁) = p.ofLp := by
    funext i
    fin_cases i
    · simp [hθ₁cos, hθ₀cos]
    · simp [hθ₁sin, hθ₀sin]
  have h1 : circlePoint θ₁ = WithLp.toLp 2 p.ofLp := by
    rw [circlePoint, hfun]
  exact h1.trans (WithLp.toLp_ofLp 2 p).symm

end MobilityMatters.Techniques.Geometry.UnitCircle
