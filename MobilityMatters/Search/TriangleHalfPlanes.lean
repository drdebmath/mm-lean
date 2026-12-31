module

public import MobilityMatters.Search.Domains
public import MobilityMatters.Search.PolygonPoints
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Half-plane description of the unit equilateral triangle

Moved verbatim (hub task #4644), with the same namespace (full names unchanged), from
`MobilityMatters/Survey/EvacuationPolygons.lean`, so that the trajectory techniques do not import a
survey file: the coordinates of the vertices, `sqrt_three_between`, the three half-planes
containing the triangle and the converse `mem_unitTriangle_of_halfplanes`.
-/

namespace MobilityMatters.Survey.EvacuationPolygons

open MobilityMatters.Search

/-- The coordinates of the first vertex. -/
lemma triangleA_coord (i : Fin 2) : triangleA i = 0 := by
  fin_cases i <;> rfl

/-- The coordinates of the second vertex. -/
lemma triangleB_coord (i : Fin 2) : triangleB i = if i = 0 then 1 else 0 := by
  fin_cases i <;> rfl

/-- The coordinates of the third vertex. -/
lemma triangleC_coord (i : Fin 2) : triangleC i = if i = 0 then (1 / 2 : ℝ) else Real.sqrt 3 / 2 := by
  fin_cases i <;> rfl

/-- The first coordinate of the first vertex. -/
lemma triangleA_coord_zero : triangleA 0 = 0 := rfl

/-- The second coordinate of the first vertex. -/
lemma triangleA_coord_one : triangleA 1 = 0 := rfl

/-- The first coordinate of the second vertex. -/
lemma triangleB_coord_zero : triangleB 0 = 1 := rfl

/-- The second coordinate of the second vertex. -/
lemma triangleB_coord_one : triangleB 1 = 0 := rfl

/-- The first coordinate of the third vertex. -/
lemma triangleC_coord_zero : triangleC 0 = (1 / 2 : ℝ) := rfl

/-- The second coordinate of the third vertex. -/
lemma triangleC_coord_one : triangleC 1 = Real.sqrt 3 / 2 := rfl

/-- The square root of `3` lies strictly between `1` and `2`. -/
lemma sqrt_three_between : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  have h0 : (0:ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

/-- The **unit equilateral triangle lies above the side that joins `(0,0)` and `(1,0)`**:
every point of the triangle has a non-negative second coordinate. -/
theorem unitTriangle_subset_above : ∀ p ∈ unitTriangle, 0 ≤ p 1 := by
  intro p hp
  have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ a * x 1 := mul_nonneg ha hx
    have h2 : 0 ≤ b * y 1 := mul_nonneg hb hy
    linarith
  have hsub : {triangleA, triangleB, triangleC} ⊆
      {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 1} := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · simp only [Set.mem_ofPred_eq, triangleA_coord_one]
      linarith
    · simp only [Set.mem_ofPred_eq, triangleB_coord_one]
      linarith
    · simp only [Set.mem_ofPred_eq, triangleC_coord_one]
      have h0 : (0:ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      linarith
  have hmem := (Convex.convexHull_subset_iff hconv).2 hsub hp
  simpa using hmem

/-- The **unit equilateral triangle lies below the side that joins `(0,0)` and
`(1/2, √3/2)`**: every point of the triangle satisfies `y ≤ √3 x`. -/
theorem unitTriangle_subset_left : ∀ p ∈ unitTriangle, p 1 ≤ Real.sqrt 3 * p 0 := by
  intro p hp
  have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ Real.sqrt 3 * q 0} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : a * x 1 ≤ a * (Real.sqrt 3 * x 0) := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * y 1 ≤ b * (Real.sqrt 3 * y 0) := mul_le_mul_of_nonneg_left hy hb
    calc a * x 1 + b * y 1 ≤ a * (Real.sqrt 3 * x 0) + b * (Real.sqrt 3 * y 0) := add_le_add h1 h2
      _ = Real.sqrt 3 * (a * x 0 + b * y 0) := by ring
  have hsub : {triangleA, triangleB, triangleC} ⊆
      {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ Real.sqrt 3 * q 0} := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · simp only [Set.mem_ofPred_eq, triangleA_coord_zero, triangleA_coord_one]
      linarith [sqrt_three_between.1]
    · simp only [Set.mem_ofPred_eq, triangleB_coord_zero, triangleB_coord_one]
      linarith [sqrt_three_between.1]
    · simp only [Set.mem_ofPred_eq, triangleC_coord_zero, triangleC_coord_one]
      linarith [sqrt_three_between.1]
  have hmem := (Convex.convexHull_subset_iff hconv).2 hsub hp
  simpa using hmem

/-- The **unit equilateral triangle lies below the side that joins `(1,0)` and
`(1/2, √3/2)`**: every point of the triangle satisfies `y ≤ √3 (1 - x)`. -/
theorem unitTriangle_subset_right :
    ∀ p ∈ unitTriangle, p 1 ≤ Real.sqrt 3 * (1 - p 0) := by
  intro p hp
  have hconv :
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ Real.sqrt 3 * (1 - q 0)} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : a * x 1 ≤ a * (Real.sqrt 3 * (1 - x 0)) := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * y 1 ≤ b * (Real.sqrt 3 * (1 - y 0)) := mul_le_mul_of_nonneg_left hy hb
    calc a * x 1 + b * y 1
        ≤ a * (Real.sqrt 3 * (1 - x 0)) + b * (Real.sqrt 3 * (1 - y 0)) := add_le_add h1 h2
      _ = Real.sqrt 3 * (a * (1 - x 0) + b * (1 - y 0)) := by ring
      _ = Real.sqrt 3 * (1 - (a * x 0 + b * y 0)) := by
        have hkey : a * (1 - x 0) + b * (1 - y 0) = 1 - (a * x 0 + b * y 0) := by
          calc a * (1 - x 0) + b * (1 - y 0) = (a + b) - (a * x 0 + b * y 0) := by ring
            _ = 1 - (a * x 0 + b * y 0) := by rw [hab]
        rw [hkey]
  have hsub : {triangleA, triangleB, triangleC} ⊆
      {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ Real.sqrt 3 * (1 - q 0)} := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · simp only [Set.mem_ofPred_eq, triangleA_coord_zero, triangleA_coord_one]
      linarith [sqrt_three_between.1]
    · simp only [Set.mem_ofPred_eq, triangleB_coord_zero, triangleB_coord_one]
      linarith [sqrt_three_between.1]
    · simp only [Set.mem_ofPred_eq, triangleC_coord_zero, triangleC_coord_one]
      linarith [sqrt_three_between.1]
  have hmem := (Convex.convexHull_subset_iff hconv).2 hsub hp
  simpa using hmem

/-- The **vertices of the unit equilateral triangle**, as a function. -/
noncomputable def triVertex : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i => match i with
  | 0 => triangleA
  | 1 => triangleB
  | 2 => triangleC

/-- **A point in the three half-planes of the triangle is in the triangle**: it is the
convex combination of the three vertices with the barycentric coordinates
`1 - x - y/√3`, `x - y/√3` and `2y/√3`, which are non-negative in the triangle. -/
lemma mem_unitTriangle_of_halfplanes {p : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 ≤ p 1) (h1 : p 1 ≤ Real.sqrt 3 * p 0) (h2 : p 1 ≤ Real.sqrt 3 * (1 - p 0)) :
    p ∈ unitTriangle := by
  rw [unitTriangle]
  have hsqrt : (0:ℝ) < Real.sqrt 3 := by
    have h0' : (0:ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  -- the barycentric coordinates of `p`
  set w : Fin 3 → ℝ := fun i => match i with
    | 0 => 1 - p 0 - p 1 / Real.sqrt 3
    | 1 => p 0 - p 1 / Real.sqrt 3
    | 2 => 2 * p 1 / Real.sqrt 3 with hw
  have hw0 : 0 ≤ w 0 := by
    simp only [hw]
    have hdiv : p 1 / Real.sqrt 3 ≤ 1 - p 0 := by
      rw [div_le_iff₀ hsqrt]
      linarith
    linarith
  have hw1 : 0 ≤ w 1 := by
    simp only [hw]
    have hdiv : p 1 / Real.sqrt 3 ≤ p 0 := by
      rw [div_le_iff₀ hsqrt]
      linarith
    linarith
  have hw2 : 0 ≤ w 2 := by
    simp only [hw]
    positivity
  have hsum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_two]
    simp [hw]
    ring
  have hmem : ∑ i : Fin 3, w i • triVertex i ∈ convexHull ℝ {triangleA, triangleB, triangleC} := by
    refine Convex.sum_mem (convex_convexHull ℝ _) (fun i _ => ?_) hsum (fun i _ => ?_)
    · fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2
    · fin_cases i
      · simp only [triVertex]
        exact subset_convexHull ℝ _ (by simp)
      · simp only [triVertex]
        exact subset_convexHull ℝ _ (by simp)
      · simp only [triVertex]
        exact subset_convexHull ℝ _ (by simp)
  have hval : ∑ i : Fin 3, w i • triVertex i = p := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_two]
    rw [WithLp.ext_iff]
    funext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    all_goals simp [hw, triVertex, triangleA, triangleB, triangleC]
    all_goals field_simp
    all_goals ring
  rw [hval] at hmem
  exact hmem

end MobilityMatters.Survey.EvacuationPolygons
