module

public import MobilityMatters.Search.Domains
public import MobilityMatters.Search.PolygonPoints
public import MobilityMatters.Search.TriangleHalfPlanes

@[expose] public section

/-!
# The unit triangle and the unit square: centroids, interiors, distances

The geometry of the polygon domains of the search models: the centroids lie in the domains and in
their interiors, the domains are convex and bounded, and the distances from the centroid.  Plain
geometry, with no model.

Moved verbatim from `Survey/EvacuationPolygons.lean` (hub task #4672; the namespace is unchanged) so
that the composed search engine (`Assemble/Search/ComposeFacts.lean`), and every technique over it,
no longer reaches a survey family.
-/

namespace MobilityMatters.Survey.EvacuationPolygons

open MobilityMatters.Search

/-! ## The domains

The five points (`squareCentroid`, `triangleCentroid`, `triangleA`, `triangleB`, `triangleC`) are
in `MobilityMatters/Search/PolygonPoints.lean` (moved verbatim on 13 Nov 2026). -/

/-- The **norm of the first vertex** is `0`. -/
lemma norm_triangleA : ‖triangleA‖ = 0 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, triangleA_coord]
  norm_num

/-- The **norm of the second vertex** is `1`. -/
lemma norm_triangleB : ‖triangleB‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, triangleB_coord]
  norm_num

/-- The **norm of the third vertex** is `1`. -/
lemma norm_triangleC : ‖triangleC‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : triangleC.ofLp 0 = (1 / 2 : ℝ) := rfl
  have h1 : triangleC.ofLp 1 = Real.sqrt 3 / 2 := rfl
  rw [h0, h1]
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [hsq]
  norm_num

/-! ## The geometry of the plane -/

/-- **A coordinate is at most the distance**: in the Euclidean plane, the difference of
two coordinates is at most the distance between the two points.  This is what lets the
robots' speed bound bound how far they can be from the starting point. -/
lemma abs_coord_le_dist (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  have hnorm : dist p q = Real.sqrt (∑ j : Fin 2, |p j - q j| ^ 2) := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, PiLp.sub_apply]
    rw [Fin.sum_univ_two]
  have hsum : |p i - q i| ^ 2 ≤ ∑ j : Fin 2, |p j - q j| ^ 2 := by
    have h : |p i - q i| ^ 2 ≤ ∑ j ∈ (Finset.univ : Finset (Fin 2)), |p j - q j| ^ 2 :=
      Finset.single_le_sum (s := (Finset.univ : Finset (Fin 2)))
        (f := fun j : Fin 2 => |p j - q j| ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa using h
  rw [hnorm]
  have h2 : |p i - q i| ^ 2 ≤ (Real.sqrt (∑ j : Fin 2, |p j - q j| ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact hsum
  nlinarith [Real.sqrt_nonneg (∑ j : Fin 2, |p j - q j| ^ 2)]

/-- The norm of a unit vector along the first axis. -/
lemma norm_unit_x (δ : ℝ) : ‖!₂[δ, 0]‖ = |δ| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  norm_num
  rw [Real.sqrt_sq_eq_abs]

/-- The norm of a unit vector along the second axis. -/
lemma norm_unit_y (δ : ℝ) : ‖!₂[0, δ]‖ = |δ| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  norm_num
  rw [Real.sqrt_sq_eq_abs]

/-- **Moving along the first axis**: the distance travelled by a robot that moves `δ`
along the first axis. -/
lemma dist_add_unit_x (p : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    dist p (p + !₂[δ, 0]) = |δ| := by
  rw [dist_eq_norm]
  have h : p - (p + !₂[δ, 0]) = -!₂[δ, 0] := by abel
  rw [h, norm_neg]
  exact norm_unit_x δ

/-- **Moving along the second axis**: the distance travelled by a robot that moves `δ`
along the second axis. -/
lemma dist_add_unit_y (p : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    dist p (p + !₂[0, δ]) = |δ| := by
  rw [dist_eq_norm]
  have h : p - (p + !₂[0, δ]) = -!₂[0, δ] := by abel
  rw [h, norm_neg]
  exact norm_unit_y δ

/-! ## The geometry of the unit square -/

/-- The **coordinate of the centre of the unit square**: it is `1/2` in both
coordinates. -/
lemma squareCentroid_coord (i : Fin 2) : squareCentroid i = (1 / 2 : ℝ) := by
  fin_cases i <;> rfl

/-- The **centre of the unit square is in the unit square**. -/
theorem squareCentroid_mem_unitSquare : squareCentroid ∈ unitSquare := by
  simp only [unitSquare, Set.mem_ofPred_eq]
  intro i
  rw [squareCentroid_coord i]
  norm_num

/-- The **unit square is convex**. -/
theorem convex_unitSquare : Convex ℝ unitSquare := by
  intro x hx y hy a b ha hb hab i
  have hx' : x i ∈ Set.Icc (0:ℝ) 1 := by
    simp only [unitSquare, Set.mem_ofPred_eq] at hx
    exact hx i
  have hy' : y i ∈ Set.Icc (0:ℝ) 1 := by
    simp only [unitSquare, Set.mem_ofPred_eq] at hy
    exact hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc] at hx' hy' ⊢
  constructor
  · have h1 : 0 ≤ a * x i := mul_nonneg ha hx'.1
    have h2 : 0 ≤ b * y i := mul_nonneg hb hy'.1
    linarith
  · have h1 : a * x i ≤ a * 1 := mul_le_mul_of_nonneg_left hx'.2 ha
    have h2 : b * y i ≤ b * 1 := mul_le_mul_of_nonneg_left hy'.2 hb
    linarith

/-- The **unit square is bounded**. -/
theorem isBounded_unitSquare : Bornology.IsBounded unitSquare := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, ?_⟩
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 := hp 0
  have h1 := hp 1
  simp only [Set.mem_Icc] at h0 h1
  simp only [Real.norm_eq_abs]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  rw [abs_of_nonneg h0.1, abs_of_nonneg h1.1]
  nlinarith

/-- The **centre of the unit square is an interior point of it**: the ball of radius
`1/2` around it is inside the square. -/
theorem squareCentroid_mem_interior : squareCentroid ∈ interior unitSquare := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro p hp
  have hdist : dist p squareCentroid < 1 / 2 := Metric.mem_ball.mp hp
  simp only [unitSquare, Set.mem_ofPred_eq]
  intro i
  rw [Set.mem_Icc]
  have h := abs_coord_le_dist p squareCentroid i
  rw [squareCentroid_coord i] at h
  have h' : |p i - 1 / 2| < 1 / 2 := lt_of_le_of_lt h hdist
  have h'' := (abs_lt.mp h')
  constructor <;> linarith

/-- The first coordinate of the diagonal unit vector. -/
lemma coord_vec_diag_zero (δ : ℝ) : (![-δ, -δ] : Fin 2 → ℝ) 0 = -δ := rfl

/-- The second coordinate of the diagonal unit vector. -/
lemma coord_vec_diag_one (δ : ℝ) : (![-δ, -δ] : Fin 2 → ℝ) 1 = -δ := rfl

/-- The first coordinate of the diagonal unit vector. -/
lemma coord_vec_diag_pos_zero (δ : ℝ) : (![δ, δ] : Fin 2 → ℝ) 0 = δ := rfl

/-- The second coordinate of the diagonal unit vector. -/
lemma coord_vec_diag_pos_one (δ : ℝ) : (![δ, δ] : Fin 2 → ℝ) 1 = δ := rfl

/-- The first coordinate of the unit vector along the second axis. -/
lemma coord_vec_y_zero (δ : ℝ) : (![0, δ] : Fin 2 → ℝ) 0 = 0 := rfl

/-- The second coordinate of the unit vector along the second axis. -/
lemma coord_vec_y_one (δ : ℝ) : (![0, δ] : Fin 2 → ℝ) 1 = δ := rfl

/-- The first coordinate of the unit vector along the first axis. -/
lemma coord_vec_x_zero (δ : ℝ) : (![δ, 0] : Fin 2 → ℝ) 0 = δ := rfl

/-- The second coordinate of the unit vector along the first axis. -/
lemma coord_vec_x_one (δ : ℝ) : (![δ, 0] : Fin 2 → ℝ) 1 = 0 := rfl

/-- The coordinate of the diagonal unit vector. -/
lemma coord_unit_diag (i : Fin 2) (δ : ℝ) : (!₂[-δ, -δ]) i = -δ := by
  fin_cases i <;> rfl

/-- The coordinate of the diagonal unit vector. -/
lemma coord_unit_diag_pos (i : Fin 2) (δ : ℝ) : (!₂[δ, δ]) i = δ := by
  fin_cases i <;> rfl

/-- **Stepping to the lower left**: the distance travelled by a robot that moves `δ` in
both coordinates, in the negative direction. -/
lemma dist_add_diag (e : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (hδ : 0 ≤ δ) :
    dist e (e + !₂[-δ, -δ]) ≤ 2 * δ := by
  have hneg : (-δ:ℝ) ≤ 0 := by linarith
  rw [dist_eq_norm]
  have h : e - (e + !₂[-δ, -δ]) = -!₂[-δ, -δ] := by abel
  rw [h, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  rw [coord_vec_diag_zero, coord_vec_diag_one]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith, ?_⟩
  simp only [abs_of_nonpos hneg]
  nlinarith

/-- **Stepping to the upper right**: the distance travelled by a robot that moves `δ` in
both coordinates, in the positive direction. -/
lemma dist_add_diag_pos (e : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (hδ : 0 ≤ δ) :
    dist e (e + !₂[δ, δ]) ≤ 2 * δ := by
  have hpos : (0:ℝ) ≤ δ := hδ
  rw [dist_eq_norm]
  have h : e - (e + !₂[δ, δ]) = -!₂[δ, δ] := by abel
  rw [h, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  rw [coord_vec_diag_pos_zero, coord_vec_diag_pos_one]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith, ?_⟩
  simp only [abs_of_nonneg hpos]
  nlinarith

/-- **Stepping out of the square**: if the `i`-th coordinate of `e` is `0` or `1`, then
`e` is within distance `2 δ` of a point outside the square. -/
lemma step_out_of_square (e : EuclideanSpace ℝ (Fin 2)) (i : Fin 2)
    (hi : e i = 0 ∨ e i = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ p, dist e p ≤ 2 * δ ∧ p i ∉ Set.Icc (0:ℝ) 1 := by
  rcases hi with hie | hie
  · refine ⟨e + !₂[-δ, -δ], ?_, ?_⟩
    · exact dist_add_diag e δ (le_of_lt hδ)
    · rw [PiLp.add_apply, coord_unit_diag i δ, hie, Set.mem_Icc]
      intro hmem
      rcases hmem with ⟨h1, h2⟩
      linarith
  · refine ⟨e + !₂[δ, δ], ?_, ?_⟩
    · exact dist_add_diag_pos e δ (le_of_lt hδ)
    · rw [PiLp.add_apply, coord_unit_diag_pos i δ, hie, Set.mem_Icc]
      intro hmem
      rcases hmem with ⟨h1, h2⟩
      linarith

/-- **The exits of the square are on its boundary**: a point of the square with a
coordinate `0` or `1` is not an interior point of the square, and it is in the square,
so it is on its frontier. -/
theorem squareExit_mem_frontier {e : EuclideanSpace ℝ (Fin 2)} (h : SquareExit e) :
    e ∈ frontier unitSquare := by
  refine (mem_frontier_iff_notMem_interior (hx := h.1)).2 ?_
  intro heint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at heint
  obtain ⟨ε, hε, hball⟩ := heint
  obtain ⟨i, hi⟩ := h.2
  set δ := min (ε / 4) (1 / 2) with hδ
  have hδpos : 0 < δ := by
    have : 0 < min (ε / 4) (1 / 2) := lt_min (by positivity) (by norm_num)
    simpa [hδ] using this
  obtain ⟨p, hdist, hpout⟩ := step_out_of_square e i hi δ hδpos
  have hmem : p ∈ Metric.ball e ε := by
    rw [Metric.mem_ball, dist_comm]
    have hle : min (ε / 4) (1 / 2) ≤ ε / 4 := min_le_left _ _
    linarith
  have hmem' : p i ∈ Set.Icc (0:ℝ) 1 := by
    have hp' : p ∈ unitSquare := hball hmem
    simp only [unitSquare, Set.mem_ofPred_eq] at hp'
    exact hp' i
  exact hpout hmem' 

/-- The **corner `(0,0)` of the unit square is one of its exits**: it is in the square
and its first coordinate is `0`. -/
lemma squareCorner_exit : SquareExit (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨?_, 0, Or.inl ?_⟩
  · simp only [unitSquare, Set.mem_ofPred_eq]
    intro i
    fin_cases i <;> simp
  · rfl

/-- **The square is an instance of the general domain**: it is a bounded convex domain,
the robots start at an interior point of it, and the exit is on its frontier. -/
theorem square_anyDomainExit {e : EuclideanSpace ℝ (Fin 2)} (h : SquareExit e) :
    AnyDomainExit unitSquare squareCentroid e := by
  refine ⟨convex_unitSquare, isBounded_unitSquare, squareCentroid_mem_interior, ?_⟩
  exact squareExit_mem_frontier h

/-! ## The geometry of the unit equilateral triangle -/

/-- The **unit equilateral triangle is convex**: it is the convex hull of its three
vertices. -/
theorem convex_unitTriangle : Convex ℝ unitTriangle := by
  rw [unitTriangle]
  exact convex_convexHull ℝ _

/-- The **three vertices of the unit equilateral triangle are in it**. -/
theorem triangleVertices_mem_unitTriangle :
    triangleA ∈ unitTriangle ∧ triangleB ∈ unitTriangle ∧ triangleC ∈ unitTriangle := by
  rw [unitTriangle]
  have hsub : {triangleA, triangleB, triangleC} ⊆ convexHull ℝ {triangleA, triangleB, triangleC} :=
    subset_convexHull ℝ _
  exact ⟨hsub (by simp), hsub (by simp), hsub (by simp)⟩

/-- The **centroid of the unit equilateral triangle is in it**: it is the midpoint of a
vertex and of the midpoint of the opposite side. -/
theorem triangleCentroid_mem_unitTriangle : triangleCentroid ∈ unitTriangle := by
  rw [unitTriangle]
  have hconv : Convex ℝ (convexHull ℝ {triangleA, triangleB, triangleC}) := convex_convexHull ℝ _
  have hA : triangleA ∈ convexHull ℝ {triangleA, triangleB, triangleC} :=
    subset_convexHull ℝ _ (by simp)
  have hB : triangleB ∈ convexHull ℝ {triangleA, triangleB, triangleC} :=
    subset_convexHull ℝ _ (by simp)
  have hC : triangleC ∈ convexHull ℝ {triangleA, triangleB, triangleC} :=
    subset_convexHull ℝ _ (by simp)
  -- the midpoint of the side that joins `(1,0)` and `(1/2, √3/2)`
  have hm : (1 / 2 : ℝ) • triangleB + (1 / 2 : ℝ) • triangleC ∈
      convexHull ℝ {triangleA, triangleB, triangleC} :=
    hconv hB hC (by norm_num) (by norm_num) (by norm_num)
  -- and the centroid is two thirds of the way from `(0,0)` to that midpoint
  have hval : (1 / 3 : ℝ) • triangleA +
      ((2 / 3 : ℝ) • ((1 / 2 : ℝ) • triangleB + (1 / 2 : ℝ) • triangleC)) = triangleCentroid := by
    rw [WithLp.ext_iff]
    funext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [triangleA, triangleB, triangleC, triangleCentroid] <;> ring
  rw [← hval]
  exact hconv hA hm (by norm_num) (by norm_num) (by norm_num)

/-- The **unit equilateral triangle is bounded**: it is inside the closed unit ball. -/
theorem isBounded_unitTriangle : Bornology.IsBounded unitTriangle := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, ?_⟩
  intro p hp
  have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    convex_closedBall _ _
  have hsub : {triangleA, triangleB, triangleC} ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_triangleA]
      norm_num
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_triangleB]
      norm_num
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_triangleC]
      norm_num
  exact (Convex.convexHull_subset_iff hconv).2 hsub hp

/-- The **vertices of the unit equilateral triangle are on its boundary**. -/
theorem triangleVertex_mem_frontier :
    triangleA ∈ frontier unitTriangle ∧ triangleB ∈ frontier unitTriangle ∧
      triangleC ∈ frontier unitTriangle := by
  have hmem : triangleA ∈ unitTriangle ∧ triangleB ∈ unitTriangle ∧
      triangleC ∈ unitTriangle := triangleVertices_mem_unitTriangle
  -- a point below the side that joins `(0,0)` and `(1,0)` is outside the triangle
  have hbelow : ∀ p, p 1 < 0 → p ∉ unitTriangle := by
    intro p hp1 hp2
    exact absurd (unitTriangle_subset_above p hp2) (by linarith)
  -- a point to the left of the side that joins `(0,0)` and `(1/2, √3/2)` is outside
  have hleft : ∀ p, p 1 > Real.sqrt 3 * p 0 → p ∉ unitTriangle := by
    intro p hp1 hp2
    exact absurd (unitTriangle_subset_left p hp2) (by linarith)
  have hA : triangleA ∉ interior unitTriangle := by
    intro hA
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hA
    obtain ⟨ε, hε, hball⟩ := hA
    have hmem' : triangleA + !₂[0, -(ε / 2)] ∉ unitTriangle := by
      apply hbelow
      simp only [PiLp.add_apply, coord_vec_y_one, triangleA_coord_one]
      linarith
    have hball' : triangleA + !₂[0, -(ε / 2)] ∈ Metric.ball triangleA ε := by
      rw [Metric.mem_ball, dist_comm, dist_add_unit_y]
      have habs : |-(ε / 2)| = ε / 2 := by
        have : -(ε / 2:ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos this]
        linarith
      rw [habs]
      linarith
    exact hmem' (hball hball')
  have hB : triangleB ∉ interior unitTriangle := by
    intro hB
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hB
    obtain ⟨ε, hε, hball⟩ := hB
    have hmem' : triangleB + !₂[0, -(ε / 2)] ∉ unitTriangle := by
      apply hbelow
      simp only [PiLp.add_apply, coord_vec_y_one, triangleB_coord_one]
      linarith
    have hball' : triangleB + !₂[0, -(ε / 2)] ∈ Metric.ball triangleB ε := by
      rw [Metric.mem_ball, dist_comm, dist_add_unit_y]
      have habs : |-(ε / 2)| = ε / 2 := by
        have : -(ε / 2:ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos this]
        linarith
      rw [habs]
      linarith
    exact hmem' (hball hball')
  have hC : triangleC ∉ interior unitTriangle := by
    intro hC
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hC
    obtain ⟨ε, hε, hball⟩ := hC
    have hmem' : triangleC + !₂[-(ε / 2), 0] ∉ unitTriangle := by
      apply hleft
      simp only [PiLp.add_apply, coord_vec_x_zero, coord_vec_x_one, triangleC_coord_zero,
        triangleC_coord_one]
      have hpos : (0:ℝ) < Real.sqrt 3 := by
        have h0 : (0:ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
        have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith
      nlinarith
    have hball' : triangleC + !₂[-(ε / 2), 0] ∈ Metric.ball triangleC ε := by
      rw [Metric.mem_ball, dist_comm, dist_add_unit_x]
      have habs : |-(ε / 2)| = ε / 2 := by
        have : -(ε / 2:ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos this]
        linarith
      rw [habs]
      linarith
    exact hmem' (hball hball')
  refine ⟨(mem_frontier_iff_notMem_interior (hx := hmem.1)).2 hA, ?_, ?_⟩
  · exact (mem_frontier_iff_notMem_interior (hx := hmem.2.1)).2 hB
  · exact (mem_frontier_iff_notMem_interior (hx := hmem.2.2)).2 hC

/-- The **centroid of the unit equilateral triangle is an interior point of it**: the
ball of radius `1/12` around it is inside the triangle. -/
theorem triangleCentroid_mem_interior : triangleCentroid ∈ interior unitTriangle := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 12, by norm_num, ?_⟩
  intro p hp
  have hdist : dist p triangleCentroid < 1 / 12 := Metric.mem_ball.mp hp
  have h0 := abs_coord_le_dist p triangleCentroid 0
  have h1 := abs_coord_le_dist p triangleCentroid 1
  have hc0 : triangleCentroid 0 = (1 / 2 : ℝ) := rfl
  have hc1 : triangleCentroid 1 = Real.sqrt 3 / 6 := rfl
  rw [hc0] at h0
  rw [hc1] at h1
  -- the coordinate estimates
  have hx0 : 5 / 12 < p 0 := by
    have habs : |p 0 - 1 / 2| < 1 / 12 := lt_of_le_of_lt h0 hdist
    have := (abs_lt.mp habs).1
    linarith
  have hx1 : p 0 < 7 / 12 := by
    have habs : |p 0 - 1 / 2| < 1 / 12 := lt_of_le_of_lt h0 hdist
    have := (abs_lt.mp habs).2
    linarith
  have hy0 : Real.sqrt 3 / 6 - 1 / 12 < p 1 := by
    have habs : |p 1 - Real.sqrt 3 / 6| < 1 / 12 := lt_of_le_of_lt h1 hdist
    have := (abs_lt.mp habs).1
    linarith
  have hy1 : p 1 < Real.sqrt 3 / 6 + 1 / 12 := by
    have habs : |p 1 - Real.sqrt 3 / 6| < 1 / 12 := lt_of_le_of_lt h1 hdist
    have := (abs_lt.mp habs).2
    linarith
  have hsqrt : (0:ℝ) < Real.sqrt 3 := by
    have h0' : (0:ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hbig : Real.sqrt 3 * (5 / 12) > Real.sqrt 3 / 6 + 1 / 12 := by
    have : (3:ℝ) * Real.sqrt 3 > 1 := by nlinarith [sqrt_three_between.1]
    nlinarith
  -- the three half-planes
  have ha : 0 ≤ p 1 := by
    have : Real.sqrt 3 / 6 > 1 / 6 := by nlinarith [sqrt_three_between.1]
    linarith
  have hb : p 1 ≤ Real.sqrt 3 * p 0 := by
    have hmul : Real.sqrt 3 * (5 / 12) < Real.sqrt 3 * p 0 :=
      mul_lt_mul_of_pos_left hx0 hsqrt
    linarith
  have hc : p 1 ≤ Real.sqrt 3 * (1 - p 0) := by
    have hmul : Real.sqrt 3 * (5 / 12) < Real.sqrt 3 * (1 - p 0) := by
      have : 5 / 12 < 1 - p 0 := by linarith
      exact mul_lt_mul_of_pos_left this hsqrt
    linarith
  exact mem_unitTriangle_of_halfplanes ha hb hc

/-- **The triangle is an instance of the general domain**: it is a bounded convex
domain, the robots start at an interior point of it, and the exit is on its frontier. -/
theorem triangle_anyDomainExit {e : EuclideanSpace ℝ (Fin 2)} (h : TriangleExit e) :
    AnyDomainExit unitTriangle triangleCentroid e := by
  refine ⟨convex_unitTriangle, isBounded_unitTriangle, triangleCentroid_mem_interior, ?_⟩
  exact h

/-- The **centroid of the unit equilateral triangle is at a positive distance from its
vertices**: the robots do not start at the exit. -/
theorem dist_triangleCentroid_vertexA : 0 < dist triangleCentroid triangleA := by
  rw [dist_pos]
  intro h
  have h1 : triangleCentroid 1 = triangleA 1 := by
    have h1' := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp [triangleCentroid, triangleA] at h1'
  simp [triangleCentroid, triangleA] at h1

end MobilityMatters.Survey.EvacuationPolygons
