module

public import MobilityMatters.Search.Domains
public import MobilityMatters.Search.PolygonPoints
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The non-obtuse triangles by their side lengths (hub task 389)

[Georgiou2026Triangle] (arXiv 2209.08544) evacuates two wireless robots from the boundary of a
non-obtuse triangle with sides `a ≥ b ≥ c` in time `(a+b+c)/2` (Theorem 1, p. 4).  This file has the
triangle of given sides in a **canonical placement**, the sides read back from the domain, and the
start of the optimal algorithm.  It is below the core of the geometric-search engine
(`Assemble/Search/Core.lean`), whose real parameters read the sides.

The placement: the shortest side `c = AB` on the first axis, `A = (0,0)`, `B = (c,0)`, the third
vertex `C` above it with `|BC| = a` and `|AC| = b`.  Evacuation does not change under an isometry of
the plane, so this fixes no more than the names of the vertices.

| source | Lean name | status |
|---|---|---|
| the triangles of [Georgiou2026Triangle], p. 4 (non-obtuse, `a ≥ b ≥ c`) | `NonObtuseSides`, `canonTriangle` | DEFINED |
| the sides are determined by the domain | `canonTriangle_injective`, `triSides_canonTriangle` | PROVED |
| the unit equilateral triangle is the instance `a = b = c = 1` | `canonTriangle_one`, `triSides_unitTriangle` | PROVED |
| the best start ([Georgiou2026Triangle] Lemmas 15 and 18, pp. 19-20) | `perimeterSplitPoint` | DEFINED |
| both boundary paths from it to the opposite vertex have length `(a+b+c)/2` | `perimeterSplitPoint_path_left`, `perimeterSplitPoint_path_right` | PROVED |
| [Georgiou2026Triangle] Theorem 1 itself (upper and lower bound) | - | NOT STATED here (a row of the model) |
-/

namespace MobilityMatters.Search

/-- **The sides of a non-obtuse triangle**, longest first: `a ≥ b ≥ c > 0`, the triangle
inequality `a < b + c`, and no obtuse angle (`a² ≤ b² + c²`, the angle opposite to the longest
side) [Georgiou2026Triangle, Theorem 1]. -/
def NonObtuseSides (a b c : ℝ) : Prop :=
  b ≤ a ∧ c ≤ b ∧ 0 < c ∧ a < b + c ∧ a ^ 2 ≤ b ^ 2 + c ^ 2

/-- The first coordinate of the vertex `C`, from `|AC| = b` and `|BC| = a`. -/
noncomputable def apexX (a b c : ℝ) : ℝ := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * c)

/-- The second coordinate of the vertex `C`: the height of the triangle over the side `c`. -/
noncomputable def apexY (a b c : ℝ) : ℝ := Real.sqrt (b ^ 2 - apexX a b c ^ 2)

/-- The vertex `C`, opposite to the shortest side. -/
noncomputable def apex (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[apexX a b c, apexY a b c]

/-- **The triangle with the sides `a`, `b`, `c`** in the canonical placement: `A = (0,0)`,
`B = (c,0)` and `C` above them, `|BC| = a`, `|AC| = b`. -/
noncomputable def canonTriangle (a b c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {!₂[0, 0], !₂[c, 0], apex a b c}

/-- **The point that halves the perimeter with the vertex `C`**: the point `P` of the shortest side
with `|PA| = (a+c-b)/2`, at distance `(a-b)/2` from the midpoint of the side.  It is the start of
the optimal algorithm [Georgiou2026Triangle, Lemmas 15 and 18]. -/
noncomputable def perimeterSplitPoint (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(a + c - b) / 2, 0]

/-! ## The three vertices -/

section Sides

variable {a b c : ℝ}

theorem NonObtuseSides.c_pos (h : NonObtuseSides a b c) : 0 < c := h.2.2.1

theorem NonObtuseSides.b_pos (h : NonObtuseSides a b c) : 0 < b := h.c_pos.trans_le h.2.1

theorem NonObtuseSides.a_pos (h : NonObtuseSides a b c) : 0 < a := h.b_pos.trans_le h.1

/-- The unit equilateral triangle is non-obtuse. -/
theorem nonObtuseSides_one : NonObtuseSides 1 1 1 := by
  unfold NonObtuseSides; norm_num

theorem two_mul_apexX (h : NonObtuseSides a b c) :
    2 * c * apexX a b c = b ^ 2 + c ^ 2 - a ^ 2 := by
  have := h.c_pos
  unfold apexX
  field_simp

theorem apexX_nonneg (h : NonObtuseSides a b c) : 0 ≤ apexX a b c :=
  div_nonneg (by linarith [h.2.2.2.2]) (by linarith [h.c_pos])

theorem apexX_lt (h : NonObtuseSides a b c) : apexX a b c < b := by
  have h1 := two_mul_apexX h
  obtain ⟨hab, hbc, hc, ht, -⟩ := h
  have : 0 < 2 * c * (b - apexX a b c) := by nlinarith
  linarith [pos_of_mul_pos_right this (by linarith : (0 : ℝ) ≤ 2 * c)]

theorem height_sq_pos (h : NonObtuseSides a b c) : 0 < b ^ 2 - apexX a b c ^ 2 := by
  nlinarith [apexX_nonneg h, apexX_lt h]

theorem apexY_pos (h : NonObtuseSides a b c) : 0 < apexY a b c := Real.sqrt_pos.mpr (height_sq_pos h)

theorem apexY_sq (h : NonObtuseSides a b c) : apexY a b c ^ 2 = b ^ 2 - apexX a b c ^ 2 :=
  Real.sq_sqrt (height_sq_pos h).le

/-- **The side `AC` has length `b`.** -/
theorem dist_A_apex (h : NonObtuseSides a b c) :
    dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) (apex a b c) = b := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  show √((0 - apexX a b c) ^ 2 + (0 - apexY a b c) ^ 2) = b
  rw [show (0 - apexX a b c) ^ 2 + (0 - apexY a b c) ^ 2 = b ^ 2 by linarith [apexY_sq h],
    Real.sqrt_sq h.b_pos.le]

/-- **The side `BC` has length `a`.** -/
theorem dist_B_apex (h : NonObtuseSides a b c) :
    dist (!₂[c, 0] : EuclideanSpace ℝ (Fin 2)) (apex a b c) = a := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  show √((c - apexX a b c) ^ 2 + (0 - apexY a b c) ^ 2) = a
  rw [show (c - apexX a b c) ^ 2 + (0 - apexY a b c) ^ 2 = a ^ 2 by
    linarith [apexY_sq h, two_mul_apexX h], Real.sqrt_sq h.a_pos.le]

/-- The distance of two points of the first axis. -/
theorem dist_axis (s t : ℝ) :
    dist (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) !₂[t, 0] = |s - t| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  show √((s - t) ^ 2 + (0 - 0) ^ 2) = |s - t|
  rw [sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

/-- **The side `AB` has length `c`.** -/
theorem dist_A_B (h : NonObtuseSides a b c) :
    dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[c, 0] = c := by
  rw [dist_axis, zero_sub, abs_neg, abs_of_pos h.c_pos]

/-- **Heron's formula**: the height over the side `c` is twice the area over `c`. -/
theorem heron (h : NonObtuseSides a b c) :
    c * apexY a b c / 2 =
      Real.sqrt ((a + b + c) / 2 * ((a + b + c) / 2 - a) * ((a + b + c) / 2 - b) *
        ((a + b + c) / 2 - c)) := by
  have h0 : 0 ≤ c * apexY a b c / 2 := by
    have := h.c_pos; have := apexY_pos h; positivity
  rw [← Real.sqrt_sq h0]
  congr 1
  have h1 := apexY_sq h
  have h2 := two_mul_apexX h
  have h3 : (c * apexY a b c / 2) ^ 2 = (4 * c ^ 2 * b ^ 2 - (2 * c * apexX a b c) ^ 2) / 16 := by
    rw [div_pow, mul_pow, h1]; ring
  rw [h3, h2]
  ring

/-! ## The triangle as an intersection of three half-planes -/

/-- **The points of a triangle with one side on the first axis**: above that side and on the inner
side of the other two. -/
theorem mem_hull_iff {c x y : ℝ} (hc : 0 < c) (hy : 0 < y) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ convexHull ℝ ({!₂[0, 0], !₂[c, 0], !₂[x, y]} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 ≤ p 1 ∧ x * p 1 ≤ y * p 0 ∧ (c - x) * p 1 ≤ y * (c - p 0) := by
  constructor
  · have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) |
        0 ≤ p 1 ∧ x * p 1 ≤ y * p 0 ∧ (c - x) * p 1 ≤ y * (c - p 0)} := by
      rintro p ⟨hp1, hp2, hp3⟩ q ⟨hq1, hq2, hq3⟩ s t hs ht hst
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by positivity, ?_, ?_⟩
      · linarith [mul_le_mul_of_nonneg_left hp2 hs, mul_le_mul_of_nonneg_left hq2 ht]
      · have h1 : y * c = s * (y * c) + t * (y * c) := by rw [← add_mul, hst, one_mul]
        linarith [mul_le_mul_of_nonneg_left hp3 hs, mul_le_mul_of_nonneg_left hq3 ht]
    refine fun hp => convexHull_min ?_ hconv hp
    rintro q (rfl | rfl | rfl)
    · show (0 : ℝ) ≤ 0 ∧ x * 0 ≤ y * 0 ∧ (c - x) * 0 ≤ y * (c - 0)
      refine ⟨le_rfl, by simp, ?_⟩
      rw [mul_zero, sub_zero]; positivity
    · show (0 : ℝ) ≤ 0 ∧ x * 0 ≤ y * c ∧ (c - x) * 0 ≤ y * (c - c)
      refine ⟨le_rfl, ?_, by simp⟩
      rw [mul_zero]; positivity
    · show (0 : ℝ) ≤ y ∧ x * y ≤ y * x ∧ (c - x) * y ≤ y * (c - x)
      exact ⟨hy.le, (mul_comm _ _).le, (mul_comm _ _).le⟩
  · rintro ⟨h1, h2, h3⟩
    set S : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[0, 0], !₂[c, 0], !₂[x, y]} with hS
    let γ : ℝ := p 1 / y
    let β : ℝ := (y * p 0 - x * p 1) / (c * y)
    let α : ℝ := (y * (c - p 0) - (c - x) * p 1) / (c * y)
    have hγ : 0 ≤ γ := div_nonneg h1 hy.le
    have hβ : 0 ≤ β := div_nonneg (by linarith) (by positivity)
    have hα : 0 ≤ α := div_nonneg (by linarith) (by positivity)
    have hsum : α + β + γ = 1 := by
      simp only [α, β, γ]; field_simp; ring
    have h := (convex_convexHull ℝ S).sum_mem (t := Finset.univ) (w := ![α, β, γ])
      (z := ![!₂[0, 0], !₂[c, 0], !₂[x, y]])
      (by intro i _; fin_cases i <;> assumption)
      (by rw [Fin.sum_univ_three]; exact hsum)
      (by
        intro i _
        apply subset_convexHull
        fin_cases i <;> simp [hS])
    have hp : p = ∑ i, (![α, β, γ] : Fin 3 → ℝ) i •
        (![!₂[0, 0], !₂[c, 0], !₂[x, y]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) i := by
      rw [Fin.sum_univ_three]
      ext i
      fin_cases i
      · show p 0 = α * 0 + β * c + γ * x
        simp only [β, γ]; field_simp; ring
      · show p 1 = α * 0 + β * 0 + γ * y
        simp only [γ]; field_simp; ring
    rw [hp]; exact h

theorem mem_canonTriangle (h : NonObtuseSides a b c) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ canonTriangle a b c ↔ 0 ≤ p 1 ∧ apexX a b c * p 1 ≤ apexY a b c * p 0 ∧
      (c - apexX a b c) * p 1 ≤ apexY a b c * (c - p 0) :=
  mem_hull_iff h.c_pos (apexY_pos h) p

/-- The points of the side `AB` are in the triangle. -/
theorem base_mem_canonTriangle_iff (h : NonObtuseSides a b c) (t : ℝ) :
    !₂[t, 0] ∈ canonTriangle a b c ↔ 0 ≤ t ∧ t ≤ c := by
  have hy := apexY_pos h
  rw [mem_canonTriangle h]
  show (0 : ℝ) ≤ 0 ∧ apexX a b c * 0 ≤ apexY a b c * t ∧
    (c - apexX a b c) * 0 ≤ apexY a b c * (c - t) ↔ _
  rw [mul_zero, mul_zero, mul_nonneg_iff_of_pos_left hy, mul_nonneg_iff_of_pos_left hy, sub_nonneg]
  simp

theorem apex_mem_canonTriangle : apex a b c ∈ canonTriangle a b c :=
  subset_convexHull ℝ _ (Or.inr (Or.inr rfl))

theorem isCompact_canonTriangle : IsCompact (canonTriangle a b c) :=
  (Set.toFinite _).isCompact_convexHull ℝ

theorem isClosed_canonTriangle : IsClosed (canonTriangle a b c) := isCompact_canonTriangle.isClosed

theorem convex_canonTriangle : Convex ℝ (canonTriangle a b c) := convex_convexHull ℝ _

/-- **A point of the triangle with a non-interior direction is on the boundary**: if the points
`p + t • v`, `t > 0`, are outside, then `p` is on the boundary. -/
theorem mem_frontier_of_exit {D : Set (EuclideanSpace ℝ (Fin 2))} {p v : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D) (hv : ∀ t : ℝ, 0 < t → p + t • v ∉ D) : p ∈ frontier D := by
  refine ⟨subset_closure hp, fun hint => ?_⟩
  have hcont : Continuous fun t : ℝ => p + t • v := by fun_prop
  have hopen : IsOpen ((fun t : ℝ => p + t • v) ⁻¹' interior D) := isOpen_interior.preimage hcont
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => p + t • v) ⁻¹' interior D := by simpa using hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  exact hv (ε / 2) (by linarith) (interior_subset (hball this))

/-- **The points of the side `AB` are on the boundary.** -/
theorem base_mem_frontier (h : NonObtuseSides a b c) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ c) :
    !₂[t, 0] ∈ frontier (canonTriangle a b c) := by
  refine mem_frontier_of_exit (v := !₂[0, -1]) ((base_mem_canonTriangle_iff h t).2 ⟨h0, h1⟩) ?_
  intro s hs hmem
  have := ((mem_canonTriangle h _).1 hmem).1
  have h2 : (0 : ℝ) ≤ 0 + s * (-1) := this
  linarith

/-- **The vertex `C` is on the boundary.** -/
theorem apex_mem_frontier (h : NonObtuseSides a b c) :
    apex a b c ∈ frontier (canonTriangle a b c) := by
  refine mem_frontier_of_exit (v := !₂[0, 1]) apex_mem_canonTriangle ?_
  intro s hs hmem
  obtain ⟨-, h2, h3⟩ := (mem_canonTriangle h _).1 hmem
  have h2' : apexX a b c * (apexY a b c + s * 1) ≤ apexY a b c * (apexX a b c + s * 0) := h2
  have h3' : (c - apexX a b c) * (apexY a b c + s * 1) ≤
      apexY a b c * (c - (apexX a b c + s * 0)) := h3
  nlinarith [mul_pos h.c_pos hs]

/-! ## The sides are determined by the domain -/

theorem canonTriangle_le {a' b' c' : ℝ} (h : NonObtuseSides a b c) (h' : NonObtuseSides a' b' c')
    (hsub : canonTriangle a b c ⊆ canonTriangle a' b' c') : c ≤ c' ∧ apexY a b c ≤ apexY a' b' c' ∧
      (apexY a b c = apexY a' b' c' → apexX a' b' c' ≤ apexX a b c) := by
  have hB := hsub ((base_mem_canonTriangle_iff h c).2 ⟨h.c_pos.le, le_rfl⟩)
  obtain ⟨-, h2, h3⟩ := (mem_canonTriangle h' _).1 (hsub (apex_mem_canonTriangle (a := a)))
  change apexX a' b' c' * apexY a b c ≤ apexY a' b' c' * apexX a b c at h2
  change (c' - apexX a' b' c') * apexY a b c ≤ apexY a' b' c' * (c' - apexX a b c) at h3
  refine ⟨((base_mem_canonTriangle_iff h' c).1 hB).2, ?_, ?_⟩
  · exact le_of_mul_le_mul_left (by linarith : c' * apexY a b c ≤ c' * apexY a' b' c') h'.c_pos
  · intro heq
    rw [heq, mul_comm] at h2
    exact le_of_mul_le_mul_left h2 (apexY_pos h')

/-- **The sorted sides are determined by the triangle.** -/
theorem canonTriangle_injective {a' b' c' : ℝ} (h : NonObtuseSides a b c)
    (h' : NonObtuseSides a' b' c') (heq : canonTriangle a b c = canonTriangle a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨hc1, hy1, hx1⟩ := canonTriangle_le h h' heq.subset
  obtain ⟨hc2, hy2, hx2⟩ := canonTriangle_le h' h heq.symm.subset
  have hc := le_antisymm hc1 hc2
  have hy := le_antisymm hy1 hy2
  have hx := le_antisymm (hx2 hy.symm) (hx1 hy)
  have hb : b = b' := (sq_eq_sq₀ h.b_pos.le h'.b_pos.le).1 (by
    have e1 := apexY_sq h; have e2 := apexY_sq h'
    rw [hy, hx] at e1; linarith)
  have ha : a = a' := (sq_eq_sq₀ h.a_pos.le h'.a_pos.le).1 (by
    have e1 := two_mul_apexX h; have e2 := two_mul_apexX h'
    rw [hx, hb, hc] at e1; linarith)
  exact ⟨ha, hb, hc⟩

open Classical in
/-- **The sides `(a, b, c)`, longest first, of a non-obtuse triangle in the canonical placement**,
read from the domain (`0` for any other domain). -/
noncomputable def triSides (D : Set (EuclideanSpace ℝ (Fin 2))) : ℝ × ℝ × ℝ :=
  if h : ∃ s : ℝ × ℝ × ℝ, NonObtuseSides s.1 s.2.1 s.2.2 ∧ D = canonTriangle s.1 s.2.1 s.2.2 then
    h.choose
  else 0

/-- **The sides read from the triangle with the sides `a`, `b`, `c` are `a`, `b`, `c`.** -/
theorem triSides_canonTriangle (h : NonObtuseSides a b c) :
    triSides (canonTriangle a b c) = (a, b, c) := by
  have hex : ∃ s : ℝ × ℝ × ℝ, NonObtuseSides s.1 s.2.1 s.2.2 ∧
      canonTriangle a b c = canonTriangle s.1 s.2.1 s.2.2 := ⟨(a, b, c), h, rfl⟩
  unfold triSides
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  obtain ⟨ea, eb, ec⟩ := canonTriangle_injective h h1 h2
  exact Prod.ext ea.symm (Prod.ext eb.symm ec.symm)

/-! ## The start of the optimal algorithm -/

/-- The perimeter-splitting point of the triangle `D`, read from the domain. -/
noncomputable def splitPointOf (D : Set (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) :=
  perimeterSplitPoint (triSides D).1 (triSides D).2.1 (triSides D).2.2

theorem splitPointOf_canonTriangle (h : NonObtuseSides a b c) :
    splitPointOf (canonTriangle a b c) = perimeterSplitPoint a b c := by
  unfold splitPointOf; rw [triSides_canonTriangle h]

/-- **The perimeter-splitting point is on the boundary**, on the shortest side. -/
theorem perimeterSplitPoint_mem_frontier (h : NonObtuseSides a b c) :
    perimeterSplitPoint a b c ∈ frontier (canonTriangle a b c) :=
  base_mem_frontier h (by linarith [h.1, h.c_pos]) (by linarith [h.2.2.2.1])

/-- **The boundary path `P → A → C` has length `(a+b+c)/2`.** -/
theorem perimeterSplitPoint_path_left (h : NonObtuseSides a b c) :
    dist (perimeterSplitPoint a b c) !₂[0, 0] +
      dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) (apex a b c) = (a + b + c) / 2 := by
  rw [dist_A_apex h, perimeterSplitPoint, dist_axis, sub_zero,
    abs_of_nonneg (by linarith [h.1, h.c_pos])]
  ring

/-- **The boundary path `P → B → C` has length `(a+b+c)/2`.** -/
theorem perimeterSplitPoint_path_right (h : NonObtuseSides a b c) :
    dist (perimeterSplitPoint a b c) !₂[c, 0] +
      dist (!₂[c, 0] : EuclideanSpace ℝ (Fin 2)) (apex a b c) = (a + b + c) / 2 := by
  rw [dist_B_apex h, perimeterSplitPoint, dist_axis, abs_sub_comm,
    abs_of_nonneg (by linarith [h.2.2.2.1])]
  ring

end Sides

/-! ## The unit equilateral triangle -/

theorem apex_one : apex 1 1 1 = !₂[1 / 2, Real.sqrt 3 / 2] := by
  have hx : apexX 1 1 1 = 1 / 2 := by unfold apexX; norm_num
  have hy : apexY 1 1 1 = Real.sqrt 3 / 2 := by
    unfold apexY
    rw [hx, show (1 : ℝ) ^ 2 - (1 / 2) ^ 2 = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  unfold apex
  rw [hx, hy]

/-- **The unit equilateral triangle is the instance `a = b = c = 1`.** -/
theorem canonTriangle_one : canonTriangle 1 1 1 = unitTriangle := by
  unfold canonTriangle unitTriangle
  rw [apex_one]

theorem triSides_unitTriangle : triSides unitTriangle = (1, 1, 1) := by
  rw [← canonTriangle_one, triSides_canonTriangle nonObtuseSides_one]

/-- On the unit equilateral triangle the perimeter-splitting point is the midpoint of `AB`, the
start of [Czyzowicz2015Wireless, Theorem 1] with offset `0`. -/
theorem splitPointOf_unitTriangle : splitPointOf unitTriangle =
    midpoint ℝ Survey.EvacuationPolygons.triangleA Survey.EvacuationPolygons.triangleB := by
  unfold splitPointOf perimeterSplitPoint
  rw [triSides_unitTriangle, midpoint_eq_smul_add]
  ext i
  fin_cases i <;> simp [Survey.EvacuationPolygons.triangleA, Survey.EvacuationPolygons.triangleB]

#print axioms canonTriangle_injective
#print axioms triSides_unitTriangle
#print axioms perimeterSplitPoint_path_left
#print axioms perimeterSplitPoint_path_right

end MobilityMatters.Search
