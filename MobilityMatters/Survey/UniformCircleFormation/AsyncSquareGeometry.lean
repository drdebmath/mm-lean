module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

@[expose] public section

/-!
# Mamino–Viglietta square geometry

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §3 and Lemmas 1–2 | `guideline_geometry` | PROVED |
| Mamino2016Square Corollary 3, first assertion | `pathways_disjoint` | PROVED |
| Mamino2016Square §5, a robot moving along its pathway | `targets_along_pathway` | PROVED |

In the frame of the guideline direction `W x` and its quarter turn, the targets are the
projections of the common centre, the spacings of opposite guidelines agree (`rel_pos`,
`rel_npos`, `a13_eq`), and the turn sign fixes the construction point (`Pos`). Corollary 3
for adjacent robots is the ordering argument `adj_core`; the other pairs follow by the
dihedral relabellings of `guideline_geometry`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquareGeometry

open MobilityMatters.Plane

/-- The quarter turn of a plane vector `u`: the vector obtained by rotating `u` through a quarter turn, with coordinates `(-u 1, u 0)` (see `qt0` and `qt1`). -/
def quarterTurn (u : P) : P :=
  WithLp.toLp 2 (MobilityMatters.Common.Plane.quarterTurn.mulVec (fun i => u i))

/-- The Euclidean dot product of the plane vectors `u` and `v`, defined as `inner ℝ u v`. No hypothesis on `u` or `v` is needed; its coordinate formula is `dot_eq`. -/
noncomputable abbrev sqDot (u v : P) : ℝ := inner ℝ u v

/-- The signed cross product of `u` and `v`, defined as the dot product `sqDot (quarterTurn u) v`. Its sign records the relative orientation of `v` with respect to `u`. -/
noncomputable def sqCross (u v : P) : ℝ := sqDot (quarterTurn u) v

/-- The signed orientation of the triple `(a, b, c)`: the signed cross product of the edge vectors `b - a` and `c - a`. It is positive when `c` lies to the left of the directed line from `a` to `b`. -/
noncomputable def orient (a b c : P) : ℝ := sqCross (b - a) (c - a)

/-- All turns of the labelled boundary have the same strict sign. -/
def StrictCycle (x : Config 4) : Prop :=
  (∀ i : Fin 4, 0 < orient (x i) (x (i + 1)) (x (i + 2))) ∨
  (∀ i : Fin 4, orient (x i) (x (i + 1)) (x (i + 2)) < 0)

/-- Parallelism of the vectors `u` and `v`, defined by the vanishing of their signed cross product `sqCross u v`. No non-vanishing hypothesis is imposed, so a zero vector is parallel to every vector. -/
def Parallel (u v : P) : Prop := sqCross u v = 0

/-- Orthogonality of the two diagonals of the configuration `x`, defined by `sqDot (x 2 - x 0) (x 3 - x 1) = 0`. The negation of this condition is part of `SquareLabelling`. -/
def DiagPerp (x : Config 4) : Prop := sqDot (x 2 - x 0) (x 3 - x 1) = 0

/-- A non-orthogonal, strictly convex labelling permits the construction of §3. -/
def SquareLabelling (x : Config 4) : Prop := StrictCycle x ∧ ¬ DiagPerp x

/-- The vector (orthogonal) projection of `u` onto the direction `v`, defined as `(sqDot u v / sqDot v v) • v`. The definition carries no hypothesis on `v`; the projection properties used later are stated for non-zero `v`. -/
noncomputable def onto (u v : P) : P := (sqDot u v / sqDot v v) • v

/-- The signed quarter-turn of the second diagonal points toward its line from robot 0. -/
noncomputable def constructionPoint (x : Config 4) : P :=
  let d := x 3 - x 1
  x 0 + if 0 < sqCross d (x 0 - x 1) then -quarterTurn d else quarterTurn d

/-- The guideline direction for robot `i` in configuration `x`. With `v = constructionPoint x - x 2`, robots `0` and `2` use `v` itself and robots `1` and `3` use its quarter turn `quarterTurn v`. -/
noncomputable def guideDir (x : Config 4) (i : Fin 4) : P :=
  let v := constructionPoint x - x 2
  if i = 0 ∨ i = 2 then v else quarterTurn v

/-- The common target centre for configuration `x`: starting from `x 0`, add the projection of `midpoint (x 1) (x 3) - x 0` onto `guideDir x 0` and the projection of `midpoint (x 0) (x 2) - x 0` onto `guideDir x 1`. -/
noncomputable def targetCentre (x : Config 4) : P :=
  x 0 + onto (midpoint ℝ (x 1) (x 3) - x 0) (guideDir x 0)
    + onto (midpoint ℝ (x 0) (x 2) - x 0) (guideDir x 1)

/-- The target vertex for robot `i` in configuration `x`: from `x i`, move by the projection of `targetCentre x - x i` onto the robot's guideline direction `guideDir x i`. -/
noncomputable def vertexTarget (x : Config 4) (i : Fin 4) : P :=
  x i + onto (targetCentre x - x i) (guideDir x i)

/-- The guideline of robot `i` in configuration `x`: the set of points `p` such that `p - x i` is parallel to `guideDir x i`, i.e. the line through `x i` in the guideline direction when `guideDir x i ≠ 0` (the whole plane if it is zero). -/
def guide (x : Config 4) (i : Fin 4) : Set P :=
  {p | Parallel (p - x i) (guideDir x i)}

/-- The pathway of robot `i` in configuration `x`: the closed segment from the robot's current position `x i` to its target vertex `vertexTarget x i`. -/
def pathway (x : Config 4) (i : Fin 4) : Set P :=
  segment ℝ (x i) (vertexTarget x i)


/-! ## Coordinates -/

/-- The first coordinate of the quarter turn of `u` is the negative of the second coordinate of `u`: `(quarterTurn u) 0 = -u 1`. -/
theorem qt0 (u : P) : quarterTurn u 0 = - u 1 := by
  simp [quarterTurn, MobilityMatters.Common.Plane.quarterTurn]

/-- The second coordinate of the quarter turn of `u` is the first coordinate of `u`: `(quarterTurn u) 1 = u 0`. -/
theorem qt1 (u : P) : quarterTurn u 1 = u 0 := by
  simp [quarterTurn, MobilityMatters.Common.Plane.quarterTurn]

/-- The dot product `sqDot u v`, defined as `inner ℝ u v`, is the sum of the products of the corresponding coordinates of `u` and `v`. No hypothesis on `u` or `v` is needed. -/
theorem dot_eq (u v : P) : sqDot u v = u 0 * v 0 + u 1 * v 1 := by
  simp [sqDot, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- The first coordinate of the midpoint of `a` and `b` is the average of their first coordinates. No hypothesis on `a` or `b` is needed. -/
theorem mid0 (a b : P) : (midpoint ℝ a b) 0 = (a 0 + b 0) / 2 := by
  rw [midpoint_eq_smul_add]; simp; ring

/-- The second coordinate of the midpoint of `a` and `b` is the average of their second coordinates. No hypothesis on `a` or `b` is needed. -/
theorem mid1 (a b : P) : (midpoint ℝ a b) 1 = (a 1 + b 1) / 2 := by
  rw [midpoint_eq_smul_add]; simp; ring

/-- Extensionality for plane vectors: if `u` and `w` agree in both coordinates (`h0` and `h1`), then they are equal as vectors. -/
theorem P_ext {u w : P} (h0 : u 0 = w 0) (h1 : u 1 = w 1) : u = w := by
  ext j; fin_cases j <;> simpa

/-- Additivity of `sqDot` in its first argument: the dot product of `a + b` with `w` is the sum of the dot products of `a` and `b` with `w`. No hypothesis on `a`, `b` or `w` is needed. -/
theorem dot_add (a b w : P) : sqDot (a + b) w = sqDot a w + sqDot b w := by
  simp only [dot_eq, PiLp.add_apply]
  ring
/-- Additivity of `sqDot` in its first argument for subtraction: the dot product of `a - b` with `w` is the difference of the dot products of `a` and `b` with `w`. No hypothesis on `a`, `b` or `w` is needed. -/
theorem dot_sub (a b w : P) : sqDot (a - b) w = sqDot a w - sqDot b w := by
  simp only [dot_eq, PiLp.sub_apply]
  ring
/-- Homogeneity of `sqDot` in its first argument: scaling `a` by the real scalar `c` scales the dot product with `w` by `c`. No hypothesis on `c`, `a` or `w` is needed. -/
theorem dot_smul (c : ℝ) (a w : P) : sqDot (c • a) w = c * sqDot a w := by
  simp only [dot_eq, PiLp.smul_apply, smul_eq_mul]
  ring
/-- Homogeneity of `sqDot` in its second argument: scaling `a` by the real scalar `c` scales the dot product with `w` by `c`. No hypothesis on `c`, `w` or `a` is needed. -/
theorem dot_smul_r (c : ℝ) (w a : P) : sqDot w (c • a) = c * sqDot w a := by
  simp only [dot_eq, PiLp.smul_apply, smul_eq_mul]
  ring
/-- Negation in the first argument negates `sqDot`: the dot product of `-a` with `w` is the negative of the dot product of `a` with `w`. No hypothesis on `a` or `w` is needed. -/
theorem dot_neg (a w : P) : sqDot (-a) w = - sqDot a w := by
  simp only [dot_eq, PiLp.neg_apply]
  ring
/-- Negation in the second argument negates `sqDot`: the dot product of `a` with `-w` is the negative of the dot product of `a` with `w`. No hypothesis on `a` or `w` is needed. -/
theorem dot_neg_r (a w : P) : sqDot a (-w) = - sqDot a w := by
  simp only [dot_eq, PiLp.neg_apply]
  ring
/-- The dot product of the zero vector with any vector `w` is zero. No hypothesis on `w` is needed. -/
theorem dot_zero (w : P) : sqDot 0 w = 0 := by
  simp only [dot_eq, PiLp.zero_apply]
  ring
/-- The dot product `sqDot` of the midpoint of `a` and `b` with `w` is the average of the dot products of `a` and `b` with `w`. No hypothesis on `a`, `b` or `w` is needed. -/
theorem dot_mid (a b w : P) : sqDot (midpoint ℝ a b) w = (sqDot a w + sqDot b w) / 2 := by
  simp only [dot_eq, mid0, mid1]
  ring
/-- A vector `v` is orthogonal to its quarter turn `quarterTurn v`: their `sqDot` is zero. No hypothesis on `v` is needed. -/
theorem dot_qt_self (v : P) : sqDot v (quarterTurn v) = 0 := by
  simp only [dot_eq, qt0, qt1]
  ring
/-- The quarter turn `quarterTurn v` is orthogonal to `v`: their `sqDot`, in the opposite order from `dot_qt_self`, is zero. No hypothesis on `v` is needed. -/
theorem dot_qt_self' (v : P) : sqDot (quarterTurn v) v = 0 := by
  simp only [dot_eq, qt0, qt1]
  ring
/-- Quarter-turning both arguments preserves `sqDot`: the dot product of `quarterTurn u` and `quarterTurn v` equals that of `u` and `v`. No hypothesis on `u` or `v` is needed. -/
theorem dot_qt_qt (u v : P) : sqDot (quarterTurn u) (quarterTurn v) = sqDot u v := by
  simp only [dot_eq, qt0, qt1]
  ring
/-- Quarter-turning the first argument changes the sign of `sqDot`: the dot product of `quarterTurn u` with `v` is the negative of the dot product of `u` with `quarterTurn v`. No hypothesis on `u` or `v` is needed. -/
theorem dot_qt_left (u v : P) : sqDot (quarterTurn u) v = - sqDot u (quarterTurn v) := by
  simp only [dot_eq, qt0, qt1]
  ring
/-- Applying the quarter turn `quarterTurn` twice negates the vector: `quarterTurn (quarterTurn u) = -u`. No hypothesis on `u` is needed. -/
theorem qt_qt (u : P) : quarterTurn (quarterTurn u) = -u := by
  apply P_ext
  · simp only [qt0, qt1, PiLp.neg_apply]
  · simp only [qt0, qt1, PiLp.neg_apply]
/-- The quarter turn `quarterTurn` commutes with real scaling: quarter-turning `c • u` gives `c • quarterTurn u`. No hypothesis on `c` or `u` is needed. -/
theorem qt_smul (c : ℝ) (u : P) : quarterTurn (c • u) = c • quarterTurn u :=
  by
    apply P_ext
    · simp only [qt0, PiLp.smul_apply, smul_eq_mul]
      ring
    · simp only [qt1, PiLp.smul_apply, smul_eq_mul]
/-- The quarter turn `quarterTurn` distributes over subtraction: `quarterTurn (u - w) = quarterTurn u - quarterTurn w`. No hypothesis on `u` or `w` is needed. -/
theorem qt_sub (u w : P) : quarterTurn (u - w) = quarterTurn u - quarterTurn w :=
  by
    apply P_ext
    · simp only [qt0, PiLp.sub_apply]
      ring
    · simp only [qt1, PiLp.sub_apply]

/-- The dot product of the projection `onto u g` of `u` onto the direction `g` with `w` is `(sqDot u g / sqDot g g) * sqDot g w`. No hypothesis on `u`, `g` or `w` is needed; when `g = 0` this is the identity obtained from the definition of `onto`. -/
theorem dot_onto (u g w : P) : sqDot (onto u g) w = sqDot u g / sqDot g g * sqDot g w := by
  rw [onto, dot_smul]

/-- For a non-zero vector `v` (`hv : v ≠ 0`), the self-dot product `sqDot v v` is strictly positive. -/
theorem dot_self_pos {v : P} (hv : v ≠ 0) : 0 < sqDot v v := by
  rw [dot_eq]
  by_contra h
  apply hv
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact P_ext (by simp [h0]) (by simp [h1])

/-- The quarter turn of a non-zero vector `v` (`hv : v ≠ 0`) is itself non-zero. -/
theorem qt_ne {v : P} (hv : v ≠ 0) : quarterTurn v ≠ 0 := by
  intro h; apply hv
  have := congrArg quarterTurn h
  rw [qt_qt] at this
  have h0 : quarterTurn (0 : P) = 0 := by
    apply P_ext
    · simp only [qt0, PiLp.zero_apply, neg_zero]
    · simp only [qt1, PiLp.zero_apply]
  rw [h0] at this; exact neg_eq_zero.1 this

/-- A non-zero vector `v` (`hv : v ≠ 0`) separates vectors by their dot products: if `a` and `b` have the same dot product with both `v` and `quarterTurn v` (`h1` and `h2`), then `a = b`. -/
theorem eq_of_dots {v a b : P} (hv : v ≠ 0) (h1 : sqDot a v = sqDot b v)
    (h2 : sqDot a (quarterTurn v) = sqDot b (quarterTurn v)) : a = b := by
  have hn := dot_self_pos hv
  rw [dot_eq] at hn
  simp only [dot_eq, qt0, qt1] at h1 h2
  apply P_ext
  · have : (a 0 - b 0) * (v 0 * v 0 + v 1 * v 1) = 0 := by
      linear_combination v 0 * h1 - v 1 * h2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · have : (a 1 - b 1) * (v 0 * v 0 + v 1 * v 1) = 0 := by
      linear_combination v 1 * h1 + v 0 * h2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith

/-- Rescaling the projection direction does not change the projection: for a nonzero scalar `μ`, `onto u (μ • g) = onto u g` for all `u` and `g`. The hypothesis `hμ` excludes the degenerate direction `μ • g = 0` arising from a zero scalar. -/
theorem onto_smul {μ : ℝ} (hμ : μ ≠ 0) (u g : P) : onto u (μ • g) = onto u g := by
  simp only [onto, dot_smul, dot_smul_r, smul_smul]
  congr 1
  rcases eq_or_ne (sqDot g g) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- Subtracting a multiple of the direction from the projected vector shifts the projection by the same multiple: if `g ≠ 0`, then `onto (u - μ • g) g = onto u g - μ • g` for every `u` and scalar `μ`. The hypothesis `hg` makes the denominator `sqDot g g` nonzero. -/
theorem onto_sub_smul {g : P} (hg : g ≠ 0) (u : P) (μ : ℝ) :
    onto (u - μ • g) g = onto u g - μ • g := by
  have hn := (dot_self_pos hg).ne'
  simp only [onto, dot_sub, dot_smul]
  rw [← sub_smul]; congr 1; field_simp

/-- The frame formula for `orient`: expanding the edge vectors in the orthonormal frame `(v, quarterTurn v)` expresses `sqDot v v * orient a b c` as the determinant of the coordinate differences of `b - a` and `c - a` in that frame. No hypothesis on `a`, `b`, `c` or `v` is needed. -/
theorem orient_frame (a b c v : P) :
    (sqDot b v - sqDot a v) * (sqDot c (quarterTurn v) - sqDot a (quarterTurn v)) -
      (sqDot b (quarterTurn v) - sqDot a (quarterTurn v)) * (sqDot c v - sqDot a v) =
      sqDot v v * orient a b c := by
  simp only [dot_eq, sqCross, orient, qt0, qt1, PiLp.sub_apply]
  ring

/-- Swapping the first two points negates the signed orientation: `orient b a c = - orient a b c`. No hypothesis on `a`, `b` or `c` is needed. -/
theorem orient_swap (a b c : P) : orient b a c = - orient a b c := by
  simp only [dot_eq, sqCross, orient, qt0, qt1, PiLp.sub_apply]
  ring
/-- The signed orientation is invariant under cyclic permutation of the three points: `orient a b c = orient b c a`. No hypothesis on `a`, `b` or `c` is needed. -/
theorem orient_cyc (a b c : P) : orient a b c = orient b c a := by
  simp only [dot_eq, sqCross, orient, qt0, qt1, PiLp.sub_apply]
  ring
/-- Reversing the triple negates the signed orientation: `orient a b c = - orient c b a`. No hypothesis on `a`, `b` or `c` is needed. -/
theorem orient_rev (a b c : P) : orient a b c = - orient c b a := by
  simp only [dot_eq, sqCross, orient, qt0, qt1, PiLp.sub_apply]
  ring

/-! ## Regular squares -/

/-- A configuration whose four vertices, relabelled by `σ`, are `c + w`, `c + quarterTurn w`, `c - w` and `c - quarterTurn w` for a nonzero side vector `w` is a regular polygon (`IsRegularPolygon T`). The hypotheses `h0`–`h3` fix the vertices in cyclic order around the centre `c`; `hw` excludes the degenerate case `w = 0`. -/
theorem reg_of {T : Config 4} (c w : P) (hw : w ≠ 0) (σ : Fin 4 ≃ Fin 4)
    (h0 : T (σ 0) = c + w) (h1 : T (σ 1) = c + quarterTurn w) (h2 : T (σ 2) = c - w)
    (h3 : T (σ 3) = c - quarterTurn w) : IsRegularPolygon T := by
  set z : ℂ := ⟨w 0, w 1⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h; apply hw
    have e0 := congrArg Complex.re h
    have e1 := congrArg Complex.im h
    simp [hz] at e0 e1
    exact P_ext (by simp [e0]) (by simp [e1])
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  have hc : ‖z‖ * Real.cos (Complex.arg z) = w 0 := by
    rw [Complex.cos_arg hz0, mul_div_cancel₀ _ hn]
  have hs : ‖z‖ * Real.sin (Complex.arg z) = w 1 := by
    rw [Complex.sin_arg, mul_div_cancel₀ _ hn]
  refine ⟨c, ‖z‖, Complex.arg z, σ, norm_pos_iff.2 hz0, ?_⟩
  set θ := Complex.arg z
  have k : ∀ a y : ℝ, y = a → θ + y = θ + a := fun a y hy => by rw [hy]
  intro i
  fin_cases i
  · show T (σ 0) = Specs.ngonVertex c ‖z‖ θ 0
    rw [h0]; apply P_ext <;> simp [Specs.ngonVertex, hc, hs]
  · show T (σ 1) = Specs.ngonVertex c ‖z‖ θ 1
    rw [h1]; simp only [Specs.ngonVertex]
    rw [k (Real.pi / 2) _ (by simp; ring)]
    apply P_ext <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, qt0, qt1, hc, hs]
  · show T (σ 2) = Specs.ngonVertex c ‖z‖ θ 2
    rw [h2]; simp only [Specs.ngonVertex]
    rw [k Real.pi _ (by simp; ring)]
    apply P_ext <;> simp [Real.cos_add_pi, Real.sin_add_pi, hc, hs] <;> ring
  · show T (σ 3) = Specs.ngonVertex c ‖z‖ θ 3
    rw [h3]; simp only [Specs.ngonVertex]
    rw [k (Real.pi / 2 + Real.pi) _ (by simp; ring), ← add_assoc]
    apply P_ext
    all_goals
      simp [Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two, qt0, qt1, hc, hs]
      try ring

/-! ## The construction in the frame of the first guideline -/

/-- The direction of the guidelines of robots 0 and 2. -/
noncomputable def W (x : Config 4) : P := constructionPoint x - x 2

/-- The sign test of `constructionPoint`. -/
def Pos (x : Config 4) : Prop := 0 < sqCross (x 3 - x 1) (x 0 - x 1)

/-- All four consecutive turns of the labelled boundary of `x` are strictly positive: each of `orient (x 0) (x 1) (x 2)`, `orient (x 1) (x 2) (x 3)`, `orient (x 2) (x 3) (x 0)` and `orient (x 3) (x 0) (x 1)` is `> 0`, so the boundary turns consistently to the left. -/
def PosCyc (x : Config 4) : Prop :=
  0 < orient (x 0) (x 1) (x 2) ∧ 0 < orient (x 1) (x 2) (x 3) ∧
    0 < orient (x 2) (x 3) (x 0) ∧ 0 < orient (x 3) (x 0) (x 1)

/-- All four consecutive turns of the labelled boundary of `x` are strictly negative: each of `orient (x 0) (x 1) (x 2)`, `orient (x 1) (x 2) (x 3)`, `orient (x 2) (x 3) (x 0)` and `orient (x 3) (x 0) (x 1)` is `< 0`, so the boundary turns consistently to the right. -/
def NegCyc (x : Config 4) : Prop :=
  orient (x 0) (x 1) (x 2) < 0 ∧ orient (x 1) (x 2) (x 3) < 0 ∧
    orient (x 2) (x 3) (x 0) < 0 ∧ orient (x 3) (x 0) (x 1) < 0

/-- A configuration has a strict cycle (`StrictCycle x`) exactly when all its consecutive turns have the same strict sign: either all are positive (`PosCyc x`) or all are negative (`NegCyc x`). No hypothesis on `x` is needed. -/
theorem strictCycle_iff {x : Config 4} : StrictCycle x ↔ PosCyc x ∨ NegCyc x := by
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨h 0, h 1, h 2, h 3⟩
    · exact Or.inr ⟨h 0, h 1, h 2, h 3⟩
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · left; intro i; fin_cases i
      exacts [h0, h1, h2, h3]
    · right; intro i; fin_cases i
      exacts [h0, h1, h2, h3]

/-- The sign test in `Pos x` is the fourth consecutive turn of the boundary: `sqCross (x 3 - x 1) (x 0 - x 1) = orient (x 3) (x 0) (x 1)`. No hypothesis on `x` is needed. -/
theorem cross_pos_eq (x : Config 4) :
    sqCross (x 3 - x 1) (x 0 - x 1) = orient (x 3) (x 0) (x 1) := by
      simp only [dot_eq, sqCross, orient, qt0, qt1, PiLp.sub_apply]
      ring

/-- A positively cyclic configuration satisfies the sign test `Pos x`: from `PosCyc x`, its fourth turn `orient (x 3) (x 0) (x 1)` is positive, which by `cross_pos_eq` is exactly `0 < sqCross (x 3 - x 1) (x 0 - x 1)`. -/
theorem pos_of_posCyc {x : Config 4} (h : PosCyc x) : Pos x := by
  unfold Pos; rw [cross_pos_eq]; exact h.2.2.2

/-- A negatively cyclic configuration fails the sign test `Pos`: from `h : NegCyc x`, all four consecutive turns are negative, in particular the fourth turn `orient (x 3) (x 0) (x 1)`, which by `cross_pos_eq` equals `sqCross (x 3 - x 1) (x 0 - x 1)`, so `0 < sqCross (x 3 - x 1) (x 0 - x 1)` is false. -/
theorem not_pos_of_negCyc {x : Config 4} (h : NegCyc x) : ¬ Pos x := by
  unfold Pos; rw [cross_pos_eq]; exact not_lt.2 h.2.2.2.le

/-- Under `hx : StrictCycle x`, the sign test `Pos x` selects the positive branch: `StrictCycle` says all four consecutive turns have the same strict sign, and `h : Pos x` rules out the negative branch by `not_pos_of_negCyc`, leaving `PosCyc x` (all four turns positive). -/
theorem posCyc_of_pos {x : Config 4} (hx : StrictCycle x) (h : Pos x) : PosCyc x := by
  rcases strictCycle_iff.1 hx with h' | h'
  · exact h'
  · exact absurd h (not_pos_of_negCyc h')

/-- Under `hx : StrictCycle x`, failing the sign test selects the negative branch: `StrictCycle` says all four consecutive turns have the same strict sign, and `h : ¬ Pos x` rules out the positive branch via `pos_of_posCyc`, leaving `NegCyc x` (all four turns negative). -/
theorem negCyc_of_not_pos {x : Config 4} (hx : StrictCycle x) (h : ¬ Pos x) : NegCyc x := by
  rcases strictCycle_iff.1 hx with h' | h'
  · exact absurd (pos_of_posCyc h') h
  · exact h'

/-- Robot `0`'s guideline direction is `W x` itself: by definition `guideDir x i` is `constructionPoint x - x 2` when `i = 0` or `i = 2`, and `W x` is exactly that vector. No hypothesis on `x` is needed. -/
theorem guideDir_0 (x : Config 4) : guideDir x 0 = W x := by
  simp only [guideDir, W]; split_ifs with h
  · rfl
  · exact absurd (Or.inl trivial) h
/-- Robot `1`'s guideline direction is the quarter turn of `W x`: `guideDir` takes the `else` branch for `i = 1`, giving `quarterTurn (constructionPoint x - x 2)`, i.e. `quarterTurn (W x)`. No hypothesis on `x` is needed. -/
theorem guideDir_1 (x : Config 4) : guideDir x 1 = quarterTurn (W x) := by
  simp only [guideDir, W]; split_ifs with h
  · exact absurd h (by decide)
  · rfl
/-- Robot `2`'s guideline direction is `W x` itself: by definition `guideDir x i` is `constructionPoint x - x 2` when `i = 0` or `i = 2`, and `W x` is exactly that vector. No hypothesis on `x` is needed. -/
theorem guideDir_2 (x : Config 4) : guideDir x 2 = W x := by
  simp only [guideDir, W]; split_ifs with h
  · rfl
  · exact absurd (Or.inr trivial) h
/-- Robot `3`'s guideline direction is the quarter turn of `W x`: `guideDir` takes the `else` branch for `i = 3`, giving `quarterTurn (constructionPoint x - x 2)`, i.e. `quarterTurn (W x)`. No hypothesis on `x` is needed. -/
theorem guideDir_3 (x : Config 4) : guideDir x 3 = quarterTurn (W x) := by
  simp only [guideDir, W]; split_ifs with h
  · exact absurd h (by decide)
  · rfl

/-- In the positive case `h : Pos x`, the sign test `0 < sqCross (x 3 - x 1) (x 0 - x 1)` holds, so `constructionPoint x` is `x 0 - quarterTurn (x 3 - x 1)` and `W x = constructionPoint x - x 2` expands to `x 0 - x 2 - quarterTurn (x 3 - x 1)`. -/
theorem W_pos {x : Config 4} (h : Pos x) : W x = x 0 - x 2 - quarterTurn (x 3 - x 1) := by
  simp only [W, constructionPoint]; split_ifs with h'
  · abel
  · exact absurd h h'

/-- In the non-positive case `h : ¬ Pos x`, the sign test fails, so `constructionPoint x` takes the other branch, `x 0 + quarterTurn (x 3 - x 1)`, and `W x = constructionPoint x - x 2` expands to `x 0 - x 2 + quarterTurn (x 3 - x 1)`. -/
theorem W_npos {x : Config 4} (h : ¬ Pos x) : W x = x 0 - x 2 + quarterTurn (x 3 - x 1) := by
  simp only [W, constructionPoint]; split_ifs with h'
  · exact absurd h' h
  · abel

/-- The spacing of the guidelines of robots 1 and 3 is the diagonal product. -/
theorem a13_eq (x : Config 4) :
    sqDot (x 1) (W x) - sqDot (x 3) (W x) = sqDot (x 2 - x 0) (x 3 - x 1) := by
  by_cases h : Pos x
  · rw [W_pos h]
    simp only [dot_eq, qt0, qt1, PiLp.sub_apply]
    ring
  · rw [W_npos h]
    simp only [dot_eq, qt0, qt1, PiLp.add_apply, PiLp.sub_apply]
    ring

/-- For a square labelling `hx : SquareLabelling x`, the guideline direction `W x` is nonzero: if `W x = 0`, then `a13_eq` gives `sqDot (x 2 - x 0) (x 3 - x 1) = 0`, i.e. `DiagPerp x`, contradicting the second component of `SquareLabelling` (the diagonals are not orthogonal). -/
theorem W_ne {x : Config 4} (hx : SquareLabelling x) : W x ≠ 0 := by
  intro h0
  apply hx.2
  unfold DiagPerp
  rw [← a13_eq, h0, dot_eq, dot_eq]; simp

/-- In the positive case `h : Pos x`, the spacings of the two guideline directions are linked through `W_pos`: the `quarterTurn (W x)`-spacing of robots `0` and `2` is the negative of the `W x`-spacing of robots `1` and `3`, and `sqDot (W x) (W x)` is the `W x`-spacing of robots `0` and `2` minus the `quarterTurn (W x)`-spacing of robots `1` and `3`. -/
theorem rel_pos {x : Config 4} (h : Pos x) :
    sqDot (x 0) (quarterTurn (W x)) - sqDot (x 2) (quarterTurn (W x)) =
        -(sqDot (x 1) (W x) - sqDot (x 3) (W x)) ∧
      sqDot (W x) (W x) = sqDot (x 0) (W x) - sqDot (x 2) (W x) -
        (sqDot (x 1) (quarterTurn (W x)) - sqDot (x 3) (quarterTurn (W x))) := by
  rw [W_pos h]
  constructor
  all_goals
    simp only [dot_eq, qt0, qt1, PiLp.sub_apply]
    ring

/-- In the non-positive case `h : ¬ Pos x`, the spacings of the two guideline directions are linked through `W_npos` with the opposite signs: the `quarterTurn (W x)`-spacing of robots `0` and `2` equals the `W x`-spacing of robots `1` and `3`, and `sqDot (W x) (W x)` is the `W x`-spacing of robots `0` and `2` plus the `quarterTurn (W x)`-spacing of robots `1` and `3`. -/
theorem rel_npos {x : Config 4} (h : ¬ Pos x) :
    sqDot (x 0) (quarterTurn (W x)) - sqDot (x 2) (quarterTurn (W x)) =
        sqDot (x 1) (W x) - sqDot (x 3) (W x) ∧
      sqDot (W x) (W x) = sqDot (x 0) (W x) - sqDot (x 2) (W x) +
        (sqDot (x 1) (quarterTurn (W x)) - sqDot (x 3) (quarterTurn (W x))) := by
  rw [W_npos h]
  constructor
  all_goals
    simp only [dot_eq, qt0, qt1, PiLp.add_apply, PiLp.sub_apply]
    ring

/-- For a square labelling `hx : SquareLabelling x`, the `quarterTurn (W x)`-coordinates of `x 0` and `x 2` differ: their `sqDot` difference is nonzero. The hypothesis `hx` is the strict cycle together with the non-orthogonality of the diagonals (`¬ DiagPerp x`). -/
theorem b02_ne {x : Config 4} (hx : SquareLabelling x) :
    sqDot (x 0) (quarterTurn (W x)) - sqDot (x 2) (quarterTurn (W x)) ≠ 0 := by
  have hd : sqDot (x 1) (W x) - sqDot (x 3) (W x) ≠ 0 := by
    rw [a13_eq]; exact hx.2
  by_cases hp : Pos x
  · rw [(rel_pos hp).1]; exact neg_ne_zero.2 hd
  · rw [(rel_npos hp).1]; exact hd

/-- The frame coordinates of the centre and of the targets (§3). -/
theorem vt_dots {x : Config 4} (hv : W x ≠ 0) :
    sqDot (targetCentre x) (W x) = (sqDot (x 1) (W x) + sqDot (x 3) (W x)) / 2 ∧
    sqDot (targetCentre x) (quarterTurn (W x)) =
      (sqDot (x 0) (quarterTurn (W x)) + sqDot (x 2) (quarterTurn (W x))) / 2 ∧
    sqDot (vertexTarget x 0) (W x) = (sqDot (x 1) (W x) + sqDot (x 3) (W x)) / 2 ∧
    sqDot (vertexTarget x 0) (quarterTurn (W x)) = sqDot (x 0) (quarterTurn (W x)) ∧
    sqDot (vertexTarget x 1) (W x) = sqDot (x 1) (W x) ∧
    sqDot (vertexTarget x 1) (quarterTurn (W x)) =
      (sqDot (x 0) (quarterTurn (W x)) + sqDot (x 2) (quarterTurn (W x))) / 2 ∧
    sqDot (vertexTarget x 2) (W x) = (sqDot (x 1) (W x) + sqDot (x 3) (W x)) / 2 ∧
    sqDot (vertexTarget x 2) (quarterTurn (W x)) = sqDot (x 2) (quarterTurn (W x)) ∧
    sqDot (vertexTarget x 3) (W x) = sqDot (x 3) (W x) ∧
    sqDot (vertexTarget x 3) (quarterTurn (W x)) =
      (sqDot (x 0) (quarterTurn (W x)) + sqDot (x 2) (quarterTurn (W x))) / 2 := by
  have hn := (dot_self_pos hv).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [vertexTarget, targetCentre, guideDir_0, guideDir_1, guideDir_2, guideDir_3,
    dot_add, dot_sub, dot_onto, dot_mid, dot_qt_self, dot_qt_self', dot_qt_qt, mul_zero,
    add_zero] <;> (field_simp; try ring)

/-- Quarter-turning `u` against the guideline frame of `x`: `sqDot (quarterTurn u) (W x)` is the negative of `sqDot u (quarterTurn (W x))`, and `sqDot (quarterTurn u) (quarterTurn (W x))` equals `sqDot u (W x)`. No hypothesis on `x` or `u` is needed. -/
theorem dot_dots (x : Config 4) (u : P) :
    sqDot (quarterTurn u) (W x) = - sqDot u (quarterTurn (W x)) ∧
    sqDot (quarterTurn u) (quarterTurn (W x)) = sqDot u (W x) :=
  ⟨dot_qt_left _ _, dot_qt_qt _ _⟩

/-- **Lemmas 1–2**: the four targets form a square. -/
theorem square_targets {x : Config 4} (hx : SquareLabelling x) :
    IsRegularPolygon (vertexTarget x) := by
  have hv := W_ne hx
  obtain ⟨c0, c1, t0a, t0b, t1a, t1b, t2a, t2b, t3a, t3b⟩ := vt_dots hv
  have hd : sqDot (x 1) (W x) - sqDot (x 3) (W x) ≠ 0 := by
    rw [a13_eq]; exact hx.2
  have hrel := b02_ne hx
  have hw : vertexTarget x 0 - targetCentre x ≠ 0 := by
    intro h
    have := congrArg (fun u => sqDot u (quarterTurn (W x))) h
    simp only [dot_sub, t0b, c1, dot_zero] at this
    apply hrel; linarith
  have E : ∀ u : P, ∀ a b : ℝ, sqDot u (W x) = a → sqDot u (quarterTurn (W x)) = b →
      ∀ u' : P, sqDot u' (W x) = a → sqDot u' (quarterTurn (W x)) = b → u = u' :=
    fun u a b h1 h2 u' h1' h2' => eq_of_dots hv (h1.trans h1'.symm) (h2.trans h2'.symm)
  have S := fun u => dot_dots x u
  by_cases hp : Pos x
  · obtain ⟨hb, -⟩ := rel_pos hp
    refine reg_of (targetCentre x) _ hw (Equiv.refl _) (by simp) ?_ ?_ ?_
    · refine E _ _ _ t1a t1b _ ?_ ?_ <;>
        simp only [dot_add, (S _).1, (S _).2, dot_sub, t0a, t0b, c0, c1] <;> linarith
    · refine E _ _ _ t2a t2b _ ?_ ?_ <;>
        simp only [dot_sub, t0a, t0b, c0, c1] <;> linarith
    · refine E _ _ _ t3a t3b _ ?_ ?_ <;>
        simp only [dot_sub, (S _).1, (S _).2, t0a, t0b, c0, c1] <;> linarith
  · obtain ⟨hb, -⟩ := rel_npos hp
    refine reg_of (targetCentre x) _ hw (Equiv.neg _) (by simp) ?_ ?_ ?_
    · show vertexTarget x 3 = _
      refine E _ _ _ t3a t3b _ ?_ ?_ <;>
        simp only [dot_add, (S _).1, (S _).2, dot_sub, t0a, t0b, c0, c1] <;> linarith
    · show vertexTarget x 2 = _
      refine E _ _ _ t2a t2b _ ?_ ?_ <;>
        simp only [dot_sub, t0a, t0b, c0, c1] <;> linarith
    · show vertexTarget x 1 = _
      refine E _ _ _ t1a t1b _ ?_ ?_ <;>
        simp only [dot_sub, (S _).1, (S _).2, t0a, t0b, c0, c1] <;> linarith

/-- Swapping the last two points negates the signed orientation: `orient a c b = - orient a b c`. No hypothesis on `a`, `b` or `c` is needed. -/
theorem orient_swap23 (a b c : P) : orient a c b = - orient a b c := by
  simp only [dot_eq, sqCross, orient, qt0, qt1, PiLp.sub_apply]
  ring

/-! ## Relabelling -/

/-- Relabelling by `f` keeps the targets and guidelines of the relabelled robots. -/
def Compat (x : Config 4) (f : Fin 4 → Fin 4) : Prop :=
  (∀ i, vertexTarget (x ∘ f) i = vertexTarget x (f i)) ∧
    ∀ i, guide (x ∘ f) i = guide x (f i)

/-- Compatibility composes: if `h1 : Compat x f` and `h2 : Compat (x ∘ f) g`, then `f ∘ g` is compatible with `x`, i.e. `Compat x (f ∘ g)`. The hypotheses are stated for the implicit configuration `x` and relabellings `f` and `g`. -/
theorem compat_comp {x : Config 4} {f g : Fin 4 → Fin 4} (h1 : Compat x f)
    (h2 : Compat (x ∘ f) g) : Compat x (f ∘ g) :=
  ⟨fun i => (h2.1 i).trans (h1.1 (g i)), fun i => (h2.2 i).trans (h1.2 (g i))⟩

/-- A relabelling `f` is compatible with `x` when it rescales each guideline direction by a nonzero scalar and fixes the common centre: `hpar` gives, for every `i`, a scalar `μ ≠ 0` with `guideDir (x ∘ f) i = μ • guideDir x (f i)`, and `hc` gives `targetCentre (x ∘ f) = targetCentre x`. -/
theorem compat_of {x : Config 4} {f : Fin 4 → Fin 4}
    (hpar : ∀ i, ∃ μ : ℝ, μ ≠ 0 ∧ guideDir (x ∘ f) i = μ • guideDir x (f i))
    (hc : targetCentre (x ∘ f) = targetCentre x) : Compat x f := by
  constructor
  · intro i
    obtain ⟨μ, hμ, h⟩ := hpar i
    simp only [vertexTarget, h, onto_smul hμ, hc, Function.comp_apply]
  · intro i
    obtain ⟨μ, hμ, h⟩ := hpar i
    ext q
    simp only [guide, Parallel, Set.mem_ofPred_eq, h, Function.comp_apply, sqCross, dot_smul_r]
    constructor
    · intro h'; exact (mul_eq_zero.1 h').resolve_left hμ
    · intro h'; rw [h', mul_zero]

/-- A square labelling is preserved by the cyclic shift `fun i => i + 1`: if `hx : SquareLabelling x`, then `x ∘ (fun i => i + 1)` is again a square labelling. -/
theorem sl_rot {x : Config 4} (hx : SquareLabelling x) :
    SquareLabelling (x ∘ fun i => i + 1) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩
  · rcases strictCycle_iff.1 h1 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact strictCycle_iff.2 (Or.inl ⟨b, c, d, a⟩)
    · exact strictCycle_iff.2 (Or.inr ⟨b, c, d, a⟩)
  · intro h; apply h2
    change sqDot (x 3 - x 1) (x 0 - x 2) = 0 at h
    unfold DiagPerp
    simp only [dot_eq, PiLp.sub_apply] at h ⊢
    linarith

/-- A square labelling is preserved by negation `fun i => -i`: if `hx : SquareLabelling x`, then `x ∘ (fun i => -i)` is again a square labelling. -/
theorem sl_neg {x : Config 4} (hx : SquareLabelling x) :
    SquareLabelling (x ∘ fun i => -i) := by
  obtain ⟨h1, h2⟩ := hx
  have e0 := orient_rev (x 0) (x 3) (x 2)
  have e1 := orient_rev (x 3) (x 2) (x 1)
  have e2 := orient_rev (x 2) (x 1) (x 0)
  have e3 := orient_rev (x 1) (x 0) (x 3)
  refine ⟨?_, ?_⟩
  · rcases strictCycle_iff.1 h1 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · refine strictCycle_iff.2 (Or.inr ⟨?_, ?_, ?_, ?_⟩)
      · change orient (x 0) (x 3) (x 2) < 0; linarith
      · change orient (x 3) (x 2) (x 1) < 0; linarith
      · change orient (x 2) (x 1) (x 0) < 0; linarith
      · change orient (x 1) (x 0) (x 3) < 0; linarith
    · refine strictCycle_iff.2 (Or.inl ⟨?_, ?_, ?_, ?_⟩)
      · change 0 < orient (x 0) (x 3) (x 2); linarith
      · change 0 < orient (x 3) (x 2) (x 1); linarith
      · change 0 < orient (x 2) (x 1) (x 0); linarith
      · change 0 < orient (x 1) (x 0) (x 3); linarith
  · intro h; apply h2
    change sqDot (x 2 - x 0) (x 1 - x 3) = 0 at h
    unfold DiagPerp
    simp only [dot_eq, PiLp.sub_apply] at h ⊢
    linarith

/-- The cyclic shift `fun i => i + 1` is compatible with `x`: if `hx : SquareLabelling x`, then `Compat x (fun i => i + 1)`, so the targets and guidelines of the shifted configuration agree with those of `x` under the shift. -/
theorem compat_rot {x : Config 4} (hx : SquareLabelling x) : Compat x (fun i => i + 1) := by
  have hyl := sl_rot hx
  set y := x ∘ fun i : Fin 4 => i + 1 with hy
  have h0 : y 0 = x 1 := rfl
  have h1 : y 1 = x 2 := rfl
  have h2 : y 2 = x 3 := rfl
  have h3 : y 3 = x 0 := rfl
  have hv := W_ne hx
  have hvy := W_ne hyl
  obtain ⟨μ, hμ, hW⟩ : ∃ μ : ℝ, μ ≠ 0 ∧ W y = μ • quarterTurn (W x) := by
    by_cases hp : Pos x
    · have hpy : Pos y := by
        obtain ⟨a, b, c, d⟩ := posCyc_of_pos hx.1 hp
        exact pos_of_posCyc (by unfold PosCyc; rw [h0, h1, h2, h3]; exact ⟨b, c, d, a⟩)
      refine ⟨-1, by norm_num, ?_⟩
      rw [W_pos hpy, W_pos hp, h0, h1, h2, h3]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    · have hpy : ¬ Pos y := by
        obtain ⟨a, b, c, d⟩ := negCyc_of_not_pos hx.1 hp
        exact not_pos_of_negCyc (by unfold NegCyc; rw [h0, h1, h2, h3]; exact ⟨b, c, d, a⟩)
      refine ⟨1, one_ne_zero, ?_⟩
      rw [W_npos hpy, W_npos hp, h0, h1, h2, h3]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
  have hJW : quarterTurn (W y) = (-μ) • W x := by
    rw [hW, qt_smul, qt_qt, smul_neg, neg_smul]
  apply compat_of
  · intro i
    fin_cases i
    · exact ⟨μ, hμ, by
        show guideDir y 0 = μ • guideDir x 1; rw [guideDir_0, guideDir_1, hW]⟩
    · exact ⟨-μ, neg_ne_zero.2 hμ, by
        show guideDir y 1 = (-μ) • guideDir x 2; rw [guideDir_1, guideDir_2, hJW]⟩
    · exact ⟨μ, hμ, by
        show guideDir y 2 = μ • guideDir x 3; rw [guideDir_2, guideDir_3, hW]⟩
    · exact ⟨-μ, neg_ne_zero.2 hμ, by
        show guideDir y 3 = (-μ) • guideDir x 0; rw [guideDir_3, guideDir_0, hJW]⟩
  · obtain ⟨c0, c1, -⟩ := vt_dots hvy
    obtain ⟨d0, d1, -⟩ := vt_dots hv
    rw [hJW, dot_smul_r, dot_smul_r, dot_smul_r, h0, h2] at c1
    rw [hW, dot_smul_r, dot_smul_r, dot_smul_r, h1, h3] at c0
    apply eq_of_dots hv
    · rw [d0]; apply mul_left_cancel₀ (neg_ne_zero.2 hμ); rw [c1]; ring
    · rw [d1]; apply mul_left_cancel₀ hμ; rw [c0]; ring

/-- Negation `fun i => -i` is compatible with `x`: if `hx : SquareLabelling x`, then `Compat x (fun i => -i)`, so the targets and guidelines of the negated configuration agree with those of `x` under negation. -/
theorem compat_neg {x : Config 4} (hx : SquareLabelling x) : Compat x (fun i => -i) := by
  have hyl := sl_neg hx
  set y := x ∘ fun i : Fin 4 => -i with hy
  have h0 : y 0 = x 0 := rfl
  have h1 : y 1 = x 3 := rfl
  have h2 : y 2 = x 2 := rfl
  have h3 : y 3 = x 1 := rfl
  have hv := W_ne hx
  have hvy := W_ne hyl
  have hW : W y = W x := by
    by_cases hp : Pos x
    · have hpy : ¬ Pos y := by
        rcases strictCycle_iff.1 hyl.1 with hc | hc
        · have a := (posCyc_of_pos hx.1 hp).2.2.1
          have b := hc.1
          change 0 < orient (x 0) (x 3) (x 2) at b
          rw [orient_rev] at b; linarith
        · exact not_pos_of_negCyc hc
      rw [W_npos hpy, W_pos hp, h0, h1, h2, h3]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.add_apply, PiLp.sub_apply]
        ring
    · have hpy : Pos y := by
        rcases strictCycle_iff.1 hyl.1 with hc | hc
        · exact pos_of_posCyc hc
        · have a := (negCyc_of_not_pos hx.1 hp).2.2.1
          have b := hc.1
          change orient (x 0) (x 3) (x 2) < 0 at b
          rw [orient_rev] at b; linarith
      rw [W_pos hpy, W_npos hp, h0, h1, h2, h3]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.add_apply, PiLp.sub_apply]
        ring
  apply compat_of
  · intro i
    fin_cases i
    · exact ⟨1, one_ne_zero, by
        show guideDir y 0 = (1 : ℝ) • guideDir x 0; rw [guideDir_0, guideDir_0, hW, one_smul]⟩
    · exact ⟨1, one_ne_zero, by
        show guideDir y 1 = (1 : ℝ) • guideDir x 3; rw [guideDir_1, guideDir_3, hW, one_smul]⟩
    · exact ⟨1, one_ne_zero, by
        show guideDir y 2 = (1 : ℝ) • guideDir x 2; rw [guideDir_2, guideDir_2, hW, one_smul]⟩
    · exact ⟨1, one_ne_zero, by
        show guideDir y 3 = (1 : ℝ) • guideDir x 1; rw [guideDir_3, guideDir_1, hW, one_smul]⟩
  · obtain ⟨c0, c1, -⟩ := vt_dots hvy
    obtain ⟨d0, d1, -⟩ := vt_dots hv
    rw [hW, h0, h2] at c1
    rw [hW, h1, h3] at c0
    apply eq_of_dots hv
    · rw [d0, c0]; ring
    · rw [d1, c1]

/-- Every cyclic shift by `k : Fin 4` is compatible with `x` and preserves its square labelling: if `hx : SquareLabelling x`, then both `Compat x (fun i => i + k)` and `SquareLabelling (x ∘ fun i => i + k)` hold. -/
theorem compat_rotk {x : Config 4} (hx : SquareLabelling x) (k : Fin 4) :
    Compat x (fun i => i + k) ∧ SquareLabelling (x ∘ fun i => i + k) := by
  have r1 := compat_rot hx
  have s1 := sl_rot hx
  have r2 := compat_comp r1 (compat_rot s1)
  have s2 := sl_rot s1
  have r3 := compat_comp r2 (compat_rot s2)
  have s3 := sl_rot s2
  fin_cases k
  · have e : (fun i : Fin 4 => i + (0 : Fin 4)) = id := funext fun i => add_zero i
    show Compat x (fun i : Fin 4 => i + (0 : Fin 4)) ∧
      SquareLabelling (x ∘ fun i : Fin 4 => i + (0 : Fin 4))
    rw [e]; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, hx⟩
  · exact ⟨r1, s1⟩
  · have e : (fun i : Fin 4 => i + (2 : Fin 4)) =
        (fun i : Fin 4 => i + 1) ∘ (fun i : Fin 4 => i + 1) := funext fun i => by
      fin_cases i <;> rfl
    show Compat x (fun i : Fin 4 => i + (2 : Fin 4)) ∧
      SquareLabelling (x ∘ fun i : Fin 4 => i + (2 : Fin 4))
    rw [e]; exact ⟨r2, s2⟩
  · have e : (fun i : Fin 4 => i + (3 : Fin 4)) =
        ((fun i : Fin 4 => i + 1) ∘ (fun i : Fin 4 => i + 1)) ∘ (fun i : Fin 4 => i + 1) :=
      funext fun i => by fin_cases i <;> rfl
    show Compat x (fun i : Fin 4 => i + (3 : Fin 4)) ∧
      SquareLabelling (x ∘ fun i : Fin 4 => i + (3 : Fin 4))
    rw [e]; exact ⟨r3, s3⟩

/-- Every reflection `fun i => k - i` is compatible with `x` and preserves its square labelling: if `hx : SquareLabelling x` and `k : Fin 4`, then both `Compat x (fun i => k - i)` and `SquareLabelling (x ∘ fun i => k - i)` hold. -/
theorem compat_refl {x : Config 4} (hx : SquareLabelling x) (k : Fin 4) :
    Compat x (fun i => k - i) ∧ SquareLabelling (x ∘ fun i => k - i) := by
  obtain ⟨r, s⟩ := compat_rotk hx k
  have hf : (fun i : Fin 4 => k - i) = fun i => -i + k := funext fun i => sub_eq_neg_add k i
  rw [hf]
  have A := compat_comp r (compat_neg s)
  have B := sl_neg s
  rw [Function.comp_def] at A
  simp only [Function.comp_def] at B ⊢
  exact ⟨A, B⟩

theorem perm_cases (e : Fin 4 ≃ Fin 4) :
    (∃ k, ∀ i, e i = i + k) ∨ (∃ k, ∀ i, e i = k - i) ∨
    ∃ a, (e 0 = a ∧ e 2 = a + 1 ∨ e 0 = a + 1 ∧ e 2 = a) ∧
      (e 1 = a + 2 ∧ e 3 = a + 3 ∨ e 1 = a + 3 ∧ e 3 = a + 2) := by
  have key : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (b = a + 1 ∧ c = a + 2 ∧ d = a + 3) ∨ (b = a - 1 ∧ c = a - 2 ∧ d = a - 3) ∨
      ∃ a', (a = a' ∧ c = a' + 1 ∨ a = a' + 1 ∧ c = a') ∧
        (b = a' + 2 ∧ d = a' + 3 ∨ b = a' + 3 ∧ d = a' + 2) := by decide
  have ne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j h => e.injective.ne h
  rcases key (e 0) (e 1) (e 2) (e 3) (ne 0 1 (by decide)) (ne 0 2 (by decide))
      (ne 0 3 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 2 3 (by decide)) with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h
  · left; refine ⟨e 0, fun i => ?_⟩
    fin_cases i
    · show e 0 = 0 + e 0; rw [zero_add]
    · show e 1 = 1 + e 0; rw [h1, add_comm]
    · show e 2 = 2 + e 0; rw [h2, add_comm]
    · show e 3 = 3 + e 0; rw [h3, add_comm]
  · right; left; refine ⟨e 0, fun i => ?_⟩
    fin_cases i
    · show e 0 = e 0 - 0; rw [sub_zero]
    · exact h1
    · exact h2
    · exact h3
  · right; right; exact h

theorem diag_neg {y : Config 4} (hy : StrictCycle y) :
    orient (y 0) (y 2) (y 1) * orient (y 0) (y 2) (y 3) < 0 := by
  rw [orient_swap23, orient_cyc (y 0) (y 2) (y 3)]
  rcases strictCycle_iff.1 hy with ⟨a, -, c, -⟩ | ⟨a, -, c, -⟩
  · nlinarith [mul_pos a c]
  · nlinarith [mul_pos_of_neg_of_neg a c]

theorem side_pos {x : Config 4} (hx : StrictCycle x) (a : Fin 4) :
    0 < orient (x a) (x (a + 1)) (x (a + 2)) * orient (x a) (x (a + 1)) (x (a + 3)) := by
  have H : ∀ p q r s : ℝ, (0 < p ∧ 0 < q ∨ p < 0 ∧ q < 0) → 0 < p * q := by
    rintro p q r s (⟨hp, hq⟩ | ⟨hp, hq⟩)
    · exact mul_pos hp hq
    · exact mul_pos_of_neg_of_neg hp hq
  rcases strictCycle_iff.1 hx with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
  fin_cases a
  all_goals first
    | (show 0 < orient (x 0) (x 1) (x 2) * orient (x 0) (x 1) (x 3)
       rw [← orient_cyc (x 3)]; exact H _ _ 0 0 (by tauto))
    | (show 0 < orient (x 1) (x 2) (x 3) * orient (x 1) (x 2) (x 0)
       rw [← orient_cyc (x 0)]; exact H _ _ 0 0 (by tauto))
    | (show 0 < orient (x 2) (x 3) (x 0) * orient (x 2) (x 3) (x 1)
       rw [← orient_cyc (x 1)]; exact H _ _ 0 0 (by tauto))
    | (show 0 < orient (x 3) (x 0) (x 1) * orient (x 3) (x 0) (x 2)
       rw [← orient_cyc (x 2)]; exact H _ _ 0 0 (by tauto))

theorem guideline_geometry {x : Config 4} (hx : SquareLabelling x) :
    IsRegularPolygon (vertexTarget x) ∧
    ∀ e : Fin 4 ≃ Fin 4, SquareLabelling (x ∘ e) →
      (∀ i, vertexTarget (x ∘ e) i = vertexTarget x (e i)) ∧
      (∀ i, guide (x ∘ e) i = guide x (e i)) := by
  refine ⟨square_targets hx, fun e he => ?_⟩
  rcases perm_cases e with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨a, hA, hB⟩
  · have h : (⇑e) = fun i => i + k := funext hk
    rw [h]; exact (compat_rotk hx k).1
  · have h : (⇑e) = fun i => k - i := funext hk
    rw [h]; exact (compat_refl hx k).1
  · exfalso
    have hd := diag_neg he.1
    have hs := side_pos hx.1 a
    simp only [Function.comp_apply] at hd
    rcases hA with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rcases hB with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;>
      rw [h0, h1, h2, h3] at hd
    · linarith
    · rw [mul_comm] at hd; linarith
    · rw [orient_swap (x a) (x (a + 1)) (x (a + 2)), orient_swap (x a) (x (a + 1)) (x (a + 3)),
        neg_mul_neg] at hd
      linarith
    · rw [orient_swap (x a) (x (a + 1)) (x (a + 2)), orient_swap (x a) (x (a + 1)) (x (a + 3)),
        neg_mul_neg, mul_comm] at hd
      linarith

/-! ## Pathways (Corollary 3) -/

/-- The ordering argument of Corollary 3 in the frame of the guidelines. -/
theorem adj_core {a0 a1 a2 a3 b0 b1 b2 b3 n s t s' t' : ℝ}
    (hn : 0 < n) (hb : b0 - b2 = -(a1 - a3)) (hnn : n = a0 - a2 - (b1 - b3))
    (hk : a1 - a3 ≠ 0)
    (O0 : 0 < (a1 - a0) * (b2 - b0) - (b1 - b0) * (a2 - a0))
    (O1 : 0 < (a2 - a1) * (b3 - b1) - (b2 - b1) * (a3 - a1))
    (O3 : 0 < (a0 - a3) * (b1 - b3) - (b0 - b3) * (a1 - a3))
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hs' : 0 ≤ s') (ht' : 0 ≤ t')
    (hst' : s' + t' = 1)
    (hα : s * a0 + t * ((a1 + a3) / 2) = s' * a1 + t' * a1)
    (hβ : s * b0 + t * b0 = s' * b1 + t' * ((b0 + b2) / 2)) : False := by
  have e1 : s * (a0 - a1) = t * (a1 - a3) / 2 := by linear_combination hα + a1 * hst' - a1 * hst
  have e2 : s' * (b0 - b1) = t' * (a1 - a3) / 2 := by
    linear_combination hβ - b0 * hst + b0 * hst' - t' / 2 * hb
  have hs0 : 0 < s := by
    rcases hs.lt_or_eq with h | h
    · exact h
    · exfalso; apply hk; subst h; nlinarith
  have hs0' : 0 < s' := by
    rcases hs'.lt_or_eq with h | h
    · exact h
    · exfalso; apply hk; subst h; nlinarith
  have hpk : 0 ≤ (a0 - a1) * (a1 - a3) := by
    have : s * ((a0 - a1) * (a1 - a3)) = t * (a1 - a3) ^ 2 / 2 := by
      linear_combination (a1 - a3) * e1
    have h2 : 0 ≤ t * (a1 - a3) ^ 2 / 2 := by positivity
    by_contra hc; push Not at hc; nlinarith
  have hqk : 0 ≤ (b0 - b1) * (a1 - a3) := by
    have : s' * ((b0 - b1) * (a1 - a3)) = t' * (a1 - a3) ^ 2 / 2 := by
      linear_combination (a1 - a3) * e2
    have h2 : 0 ≤ t' * (a1 - a3) ^ 2 / 2 := by positivity
    by_contra hc; push Not at hc; nlinarith
  rcases hk.lt_or_gt with hneg | hpos
  · -- k < 0
    have hp : a0 - a1 ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_neg_of_pos_of_neg hc hneg]
    have hq : b0 - b1 ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_neg_of_pos_of_neg hc hneg]
    have key : (a0 - a1) * (b0 - b1) * ((a2 - a1) * (b3 - b1) - (b2 - b1) * (a3 - a1)) =
        (a0 - a1) * (b3 - b1) * ((a1 - a0) * (b2 - b0) - (b1 - b0) * (a2 - a0)) -
        (a0 - a1) * ((b0 - b1) + (a1 - a3)) *
          ((a0 - a3) * (b1 - b3) - (b0 - b3) * (a1 - a3)) := by
      have : b2 = b0 + (a1 - a3) := by linarith
      subst this; ring
    have O3' : (a0 - a3) * (b1 - b3) - (b0 - b3) * (a1 - a3) =
        -((b0 - b1) * (a1 - a3)) - (a0 - a1) * (b3 - b1) := by ring
    have hpb : (a0 - a1) * (b3 - b1) < 0 := by linarith
    have t1 : (a0 - a1) * (b3 - b1) * ((a1 - a0) * (b2 - b0) - (b1 - b0) * (a2 - a0)) < 0 :=
      mul_neg_of_neg_of_pos hpb O0
    have t2 : 0 ≤ (a0 - a1) * ((b0 - b1) + (a1 - a3)) :=
      mul_nonneg_of_nonpos_of_nonpos hp (by linarith)
    have t3 := mul_nonneg t2 O3.le
    have t4 : 0 ≤ (a0 - a1) * (b0 - b1) * ((a2 - a1) * (b3 - b1) - (b2 - b1) * (a3 - a1)) :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hp hq) O1.le
    linarith
  · -- k > 0
    have hp : 0 ≤ a0 - a1 := by
      by_contra hc; push Not at hc; nlinarith [mul_neg_of_neg_of_pos hc hpos]
    have hq : 0 ≤ b0 - b1 := by
      by_contra hc; push Not at hc; nlinarith [mul_neg_of_neg_of_pos hc hpos]
    have key : (a0 - a1) * ((a1 - a0) * (b2 - b0) - (b1 - b0) * (a2 - a0)) +
        (b0 - b1) * ((a0 - a3) * (b1 - b3) - (b0 - b3) * (a1 - a3)) +
        (a0 - a1) * (b0 - b1) * n = -(a1 - a3) * ((a0 - a1) ^ 2 + (b0 - b1) ^ 2) := by
      have : b2 = b0 + (a1 - a3) := by linarith
      subst this hnn; ring
    have u1 := mul_nonneg hp O0.le
    have u2 := mul_nonneg hq O3.le
    have u3 := mul_nonneg (mul_nonneg hp hq) hn.le
    have hsq : (a1 - a3) * ((a0 - a1) ^ 2 + (b0 - b1) ^ 2) ≤ 0 := by linarith
    have hsq' : (a0 - a1) ^ 2 + (b0 - b1) ^ 2 ≤ 0 := by
      by_contra hc; push Not at hc; linarith [mul_pos hpos hc]
    have hp0 : a0 - a1 = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg (a0 - a1), sq_nonneg (b0 - b1)])
    have hq0 : b0 - b1 = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg (a0 - a1), sq_nonneg (b0 - b1)])
    have : a0 = a1 := by linarith
    have : b0 = b1 := by linarith
    subst a0 b0
    have : (a1 - a3) * (b1 - b3) - (b1 - b3) * (a1 - a3) = 0 := by ring
    linarith

theorem pathway_compat {x : Config 4} {f : Fin 4 → Fin 4} (h : Compat x f) (i : Fin 4) :
    pathway (x ∘ f) i = pathway x (f i) := by
  simp only [pathway, h.1 i, Function.comp_apply]

theorem disj02 {x : Config 4} (hx : SquareLabelling x) :
    Disjoint (pathway x 0) (pathway x 2) := by
  have hv := W_ne hx
  obtain ⟨-, -, -, t0b, -, -, -, t2b, -, -⟩ := vt_dots hv
  have hrel := b02_ne hx
  rw [Set.disjoint_left]
  rintro z ⟨s, t, hs, ht, hst, rfl⟩ ⟨s', t', hs', ht', hst', hz⟩
  have hβ := congrArg (fun u => sqDot u (quarterTurn (W x))) hz
  simp only [dot_add, dot_smul, t0b, t2b] at hβ
  apply hrel
  have e1 : s' * sqDot (x 2) (quarterTurn (W x)) + t' * sqDot (x 2) (quarterTurn (W x)) =
      sqDot (x 2) (quarterTurn (W x)) := by rw [← add_mul, hst', one_mul]
  have e2 : s * sqDot (x 0) (quarterTurn (W x)) + t * sqDot (x 0) (quarterTurn (W x)) =
      sqDot (x 0) (quarterTurn (W x)) := by rw [← add_mul, hst, one_mul]
  linarith

theorem disj01_pos {x : Config 4} (hx : SquareLabelling x) (hp : PosCyc x) :
    Disjoint (pathway x 0) (pathway x 1) := by
  have hv := W_ne hx
  obtain ⟨hb, hnn⟩ := rel_pos (pos_of_posCyc hp)
  obtain ⟨-, -, t0a, t0b, t1a, t1b, -⟩ := vt_dots hv
  have hn := dot_self_pos hv
  have O : ∀ a b c : P, 0 < orient a b c →
      0 < (sqDot b (W x) - sqDot a (W x)) *
          (sqDot c (quarterTurn (W x)) - sqDot a (quarterTurn (W x))) -
        (sqDot b (quarterTurn (W x)) - sqDot a (quarterTurn (W x))) *
          (sqDot c (W x) - sqDot a (W x)) := fun a b c h => by
    rw [orient_frame]; exact mul_pos hn h
  have hk : sqDot (x 1) (W x) - sqDot (x 3) (W x) ≠ 0 := by rw [a13_eq]; exact hx.2
  rw [Set.disjoint_left]
  rintro z ⟨s, t, hs, ht, hst, rfl⟩ ⟨s', t', hs', ht', hst', hz⟩
  have hα := congrArg (fun u => sqDot u (W x)) hz
  have hβ := congrArg (fun u => sqDot u (quarterTurn (W x))) hz
  simp only [dot_add, dot_smul, t0a, t0b, t1a, t1b] at hα hβ
  exact adj_core hn hb hnn hk (O _ _ _ hp.1) (O _ _ _ hp.2.1) (O _ _ _ hp.2.2.2)
    hs ht hst hs' ht' hst' hα.symm hβ.symm

theorem disj01 {x : Config 4} (hx : SquareLabelling x) :
    Disjoint (pathway x 0) (pathway x 1) := by
  rcases strictCycle_iff.1 hx.1 with hp | hn
  · exact disj01_pos hx hp
  · obtain ⟨hc, hy⟩ := compat_refl hx 1
    have hpy : PosCyc (x ∘ fun i => 1 - i) := by
      rcases strictCycle_iff.1 hy.1 with h' | h'
      · exact h'
      · exfalso
        have a := h'.1
        change orient (x 1) (x 0) (x 3) < 0 at a
        rw [orient_swap, ← orient_cyc (x 3)] at a
        linarith [hn.2.2.2]
    have H := disj01_pos hy hpy
    have e0 : pathway (x ∘ fun i => 1 - i) 0 = pathway x 1 := pathway_compat hc 0
    have e1 : pathway (x ∘ fun i => 1 - i) 1 = pathway x 0 := pathway_compat hc 1
    rw [e0, e1] at H
    exact H.symm

/-- The guideline frame along a pathway: moving robot `i` along its own guideline. -/
theorem guideDir_ne {x : Config 4} (hv : W x ≠ 0) (j : Fin 4) : guideDir x j ≠ 0 := by
  fin_cases j
  · show guideDir x 0 ≠ 0; rw [guideDir_0]; exact hv
  · show guideDir x 1 ≠ 0; rw [guideDir_1]; exact qt_ne hv
  · show guideDir x 2 ≠ 0; rw [guideDir_2]; exact hv
  · show guideDir x 3 ≠ 0; rw [guideDir_3]; exact qt_ne hv

theorem vt_eq_of_move {x y : Config 4} (hv : W x ≠ 0) {l : ℝ} (hl : l ≠ 0)
    (hW : W y = l • W x) (hm : ∀ j, ∃ ν : ℝ, y j = x j + ν • guideDir x j) :
    vertexTarget y = vertexTarget x := by
  have hgd : ∀ j, guideDir y j = l • guideDir x j := by
    intro j
    fin_cases j
    · show guideDir y 0 = l • guideDir x 0; rw [guideDir_0, guideDir_0, hW]
    · show guideDir y 1 = l • guideDir x 1; rw [guideDir_1, guideDir_1, hW, qt_smul]
    · show guideDir y 2 = l • guideDir x 2; rw [guideDir_2, guideDir_2, hW]
    · show guideDir y 3 = l • guideDir x 3; rw [guideDir_3, guideDir_3, hW, qt_smul]
  have m0 : sqDot (y 0) (quarterTurn (W x)) = sqDot (x 0) (quarterTurn (W x)) := by
    obtain ⟨ν, h⟩ := hm 0
    rw [h, guideDir_0, dot_add, dot_smul, dot_qt_self, mul_zero, add_zero]
  have m2 : sqDot (y 2) (quarterTurn (W x)) = sqDot (x 2) (quarterTurn (W x)) := by
    obtain ⟨ν, h⟩ := hm 2
    rw [h, guideDir_2, dot_add, dot_smul, dot_qt_self, mul_zero, add_zero]
  have m1 : sqDot (y 1) (W x) = sqDot (x 1) (W x) := by
    obtain ⟨ν, h⟩ := hm 1
    rw [h, guideDir_1, dot_add, dot_smul, dot_qt_self', mul_zero, add_zero]
  have m3 : sqDot (y 3) (W x) = sqDot (x 3) (W x) := by
    obtain ⟨ν, h⟩ := hm 3
    rw [h, guideDir_3, dot_add, dot_smul, dot_qt_self', mul_zero, add_zero]
  have hvy : W y ≠ 0 := by rw [hW]; exact smul_ne_zero hl hv
  have hc : targetCentre y = targetCentre x := by
    obtain ⟨c0, c1, -⟩ := vt_dots hvy
    obtain ⟨d0, d1, -⟩ := vt_dots hv
    rw [hW, dot_smul_r, dot_smul_r, dot_smul_r, m1, m3] at c0
    rw [hW, qt_smul, dot_smul_r, dot_smul_r, dot_smul_r, m0, m2] at c1
    apply eq_of_dots hv
    · rw [d0]; apply mul_left_cancel₀ hl; rw [c0]; ring
    · rw [d1]; apply mul_left_cancel₀ hl; rw [c1]; ring
  funext j
  obtain ⟨ν, h⟩ := hm j
  simp only [vertexTarget]
  rw [hgd j, onto_smul hl, hc, h, sub_add_eq_sub_sub, onto_sub_smul (guideDir_ne hv j)]
  abel

theorem pos_iff_turns {x : Config 4} (hx : StrictCycle x) :
    (Pos x ↔ 0 < orient (x 0) (x 1) (x 2)) ∧ (Pos x ↔ 0 < orient (x 1) (x 2) (x 3)) ∧
    (Pos x ↔ 0 < orient (x 2) (x 3) (x 0)) ∧ (Pos x ↔ 0 < orient (x 3) (x 0) (x 1)) := by
  rcases strictCycle_iff.1 hx with h | h
  · have hp := pos_of_posCyc h
    exact ⟨iff_of_true hp h.1, iff_of_true hp h.2.1, iff_of_true hp h.2.2.1,
      iff_of_true hp h.2.2.2⟩
  · have hp := not_pos_of_negCyc h
    exact ⟨iff_of_false hp (not_lt.2 h.1.le), iff_of_false hp (not_lt.2 h.2.1.le),
      iff_of_false hp (not_lt.2 h.2.2.1.le), iff_of_false hp (not_lt.2 h.2.2.2.le)⟩

theorem pathways_disjoint {x : Config 4} (hx : SquareLabelling x)
    {i j : Fin 4} (hij : i ≠ j) : Disjoint (pathway x i) (pathway x j) := by
  obtain ⟨hc, hy⟩ := compat_rotk hx i
  obtain ⟨m, hm, rfl⟩ : ∃ m : Fin 4, m ≠ 0 ∧ j = m + i :=
    ⟨j - i, sub_ne_zero.2 hij.symm, (sub_add_cancel j i).symm⟩
  have e0 : pathway x i = pathway (x ∘ fun l => l + i) 0 := by
    rw [pathway_compat hc 0, zero_add]
  rw [e0, ← pathway_compat hc m]
  set y := x ∘ fun l => l + i
  fin_cases m
  · exact absurd rfl hm
  · exact disj01 hy
  · exact disj02 hy
  · obtain ⟨hc', hz⟩ := compat_rotk hy 3
    have f0 : pathway (y ∘ fun l => l + 3) 0 = pathway y 3 := pathway_compat hc' 0
    have f1 : pathway (y ∘ fun l => l + 3) 1 = pathway y 0 := pathway_compat hc' 1
    have H := disj01 hz
    rw [f0, f1] at H
    exact H.symm

theorem targets_along_pathway {x : Config 4} {i : Fin 4} {p : P}
    (hp : p ∈ pathway x i)
    (h : ∀ q ∈ segment ℝ (x i) p, SquareLabelling (Function.update x i q)) :
    vertexTarget (Function.update x i p) = vertexTarget x := by
  have hx : SquareLabelling x := by
    have := h (x i) (left_mem_segment ℝ _ _)
    rwa [Function.update_eq_self] at this
  have hy := h p (right_mem_segment ℝ _ _)
  have hv := W_ne hx
  obtain ⟨μ, hpμ⟩ : ∃ μ : ℝ, p = x i + μ • guideDir x i := by
    rw [pathway, segment_eq_image'] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact ⟨t * (sqDot (targetCentre x - x i) (guideDir x i) /
      sqDot (guideDir x i) (guideDir x i)), by
        simp only [vertexTarget, onto, add_sub_cancel_left, smul_smul]⟩
  have hm : ∀ j, ∃ ν : ℝ, Function.update x i p j = x j + ν • guideDir x j := by
    intro j
    by_cases hj : j = i
    · subst hj; exact ⟨μ, by rw [Function.update_self]; exact hpμ⟩
    · exact ⟨0, by rw [Function.update_of_ne hj, zero_smul, add_zero]⟩
  suffices H : ∃ l : ℝ, W (Function.update x i p) = l • W x by
    obtain ⟨l, hl⟩ := H
    have hl0 : l ≠ 0 := fun h0 => W_ne hy (by rw [hl, h0, zero_smul])
    exact vt_eq_of_move hv hl0 hl hm
  have P1 := pos_iff_turns hx.1
  have P2 := pos_iff_turns hy.1
  have cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  clear hm h hp
  obtain rfl | rfl | rfl | rfl := cases i
  · have u0 : Function.update x 0 p 0 = p := Function.update_self _ _ _
    have u1 : Function.update x 0 p 1 = x 1 := Function.update_of_ne (by decide) _ _
    have u2 : Function.update x 0 p 2 = x 2 := Function.update_of_ne (by decide) _ _
    have u3 : Function.update x 0 p 3 = x 3 := Function.update_of_ne (by decide) _ _
    have hP : Pos (Function.update x 0 p) ↔ Pos x := by rw [P2.2.1, P1.2.1, u1, u2, u3]
    rw [guideDir_0] at hpμ
    by_cases hpx : Pos x
    · refine ⟨1 + μ, ?_⟩
      rw [W_pos (hP.2 hpx), u0, u1, u2, u3, hpμ, W_pos hpx]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    · refine ⟨1 + μ, ?_⟩
      rw [W_npos (mt hP.1 hpx), u0, u1, u2, u3, hpμ, W_npos hpx]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
  · have u0 : Function.update x 1 p 0 = x 0 := Function.update_of_ne (by decide) _ _
    have u1 : Function.update x 1 p 1 = p := Function.update_self _ _ _
    have u2 : Function.update x 1 p 2 = x 2 := Function.update_of_ne (by decide) _ _
    have u3 : Function.update x 1 p 3 = x 3 := Function.update_of_ne (by decide) _ _
    have hP : Pos (Function.update x 1 p) ↔ Pos x := by
      rw [P2.2.2.1, P1.2.2.1, u0, u2, u3]
    rw [guideDir_1] at hpμ
    by_cases hpx : Pos x
    · refine ⟨1 - μ, ?_⟩
      rw [W_pos (hP.2 hpx), u0, u1, u2, u3, hpμ, W_pos hpx]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    · refine ⟨1 + μ, ?_⟩
      rw [W_npos (mt hP.1 hpx), u0, u1, u2, u3, hpμ, W_npos hpx]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
  · have u0 : Function.update x 2 p 0 = x 0 := Function.update_of_ne (by decide) _ _
    have u1 : Function.update x 2 p 1 = x 1 := Function.update_of_ne (by decide) _ _
    have u2 : Function.update x 2 p 2 = p := Function.update_self _ _ _
    have u3 : Function.update x 2 p 3 = x 3 := Function.update_of_ne (by decide) _ _
    have hP : Pos (Function.update x 2 p) ↔ Pos x := by
      rw [P2.2.2.2, P1.2.2.2, u0, u1, u3]
    rw [guideDir_2] at hpμ
    by_cases hpx : Pos x
    · refine ⟨1 - μ, ?_⟩
      rw [W_pos (hP.2 hpx), u0, u1, u2, u3, hpμ, W_pos hpx]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    · refine ⟨1 - μ, ?_⟩
      rw [W_npos (mt hP.1 hpx), u0, u1, u2, u3, hpμ, W_npos hpx]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
  · have u0 : Function.update x 3 p 0 = x 0 := Function.update_of_ne (by decide) _ _
    have u1 : Function.update x 3 p 1 = x 1 := Function.update_of_ne (by decide) _ _
    have u2 : Function.update x 3 p 2 = x 2 := Function.update_of_ne (by decide) _ _
    have u3 : Function.update x 3 p 3 = p := Function.update_self _ _ _
    have hP : Pos (Function.update x 3 p) ↔ Pos x := by
      rw [P2.1, P1.1, u0, u1, u2]
    rw [guideDir_3] at hpμ
    by_cases hpx : Pos x
    · refine ⟨1 + μ, ?_⟩
      rw [W_pos (hP.2 hpx), u0, u1, u2, u3, hpμ, W_pos hpx]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    · refine ⟨1 - μ, ?_⟩
      rw [W_npos (mt hP.1 hpx), u0, u1, u2, u3, hpμ, W_npos hpx]
      apply P_ext
      all_goals
        simp only [qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring

end MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
