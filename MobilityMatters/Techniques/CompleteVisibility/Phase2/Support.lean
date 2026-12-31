module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Sight

@[expose] public section

/-!
# Phase 2 of complete visibility: strictly expose every final point

After round 5 of the parabolic construction every corner stays put and every side robot sits on
the shallow parabola `y = K x (L - x)` over its original edge (`K = δ / (100 D²)`, clearance `δ`,
diameter `D`). For a robot at abscissa `s` of edge `e` (a corner: `s = 0` or `s = L`) the affine
tangent test `g(z) = y(z) - K((L - 2s) x(z) + s²)` vanishes at the robot, equals `-K (x - s)²` on
its own arc, is at most `-0.99 δ` at every corner off `e`, and is negative at every side robot of
another edge (barycentric weight of an off-edge endpoint against a lift of at most
`δ/100` times that weight). So every final point lies strictly outside the convex hull of the
others.

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `phase2_strict` | PROVED (parabolic construction of `Phase2Layout.state`) |
| tangent test, cases | `p2s_neg`, `p2s_arc`, `p2s_corner`, `p2s_other` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- The affine tangent test of edge `eI` at abscissa `s`. -/
noncomputable def p2sTest {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (eI : Fin D.m) (s : ℝ)
    (z : P) : ℝ :=
  (D.edges eI).height z -
    D.coeff * (((D.edges eI).length - 2 * s) * (D.edges eI).along z + s ^ 2)

/-- Moving a point `z` by `c • v` changes the height over edge `e` by `c` times the inner product of the edge normal `e.n` with `v`. -/
theorem p2s_height_add {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z v : P) (c : ℝ) :
    e.height (z + c • v) = e.height z + c * inner ℝ e.n v := by
  unfold Phase2Edge.height
  rw [show z + c • v - p e.a = (z - p e.a) + c • v by abel, inner_add_right,
    real_inner_smul_right]

/-- Moving a point `z` by `c • v` changes the abscissa along edge `e` by `c` times the inner product of the edge direction `e.u` with `v`. -/
theorem p2s_along_add {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z v : P) (c : ℝ) :
    e.along (z + c • v) = e.along z + c * inner ℝ e.u v := by
  unfold Phase2Edge.along
  rw [show z + c • v - p e.a = (z - p e.a) + c • v by abel, inner_add_right,
    real_inner_smul_right]

/-- For weights `a + b = 1`, `a • x + b • y - q = a • (x - q) + b • (y - q)`: an affine combination commutes with translation by `q`. -/
theorem p2s_sub_comb (x y q : P) (a b : ℝ) (hab : a + b = 1) :
    a • x + b • y - q = a • (x - q) + b • (y - q) := by
  have h : q = a • q + b • q := by rw [← add_smul, hab, one_smul]
  conv_lhs => rw [h]
  rw [smul_sub, smul_sub]
  abel

/-- The height over edge `e` is affine: for `a + b = 1` it maps the combination `a • x + b • y` to `a * height x + b * height y`. -/
theorem p2s_height_comb {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (x y : P) (a b : ℝ)
    (hab : a + b = 1) : e.height (a • x + b • y) = a * e.height x + b * e.height y := by
  unfold Phase2Edge.height
  rw [p2s_sub_comb x y (p e.a) a b hab, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]

/-- The abscissa along edge `e` is affine: for `a + b = 1` it maps the combination `a • x + b • y` to `a * along x + b * along y`. -/
theorem p2s_along_comb {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (x y : P) (a b : ℝ)
    (hab : a + b = 1) : e.along (a • x + b • y) = a * e.along x + b * e.along y := by
  unfold Phase2Edge.along
  rw [p2s_sub_comb x y (p e.a) a b hab, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]

/-- The start point `p e.a` of an edge has abscissa `0` along that edge. -/
theorem p2s_along_a {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) : e.along (p e.a) = 0 := by
  simp [Phase2Edge.along]

/-- The end point `p e.b` of an edge has abscissa equal to the edge length. -/
theorem p2s_along_b {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) :
    e.along (p e.b) = e.length := by
  unfold Phase2Edge.along
  rw [e.stop, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, e.unit_u]
  ring

/-- The distance between the two end points of edge `e` equals `e.length`. -/
theorem p2s_dist_ab {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) :
    dist (p e.b) (p e.a) = e.length := by
  rw [dist_eq_norm, e.stop, add_sub_cancel_left, norm_smul, e.unit_u,
    Real.norm_of_nonneg e.length_pos.le, mul_one]

/-- A robot on the line of an edge is `p a + x • u`. -/
theorem p2s_on_line {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (j : Fin k)
    (h : e.height (p j) = 0) : p j = p e.a + e.along (p j) • e.u := by
  obtain ⟨a, b, ha, hb, hab, hc⟩ := e.face j h
  have h1 := seg_sub_aux hab hc
  rw [e.stop, add_sub_cancel_left, smul_smul] at h1
  have h2 : e.along (p j) = b * e.length := by
    unfold Phase2Edge.along
    rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq, e.unit_u]
    ring
  rw [h2, ← h1]
  abel

/-- Constants of the parabola coefficient `K = D.coeff`: `K > 0`, `K * diameter² = clearance / 100`, and `K * diameter ≤ 1/100` (the clearance is at most the diameter). -/
theorem p2s_consts {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) :
    0 < D.coeff ∧ D.coeff * phase2Diameter D.cornerPoints ^ 2 =
      phase2Clearance D.cornerPoints / 100 ∧
    D.coeff * phase2Diameter D.cornerPoints ≤ 1 / 100 := by
  have hδ : 0 < phase2Clearance D.cornerPoints := D.clearance_pos
  have hD : 0 < phase2Diameter D.cornerPoints := D.diameter_pos
  have hle : phase2Clearance D.cornerPoints ≤ phase2Diameter D.cornerPoints :=
    D.clearance_le_diameter
  unfold Phase2Layout.coeff
  refine ⟨by positivity, by field_simp, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Every edge of the layout has length at most the diameter of the corner points. -/
theorem p2s_length_le {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (eI : Fin D.m) :
    (D.edges eI).length ≤ phase2Diameter D.cornerPoints := by
  rw [← p2s_dist_ab]
  exact D.dist_le_diameter _ (D.ends eI).2 _ (D.ends eI).1

/-- For a corner `c`, the absolute abscissa of `p c` along any edge is at most the diameter of the corner points. -/
theorem p2s_along_le {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (eI : Fin D.m) (c : Fin k)
    (hc : c ∈ D.corners) : |(D.edges eI).along (p c)| ≤ phase2Diameter D.cornerPoints := by
  unfold Phase2Edge.along
  calc _ ≤ ‖(D.edges eI).u‖ * ‖p c - p (D.edges eI).a‖ := abs_real_inner_le_norm _ _
    _ = dist (p c) (p (D.edges eI).a) := by rw [(D.edges eI).unit_u, one_mul, dist_eq_norm]
    _ ≤ _ := D.dist_le_diameter _ hc _ (D.ends eI).1

/-- A corner strictly below edge `eI` (negative height) fails the tangent test at any abscissa `s` in `[0, length]` by at least `0.99` times the clearance: `p2sTest ≤ -(99/100) * clearance`. -/
theorem p2s_corner {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (eI : Fin D.m) (s : ℝ)
    (hs0 : 0 ≤ s) (hsL : s ≤ (D.edges eI).length) (c : Fin k) (hc : c ∈ D.corners)
    (hneg : (D.edges eI).height (p c) < 0) :
    p2sTest D eI s (p c) ≤ -(99 / 100) * phase2Clearance D.cornerPoints := by
  obtain ⟨hK, hK2, -⟩ := p2s_consts D
  have hdepth : phase2Clearance D.cornerPoints ≤ -(D.edges eI).height (p c) :=
    D.clearance_le_depth eI c hc hneg
  have hx := p2s_along_le D eI c hc
  have hL := p2s_length_le D eI
  have hA : |(D.edges eI).length - 2 * s| ≤ phase2Diameter D.cornerPoints := by
    rw [abs_le]; constructor <;> linarith
  have h1 : |((D.edges eI).length - 2 * s) * (D.edges eI).along (p c)| ≤
      phase2Diameter D.cornerPoints * phase2Diameter D.cornerPoints := by
    rw [abs_mul]; exact mul_le_mul hA hx (abs_nonneg _) (le_trans (abs_nonneg _) hA)
  have h2 := neg_abs_le (((D.edges eI).length - 2 * s) * (D.edges eI).along (p c))
  have h3 : D.coeff * (-(phase2Diameter D.cornerPoints * phase2Diameter D.cornerPoints)) ≤
      D.coeff * (((D.edges eI).length - 2 * s) * (D.edges eI).along (p c)) :=
    mul_le_mul_of_nonneg_left (by linarith) hK.le
  have h4 : 0 ≤ D.coeff * s ^ 2 := mul_nonneg hK.le (sq_nonneg s)
  unfold p2sTest
  nlinarith

/-- Translating `z` by `c • v` changes the tangent test by `c * (⟨n, v⟩ - K (L - 2s) ⟨u, v⟩)`, where `n`, `u` are the normal and direction of edge `eI`. -/
theorem p2s_test_add {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (eI : Fin D.m) (s : ℝ)
    (z v : P) (c : ℝ) :
    p2sTest D eI s (z + c • v) = p2sTest D eI s z +
      c * (inner ℝ (D.edges eI).n v -
        D.coeff * ((D.edges eI).length - 2 * s) * inner ℝ (D.edges eI).u v) := by
  unfold p2sTest
  rw [p2s_height_add, p2s_along_add]
  ring

/-- The tangent test is affine: for `a + b = 1` it maps `a • x + b • y` to `a * test x + b * test y`. -/
theorem p2s_test_comb {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (eI : Fin D.m) (s : ℝ)
    (x y : P) (a b : ℝ) (hab : a + b = 1) :
    p2sTest D eI s (a • x + b • y) = a * p2sTest D eI s x + b * p2sTest D eI s y := by
  unfold p2sTest
  rw [p2s_height_comb _ x y a b hab, p2s_along_comb _ x y a b hab]
  obtain rfl : b = 1 - a := by linarith
  ring

/-- After round 5 a corner robot `j` is still at its original position `p j`. -/
theorem p2s_Z_corner {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (j : Fin k)
    (hj : j ∈ D.corners) : (D.state 5 j).1 = p j := by
  simp [Phase2Layout.state, hj]

/-- After round 5 a non-corner (side) robot `j` sits at its parabola point `D.arcPoint j`. -/
theorem p2s_Z_side {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (j : Fin k)
    (hj : j ∉ D.corners) : (D.state 5 j).1 = D.arcPoint j := by
  simp [Phase2Layout.state, hj]

/-- Every corner satisfies the tangent test non-strictly (`p2sTest ≤ 0`) for any abscissa `s` in `[0, length]`: strictly below the edge by `p2s_corner`, on the edge at its end points by direct computation. -/
theorem p2s_corner_le {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (eI : Fin D.m) (s : ℝ)
    (hs0 : 0 ≤ s) (hsL : s ≤ (D.edges eI).length) (c : Fin k) (hc : c ∈ D.corners) :
    p2sTest D eI s (p c) ≤ 0 := by
  obtain ⟨hK, -, -⟩ := p2s_consts D
  have hδ : 0 < phase2Clearance D.cornerPoints := D.clearance_pos
  rcases lt_or_eq_of_le ((D.edges eI).supports c) with h | h
  · have := p2s_corner D eI s hs0 hsL c hc h
    linarith
  · have hh : (D.edges eI).height (p c) = 0 := h
    unfold p2sTest
    rw [hh]
    rcases (D.corner_on_edge eI c hc).1 hh with h' | h'
    · rw [h', p2s_along_a]
      nlinarith [sq_nonneg s]
    · rw [h', p2s_along_b]
      nlinarith [sq_nonneg ((D.edges eI).length - s)]

/-- On the arc of its own edge the tangent test is `-K (x - s)²`. -/
theorem p2s_arc {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (eI : Fin D.m) (s : ℝ)
    (j : Fin k) (hh : (D.edges eI).height (p j) = 0)
    (hj : j ∈ D.corners ∨ D.edgeAt j = eI) :
    p2sTest D eI s (D.state 5 j).1 = -D.coeff * ((D.edges eI).along (p j) - s) ^ 2 := by
  by_cases hc : j ∈ D.corners
  · rw [p2s_Z_corner D j hc]
    have hx : (D.edges eI).along (p j) * ((D.edges eI).length - (D.edges eI).along (p j)) = 0 := by
      rcases (D.corner_on_edge eI j hc).1 hh with h | h
      · rw [h, p2s_along_a]; ring
      · rw [h, p2s_along_b]; ring
    unfold p2sTest
    rw [hh]
    linear_combination (-D.coeff) * hx
  · have he : D.edgeAt j = eI := hj.resolve_left hc
    subst he
    rw [p2s_Z_side D j hc]
    have hZ : D.arcPoint j = p j + (D.coeff * (D.edges (D.edgeAt j)).along (p j) *
        ((D.edges (D.edgeAt j)).length - (D.edges (D.edgeAt j)).along (p j))) •
          (D.edges (D.edgeAt j)).n := rfl
    rw [hZ, p2s_test_add, real_inner_self_eq_norm_sq, (D.edges (D.edgeAt j)).unit_n,
      (D.edges (D.edgeAt j)).orthogonal]
    unfold p2sTest
    rw [hh]
    ring

/-- Real arithmetic for the side-robot case: with positive weights `a + b = 1`, non-positive values `ga, gb`, one of them at most `-(99/100) δ`, a lift `0 ≤ d ≤ δ/100 * (a b)` and `Q ≤ 101/100`, we get `a * ga + b * gb + d * Q < 0`. -/
theorem p2s_arith (a b ga gb d Q δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hga : ga ≤ 0) (hgb : gb ≤ 0) (hoff : ga ≤ -(99 / 100) * δ ∨ gb ≤ -(99 / 100) * δ)
    (hδ : 0 < δ) (hd0 : 0 ≤ d) (hd : d ≤ δ / 100 * (a * b)) (hQ : Q ≤ 101 / 100) :
    a * ga + b * gb + d * Q < 0 := by
  have h3 : d * Q ≤ d * (101 / 100) := mul_le_mul_of_nonneg_left hQ hd0
  rcases hoff with h | h
  · have h1 : a * ga ≤ a * (-(99 / 100) * δ) := mul_le_mul_of_nonneg_left h ha.le
    have h2 : b * gb ≤ 0 := by nlinarith
    have h5 : δ * (a * b) ≤ δ * a := mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
    have h7 := mul_pos hδ ha
    linarith
  · have h1 : b * gb ≤ b * (-(99 / 100) * δ) := mul_le_mul_of_nonneg_left h hb.le
    have h2 : a * ga ≤ 0 := by nlinarith
    have h5 : δ * (a * b) ≤ δ * b := mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
    have h7 := mul_pos hδ hb
    linarith

/-- A side robot of another edge fails the tangent test strictly. -/
theorem p2s_other {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (eI : Fin D.m) (s : ℝ)
    (hs0 : 0 ≤ s) (hsL : s ≤ (D.edges eI).length) (j : Fin k) (hj : j ∉ D.corners)
    (hne : D.edgeAt j ≠ eI) :
    p2sTest D eI s (D.arcPoint j) < 0 := by
  obtain ⟨hK, hK2, hK1⟩ := p2s_consts D
  have hδ : 0 < phase2Clearance D.cornerPoints := D.clearance_pos
  have hDm : 0 < phase2Diameter D.cornerPoints := D.diameter_pos
  obtain ⟨hh, hx0, hxL⟩ := D.side j hj
  obtain ⟨a, b, ha, hb, hab, hc⟩ := (D.edges (D.edgeAt j)).face j hh
  have hxb : (D.edges (D.edgeAt j)).along (p j) = b * (D.edges (D.edgeAt j)).length := by
    rw [← hc, p2s_along_comb _ _ _ a b hab, p2s_along_a, p2s_along_b]; ring
  have hLpos := (D.edges (D.edgeAt j)).length_pos
  have hL' := p2s_length_le D (D.edgeAt j)
  have hL := p2s_length_le D eI
  have hx0' : 0 < b * (D.edges (D.edgeAt j)).length := hxb ▸ hx0
  have hxL' : b * (D.edges (D.edgeAt j)).length < (D.edges (D.edgeAt j)).length := hxb ▸ hxL
  have hb0 : 0 < b := by nlinarith
  have ha0 : 0 < a := by nlinarith
  have hZ : D.arcPoint j = p j + (D.coeff * (D.edges (D.edgeAt j)).along (p j) *
      ((D.edges (D.edgeAt j)).length - (D.edges (D.edgeAt j)).along (p j))) •
        (D.edges (D.edgeAt j)).n := rfl
  rw [hZ, p2s_test_add, hxb, ← hc, p2s_test_comb D eI s _ _ a b hab]
  have hca := (D.ends (D.edgeAt j)).1
  have hcb := (D.ends (D.edgeAt j)).2
  have hA : |(D.edges eI).length - 2 * s| ≤ phase2Diameter D.cornerPoints := by
    rw [abs_le]; constructor <;> linarith
  have hi1 := abs_real_inner_le_norm (D.edges eI).n (D.edges (D.edgeAt j)).n
  have hi2 := abs_real_inner_le_norm (D.edges eI).u (D.edges (D.edgeAt j)).n
  rw [(D.edges eI).unit_n, (D.edges (D.edgeAt j)).unit_n, one_mul] at hi1
  rw [(D.edges eI).unit_u, (D.edges (D.edgeAt j)).unit_n, one_mul] at hi2
  refine p2s_arith a b _ _ _ _ _ ha0 hb0 hab (p2s_corner_le D eI s hs0 hsL _ hca)
    (p2s_corner_le D eI s hs0 hsL _ hcb) ?_ hδ ?_ ?_ ?_
  · rcases D.unique_edge (D.edgeAt j) eI hne with h | h
    · exact Or.inl (p2s_corner D eI s hs0 hsL _ hca h)
    · exact Or.inr (p2s_corner D eI s hs0 hsL _ hcb h)
  · have : 0 ≤ (D.edges (D.edgeAt j)).length - b * (D.edges (D.edgeAt j)).length := by linarith
    exact mul_nonneg (mul_nonneg hK.le (mul_nonneg hb hLpos.le)) this
  · have hsq : (D.edges (D.edgeAt j)).length ^ 2 ≤ phase2Diameter D.cornerPoints ^ 2 := by
      nlinarith
    have hKL : D.coeff * (D.edges (D.edgeAt j)).length ^ 2 ≤
        phase2Clearance D.cornerPoints / 100 := by
      rw [← hK2]; exact mul_le_mul_of_nonneg_left hsq hK.le
    have hab0 : 0 ≤ a * b := mul_nonneg ha hb
    have h1 := mul_le_mul_of_nonneg_right hKL hab0
    have ha' : a = 1 - b := by linarith
    have e1 : D.coeff * (b * (D.edges (D.edgeAt j)).length) *
        ((D.edges (D.edgeAt j)).length - b * (D.edges (D.edgeAt j)).length) =
        D.coeff * (D.edges (D.edgeAt j)).length ^ 2 * (a * b) := by
      rw [ha']; ring
    linarith
  · have h3 : |D.coeff * ((D.edges eI).length - 2 * s) *
        inner ℝ (D.edges eI).u (D.edges (D.edgeAt j)).n| ≤ 1 / 100 := by
      rw [abs_mul, abs_mul, abs_of_pos hK]
      calc D.coeff * |(D.edges eI).length - 2 * s| *
            |inner ℝ (D.edges eI).u (D.edges (D.edgeAt j)).n|
          ≤ D.coeff * phase2Diameter D.cornerPoints * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA hK.le) hi2 (abs_nonneg _)
              (mul_nonneg hK.le hDm.le)
        _ ≤ 1 / 100 := by linarith
    have h4 := le_abs_self (inner ℝ (D.edges eI).n (D.edges (D.edgeAt j)).n)
    have h5 := neg_abs_le (D.coeff * ((D.edges eI).length - 2 * s) *
      inner ℝ (D.edges eI).u (D.edges (D.edgeAt j)).n)
    linarith

/-- Every final robot fails the tangent test strictly, or sits at abscissa `s` on the edge. -/
theorem p2s_neg {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (eI : Fin D.m) (s : ℝ)
    (hs0 : 0 ≤ s) (hsL : s ≤ (D.edges eI).length) (j : Fin k) :
    p2sTest D eI s (D.state 5 j).1 < 0 ∨
      ((D.edges eI).height (p j) = 0 ∧ (D.edges eI).along (p j) = s) := by
  obtain ⟨hK, -, -⟩ := p2s_consts D
  have arc : (D.edges eI).height (p j) = 0 → (j ∈ D.corners ∨ D.edgeAt j = eI) →
      p2sTest D eI s (D.state 5 j).1 < 0 ∨
        ((D.edges eI).height (p j) = 0 ∧ (D.edges eI).along (p j) = s) := by
    intro hh hj
    by_cases hx : (D.edges eI).along (p j) = s
    · exact Or.inr ⟨hh, hx⟩
    · left
      rw [p2s_arc D eI s j hh hj]
      have h1 : 0 < ((D.edges eI).along (p j) - s) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hx)))
      have := mul_pos hK h1
      linarith
  by_cases hc : j ∈ D.corners
  · rcases lt_or_eq_of_le ((D.edges eI).supports j) with h | h
    · left
      rw [p2s_Z_corner D j hc]
      have := p2s_corner D eI s hs0 hsL j hc h
      have hδ : 0 < phase2Clearance D.cornerPoints := D.clearance_pos
      linarith
    · exact arc h (Or.inl hc)
  · by_cases he : D.edgeAt j = eI
    · obtain ⟨h1, -, -⟩ := D.side j hc
      exact arc (he ▸ h1) (Or.inr he)
    · left
      rw [p2s_Z_side D j hc]
      exact p2s_other D eI s hs0 hsL j hc he

/-- The strict sublevel set `{z | p2sTest D eI s z < 0}` is convex, since the test is affine (`p2s_test_comb`). -/
theorem p2s_convex {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (eI : Fin D.m) (s : ℝ) :
    Convex ℝ {z : P | p2sTest D eI s z < 0} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [p2s_test_comb D eI s x y a b hab]
  have h1 : a * p2sTest D eI s x ≤ a * max (p2sTest D eI s x) (p2sTest D eI s y) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) ha
  have h2 : b * p2sTest D eI s y ≤ b * max (p2sTest D eI s x) (p2sTest D eI s y) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hb
  have h3 : max (p2sTest D eI s x) (p2sTest D eI s y) < 0 := max_lt hx hy
  have h4 : a * max (p2sTest D eI s x) (p2sTest D eI s y) +
      b * max (p2sTest D eI s x) (p2sTest D eI s y) =
      max (p2sTest D eI s x) (p2sTest D eI s y) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- After round 5 the final points `(D.state 5 i).1` are convex independent: each lies outside the convex hull of the others. Proof: pick the edge and abscissa through robot `i`; the tangent test vanishes at `i` and is negative at all other final points, and its strict sublevel set is convex. -/
theorem phase2_strict {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) :
    ConvexIndependent ℝ (fun i => (D.state 5 i).1) := by
  have hinj : Function.Injective p := D.boundary.1.1.1
  intro S i hi
  by_contra hiS
  obtain ⟨eI, s, hs0, hsL, hh, hs, hj⟩ : ∃ eI : Fin D.m, ∃ s : ℝ, 0 ≤ s ∧
      s ≤ (D.edges eI).length ∧ (D.edges eI).height (p i) = 0 ∧
      (D.edges eI).along (p i) = s ∧ (i ∈ D.corners ∨ D.edgeAt i = eI) := by
    by_cases hc : i ∈ D.corners
    · obtain ⟨e, f, -, he, -⟩ := D.incident i hc
      rcases (D.corner_on_edge e i hc).1 he with h | h
      · refine ⟨e, 0, le_rfl, (D.edges e).length_pos.le, he, ?_, Or.inl hc⟩
        rw [h, p2s_along_a]
      · refine ⟨e, (D.edges e).length, (D.edges e).length_pos.le, le_rfl, he, ?_, Or.inl hc⟩
        rw [h, p2s_along_b]
    · obtain ⟨h1, h2, h3⟩ := D.side i hc
      exact ⟨D.edgeAt i, _, h2.le, h3.le, h1, rfl, Or.inr rfl⟩
  have h0 : p2sTest D eI s (D.state 5 i).1 = 0 := by
    rw [p2s_arc D eI s i hh hj, hs]; ring
  have hsub : (fun j => (D.state 5 j).1) '' S ⊆ {z | p2sTest D eI s z < 0} := by
    rintro _ ⟨j, hjS, rfl⟩
    rcases p2s_neg D eI s hs0 hsL j with h | ⟨hh', hs'⟩
    · exact h
    · exfalso
      have e1 := p2s_on_line _ j hh'
      have e2 := p2s_on_line _ i hh
      rw [hs'] at e1
      rw [hs] at e2
      have : j = i := hinj (e1.trans e2.symm)
      exact hiS (this ▸ hjS)
  have := convexHull_min hsub (p2s_convex D eI s) hi
  simp only [Set.mem_ofPred_eq] at this
  linarith

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
