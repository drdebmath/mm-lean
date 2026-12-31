module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Sight
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Scout

@[expose] public section

/-!
# Phase 2 of complete visibility: put the new extremal side robots on the parabola in round 3

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `phase2_anchor` | PROVED (parabolic construction) |

Proof (hub task #1962). The rule `anRule` reads only the opaque coloured view in the robot's
frame. Corners (colour `0`) and scouts (colour `2`) stay with their colour. A robot of colour `1`
is an anchor iff it sees a robot of colour `0` and a stationary robot (colour `0` or `1`) on
opposite rays (`anBase`): both then lie on its side line, so the first is an endpoint of its side
(`an_decode_base`, `an_anchor_of_base`); conversely the endpoint it sees and the first stationary
robot towards the other endpoint qualify (`an_exists`). The scouts of its side are the robots of
colour `2` separated from a stationary robot by the side line (`anOuter`): every other moved scout
stays strictly inside the side's half-plane (`an_other_height`, from the clearance bound). Both
scouts of the side are in sight (`an_scout_seen`). The corner and the two scouts lie on the side's
parabola `x ↦ p a + x u + c x (L - x) n`, which is quadratic in the along-side coordinate, so the
Lagrange interpolation at the robot's own coordinate gives its parabola point (`an_lagrange`). The
interpolation uses only ratios of inner products and an affine combination, so it commutes with
every similarity frame, reflections included (`an_ratio_loc`, `an_target_loc`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-! ## Frames -/

/-- Translating a global point by `w` adds the local image of `w` in the frame `F`:
`F.toLocal (x + w)` is `F.toLocal x` shifted by `scLoc F w`, the linear part of `F.toLocal`.
No hypothesis on `F`, `x` or `w` is needed. -/
theorem an_toLocal_add (F : Frame) (x w : P) : F.toLocal (x + w) = F.toLocal x + scLoc F w := by
  have h := sc_toLocal_sub F (x + w) x
  rw [add_sub_cancel_left] at h
  rw [← h]
  abel

/-- The affine map underlying `F.toLocal`: its underlying function is `F.toLocal` and its
linear part is `scLoc F`, so vector addition in the global plane is sent to vector addition
in the local frame (see `an_toLocal_add`). -/
noncomputable def anAff (F : Frame) : P →ᵃ[ℝ] P where
  toFun := F.toLocal
  linear := scLoc F
  map_vadd' x w := by
    simp only [vadd_eq_add]
    rw [add_comm w x, an_toLocal_add, add_comm]

/-- Membership in an open segment is preserved by a frame change: `z` lies strictly
between `x` and `y` iff its local image lies strictly between the local images of `x` and `y`.
This holds for every frame, including reflected ones, since `anAff F` is an affine bijection. -/
theorem an_mem_openSegment (F : Frame) (x y z : P) :
    F.toLocal z ∈ openSegment ℝ (F.toLocal x) (F.toLocal y) ↔ z ∈ openSegment ℝ x y := by
  change (anAff F) z ∈ openSegment ℝ ((anAff F) x) ((anAff F) y) ↔ _
  rw [← image_openSegment]
  exact (sc_toLocal_injective F).mem_set_image

/-- Points on the line through `o` and `A` are preserved by a frame change: `z` is the
point at parameter `μ` from `o` towards `A` iff its local image is the point at the same
parameter `μ` from `F.toLocal o` towards `F.toLocal A`. No hypothesis on `μ` or the points. -/
theorem an_line (F : Frame) (o A z : P) (μ : ℝ) :
    F.toLocal z = F.toLocal o + μ • (F.toLocal A - F.toLocal o) ↔ z = o + μ • (A - o) := by
  rw [sc_toLocal_sub, ← map_smul (scLoc F) μ (A - o), ← an_toLocal_add]
  exact (sc_toLocal_injective F).eq_iff

/-- The along-line coordinate of `z` on the line from `A` to `o`, with `A ↦ 0` and `o ↦ 1`. -/
noncomputable def anRatio (o A z : P) : ℝ := inner ℝ (z - A) (o - A) / ‖o - A‖ ^ 2

/-- The along-line coordinate `anRatio` is frame-invariant: the ratio computed from local
images equals the ratio computed from the global points. The positive scale of `F` cancels
in the ratio, so this holds for reflected frames as well. -/
theorem an_ratio_loc (F : Frame) (o A z : P) :
    anRatio (F.toLocal o) (F.toLocal A) (F.toLocal z) = anRatio o A z := by
  unfold anRatio
  rw [sc_toLocal_sub, sc_toLocal_sub, sc_inner, sc_norm, mul_pow]
  have := F.scale_pos
  rw [mul_div_mul_left _ _ (by positivity : F.scale ^ 2 ≠ 0)]

/-- Lagrange interpolation at ratio `1` through the nodes `0` (at `A`), `s₁` and `s₂`. -/
noncomputable def anTarget (o A S1 S2 : P) : P :=
  let s1 := anRatio o A S1
  let s2 := anRatio o A S2
  A + ((1 - s2) / (s1 * (s1 - s2))) • (S1 - A) + ((1 - s1) / (s2 * (s2 - s1))) • (S2 - A)

/-- The Lagrange interpolation point `anTarget` commutes with a frame change: interpolating
the local images of `o`, `A`, `S1` and `S2` gives the local image of the global interpolation
point. It follows from frame-invariance of `anRatio` (`an_ratio_loc`) and `an_toLocal_add`. -/
theorem an_target_loc (F : Frame) (o A S1 S2 : P) :
    anTarget (F.toLocal o) (F.toLocal A) (F.toLocal S1) (F.toLocal S2) =
      F.toLocal (anTarget o A S1 S2) := by
  simp only [anTarget, an_ratio_loc, sc_toLocal_sub]
  rw [add_assoc, add_assoc, an_toLocal_add, map_add, map_smul, map_smul]

/-- **Lagrange interpolation is exact on the parabola.** -/
theorem an_lagrange (A u n : P) (hu : ‖u‖ = 1) (hnu : inner ℝ n u = 0) (c L xA x1 x2 xo : ℝ)
    (hA : xA * (L - xA) = 0) (h1 : x1 ≠ xA) (h2 : x2 ≠ xA) (h12 : x1 ≠ x2) (ho : xo ≠ xA) :
    anTarget (A + (xo - xA) • u) A (A + (x1 - xA) • u + (c * x1 * (L - x1)) • n)
      (A + (x2 - xA) • u + (c * x2 * (L - x2)) • n) =
      A + (xo - xA) • u + (c * xo * (L - xo)) • n := by
  have hd : xo - xA ≠ 0 := sub_ne_zero.2 ho
  have hr : ∀ x q : ℝ, anRatio (A + (xo - xA) • u) A (A + (x - xA) • u + q • n) =
      (x - xA) / (xo - xA) := by
    intro x q
    unfold anRatio
    rw [show A + (x - xA) • u + q • n - A = (x - xA) • u + q • n by abel, add_sub_cancel_left]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hnu, norm_smul, Real.norm_eq_abs, sq_abs,
      one_pow, mul_one, mul_zero, add_zero]
    field_simp
  simp only [anTarget, hr]
  generalize hs1 : (x1 - xA) / (xo - xA) = s1
  generalize hs2 : (x2 - xA) / (xo - xA) = s2
  have hx1 : x1 - xA = s1 * (xo - xA) := by rw [← hs1]; field_simp
  have hx2 : x2 - xA = s2 * (xo - xA) := by rw [← hs2]; field_simp
  have hs1n : s1 ≠ 0 := by rw [← hs1]; exact div_ne_zero (sub_ne_zero.2 h1) hd
  have hs2n : s2 ≠ 0 := by rw [← hs2]; exact div_ne_zero (sub_ne_zero.2 h2) hd
  have hs12 : s1 - s2 ≠ 0 := by
    intro h
    apply h12
    have : x1 - xA = x2 - xA := by rw [hx1, hx2, show s1 = s2 by linarith]
    linarith
  have hs21 : s2 - s1 ≠ 0 := by intro h; apply hs12; linarith
  have E1 : (1 - s2) / (s1 * (s1 - s2)) * s1 + (1 - s1) / (s2 * (s2 - s1)) * s2 = 1 := by
    field_simp
    ring
  have E2 : (1 - s2) / (s1 * (s1 - s2)) * s1 ^ 2 + (1 - s1) / (s2 * (s2 - s1)) * s2 ^ 2 = 1 := by
    field_simp
    ring
  have ex1 : x1 = xA + s1 * (xo - xA) := by linarith
  have ex2 : x2 = xA + s2 * (xo - xA) := by linarith
  have key1 : (1 - s2) / (s1 * (s1 - s2)) * (x1 - xA) + (1 - s1) / (s2 * (s2 - s1)) * (x2 - xA) =
      xo - xA := by
    rw [hx1, hx2]
    linear_combination (xo - xA) * E1
  have key2 : (1 - s2) / (s1 * (s1 - s2)) * (c * x1 * (L - x1)) +
      (1 - s1) / (s2 * (s2 - s1)) * (c * x2 * (L - x2)) = c * xo * (L - xo) := by
    rw [ex1, ex2]
    linear_combination (c * ((1 - s2) / (s1 * (s1 - s2)) + (1 - s1) / (s2 * (s2 - s1)) - 1)) * hA +
      (c * (xo - xA) * (L - 2 * xA)) * E1 - (c * (xo - xA) ^ 2) * E2
  linear_combination (norm := module) key1 • u + key2 • n

/-! ## Edge coordinates -/

/-- The signed height `f.height` over the edge `f` is affine: at an affine combination
`a • x + b • y` with `a + b = 1` it equals the same combination of the heights of `x` and `y`.
Only `hab` is assumed; `a` and `b` need not be nonnegative. -/
theorem an_height_comb {k : ℕ} {p : Fin k → P} (f : Phase2Edge p) (x y : P) (a b : ℝ)
    (hab : a + b = 1) : f.height (a • x + b • y) = a * f.height x + b * f.height y := by
  unfold Phase2Edge.height
  rw [show a • x + b • y - p f.a = a • (x - p f.a) + b • (y - p f.a) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]]
  rw [inner_add_right, inner_smul_right, inner_smul_right]

/-- The along-edge coordinate `f.along` is affine: at an affine combination `a • x + b • y`
with `a + b = 1` it equals the same combination of the along-coordinates of `x` and `y`.
Only `hab` is assumed; `a` and `b` need not be nonnegative. -/
theorem an_along_comb {k : ℕ} {p : Fin k → P} (f : Phase2Edge p) (x y : P) (a b : ℝ)
    (hab : a + b = 1) : f.along (a • x + b • y) = a * f.along x + b * f.along y := by
  unfold Phase2Edge.along
  rw [show a • x + b • y - p f.a = a • (x - p f.a) + b • (y - p f.a) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]]
  rw [inner_add_right, inner_smul_right, inner_smul_right]

/-- The signed height `f.height` over the edge `f` interpolates linearly along the line
through `x` and `y`: at `x + μ • (y - x)` it is `f.height x + μ * (f.height y - f.height x)`.
No hypothesis on `μ` is needed; `μ = 0` and `μ = 1` recover `x` and `y`. -/
theorem an_height_line {k : ℕ} {p : Fin k → P} (f : Phase2Edge p) (x y : P) (μ : ℝ) :
    f.height (x + μ • (y - x)) = f.height x + μ * (f.height y - f.height x) := by
  unfold Phase2Edge.height
  rw [show x + μ • (y - x) - p f.a = (x - p f.a) + μ • ((y - p f.a) - (x - p f.a)) by module]
  simp only [inner_add_right, inner_smul_right, inner_sub_right]

/-- A point of height `0` over the edge `e` lies on the edge line: it is `p e.a` moved by
`e.along z` units along the unit tangent `e.u`. The hypothesis `hz` says `z` is on the line
through `p e.a` and `p e.b`; the along-coordinate then fixes its position on that line. -/
theorem an_on_line {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P) (hz : e.height z = 0) :
    z = p e.a + e.along z • e.u := by
  have h := sc_rel e z (p e.a)
  rw [hz, (sc_edge_a e).1, (sc_edge_a e).2] at h
  simp only [sub_zero, zero_smul, add_zero] at h
  rw [← h]
  abel

/-- On the affine line `B + t • u`, a scalar strictly between `x` and `y` gives a point
strictly between the points at `x` and `y`: the hypothesis `h` is exactly that `z` lies
strictly between `x` and `y`, in either order. -/
theorem an_open_line (B u : P) (x y z : ℝ) (h : (x < z ∧ z < y) ∨ (y < z ∧ z < x)) :
    B + z • u ∈ openSegment ℝ (B + x • u) (B + y • u) := by
  have hne : y - x ≠ 0 := by
    intro h'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  refine ⟨(y - z) / (y - x), (z - x) / (y - x), ?_, ?_, ?_, ?_⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · field_simp
    ring
  · have h1 : (y - z) / (y - x) + (z - x) / (y - x) = 1 := by field_simp; ring
    have h2 : (y - z) / (y - x) * x + (z - x) / (y - x) * y = z := by field_simp; ring
    linear_combination (norm := module) h1 • B + h2 • u

/-- The edge version of `an_open_line`: if `z`, `x` and `y` all lie on the line of the edge
`e` (each has height `0` over `e`) and `e.along z` lies strictly between `e.along x` and
`e.along y`, then `z` lies in the open segment from `x` to `y`. -/
theorem an_open_line' {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z x y : P)
    (hz : e.height z = 0) (hx : e.height x = 0) (hy : e.height y = 0)
    (h : (e.along x < e.along z ∧ e.along z < e.along y) ∨
      (e.along y < e.along z ∧ e.along z < e.along x)) :
    z ∈ openSegment ℝ x y := by
  have := an_open_line (p e.a) e.u (e.along x) (e.along y) (e.along z) h
  rwa [← an_on_line e x hx, ← an_on_line e y hy, ← an_on_line e z hz] at this

/-- A convex combination of two distinct reals lies strictly between them: with positive
weights `a` and `b` summing to `1`, `a * X + b * Y` is strictly between `X` and `Y`, in
whichever order `X` and `Y` occur. -/
theorem an_between (a b X Y : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (h : X ≠ Y) :
    (X < a * X + b * Y ∧ a * X + b * Y < Y) ∨ (Y < a * X + b * Y ∧ a * X + b * Y < X) := by
  have ha' : a = 1 - b := by linarith
  subst ha'
  rcases lt_or_gt_of_ne h with h | h
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith

/-- Opaque visibility is symmetric: if robot `i` sees robot `j` in configuration `q` (no third
robot lies on the open segment between them), then `j` sees `i`, since the open segment from
`j` to `i` is the same set as the open segment from `i` to `j`. -/
theorem an_sees_symm {k : ℕ} (q : Fin k → P) {i j : Fin k} (h : SeesOpaque q i j) :
    SeesOpaque q j i := fun l h1 h2 hm => h l h2 h1 (by rwa [openSegment_symm])

/-- The first robot on a segment from `q i`, not at `q i`, is in sight. -/
theorem an_first {k : ℕ} (q : Fin k → P) (i j : Fin k) (y : P) (hj : q j ∈ segment ℝ (q i) y)
    (hji : q j ≠ q i) :
    ∃ l, l ≠ i ∧ SeesOpaque q i l ∧ q l ∈ segment ℝ (q i) y ∧ q l ≠ q i := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter (fun l => q l ∈ segment ℝ (q i) y ∧ q l ≠ q i)
  have hne : S.Nonempty := ⟨j, by simp [S, hj, hji]⟩
  obtain ⟨l, hlS, hmin⟩ := S.exists_min_image (fun l => dist (q i) (q l)) hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hlS
  refine ⟨l, fun h => hlS.2 (by rw [h]), ?_, hlS.1, hlS.2⟩
  intro m hmi hml hm
  have hmseg : q m ∈ segment ℝ (q i) y :=
    (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hlS.1
      (openSegment_subset_segment _ _ _ hm)
  obtain ⟨a, b, ha, hb, hab, h⟩ := hm
  have hsub := seg_sub_aux hab h
  have hpos : 0 < ‖q l - q i‖ := norm_pos_iff.2 (sub_ne_zero.2 hlS.2)
  have hmi' : q m ≠ q i := by
    intro e
    rw [e, sub_self] at hsub
    have := congrArg norm hsub
    rw [norm_zero, norm_smul, Real.norm_of_nonneg hb.le] at this
    nlinarith
  have h1 := hmin m (by simp [S, hmseg, hmi'])
  have hd : dist (q i) (q m) = b * ‖q l - q i‖ := by
    rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hb.le]
  have hd' : dist (q i) (q l) = ‖q l - q i‖ := by rw [dist_comm, dist_eq_norm]
  rw [hd, hd'] at h1
  nlinarith

/-! ## Heights of the moved scouts (as in `Phase2/Injectivity.lean`) -/

/-- Shifting a point by `t • e.n` along the normal of the edge `e` changes its signed height
over another edge `f` by `t * inner ℝ f.n e.n`: the height of the shifted point is the height
of `z` plus `t` times the inner product of the two unit normals. No relation between `f` and
`e` is assumed; for `f = e` the increment is `t`, since `e.n` is a unit vector. -/
theorem an_normal_shift {k : ℕ} {p : Fin k → P}
    (f e : Phase2Edge p) (z : P) (t : ℝ) :
    f.height (z + t • e.n) = f.height z + t * inner ℝ f.n e.n := by
  unfold Phase2Edge.height
  rw [show z + t • e.n - p f.a = (z - p f.a) + t • e.n by abel,
    inner_add_right, inner_smul_right]

/-- A robot on the line of an edge has coordinates in that edge's frame. The hypothesis `h` says `p i` has height `0` over `e`, so it lies on the line through the endpoints `p e.a` and `p e.b`. The conclusion gives nonnegative weights `a` and `b` with `a + b = 1` expressing `p i` as `a • p e.a + b • p e.b`, records that its along-coordinate is the fraction `b` of the edge length, and writes the displacement from `p e.a` as `e.along (p i)` units along the unit tangent `e.u`. -/
theorem an_side_coordinates {k : ℕ} {p : Fin k → P}
    (e : Phase2Edge p) (i : Fin k) (h : e.height (p i) = 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      a • p e.a + b • p e.b = p i ∧
      e.along (p i) = b * e.length ∧
      p i - p e.a = e.along (p i) • e.u := by
  obtain ⟨a, b, ha, hb, hab, hp⟩ := e.face i h
  have hvec : p i - p e.a = (b * e.length) • e.u := by
    rw [seg_sub_aux hab hp, e.stop,
      show p e.a + e.length • e.u - p e.a = e.length • e.u by abel, smul_smul]
  have hx : e.along (p i) = b * e.length := by
    rw [Phase2Edge.along, hvec, inner_smul_right, real_inner_self_eq_norm_sq, e.unit_u]
    ring
  exact ⟨a, b, ha, hb, hab, hp, hx, hx ▸ hvec⟩

/-- The parabolic coefficient `D.coeff` is positive. By definition `D.coeff` is the clearance of the corner points divided by `100` times the square of their diameter, and the layout fields `D.clearance_pos` and `D.diameter_pos` make both the numerator and the denominator positive. No hypothesis on the layout beyond being a `Phase2Layout` is needed. -/
theorem an_coeff_pos {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) : 0 < D.coeff :=
  div_pos D.clearance_pos (mul_pos (by norm_num) (pow_pos D.diameter_pos _))

/-- A non-corner robot's arc point lies strictly above its own side line. The hypothesis `hi` says `i` is not a corner, so the layout's `side` field places `p i` on the line of `D.sideEdge i` with along-coordinate strictly between `0` and the edge length. Since `D.coeff` is positive (`an_coeff_pos`), the normal shift defining `D.arcPoint i` is a positive multiple of the outward unit normal, hence its height over `D.sideEdge i` is positive. -/
theorem an_own_height {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (i : Fin k) (hi : i ∉ D.corners) :
    0 < (D.sideEdge i).height (D.arcPoint i) := by
  let e := D.sideEdge i
  have hs : e.height (p i) = 0 ∧ 0 < e.along (p i) ∧ e.along (p i) < e.length :=
    D.side i hi
  have hc : 0 < D.coeff := an_coeff_pos D
  change 0 < e.height (p i + (D.coeff * e.along (p i) * (e.length - e.along (p i))) • e.n)
  rw [an_normal_shift, hs.1, real_inner_self_eq_norm_sq, e.unit_n]
  simpa using mul_pos (mul_pos hc hs.2.1) (sub_pos.mpr hs.2.2)

/-- A non-corner robot's arc point stays strictly below every other edge line. The hypothesis `hi` says `i` is not a corner, and `hj` says `j` is not the edge `D.edgeAt i` assigned to `i`. The parabolic lift of `D.arcPoint i` over its own side is bounded by the corner clearance, while the endpoints of its side lie at depth at least the clearance below some other edge; hence the height of `D.arcPoint i` over `D.edges j` is negative. -/
theorem an_other_height {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (i : Fin k) (hi : i ∉ D.corners)
    (j : Fin D.m) (hj : D.edgeAt i ≠ j) :
    (D.edges j).height (D.arcPoint i) < 0 := by
  let e := D.sideEdge i
  let f := D.edges j
  let d := phase2Diameter D.cornerPoints
  let δ := phase2Clearance D.cornerPoints
  let x := e.along (p i)
  let y := e.length - x
  have hs : e.height (p i) = 0 ∧ 0 < x ∧ x < e.length := D.side i hi
  have hy : 0 < y := sub_pos.mpr hs.2.2
  have hd : 0 < d := D.diameter_pos
  have hδ : 0 < δ := D.clearance_pos
  have hc : 0 ≤ D.coeff := div_nonneg hδ.le (by positivity)
  obtain ⟨a, b, ha, hb, hab, hp, hx, -⟩ := an_side_coordinates e i hs.1
  change x = b * e.length at hx
  have hy' : y = a * e.length := by
    change e.length - x = a * e.length
    rw [hx, show a = 1 - b by linarith]
    ring
  have ha' : 0 < a := by
    by_contra! h
    exact hy.not_ge (hy' ▸ mul_nonpos_of_nonpos_of_nonneg h e.length_pos.le)
  have hb' : 0 < b := by
    by_contra! h
    exact hs.2.1.not_ge (hx ▸ mul_nonpos_of_nonpos_of_nonneg h e.length_pos.le)
  have hend : e.a ∈ D.corners ∧ e.b ∈ D.corners := D.ends (D.edgeAt i)
  have hlen : e.length ≤ d := by
    have hdist : dist (p e.b) (p e.a) = e.length := by
      rw [dist_eq_norm, e.stop,
        show p e.a + e.length • e.u - p e.a = e.length • e.u by abel,
        norm_smul, Real.norm_of_nonneg e.length_pos.le, e.unit_u, mul_one]
    rw [← hdist]
    exact D.dist_le_diameter _ hend.2 _ hend.1
  let weight (z : P) (w : ℝ) := if f.height z < 0 then w else 0
  let t := weight (p e.a) a + weight (p e.b) b
  have weight_nonneg (z : P) (w : ℝ) (hw : 0 ≤ w) : 0 ≤ weight z w := by
    unfold weight
    split
    · exact hw
    · exact le_rfl
  have hprod : a * b ≤ t := by
    change a * b ≤ weight (p e.a) a + weight (p e.b) b
    rcases D.unique_edge (D.edgeAt i) j hj with hA | hB
    · change f.height (p e.a) < 0 at hA
      rw [show weight (p e.a) a = a by simp [weight, hA]]
      exact (mul_le_of_le_one_right ha (by linarith)).trans
        (le_add_of_nonneg_right (weight_nonneg _ _ hb))
    · change f.height (p e.b) < 0 at hB
      rw [show weight (p e.b) b = b by simp [weight, hB], mul_comm a b]
      exact (mul_le_of_le_one_right hb (by linarith)).trans
        (le_add_of_nonneg_left (weight_nonneg _ _ ha))
  have ht : 0 < t := (mul_pos ha' hb').trans_le hprod
  have hcap : D.coeff * x * y ≤ δ * t / 100 := calc
    D.coeff * x * y = D.coeff * (a * b * e.length ^ 2) := by rw [hx, hy']; ring
    _ ≤ D.coeff * (t * d ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hprod (pow_le_pow_left₀ e.length_pos.le hlen 2) (sq_nonneg _) ht.le) hc
    _ = δ * t / 100 := by
      change (δ / (100 * d ^ 2)) * (t * d ^ 2) = _
      field_simp [hd.ne']
  have hnormal : inner ℝ f.n e.n ≤ 1 := by
    simpa [f.unit_n, e.unit_n] using real_inner_le_norm f.n e.n
  have hmove : f.height (D.arcPoint i) ≤ f.height (p i) + D.coeff * x * y := by
    change f.height (p i + (D.coeff * x * y) • e.n) ≤ _
    rw [an_normal_shift]
    exact add_le_add_right
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hc hs.2.1.le) hy.le) hnormal) _
  have hbase : f.height (p i) = a * f.height (p e.a) + b * f.height (p e.b) := by
    have hv : p i - p f.a = a • (p e.a - p f.a) + b • (p e.b - p f.a) := by
      rw [← hp, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    simp only [Phase2Edge.height, hv, inner_add_right, inner_smul_right]
  have depth_bound (r : Fin k) (hr : r ∈ D.corners) (w : ℝ) (hw : 0 ≤ w) :
      w * f.height (p r) ≤ -(δ * weight (p r) w) := by
    unfold weight
    split
    · rename_i h
      have hclear : δ ≤ -f.height (p r) := D.clearance_le_depth j r hr h
      calc
        _ ≤ w * (-δ) :=
          mul_le_mul_of_nonneg_left (show f.height (p r) ≤ -δ by linarith) hw
        _ = _ := by ring
    · simpa using (mul_nonpos_of_nonneg_of_nonpos hw
        (show f.height (p r) ≤ 0 from f.supports r))
  have hdepth : f.height (p i) ≤ -(δ * t) := by
    rw [hbase]
    change _ ≤ -(δ * (weight (p e.a) a + weight (p e.b) b))
    rw [mul_add, neg_add]
    exact add_le_add (depth_bound _ hend.1 a ha) (depth_bound _ hend.2 b hb)
  change f.height (D.arcPoint i) < 0
  linarith only [hmove, hdepth, hcap, mul_pos hδ ht]

/-- Moving from `p i` to its arc point does not change the along-coordinate over the robot's own side edge. The arc point is obtained by a shift along the normal `(D.sideEdge i).n`, which is orthogonal to the unit tangent, so the along-coordinate is unchanged. No hypothesis on `i` is needed; the statement holds for every robot, using `D.sideEdge i` in either case. -/
theorem an_arc_along {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) :
    (D.sideEdge i).along (D.arcPoint i) = (D.sideEdge i).along (p i) := by
  let e := D.sideEdge i
  let t := D.coeff * e.along (p i) * (e.length - e.along (p i))
  change e.along (p i + t • e.n) = e.along (p i)
  unfold Phase2Edge.along
  rw [show p i + t • e.n - p e.a = (p i - p e.a) + t • e.n by abel,
    inner_add_right, inner_smul_right, e.orthogonal, mul_zero, add_zero]

/-- Unfolding the definition of `D.arcPoint i`: it is `p i` shifted along the outward normal `(D.sideEdge i).n` by `D.coeff` times the product of the along-coordinate of `p i` and the remaining distance to the far end of the side edge. The offset vanishes at both ends of the edge. This is definitional, so no hypothesis is needed. -/
theorem an_arc_eq {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) :
    D.arcPoint i = p i + (D.coeff * (D.sideEdge i).along (p i) *
      ((D.sideEdge i).length - (D.sideEdge i).along (p i))) • (D.sideEdge i).n := rfl

/-- The signed height over an edge `f` is nonpositive on every closed segment joining two robots. The hypothesis `hz` writes `z` as a convex combination of `p j1` and `p j2`; since `f` supports the configuration, both endpoints have height at most `0`, and height is affine (`an_height_comb`), so `z` also has height at most `0`. -/
theorem an_height_seg {k : ℕ} {p : Fin k → P} (f : Phase2Edge p) (j1 j2 : Fin k) (z : P)
    (hz : z ∈ segment ℝ (p j1) (p j2)) : f.height z ≤ 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [an_height_comb f _ _ a b hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (f.supports j1))
    (mul_nonpos_of_nonneg_of_nonpos hb (f.supports j2))

/-- The arc point of a non-corner robot lies on no closed segment joining two robots. The hypothesis `hj` says `j` is not a corner, so `D.arcPoint j` has positive height over its own side edge (`an_own_height`), whereas every point of a segment between `p j1` and `p j2` has nonpositive height over that edge (`an_height_seg`). The indices `j1` and `j2` are arbitrary. -/
theorem an_arc_ne_seg {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (j : Fin k)
    (hj : j ∉ D.corners) (j1 j2 : Fin k) : D.arcPoint j ∉ segment ℝ (p j1) (p j2) :=
  fun h => (an_own_height D j hj).not_ge (an_height_seg _ _ _ _ h)

/-- A side robot on the line of an edge belongs to that edge. -/
theorem an_edgeAt {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (E : Fin D.m) (j : Fin k)
    (hj : j ∉ D.corners) (h : (D.edges E).height (p j) = 0) : D.edgeAt j = E := by
  by_contra hne
  have hfj : (D.edges (D.edgeAt j)).height (p j) = 0 := (D.side j hj).1
  obtain ⟨a, b, ha, hb, hab, hp⟩ := (D.edges E).face j h
  have hc := an_height_comb (D.edges (D.edgeAt j)) (p (D.edges E).a) (p (D.edges E).b) a b hab
  rw [hp, hfj] at hc
  have hA : (D.edges (D.edgeAt j)).height (p (D.edges E).a) ≤ 0 := (D.edges _).supports _
  have hB : (D.edges (D.edgeAt j)).height (p (D.edges E).b) ≤ 0 := (D.edges _).supports _
  have hends := D.ends E
  have hpa := mul_nonpos_of_nonneg_of_nonpos ha hA
  have hpb := mul_nonpos_of_nonneg_of_nonpos hb hB
  rcases D.unique_edge E (D.edgeAt j) (Ne.symm hne) with h1 | h1
  · have h0 : a * (D.edges (D.edgeAt j)).height (p (D.edges E).a) = 0 := by linarith
    have ha0 : a = 0 := (mul_eq_zero.1 h0).resolve_right h1.ne
    have hb1 : b = 1 := by linarith
    rw [ha0, hb1, zero_smul, zero_add, one_smul] at hp
    exact hj (sc_inj D hp ▸ hends.2)
  · have h0 : b * (D.edges (D.edgeAt j)).height (p (D.edges E).b) = 0 := by linarith
    have hb0 : b = 0 := (mul_eq_zero.1 h0).resolve_right h1.ne
    have ha1 : a = 1 := by linarith
    rw [hb0, ha1, zero_smul, add_zero, one_smul] at hp
    exact hj (sc_inj D hp ▸ hends.1)

/-- Robots assigned to the same hull edge have the same side edge. By definition `D.sideEdge i` is `D.edges (D.edgeAt i)`, so the hypothesis `h`, equality of the assigned edge indices, immediately gives equality of the edges. No hypothesis about corners or scouts is needed. -/
theorem an_sideEdge_eq {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {m i : Fin k}
    (h : D.edgeAt m = D.edgeAt i) : D.sideEdge m = D.sideEdge i := by
  unfold Phase2Layout.sideEdge
  rw [h]

/-- Every edge line has a corner strictly below it. The edge `E` has corner endpoints, and each endpoint lies on a second, distinct edge; the uniqueness of the edge through a corner endpoint forces one endpoint of that second edge to have strictly negative height over `E`. The conclusion only asserts existence of such a corner `c`. -/
theorem an_corner_neg {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (E : Fin D.m) :
    ∃ c ∈ D.corners, (D.edges E).height (p c) < 0 := by
  obtain ⟨e1, f1, hef, -, -⟩ := D.incident _ (D.ends E).1
  obtain ⟨g, hg⟩ : ∃ g, g ≠ E := by
    by_cases h : e1 = E
    · exact ⟨f1, fun h' => hef (h.trans h'.symm)⟩
    · exact ⟨e1, h⟩
  rcases D.unique_edge g E hg with h | h
  · exact ⟨_, (D.ends g).1, h⟩
  · exact ⟨_, (D.ends g).2, h⟩

/-! ## Round 3 -/

open Classical in
/-- Unfolding `Phase2Layout.state` at round `3`. Corners stay at `p j` with colour `0`; otherwise, scouts move to `D.arcPoint j` with colour `2`; all remaining robots stay at `p j` with colour `1`. The corner test takes priority over the scout test. No hypothesis is needed. -/
theorem an_state3 {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (j : Fin k) :
    D.state 3 j = if j ∈ D.corners then (p j, 0)
      else if D.scout j then (D.arcPoint j, 2) else (p j, 1) := rfl

open Classical in
/-- Unfolding `Phase2Layout.state` at round `4`. Corners stay at `p j` with colour `0`; otherwise, scouts stay at `D.arcPoint j` with colour `2`; otherwise, anchors move to `D.arcPoint j` with colour `3`; all remaining robots stay at `p j` with colour `1`. The tests are applied in the order corners, scouts, anchors. No hypothesis is needed. -/
theorem an_state4 {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (j : Fin k) :
    D.state 4 j = if j ∈ D.corners then (p j, 0)
      else if D.scout j then (D.arcPoint j, 2)
      else if D.anchor j then (D.arcPoint j, 3) else (p j, 1) := rfl

/-- In round `3`, a robot whose colour is `0` or `1` has not moved. Colour `0` marks corners and colour `1` marks non-corner, non-scout robots, both of which are at their initial position `p j` in `D.state 3`; only scouts, of colour `2`, are at `D.arcPoint j`. The hypothesis `h` excludes the scout case. -/
theorem an_stat {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (h : (D.state 3 j).2 = 0 ∨ (D.state 3 j).2 = 1) : (D.state 3 j).1 = p j := by
  rw [an_state3] at h ⊢
  split_ifs at h ⊢ <;> first | rfl | simp at h

/-- In round `3`, colour `0` marks exactly the corners. The hypothesis `h` says robot `j` has colour `0` in `D.state 3`; by the definition of round `3`, this can only happen in the corner branch, so `j ∈ D.corners`. -/
theorem an_col0 {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (h : (D.state 3 j).2 = 0) : j ∈ D.corners := by
  rw [an_state3] at h
  split_ifs at h with h1 <;> first | exact h1 | simp at h

/-- In round `3`, colour `2` marks exactly the scouts, which have moved to their arc points. The hypothesis `h` says robot `j` has colour `2` in `D.state 3`; by the definition of round `3`, this requires `j` not to be a corner and to be a scout, and then its position is `D.arcPoint j`. -/
theorem an_col2 {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (h : (D.state 3 j).2 = 2) :
    j ∉ D.corners ∧ D.scout j ∧ (D.state 3 j).1 = D.arcPoint j := by
  rw [an_state3] at h ⊢
  split_ifs at h ⊢ with h1 h2 <;> first | exact ⟨h1, h2, rfl⟩ | simp at h

theorem an_pos3_ns {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (h : ¬ D.scout j) : (D.state 3 j).1 = p j := by
  rw [an_state3]
  split_ifs <;> rfl

theorem an_seg_stat {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {l j1 j2 : Fin k}
    (h : (D.state 3 l).1 ∈ segment ℝ (p j1) (p j2)) :
    (D.state 3 l).1 = p l ∧ ((D.state 3 l).2 = 0 ∨ (D.state 3 l).2 = 1) := by
  rw [an_state3] at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨rfl, Or.inl rfl⟩
  · exact absurd h (an_arc_ne_seg D l h1 j1 j2)
  · exact ⟨rfl, Or.inr rfl⟩

theorem an_view_own {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) (i : Fin k) :
    (viewOf F (D.state 3) i).own = F.toLocal (D.state 3 i).1 := rfl

theorem an_view_light {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) (i : Fin k) :
    (viewOf F (D.state 3) i).ownLight = some (D.state 3 i).2 := rfl

/-- A positive height above the robot's side line in round 3 is a moved scout of that side. -/
theorem an_pos_height {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i j : Fin k)
    (h : 0 < (D.sideEdge i).height (D.state 3 j).1) :
    j ∉ D.corners ∧ D.scout j ∧ D.edgeAt j = D.edgeAt i ∧ (D.state 3 j).1 = D.arcPoint j := by
  have hsup : (D.sideEdge i).height (p j) ≤ 0 := (D.sideEdge i).supports j
  rw [an_state3] at h
  split_ifs at h with h1 h2
  · exact absurd h (not_lt.2 hsup)
  · refine ⟨h1, h2, ?_, by rw [an_state3, ite_eq_right h1, ite_eq_left h2]⟩
    by_contra hE
    have := an_other_height D j h1 (D.edgeAt i) hE
    change (D.sideEdge i).height (D.arcPoint j) < 0 at this
    linarith
  · exact absurd h (not_lt.2 hsup)

/-! ## The rule -/

/-- A seen corner `A` with a stationary seen robot on the opposite ray. -/
def anBase (v : CView 4) (A : P) : Prop :=
  (A, (0 : Fin 4)) ∈ v.othersLights ∧ ∃ r c, (r, c) ∈ v.othersLights ∧
    (c = 0 ∨ c = 1) ∧ v.own ∈ openSegment ℝ A r

/-- A seen scout separated by the line through the robot and `A` from a stationary seen robot. -/
def anOuter (v : CView 4) (A S : P) : Prop :=
  (S, (2 : Fin 4)) ∈ v.othersLights ∧ ∃ r c, (r, c) ∈ v.othersLights ∧ (c = 0 ∨ c = 1) ∧
    ∃ y ∈ openSegment ℝ S r, ∃ μ : ℝ, y = v.own + μ • (A - v.own)

def anGood (v : CView 4) (t : P × P × P) : Prop :=
  anBase v t.1 ∧ anOuter v t.1 t.2.1 ∧ anOuter v t.1 t.2.2 ∧ t.2.1 ≠ t.2.2

open Classical in
noncomputable def anRule (v : CView 4) : P × Fin 4 :=
  if v.ownLight = some 1 ∧ ∃ t, anGood v t then
    (anTarget v.own (Classical.epsilon (anGood v)).1 (Classical.epsilon (anGood v)).2.1
      (Classical.epsilon (anGood v)).2.2, 3)
  else (v.own, v.ownLight.getD 0)

theorem an_decode_base {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hs : ¬ D.scout i) {A : P}
    (h : anBase (viewOf F (D.state 3) i) A) :
    ∃ ja, ja ∈ D.corners ∧ A = F.toLocal (p ja) ∧ (D.sideEdge i).height (p ja) = 0 ∧
      SeesOpaque (fun l => (D.state 3 l).1) i ja := by
  obtain ⟨hA, r, c, hr, hc, ho⟩ := h
  have hi3 : D.state 3 i = (p i, 1) := by rw [an_state3, ite_eq_right hi, ite_eq_right hs]
  rcases (sc_mem_others F (D.state 3) i (A, 0)).1 hA with h | ⟨ja, -, hsee, heq⟩
  · rw [hi3] at h
    simp at h
  have hc0 : (D.state 3 ja).2 = 0 := (Prod.mk.inj heq).2
  have hjac := an_col0 D hc0
  have hA' : A = F.toLocal (p ja) := by
    rw [← (Prod.mk.inj heq).1, an_stat D (Or.inl hc0)]
  have hr' : ∃ jr, r = F.toLocal (p jr) := by
    rcases (sc_mem_others F (D.state 3) i (r, c)).1 hr with h | ⟨jr, -, -, heq'⟩
    · rw [hi3] at h
      exact ⟨i, (Prod.mk.inj h).1⟩
    · have hc' : (D.state 3 jr).2 = c := (Prod.mk.inj heq').2
      refine ⟨jr, ?_⟩
      rw [← (Prod.mk.inj heq').1, an_stat D (by rw [hc']; exact hc)]
  obtain ⟨jr, rfl⟩ := hr'
  rw [an_view_own, hi3, hA', an_mem_openSegment] at ho
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := ho
  have h1 := an_height_comb (D.sideEdge i) (p ja) (p jr) a b hab
  rw [hcomb, (sc_side D hi).1] at h1
  have hA0 : (D.sideEdge i).height (p ja) ≤ 0 := (D.sideEdge i).supports ja
  have hR0 : (D.sideEdge i).height (p jr) ≤ 0 := (D.sideEdge i).supports jr
  have hpa := mul_nonpos_of_nonneg_of_nonpos ha.le hA0
  have hpb := mul_nonpos_of_nonneg_of_nonpos hb.le hR0
  have h0 : a * (D.sideEdge i).height (p ja) = 0 := by linarith
  exact ⟨ja, hjac, hA', (mul_eq_zero.1 h0).resolve_left ha.ne', hsee⟩

theorem an_anchor_of_base {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hs : ¬ D.scout i) {A : P}
    (h : anBase (viewOf F (D.state 3) i) A) : D.anchor i := by
  obtain ⟨ja, hjac, -, hja0, hsee⟩ := an_decode_base D F hi hs h
  refine ⟨hi, hs, ja, hjac, hja0, fun l hli hlj hl hmem => hsee l hli hlj ?_⟩
  have hi3 : (D.state 3 i).1 = p i := an_pos3_ns D hs
  have hja3 : (D.state 3 ja).1 = p ja := by rw [an_state3, ite_eq_left hjac]
  dsimp only
  rw [an_pos3_ns D hl, hi3, hja3]
  exact hmem

theorem an_decode_outer {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hs : ¬ D.scout i) {ja : Fin k}
    (hja0 : (D.sideEdge i).height (p ja) = 0) {S : P}
    (h : anOuter (viewOf F (D.state 3) i) (F.toLocal (p ja)) S) :
    ∃ m, m ∉ D.corners ∧ D.sideEdge m = D.sideEdge i ∧ S = F.toLocal (D.arcPoint m) := by
  obtain ⟨hS, r, c, hr, hc, y, hy, μ, hμ⟩ := h
  have hi3 : D.state 3 i = (p i, 1) := by rw [an_state3, ite_eq_right hi, ite_eq_right hs]
  rcases (sc_mem_others F (D.state 3) i (S, 2)).1 hS with h | ⟨m, -, -, heq⟩
  · rw [hi3] at h
    simp at h
  obtain ⟨hmc, -, hpm⟩ := an_col2 D (Prod.mk.inj heq).2
  have hS' : S = F.toLocal (D.arcPoint m) := by rw [← (Prod.mk.inj heq).1, hpm]
  have hr' : ∃ jr, r = F.toLocal (p jr) := by
    rcases (sc_mem_others F (D.state 3) i (r, c)).1 hr with h | ⟨jr, -, -, heq'⟩
    · rw [hi3] at h
      exact ⟨i, (Prod.mk.inj h).1⟩
    · have hc' : (D.state 3 jr).2 = c := (Prod.mk.inj heq').2
      refine ⟨jr, ?_⟩
      rw [← (Prod.mk.inj heq').1, an_stat D (by rw [hc']; exact hc)]
  obtain ⟨jr, rfl⟩ := hr'
  have hyg : y = F.toLocal (F.toGlobal y) := (F.toLocal_toGlobal y).symm
  rw [hyg, hS', an_mem_openSegment] at hy
  rw [hyg, an_view_own, hi3, an_line] at hμ
  have hy0 : (D.sideEdge i).height (F.toGlobal y) = 0 := by
    rw [hμ, an_height_line, (sc_side D hi).1, hja0]
    ring
  have hE : D.edgeAt m = D.edgeAt i := by
    by_contra hE
    have hneg : (D.sideEdge i).height (D.arcPoint m) < 0 := an_other_height D m hmc (D.edgeAt i) hE
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hy
    have := an_height_comb (D.sideEdge i) (D.arcPoint m) (p jr) a b hab
    rw [hcomb, hy0] at this
    have hR0 : (D.sideEdge i).height (p jr) ≤ 0 := (D.sideEdge i).supports jr
    have h1 := mul_neg_of_pos_of_neg ha hneg
    have h2 := mul_nonpos_of_nonneg_of_nonpos hb.le hR0
    linarith
  exact ⟨m, hmc, an_sideEdge_eq D hE, hS'⟩

theorem an_correct {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hs : ¬ D.scout i) {A S1 S2 : P}
    (hg : anGood (viewOf F (D.state 3) i) (A, S1, S2)) :
    F.toGlobal (anTarget (F.toLocal (p i)) A S1 S2) = D.arcPoint i := by
  obtain ⟨hb, ho1, ho2, hne⟩ := hg
  obtain ⟨ja, hjac, rfl, hja0, -⟩ := an_decode_base D F hi hs hb
  obtain ⟨m1, hm1c, hside1, rfl⟩ := an_decode_outer D F hi hs hja0 ho1
  obtain ⟨m2, hm2c, hside2, rfl⟩ := an_decode_outer D F hi hs hja0 ho2
  rw [an_target_loc, F.toGlobal_toLocal]
  have hce : ja = (D.sideEdge i).a ∨ ja = (D.sideEdge i).b :=
    (D.corner_on_edge (D.edgeAt i) ja hjac).1 hja0
  have hxA : (D.sideEdge i).along (p ja) = 0 ∨
      (D.sideEdge i).along (p ja) = (D.sideEdge i).length := by
    rcases hce with h | h
    · left; rw [h]; exact (sc_edge_a _).1
    · right; rw [h]; exact (sc_edge_b _).1
  obtain ⟨hi0, hxo0, hxoL⟩ := sc_side D hi
  obtain ⟨h10, hx10, hx1L⟩ := sc_side D hm1c
  obtain ⟨h20, hx20, hx2L⟩ := sc_side D hm2c
  rw [hside1] at h10 hx10 hx1L
  rw [hside2] at h20 hx20 hx2L
  have hP : ∀ z, (D.sideEdge i).height z = 0 →
      z = p ja + ((D.sideEdge i).along z - (D.sideEdge i).along (p ja)) • (D.sideEdge i).u := by
    intro z hz
    have h1 := an_on_line (D.sideEdge i) z hz
    have h2 := an_on_line (D.sideEdge i) (p ja) hja0
    linear_combination (norm := module) h1 - h2
  have harc : ∀ m, D.sideEdge m = D.sideEdge i → (D.sideEdge i).height (p m) = 0 →
      D.arcPoint m = p ja + ((D.sideEdge i).along (p m) - (D.sideEdge i).along (p ja)) •
        (D.sideEdge i).u + (D.coeff * (D.sideEdge i).along (p m) *
          ((D.sideEdge i).length - (D.sideEdge i).along (p m))) • (D.sideEdge i).n := by
    intro m hm hm0
    rw [an_arc_eq, hm]
    have := hP (p m) hm0
    linear_combination (norm := module) this
  have hpi := hP (p i) hi0
  rw [harc m1 hside1 h10, harc m2 hside2 h20, harc i rfl hi0] at *
  have h12 : (D.sideEdge i).along (p m1) ≠ (D.sideEdge i).along (p m2) := by
    intro h
    apply hne
    rw [h]
  have hA' : (D.sideEdge i).along (p ja) * ((D.sideEdge i).length -
      (D.sideEdge i).along (p ja)) = 0 := by
    rcases hxA with h | h <;> rw [h] <;> ring
  have h1 : (D.sideEdge i).along (p m1) ≠ (D.sideEdge i).along (p ja) := by
    intro h; rcases hxA with h' | h' <;> linarith
  have h2 : (D.sideEdge i).along (p m2) ≠ (D.sideEdge i).along (p ja) := by
    intro h; rcases hxA with h' | h' <;> linarith
  have ho : (D.sideEdge i).along (p i) ≠ (D.sideEdge i).along (p ja) := by
    intro h; rcases hxA with h' | h' <;> linarith
  have key := an_lagrange (p ja) (D.sideEdge i).u (D.sideEdge i).n (D.sideEdge i).unit_u
    (sc_nu _) D.coeff (D.sideEdge i).length _ _ _ _ hA' h1 h2 h12 ho
  generalize (D.sideEdge i).along (p i) = xo at hpi key ⊢
  rw [hpi]
  exact key

/-- A stationary robot strictly inside the side's half-plane is in sight. -/
theorem an_inner_seen {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k}
    (hi : i ∉ D.corners) (hs : ¬ D.scout i) :
    ∃ l, l ≠ i ∧ SeesOpaque (fun l => (D.state 3 l).1) i l ∧
      ((D.state 3 l).2 = 0 ∨ (D.state 3 l).2 = 1) ∧ (D.state 3 l).1 = p l ∧
      (D.sideEdge i).height (p l) < 0 := by
  obtain ⟨c, hc, hneg⟩ := an_corner_neg D (D.edgeAt i)
  change (D.sideEdge i).height (p c) < 0 at hneg
  have hc3 : (D.state 3 c).1 = p c := by rw [an_state3, ite_eq_left hc]
  have hi3 : (D.state 3 i).1 = p i := an_pos3_ns D hs
  have hci : p c ≠ p i := fun h => hi (sc_inj D h ▸ hc)
  obtain ⟨l, hli, hsee, hseg, hne⟩ := an_first (fun l => (D.state 3 l).1) i c (p c)
    (by rw [hc3, hi3]; exact right_mem_segment _ _ _)
    (by rw [hc3, hi3]; exact hci)
  rw [hi3] at hseg hne
  obtain ⟨hl3, hcol⟩ := an_seg_stat D hseg
  rw [hl3] at hseg hne
  refine ⟨l, hli, hsee, hcol, hl3, ?_⟩
  obtain ⟨a, b, ha, hb, hab, hq⟩ := hseg
  have hbpos : 0 < b := by
    rcases hb.lt_or_eq with hb' | hb'
    · exact hb'
    · exfalso
      apply hne
      rw [← hq, ← hb', show a = 1 by linarith]
      simp
  rw [← hq, an_height_comb _ _ _ a b hab, (sc_side D hi).1, mul_zero, zero_add]
  exact mul_neg_of_pos_of_neg hbpos hneg

/-- The scout of the robot's side towards the endpoint `J` is in sight in round 3. -/
theorem an_scout_seen {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k}
    (hi : i ∉ D.corners) (hs : ¬ D.scout i) {J : Fin k}
    (hJ : J = (D.sideEdge i).a ∨ J = (D.sideEdge i).b) :
    ∃ m, m ∉ D.corners ∧ D.scout m ∧ D.edgeAt m = D.edgeAt i ∧
      (((D.sideEdge i).along (p J) < (D.sideEdge i).along (p m) ∧
          (D.sideEdge i).along (p m) < (D.sideEdge i).along (p i)) ∨
        ((D.sideEdge i).along (p i) < (D.sideEdge i).along (p m) ∧
          (D.sideEdge i).along (p m) < (D.sideEdge i).along (p J))) ∧
      SeesOpaque (fun l => (D.state 3 l).1) i m := by
  have hinj := sc_inj D
  have hends : (D.sideEdge i).a ∈ D.corners ∧ (D.sideEdge i).b ∈ D.corners :=
    D.ends (D.edgeAt i)
  have hce : ∀ j ∈ D.corners, (D.sideEdge i).height (p j) = 0 →
      j = (D.sideEdge i).a ∨ j = (D.sideEdge i).b :=
    fun j hj => (D.corner_on_edge (D.edgeAt i) j hj).1
  have hxe : ∀ j ∈ D.corners, (D.sideEdge i).height (p j) = 0 →
      (D.sideEdge i).along (p j) = 0 ∨ (D.sideEdge i).along (p j) = (D.sideEdge i).length := by
    intro j hj h0
    rcases hce j hj h0 with h | h
    · left; rw [h]; exact (sc_edge_a _).1
    · right; rw [h]; exact (sc_edge_b _).1
  have hJc : J ∈ D.corners := by rcases hJ with h | h <;> rw [h]; exacts [hends.1, hends.2]
  have hJ0 : (D.sideEdge i).height (p J) = 0 := by
    rcases hJ with h | h <;> rw [h]; exacts [(sc_edge_a _).2, (sc_edge_b _).2]
  have hxJ := hxe J hJc hJ0
  obtain ⟨hi0, hxo0, hxoL⟩ := sc_side D hi
  have hJi : J ≠ i := fun h => hi (h ▸ hJc)
  obtain ⟨l, hlJ, hsee, hseg⟩ := exists_sees_on_segment p hinj J i hJi
  have hli : l ≠ i := by
    rintro rfl
    exact hs ⟨hi, J, hJc, Ne.symm hJi, hJ0, an_sees_symm p hsee⟩
  obtain ⟨a, b, ha, hb, hab, hpl⟩ := hseg
  have hl0 : (D.sideEdge i).height (p l) = 0 := by
    rw [← hpl, an_height_comb _ _ _ a b hab, hJ0, hi0]
    ring
  have hxl : (D.sideEdge i).along (p l) =
      a * (D.sideEdge i).along (p J) + b * (D.sideEdge i).along (p i) := by
    rw [← hpl, an_along_comb _ _ _ a b hab]
  have ha0 : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, zero_add, show b = 1 by linarith, one_smul] at hpl
      exact hli (hinj hpl).symm
  have hb0 : 0 < b := by
    rcases hb.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, add_zero, show a = 1 by linarith, one_smul] at hpl
      exact hlJ (hinj hpl).symm
  have hJo : (D.sideEdge i).along (p J) ≠ (D.sideEdge i).along (p i) := by
    intro h; rcases hxJ with h' | h' <;> linarith
  have hbet := an_between a b _ _ ha0 hb0 hab hJo
  rw [← hxl] at hbet
  have hlc : l ∉ D.corners := by
    intro hlc
    rcases hxe l hlc hl0 with h | h <;> rw [h] at hbet <;> rcases hxJ with h' | h' <;>
      rw [h'] at hbet <;> rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hlE : D.edgeAt l = D.edgeAt i := an_edgeAt D (D.edgeAt i) l hlc hl0
  have hside : D.sideEdge l = D.sideEdge i := an_sideEdge_eq D hlE
  have hlscout : D.scout l :=
    ⟨hlc, J, hJc, hlJ, by rw [hside]; exact hJ0, an_sees_symm p hsee⟩
  refine ⟨l, hlc, hlscout, hlE, hbet, ?_⟩
  intro m hmi hml hmem
  dsimp only at hmem
  have hpi3 : (D.state 3 i).1 = p i := an_pos3_ns D hs
  have hpl3 : (D.state 3 l).1 = D.arcPoint l := by rw [an_state3, ite_eq_right hlc, ite_eq_left hlscout]
  rw [hpi3, hpl3] at hmem
  obtain ⟨a', b', ha', hb', hab', hm⟩ := hmem
  have harc : 0 < (D.sideEdge i).height (D.arcPoint l) := by
    have := an_own_height D l hlc
    rwa [hside] at this
  have hmh : 0 < (D.sideEdge i).height (D.state 3 m).1 := by
    rw [← hm, an_height_comb _ _ _ a' b' hab', hi0]
    linarith [mul_pos hb' harc]
  obtain ⟨hmc, hms, hmE, hpm3⟩ := an_pos_height D i m hmh
  have hsm : D.sideEdge m = D.sideEdge i := an_sideEdge_eq D hmE
  have hm_al : (D.sideEdge i).along (D.arcPoint m) = (D.sideEdge i).along (p m) := by
    have := an_arc_along D m; rwa [hsm] at this
  have hl_al : (D.sideEdge i).along (D.arcPoint l) = (D.sideEdge i).along (p l) := by
    have := an_arc_along D l; rwa [hside] at this
  have hxm : (D.sideEdge i).along (p m) =
      a' * (D.sideEdge i).along (p i) + b' * (D.sideEdge i).along (p l) := by
    rw [← hm_al, ← hl_al, ← an_along_comb _ _ _ a' b' hab', hm, hpm3]
  have hol : (D.sideEdge i).along (p i) ≠ (D.sideEdge i).along (p l) := by
    intro h; rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hbm := an_between a' b' _ _ ha' hb' hab' hol
  rw [← hxm] at hbm
  have hm0 : (D.sideEdge i).height (p m) = 0 := by
    have := (sc_side D hmc).1; rwa [hsm] at this
  obtain ⟨-, J', hJ'c, -, hJ'0, hseeJ'⟩ := hms
  rw [hsm] at hJ'0
  have hxJ' := hxe J' hJ'c hJ'0
  by_cases hJJ : (D.sideEdge i).along (p J') = (D.sideEdge i).along (p J)
  · refine hseeJ' l (Ne.symm hml) (fun h => hlc (h ▸ hJ'c)) ?_
    apply an_open_line' (D.sideEdge i) _ _ _ hl0 hm0 hJ'0
    rw [hJJ]
    rcases hxJ with h1 | h1 <;> rw [h1] at hbet ⊢ <;>
      rcases hbet with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hbm with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      first
        | (exfalso; linarith)
        | (left; constructor <;> linarith)
        | (right; constructor <;> linarith)
  · refine hseeJ' i hmi.symm (fun h => hi (h ▸ hJ'c)) ?_
    apply an_open_line' (D.sideEdge i) _ _ _ hi0 hm0 hJ'0
    rcases hxJ with h1 | h1 <;> rcases hxJ' with h2 | h2 <;>
      (try exact absurd (h2.trans h1.symm) hJJ) <;>
      rw [h1] at hbet <;> rw [h2] <;>
      rcases hbet with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hbm with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      first
        | (exfalso; linarith)
        | (left; constructor <;> linarith)
        | (right; constructor <;> linarith)

theorem an_outer_exists {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hs : ¬ D.scout i) {ja : Fin k}
    (hja0 : (D.sideEdge i).height (p ja) = 0)
    (hAo : (D.sideEdge i).along (p ja) ≠ (D.sideEdge i).along (p i)) {m : Fin k}
    (hmc : m ∉ D.corners) (hms : D.scout m) (hmE : D.edgeAt m = D.edgeAt i)
    (hsee : SeesOpaque (fun l => (D.state 3 l).1) i m) (hmi : m ≠ i) :
    anOuter (viewOf F (D.state 3) i) (F.toLocal (p ja)) (F.toLocal (D.arcPoint m)) := by
  obtain ⟨l, hli, hseel, hcol, hpl, hneg⟩ := an_inner_seen D hi hs
  have hpm3 : (D.state 3 m).1 = D.arcPoint m := by rw [an_state3, ite_eq_right hmc, ite_eq_left hms]
  have hcm3 : (D.state 3 m).2 = 2 := by rw [an_state3, ite_eq_right hmc, ite_eq_left hms]
  have hi3 : (D.state 3 i).1 = p i := an_pos3_ns D hs
  refine ⟨(sc_mem_others F (D.state 3) i _).2 (Or.inr ⟨m, hmi, hsee, by rw [hpm3, hcm3]⟩),
    F.toLocal (p l), (D.state 3 l).2,
    (sc_mem_others F (D.state 3) i _).2 (Or.inr ⟨l, hli, hseel, by rw [hpl]⟩), hcol, ?_⟩
  have hsm : D.sideEdge m = D.sideEdge i := an_sideEdge_eq D hmE
  have hS : 0 < (D.sideEdge i).height (D.arcPoint m) := by
    have := an_own_height D m hmc; rwa [hsm] at this
  set hSv := (D.sideEdge i).height (D.arcPoint m) with hSdef
  set hRv := (D.sideEdge i).height (p l) with hRdef
  have hden : 0 < hSv - hRv := by linarith
  set ν := hSv / (hSv - hRv) with hν
  have hν0 : 0 < ν := div_pos hS hden
  have hν1 : ν < 1 := (div_lt_one hden).2 (by linarith)
  set y := D.arcPoint m + ν • (p l - D.arcPoint m) with hydef
  have hy0 : (D.sideEdge i).height y = 0 := by
    rw [hydef, an_height_line, ← hSdef, ← hRdef, hν]
    field_simp
    ring
  refine ⟨F.toLocal y, ?_, ((D.sideEdge i).along y - (D.sideEdge i).along (p i)) /
    ((D.sideEdge i).along (p ja) - (D.sideEdge i).along (p i)), ?_⟩
  · rw [an_mem_openSegment]
    exact ⟨1 - ν, ν, by linarith, hν0, by ring, by rw [hydef]; module⟩
  · rw [an_view_own, hi3, an_line]
    have hY := an_on_line (D.sideEdge i) y hy0
    have hI := an_on_line (D.sideEdge i) (p i) (sc_side D hi).1
    have hJ := an_on_line (D.sideEdge i) (p ja) hja0
    set μ := ((D.sideEdge i).along y - (D.sideEdge i).along (p i)) /
      ((D.sideEdge i).along (p ja) - (D.sideEdge i).along (p i)) with hμ
    have hμ' : μ * ((D.sideEdge i).along (p ja) - (D.sideEdge i).along (p i)) =
        (D.sideEdge i).along y - (D.sideEdge i).along (p i) := by
      rw [hμ]; field_simp [sub_ne_zero.2 hAo]
    linear_combination (norm := module) hY - hI - μ • hJ + μ • hI - hμ' • (D.sideEdge i).u

theorem an_exists {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hs : ¬ D.scout i) (ha : D.anchor i) :
    ∃ t, anGood (viewOf F (D.state 3) i) t := by
  obtain ⟨-, -, ja, hjac, hja0, hclear⟩ := ha
  have hi3 : (D.state 3 i).1 = p i := an_pos3_ns D hs
  have hja3 : (D.state 3 ja).1 = p ja := by rw [an_state3, ite_eq_left hjac]
  have hjai : ja ≠ i := fun h => hi (h ▸ hjac)
  obtain ⟨hi0, hxo0, hxoL⟩ := sc_side D hi
  have hseeA : SeesOpaque (fun l => (D.state 3 l).1) i ja := by
    intro l hli hlj hmem
    dsimp only at hmem
    rw [hi3, hja3] at hmem
    by_cases hl : D.scout l
    · rw [show (D.state 3 l).1 = D.arcPoint l by rw [an_state3, ite_eq_right hl.1, ite_eq_left hl]] at hmem
      exact an_arc_ne_seg D l hl.1 i ja (openSegment_subset_segment _ _ _ hmem)
    · rw [an_pos3_ns D hl] at hmem
      exact hclear l hli hlj hl hmem
  have hAmem : (F.toLocal (p ja), (0 : Fin 4)) ∈ (viewOf F (D.state 3) i).othersLights :=
    (sc_mem_others F (D.state 3) i _).2
      (Or.inr ⟨ja, hjai, hseeA, by rw [hja3, an_state3, ite_eq_left hjac]⟩)
  have hce : ja = (D.sideEdge i).a ∨ ja = (D.sideEdge i).b :=
    (D.corner_on_edge (D.edgeAt i) ja hjac).1 hja0
  obtain ⟨jb, hjbc, hjb0, hAB⟩ : ∃ jb, jb ∈ D.corners ∧ (D.sideEdge i).height (p jb) = 0 ∧
      (((D.sideEdge i).along (p ja) = 0 ∧ (D.sideEdge i).along (p jb) = (D.sideEdge i).length) ∨
        ((D.sideEdge i).along (p ja) = (D.sideEdge i).length ∧
          (D.sideEdge i).along (p jb) = 0)) := by
    rcases hce with h | h
    · exact ⟨(D.sideEdge i).b, (D.ends (D.edgeAt i)).2, (sc_edge_b _).2,
        Or.inl ⟨by rw [h]; exact (sc_edge_a _).1, (sc_edge_b _).1⟩⟩
    · exact ⟨(D.sideEdge i).a, (D.ends (D.edgeAt i)).1, (sc_edge_a _).2,
        Or.inr ⟨by rw [h]; exact (sc_edge_b _).1, (sc_edge_a _).1⟩⟩
  have hjb3 : (D.state 3 jb).1 = p jb := by rw [an_state3, ite_eq_left hjbc]
  have hjbi : p jb ≠ p i := fun h => hi (sc_inj D h ▸ hjbc)
  obtain ⟨l, hli, hseel, hseg, hne⟩ := an_first (fun l => (D.state 3 l).1) i jb (p jb)
    (by rw [hjb3, hi3]; exact right_mem_segment _ _ _)
    (by rw [hjb3, hi3]; exact hjbi)
  rw [hi3] at hseg hne
  obtain ⟨hl3, hcol⟩ := an_seg_stat D hseg
  rw [hl3] at hseg hne
  obtain ⟨a, b, ha, hb, hab, hq⟩ := hseg
  have hbpos : 0 < b := by
    rcases hb.lt_or_eq with hb' | hb'
    · exact hb'
    · exfalso
      apply hne
      rw [← hq, ← hb', show a = 1 by linarith]
      simp
  have hl0 : (D.sideEdge i).height (p l) = 0 := by
    rw [← hq, an_height_comb _ _ _ a b hab, hi0, hjb0]
    ring
  have hxl : (D.sideEdge i).along (p l) =
      a * (D.sideEdge i).along (p i) + b * (D.sideEdge i).along (p jb) := by
    rw [← hq, an_along_comb _ _ _ a b hab]
  have hor : p i ∈ openSegment ℝ (p ja) (p l) := by
    apply an_open_line' (D.sideEdge i) _ _ _ hi0 hja0 hl0
    have ha' : a = 1 - b := by linarith
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [h1]
      refine ⟨hxo0, ?_⟩
      rw [hxl, h2, ha']
      nlinarith
    · right
      rw [h1]
      refine ⟨?_, hxoL⟩
      rw [hxl, h2, ha']
      nlinarith
  have hbase : anBase (viewOf F (D.state 3) i) (F.toLocal (p ja)) :=
    ⟨hAmem, F.toLocal (p l), (D.state 3 l).2,
      (sc_mem_others F (D.state 3) i _).2 (Or.inr ⟨l, hli, hseel, by rw [hl3]⟩), hcol,
      by rw [an_view_own, hi3, an_mem_openSegment]; exact hor⟩
  have hAo : (D.sideEdge i).along (p ja) ≠ (D.sideEdge i).along (p i) := by
    intro h; rcases hAB with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
  obtain ⟨m1, hm1c, hm1s, hm1E, hm1x, hm1see⟩ :=
    an_scout_seen D hi hs (J := (D.sideEdge i).a) (Or.inl rfl)
  obtain ⟨m2, hm2c, hm2s, hm2E, hm2x, hm2see⟩ :=
    an_scout_seen D hi hs (J := (D.sideEdge i).b) (Or.inr rfl)
  rw [(sc_edge_a _).1] at hm1x
  rw [(sc_edge_b _).1] at hm2x
  have hm1i : m1 ≠ i := fun h => hs (h ▸ hm1s)
  have hm2i : m2 ≠ i := fun h => hs (h ▸ hm2s)
  have hne12 : F.toLocal (D.arcPoint m1) ≠ F.toLocal (D.arcPoint m2) := by
    intro h
    have h' := congrArg (D.sideEdge i).along (sc_toLocal_injective F h)
    have e1 := an_arc_along D m1
    have e2 := an_arc_along D m2
    rw [an_sideEdge_eq D hm1E] at e1
    rw [an_sideEdge_eq D hm2E] at e2
    rw [e1, e2] at h'
    rcases hm1x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hm2x with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  exact ⟨(F.toLocal (p ja), F.toLocal (D.arcPoint m1), F.toLocal (D.arcPoint m2)), hbase,
    an_outer_exists D F hi hs hja0 hAo hm1c hm1s hm1E hm1see hm1i,
    an_outer_exists D F hi hs hja0 hAo hm2c hm2s hm2E hm2see hm2i, hne12⟩

theorem phase2_anchor : ∃ rule, Phase2Realizes 3 rule := by
  refine ⟨anRule, ?_⟩
  intro k p D F i
  show (F.toGlobal (anRule (viewOf F (D.state 3) i)).1, (anRule (viewOf F (D.state 3) i)).2) =
    D.state 4 i
  have hlight := an_view_light D F i
  have hown := an_view_own D F i
  by_cases hc : i ∈ D.corners
  · have h3 : D.state 3 i = (p i, 0) := by rw [an_state3, ite_eq_left hc]
    have h4 : D.state 4 i = (p i, 0) := by rw [an_state4, ite_eq_left hc]
    rw [h3] at hlight hown
    rw [h4, anRule, ite_eq_right (by rw [hlight]; simp), hlight, hown]
    simp [F.toGlobal_toLocal]
  by_cases hs : D.scout i
  · have h3 : D.state 3 i = (D.arcPoint i, 2) := by rw [an_state3, ite_eq_right hc, ite_eq_left hs]
    have h4 : D.state 4 i = (D.arcPoint i, 2) := by rw [an_state4, ite_eq_right hc, ite_eq_left hs]
    rw [h3] at hlight hown
    rw [h4, anRule, ite_eq_right (by rw [hlight]; simp), hlight, hown]
    simp [F.toGlobal_toLocal]
  have h3 : D.state 3 i = (p i, 1) := by rw [an_state3, ite_eq_right hc, ite_eq_right hs]
  rw [h3] at hlight hown
  by_cases ha : D.anchor i
  · have h4 : D.state 4 i = (D.arcPoint i, 3) := by
      rw [an_state4, ite_eq_right hc, ite_eq_right hs, ite_eq_left ha]
    have hex := an_exists D F hc hs ha
    have hspec := Classical.epsilon_spec hex
    rw [h4, anRule, ite_eq_left ⟨hlight, hex⟩]
    generalize Classical.epsilon (anGood (viewOf F (D.state 3) i)) = t at hspec ⊢
    obtain ⟨A, S1, S2⟩ := t
    refine Prod.ext ?_ rfl
    dsimp only
    rw [hown]
    exact an_correct D F hc hs hspec
  · have h4 : D.state 4 i = (p i, 1) := by
      rw [an_state4, ite_eq_right hc, ite_eq_right hs, ite_eq_right ha]
    have hno : ¬ ((viewOf F (D.state 3) i).ownLight = some 1 ∧
        ∃ t, anGood (viewOf F (D.state 3) i) t) := by
      rintro ⟨-, t, ht⟩
      exact ha (an_anchor_of_base D F hc hs ht.1)
    rw [h4, anRule, ite_eq_right hno, hlight, hown]
    simp [F.toGlobal_toLocal]

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
