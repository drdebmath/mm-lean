module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.FaceToFaceLower
public import MobilityMatters.Survey.EvacuationRows.CentroidTwoLower
public import MobilityMatters.Survey.Evacuation.Models.TriangleTwoF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.TriangleTwoF2f

@[expose] public section

/-! The meeting and information-cone inequalities used in Theorem 3.2. -/

namespace MobilityMatters.Survey.EvacuationRows.TriangleTwoLower

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.FaceToFaceLower
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! Coordinates for the relabelling used in the Lemma 3.3 repair. -/
abbrev Boundary33 := {p : E // TriangleExit p}
/-- The relabelled apex: `l33A` is the original vertex `triangleC`, i.e. the point
`!₂[1/2, Real.sqrt 3/2]`. In the relabelling of the Lemma 3.3 repair, the side
`l33B`–`l33A` and the side `l33C`–`l33A` are the two sloping sides of the triangle. -/
noncomputable def l33A : E := triangleC
/-- The relabelled base vertex: `l33B` is the original vertex `triangleA`, i.e. the
point `!₂[0, 0]`. It is the left endpoint of the base `l33B`–`l33C`. -/
def l33B : E := triangleA
/-- The relabelled base vertex: `l33C` is the original vertex `triangleB`, i.e. the
point `!₂[1, 0]`. It is the right endpoint of the base `l33B`–`l33C`. -/
def l33C : E := triangleB
/-- The midpoint of the sloping side `l33B`–`l33A`, at coordinates
`!₂[1/4, Real.sqrt 3/4]`. It is the point `d33` of `Boundary33` in the
`MidpointVertex33`/`Case33` structures. -/
noncomputable def l33D : E := !₂[1/4, Real.sqrt 3/4]
/-- The midpoint of the sloping side `l33C`–`l33A`, at coordinates
`!₂[3/4, Real.sqrt 3/4]`. It is the point `e33` of `Boundary33` whose `V.F`
value is bounded by `tau33` below and by `U33` above in `MidpointVertex33`. -/
noncomputable def l33E : E := !₂[3/4, Real.sqrt 3/4]
/-- The midpoint of the base `l33B`–`l33C`, at coordinates `!₂[1/2, 0]`, i.e.
`base33 (1/2)`. It is the point `f33` of `Boundary33`. -/
noncomputable def l33F : E := !₂[1/2, 0]
/-- The height of the centroid above the base: `Real.sqrt 3/6`, which is the
second coordinate of `triangleCentroid`. It is the vertical offset used in
`h33`, `L33`, `U33` and `tau33`, and the lower bound for `radius33 x` in
`lemma33_radius_bounds`. -/
noncomputable def y33 : ℝ := Real.sqrt 3/6
/-- The height of the triangle: `3 * y33`, i.e. `Real.sqrt 3/2`, the second
coordinate of `l33A` and the distance from `l33B` or `l33C` to `l33E` or `l33D`
respectively (see `lemma33_marked_distances`). -/
noncomputable def h33 : ℝ := 3*y33
/-- The lower-bound constant `1 + 4 * y33`, equal to `1 + 2 / Real.sqrt 3` by
`lemma33_exact_constant`. It is the threshold in `lemma33_detour_arithmetic`
(the hypothesis `T < L33`) and the bound proved for `V.T` in the Theorem 3.2
argument. -/
noncomputable def L33 : ℝ := 1+4*y33
/-- The upper threshold `1/2 + 4 * y33` for the value `V.F e33` at the midpoint
`l33E`: the field `e_upper` of `MidpointVertex33` requires `V.F e33 < U33`.
It is `L33 - 1/2`. -/
noncomputable def U33 : ℝ := 1/2+4*y33
/-- The lower threshold `1 + y33` for the value `V.F e33` at the midpoint
`l33E`: the field `e_lower` of `MidpointVertex33` requires `1 + y33 ≤ V.F e33`. -/
noncomputable def tau33 : ℝ := 1+y33
/-- The point on the base line at first coordinate `x`, namely `!₂[x, 0]`.
For `x ∈ Set.Icc 0 1` it lies on the base `l33B`–`l33C` and is a `TriangleExit`
(`base33_frontier`); `radius33 x` measures its distance from `triangleCentroid`. -/
def base33 (x : ℝ) : E := !₂[x, 0]
/-- Point on the sloping side from `l33B` (the origin) to the apex `l33A`: `side33 u` is the scalar multiple `u • l33A`. At `u = 0` it is `l33B` and at `u = 1` it is `l33A`; for `u ∈ Set.Icc 0 1` it lies on the triangle frontier (`side33_frontier`). -/
noncomputable def side33 (u : ℝ) : E := u • l33A
/-- Point on the sloping side from `l33C` to the apex `l33A`: the affine combination `(1 - z) • l33C + z • l33A`. At `z = 0` it is `l33C` and at `z = 1` it is `l33A`; for `z ∈ Set.Icc 0 1` it lies on the triangle frontier (`ce33_frontier`). -/
noncomputable def ce33 (z : ℝ) : E := (1-z) • l33C + z • l33A
/-- Distance from the triangle centroid `triangleCentroid` to the base point `base33 x`, i.e. `dist triangleCentroid (base33 x)`. Its bounds for `x ∈ Set.Icc 0 (1/2)` are given by `lemma33_radius_bounds`. -/
noncomputable def radius33 (x : ℝ) : ℝ := dist triangleCentroid (base33 x)
/-- Perpendicular distance from `M` to the line through `l33B` and `l33A` (the line containing `side33`), expressed as `|h33 * M 0 - M 1 / 2|`. In particular it lower-bounds `dist (side33 u) M` for every `u` (`lemma33_line_side_distance`) and, at the centroid, equals `y33` (`lemma33_line_centroid`). -/
noncomputable def lineDistance33 (M : E) : ℝ := |h33*M 0 - M 1/2|

/-- The lower-bound constant `L33 = 1 + 4 * y33` in closed form: `L33 = 1 + 2 / Real.sqrt 3`. No hypotheses; this identifies the threshold used throughout the Lemma 3.3 argument. -/
theorem lemma33_exact_constant : L33 = 1 + 2 / Real.sqrt 3 := by
  unfold L33 y33
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The strict margin `0 < 1/2 - 3 * y33 / 2` for `y33 = Real.sqrt 3 / 6`, i.e. `Real.sqrt 3 / 4 < 1/2`. No hypotheses; the positivity of this gap is what makes the strict inequalities in the Lemma 3.3 estimates possible. -/
theorem lemma33_positive_margin : 0 < 1/2 - 3*y33/2 := by
  unfold y33
  have hs := Real.sqrt_nonneg 3
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith

/-- Every base point `base33 x` with `x ∈ Set.Icc 0 1` lies on the triangle frontier, i.e. `TriangleExit (base33 x)`. The hypothesis is exactly that `x` ranges over the base segment from `l33B` (`x = 0`) to `l33C` (`x = 1`). -/
theorem base33_frontier {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    TriangleExit (base33 x) := by
  open MobilityMatters.Survey.EvacuationRows.CentroidTwoLower in
  apply triangle_frontier_of_support
  · apply mem_unitTriangle_of_halfplanes <;>
      simp only [base33, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · linarith
    · exact mul_nonneg (Real.sqrt_nonneg 3) hx.1
    · exact mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr hx.2)
  · left; rfl

/-- Every point `side33 u` on the side from `l33B` to `l33A` with `u ∈ Set.Icc 0 1` lies on the triangle frontier, i.e. `TriangleExit (side33 u)`. The endpoints are `l33B` at `u = 0` and `l33A` at `u = 1`. -/
theorem side33_frontier {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    TriangleExit (side33 u) := by
  open MobilityMatters.Survey.EvacuationRows.CentroidTwoLower in
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs0 : 0 ≤ Real.sqrt 3 * u := mul_nonneg hs hu.1
  have hs1 : 0 ≤ Real.sqrt 3 * (1-u) := mul_nonneg hs (sub_nonneg.mpr hu.2)
  apply triangle_frontier_of_support
  · apply mem_unitTriangle_of_halfplanes <;>
      simp only [side33, l33A, triangleC, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> nlinarith
  · right; left
    simp [side33, l33A, triangleC, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Every point `ce33 z` on the side from `l33C` to `l33A` with `z ∈ Set.Icc 0 1` lies on the triangle frontier, i.e. `TriangleExit (ce33 z)`. The endpoints are `l33C` at `z = 0` and `l33A` at `z = 1`. -/
theorem ce33_frontier {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    TriangleExit (ce33 z) := by
  open MobilityMatters.Survey.EvacuationRows.CentroidTwoLower in
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs0 : 0 ≤ Real.sqrt 3 * z := mul_nonneg hs hz.1
  have hs1 : 0 ≤ Real.sqrt 3 * (1-z) := mul_nonneg hs (sub_nonneg.mpr hz.2)
  apply triangle_frontier_of_support
  · apply mem_unitTriangle_of_halfplanes <;>
      simp only [ce33, l33A, l33C, triangleC, triangleB, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> nlinarith
  · right; right
    simp [ce33, l33A, l33C, triangleC, triangleB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- The centroid-to-base distances used by the shared-trace argument. -/
theorem lemma33_radius_bounds {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    y33 ≤ radius33 x ∧ radius33 x+x ≤ y33+1/2 ∧ radius33 x+x/2 ≤ 2*y33 := by
  open MobilityMatters.Survey.EvacuationRows.Polygons in
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 := sqrt3_sq
  have hslo : (3 : ℝ)/2 ≤ Real.sqrt 3 := by nlinarith
  have hshi : Real.sqrt 3 ≤ (7 : ℝ)/4 := by nlinarith
  have hy2 : y33^2 = 1/12 := by unfold y33; nlinarith
  have hylo : (1 : ℝ)/4 ≤ y33 := by unfold y33; linarith
  have hyhi : y33 ≤ (7 : ℝ)/24 := by unfold y33; linarith
  have hr2 : (radius33 x)^2 = (1/2-x)^2 + y33^2 := by
    unfold radius33 triangleCentroid base33 y33
    rw [dist_pt, Real.sq_sqrt (by positivity)]
    ring
  have hr0 : 0 ≤ radius33 x := dist_nonneg
  have hy0 : 0 ≤ y33 := by unfold y33; positivity
  have hfirst : y33 ≤ radius33 x := by nlinarith [sq_nonneg (1/2-x)]
  have hlinear : radius33 x ≤ y33 + (1/2-x) := by
    have hprod : 0 ≤ y33 * (1/2-x) := mul_nonneg hy0 (by linarith [hx.2])
    have hsum : 0 ≤ y33 + (1/2-x) := by linarith [hx.2]
    nlinarith [sq_nonneg (radius33 x - (y33 + (1/2-x)))]
  have hxquad : x^2 ≤ x/2 := by nlinarith [mul_nonneg hx.1 (show 0 ≤ 1/2-x by linarith [hx.2])]
  have hlast : radius33 x ≤ 2*y33-x/2 := by
    have hp : 0 ≤ 2*y33-x/2 := by linarith [hx.2]
    nlinarith
  exact ⟨hfirst, by linarith, by linarith⟩

/-- The two linear consequences of the information and detour charges. -/
theorem lemma33_detour_arithmetic {m c u b d T : ℝ}
    (hT : T < L33) (hcharge : 1+2*y33+u+d ≤ m+c)
    (hnews : c+b ≤ m) (htail : m+b ≤ T) (hheight : h33 ≤ b+d) :
    u+y33 < c ∧ 2*L33-T ≤ m+d+1-u := by
  unfold L33 h33 at *
  constructor <;> linarith

/-- Projection of a base-to-side displacement onto the unit vector `BA`. -/
theorem lemma33_base_side_projection (x u : ℝ) :
    u-x/2 ≤ dist (base33 x) (side33 u) := by
  apply le_dist_of_sq
  simp only [base33, side33, l33A, triangleC, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
  have hs := MobilityMatters.Survey.EvacuationRows.Polygons.sqrt3_sq
  have hsu : (Real.sqrt 3)^2 * u^2 = 3*u^2 := by rw [hs]
  nlinarith [sq_nonneg x]

/-- A point at or beyond D on AB has height at least half the triangle height. -/
theorem lemma33_base_side_height (x u : ℝ) (hu : 1/2 ≤ u) :
    h33/2 ≤ dist (base33 x) (side33 u) := by
  have hp := abs_coord_le_dist (base33 x) (side33 u) 1
  simp only [base33, side33, l33A, triangleC, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp
  have hs := Real.sqrt_nonneg 3
  have hu0 : 0 ≤ u := by linarith
  have hprod : 0 ≤ u * Real.sqrt 3 / 2 := by positivity
  rw [abs_of_nonpos (by linarith)] at hp
  change -(0 - u * (Real.sqrt 3 / 2)) ≤ dist (base33 x) (side33 u) at hp
  unfold h33 y33
  nlinarith [mul_nonneg hs (show 0 ≤ u-1/2 by linarith)]

/-- Every point on the line AB is at least the perpendicular distance from M. -/
theorem lemma33_line_side_distance (M : E) (u : ℝ) :
    lineDistance33 M ≤ dist (side33 u) M := by
  apply le_dist_of_sq
  simp only [lineDistance33, h33, y33, sq_abs, side33, l33A, triangleC,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hs := MobilityMatters.Survey.EvacuationRows.Polygons.sqrt3_sq
  have hs0 : (Real.sqrt 3)^2 * (M 0)^2 = 3*(M 0)^2 := by rw [hs]
  have hs1 : (Real.sqrt 3)^2 * (M 1)^2 = 3*(M 1)^2 := by rw [hs]
  have hsu : (Real.sqrt 3)^2 * u^2 = 3*u^2 := by rw [hs]
  have hsu0 : (Real.sqrt 3)^2 * u * M 0 = 3*u*M 0 := by rw [hs]
  nlinarith [sq_nonneg (u - M 0/2 - Real.sqrt 3*M 1/2)]

/-- A point and its distance to the line AB together span the height from C. -/
theorem lemma33_line_height (M : E) :
    h33 ≤ dist l33C M + lineDistance33 M := by
  have hp : h33 - (h33*M 0 - M 1/2) ≤ dist l33C M := by
    apply le_dist_of_sq
    simp only [h33, y33, l33C, triangleB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hs := MobilityMatters.Survey.EvacuationRows.Polygons.sqrt3_sq
    have hs0 : (Real.sqrt 3)^2 * (M 0)^2 = 3*(M 0)^2 := by rw [hs]
    have hs1 : (Real.sqrt 3)^2 * (M 1)^2 = 3*(M 1)^2 := by rw [hs]
    have hsx : (Real.sqrt 3)^2 * M 0 = 3*M 0 := by rw [hs]
    nlinarith [sq_nonneg ((1-M 0)/2 - Real.sqrt 3*M 1/2)]
  have habs := le_abs_self (h33*M 0 - M 1/2)
  unfold lineDistance33
  linarith

/-- The fixed distances used for the marked midpoint/vertex cases. -/
theorem lemma33_marked_distances :
    dist triangleCentroid l33D = y33 ∧ dist l33D l33B = 1/2 ∧
    dist l33B l33E = h33 ∧ dist l33A l33E = 1/2 ∧
    dist l33B l33D = 1/2 ∧ dist l33C l33D = h33 ∧
    dist l33C l33F = 1/2 ∧ dist l33F l33E = 1/2 ∧
    dist l33A l33D = 1/2 := by
  open MobilityMatters.Survey.EvacuationRows.Polygons in
  have hs := sqrt3_sq
  have hs0 := Real.sqrt_nonneg 3
  repeat' constructor
  all_goals
    apply dist_of_sq (by simp [h33, y33] <;> positivity)
    · exact dist_pt _ _ _ _
    · simp [h33, y33] <;> nlinarith

/-- The apex `l33A` as an element of `Boundary33`, bundled with its proof that `l33A` is a triangle vertex, hence a `TriangleExit`. -/
noncomputable def a33 : Boundary33 := ⟨l33A, triangleVertex_mem_frontier.2.2⟩
/-- The base vertex `l33B` as an element of `Boundary33`, bundled with its proof that `l33B` is a triangle vertex, hence a `TriangleExit`. -/
noncomputable def b33 : Boundary33 := ⟨l33B, triangleVertex_mem_frontier.1⟩
/-- The base vertex `l33C` as an element of `Boundary33`, bundled with its proof that `l33C` is a triangle vertex, hence a `TriangleExit`. -/
noncomputable def c33 : Boundary33 := ⟨l33C, triangleVertex_mem_frontier.2.1⟩
noncomputable def d33 : Boundary33 := ⟨l33D, by
  have h := side33_frontier (u := 1/2) (by norm_num)
  convert h using 1 <;> ext i <;> fin_cases i <;>
    simp [side33, l33A, l33D, triangleC, PiLp.smul_apply, smul_eq_mul] <;> ring⟩
noncomputable def e33 : Boundary33 := ⟨l33E, by
  have h := ce33_frontier (z := 1/2) (by norm_num)
  convert h using 1 <;> ext i <;> fin_cases i <;>
    simp [ce33, l33A, l33C, l33E, triangleC, triangleB, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] <;> ring⟩
noncomputable def f33 : Boundary33 := ⟨l33F, base33_frontier (x := 1/2) (by norm_num)⟩

def Hit33 (V : VertexRuns Boundary33 2) (i : Fin 2) (p : Boundary33) : Prop :=
  V.run a33 i (V.F p) = p.val

structure MidpointVertex33 (V : VertexRuns Boundary33 2) : Prop where
  exits : V.v = (fun p => p.val)
  centroid : V.c = triangleCentroid
  b_le : V.F b33 ≤ V.F e33
  c_le : V.F c33 ≤ V.F e33
  d_le : V.F d33 ≤ V.F e33
  f_le : V.F f33 ≤ V.F e33
  e_le : V.F e33 ≤ V.F a33
  e_lower : 1+y33 ≤ V.F e33
  e_upper : V.F e33 < U33
  hitE : Hit33 V 0 e33

structure Case33 (V : VertexRuns Boundary33 2) : Prop extends MidpointVertex33 V where
  hitB : Hit33 V 1 b33
  hitD : Hit33 V 1 d33
  hitC : Hit33 V 0 c33
  hitF : Hit33 V 0 f33

/-- If one robot visits `p` and another subsequently visits `q`, a meeting
in between requires at least the distance from `p` to `q`. -/
theorem meeting_distance {γ : Fin 2 → ℝ → E} (speed : ∀ i, SpeedBounded 1 (γ i))
    {i j : Fin 2} {a m b : ℝ} {p q : E}
    (ha : 0 ≤ a) (ham : a ≤ m) (hmb : m ≤ b)
    (hp : γ i a = p) (hq : γ j b = q) (hm : γ i m = γ j m) :
    dist p q ≤ b - a := by
  have h₁ := lip_le (speed i) ha ham
  have h₂ := lip_le (speed j) (ha.trans ham) hmb
  rw [hp, hm] at h₁
  rw [hq] at h₂
  have htri := dist_triangle p (γ j m) q
  rw [dist_comm p (γ j m), dist_comm (γ j m) q] at htri
  linarith

/-- A robot visiting three separated points must spend the initial distance
and both intervening distances; used in the fifth-discovery bound. -/
theorem three_visits_time {γ : ℝ → E} (speed : SpeedBounded 1 γ)
    {p q r : E} {a b c ρ δ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hp : γ a = p) (hq : γ b = q) (hr : γ c = r)
    (hstart : ρ ≤ dist (γ 0) p) (hpq : δ ≤ dist p q) (hqr : δ ≤ dist q r) :
    ρ + 2 * δ ≤ c := by
  have h₁ := lip_le speed le_rfl ha
  have h₂ := lip_le speed ha hab
  have h₃ := lip_le speed (ha.trans hab) hbc
  rw [hp, dist_comm] at h₁
  rw [hq, hp, dist_comm] at h₂
  rw [hr, hq, dist_comm] at h₃
  linarith

/-- A divergence before a robot reaches `p` requires enough time for news from
one of the two discoveries to reach `p`. This applies to arbitrary unit-speed
face-to-face causal trajectories, not just polygonal paths. -/
theorem divergence_before_visit {k : ℕ} {γa γb : Fin k → ℝ → E}
    {va vb p : E} {Fa Fb s t : ℝ}
    (hsa : ∀ i, SpeedBounded 1 (γa i)) (hsb : ∀ i, SpeedBounded 1 (γb i))
    (h0 : ∀ i, γa i 0 = γb i 0)
    (hFa : ∀ j h, 0 ≤ h → γa j h = va → Fa ≤ h)
    (hFb : ∀ j h, 0 ≤ h → γb j h = vb → Fb ≤ h)
    (hc : F2FCausal γa γb va vb) (i : Fin k)
    (hs : 0 ≤ s) (hst : s ≤ t) (hne : γa i s ≠ γb i s)
    (hp : γa i t = p) :
    Fa + dist va p ≤ t ∨ Fb + dist vb p ≤ t := by
  have hgap := lip_le (hsa i) hs hst
  rw [hp] at hgap
  rcases cone_lemma hsa hsb h0 hFa hFb hc i hs hne with h | h
  · left
    have htri := dist_triangle va (γa i s) p
    rw [dist_comm va (γa i s), dist_comm (γa i s) p] at htri
    linarith
  · right
    have htri := dist_triangle vb (γa i s) p
    rw [dist_comm vb (γa i s), dist_comm (γa i s) p] at htri
    linarith

/-- Two undiscovered candidate exits force the later exit run to pay the
distance between them after the earlier discovery.  This is the causal,
closed-time version of Observation 3.1, for any finite positive team. -/
theorem two_unvisited_lower {ι : Type} {k : ℕ} (V : VertexRuns ι k)
    (a b : ι) {τ : ℝ} (hτa : τ ≤ V.F a) (hτb : τ ≤ V.F b) :
    τ + dist (V.v a) (V.v b) ≤ V.T := by
  rcases le_total (V.F a) (V.F b) with hab | hba
  · obtain ⟨i, hi⟩ := (V.F_spec a).2.1
    have hagree := V.agree a b i (V.F_spec a).1 (le_min le_rfl hab)
    obtain ⟨t, ht0, htT, ht⟩ := V.reach b i
    have hFt : V.F a ≤ t := hab.trans ((V.F_spec b).2.2 i t ht0 ht)
    have hgap := V.gap (a := b) (i := i) (V.F_spec a).1 hFt
    rw [← hagree, hi, ht] at hgap
    linarith
  · obtain ⟨i, hi⟩ := (V.F_spec b).2.1
    have hagree := V.agree b a i (V.F_spec b).1 (le_min le_rfl hba)
    obtain ⟨t, ht0, htT, ht⟩ := V.reach a i
    have hFt : V.F b ≤ t := hba.trans ((V.F_spec a).2.2 i t ht0 ht)
    have hgap := V.gap (a := a) (i := i) (V.F_spec b).1 hFt
    rw [← hagree, hi, ht, dist_comm] at hgap
    linarith

/-- If a point has not been visited in the reference run through `s`, and
the reference exit has not been discovered earlier than `s`, its own-run
first discovery cannot precede `s`. -/
theorem unvisited_reference_to_own {ι : Type} {k : ℕ} (V : VertexRuns ι k)
    (a p : ι) {s : ℝ} (hs : 0 ≤ s) (ha : s ≤ V.F a)
    (hp : ∀ i t, 0 ≤ t → t ≤ s → V.run a i t ≠ V.v p) :
    s ≤ V.F p := by
  by_contra h
  have hlt : V.F p < s := lt_of_not_ge h
  obtain ⟨i, hi⟩ := (V.F_spec p).2.1
  have hagree := V.agree p a i (V.F_spec p).1 (le_min le_rfl (hlt.le.trans ha))
  exact hp i (V.F p) (V.F_spec p).1 hlt.le (hagree.symm.trans hi)

/-- Two points unvisited in the same reference run force the corresponding
two-exit lower bound, without assuming identical behaviour after discovery. -/
theorem two_unvisited_on_reference {ι : Type} {k : ℕ} (V : VertexRuns ι k)
    (a p : ι) {s : ℝ} (hs : 0 ≤ s)
    (ha : ∀ i t, 0 ≤ t → t ≤ s → V.run a i t ≠ V.v a)
    (hp : ∀ i t, 0 ≤ t → t ≤ s → V.run a i t ≠ V.v p) :
    s + dist (V.v a) (V.v p) ≤ V.T := by
  have hFa : s ≤ V.F a := by
    by_contra h
    have hlt : V.F a < s := lt_of_not_ge h
    obtain ⟨i, hi⟩ := (V.F_spec a).2.1
    exact ha i (V.F a) (V.F_spec a).1 hlt.le hi
  exact two_unvisited_lower V a p hFa (unvisited_reference_to_own V a p hs hFa hp)

/-- Two strict cone gaps at a later reference visit force agreement throughout
the time interval leading to that visit. -/
theorem agree_through_visit_of_cone_gaps {k : ℕ} {γa γb : Fin k → ℝ → E}
    {va vb p : E} {Fa Fb t : ℝ}
    (hsa : ∀ i, SpeedBounded 1 (γa i)) (hsb : ∀ i, SpeedBounded 1 (γb i))
    (h0 : ∀ i, γa i 0 = γb i 0)
    (hFa : ∀ j h, 0 ≤ h → γa j h = va → Fa ≤ h)
    (hFb : ∀ j h, 0 ≤ h → γb j h = vb → Fb ≤ h)
    (hc : F2FCausal γa γb va vb) (i : Fin k) (ht : 0 ≤ t)
    (hp : γa i t = p) (hgapA : t < Fa + dist va p)
    (hgapB : t < Fb + dist vb p) :
    ∀ s, 0 ≤ s → s ≤ t → γa i s = γb i s := by
  intro s hs hst
  by_contra hne
  rcases divergence_before_visit hsa hsb h0 hFa hFb hc i hs hst hne hp with h | h <;>
    linarith

/-- In the run whose exit is discovered no earlier than `b`, the first
discovery of `b` has the same time and finder as in its own exit run. -/
theorem earlier_discovery_on_last_run {ι : Type} {k : ℕ} (V : VertexRuns ι k)
    (a b : ι) (hba : V.F b ≤ V.F a) :
    (∃ i, V.run a i (V.F b) = V.v b) ∧
      ∀ i t, 0 ≤ t → t < V.F b → V.run a i t ≠ V.v b := by
  constructor
  · obtain ⟨i, hi⟩ := (V.F_spec b).2.1
    refine ⟨i, ?_⟩
    rw [← V.agree b a i (V.F_spec b).1 (le_min le_rfl hba)]
    exact hi
  · intro i t ht htF hv
    have heq := V.agree b a i ht (le_min htF.le (htF.le.trans hba))
    have := (V.F_spec b).2.2 i t ht (heq.trans hv)
    linarith

/-- For any finite nonempty set of candidate exits, a last-discovery run
contains the first visits of all candidates at their own-run discovery times.
Equal discovery times are allowed. -/
theorem finite_last_discovery {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ}
    (V : VertexRuns ι k) :
    ∃ a, ∀ b, V.F b ≤ V.F a ∧
      (∃ i, V.run a i (V.F b) = V.v b) ∧
        ∀ i t, 0 ≤ t → t < V.F b → V.run a i t ≠ V.v b := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ V.F Finset.univ_nonempty
  refine ⟨a, fun b => ?_⟩
  have hab : V.F b ≤ V.F a := ha b (Finset.mem_univ b)
  exact ⟨hab, earlier_discovery_on_last_run V a b hab⟩

/-- In the repaired Lemma 3.3 branch, D cannot be discovered by R2 before B
under a deadline strictly below the claimed lower bound. -/
theorem lemma33_B_before_D (V : VertexRuns Boundary33 2) (H : Case33 V)
    (hT : V.T < L33) : V.F b33 < V.F d33 := by
  by_contra hn
  have hdb : V.F d33 ≤ V.F b33 := le_of_not_gt hn
  have hD : V.run a33 1 (V.F d33) = l33D := H.hitD
  have hB : V.run a33 1 (V.F b33) = l33B := H.hitB
  have hE : V.run a33 0 (V.F e33) = l33E := H.hitE
  have hd0 := (V.F_spec d33).1
  have hb0 := (V.F_spec b33).1
  have he0 := (V.F_spec e33).1
  have hd1 := V.gap (a := a33) (i := 1) le_rfl hd0
  rw [V.start a33 1, H.centroid, hD, lemma33_marked_distances.1] at hd1
  have hd2 := V.gap (a := a33) (i := 1) hd0 hdb
  rw [hD, hB, lemma33_marked_distances.2.1] at hd2
  have htime : y33 + 1/2 ≤ V.F b33 := by linarith
  have hv (p : Boundary33) : V.v p = p.val := congrFun H.exits p
  have hagree : ∀ s, 0 ≤ s → s ≤ V.F e33 →
      V.run a33 0 s = V.run b33 0 s := by
    apply agree_through_visit_of_cone_gaps
      (fun i => V.speed a33 i) (fun i => V.speed b33 i)
      (fun i => (V.start a33 i).trans (V.start b33 i).symm)
      (fun j t ht hv => (V.F_spec a33).2.2 j t ht hv)
      (fun j t ht hv => (V.F_spec b33).2.2 j t ht hv)
      (V.causal a33 b33) 0 he0 hE
    · rw [hv a33]
      change V.F e33 < V.F a33 + dist l33A l33E
      rw [lemma33_marked_distances.2.2.2.1]
      linarith [H.e_le]
    · rw [hv b33]
      change V.F e33 < V.F b33 + dist l33B l33E
      rw [lemma33_marked_distances.2.2.1]
      have hu := H.e_upper
      change V.F e33 < 1/2 + 4*y33 at hu
      dsimp [h33]
      linarith
  have hEb : V.run b33 0 (V.F e33) = l33E := (hagree _ he0 le_rfl).symm.trans hE
  obtain ⟨t, ht0, htT, ht⟩ := V.reach b33 0
  rw [hv b33] at ht
  change V.run b33 0 t = l33B at ht
  have hlate : V.F e33 ≤ t := by
    by_contra hn'
    have hte : t ≤ V.F e33 := le_of_not_ge hn'
    have hgap := V.gap (a := b33) (i := 0) ht0 hte
    rw [ht, hEb, lemma33_marked_distances.2.2.1] at hgap
    have hfirst := (V.F_spec b33).2.2 0 t ht0 (by rw [hv b33]; exact ht)
    have hu := H.e_upper
    change V.F e33 < 1/2 + 4*y33 at hu
    dsimp [h33] at hgap
    linarith
  have hgap := V.gap (a := b33) (i := 0) he0 hlate
  rw [hEb, ht, dist_comm, lemma33_marked_distances.2.2.1] at hgap
  dsimp [L33] at hT
  dsimp [h33] at hgap
  have helo := H.e_lower
  linarith

/-- The apex is at least one triangle height from every point on the base. -/
theorem lemma33_apex_base_height (x : ℝ) :
    h33 ≤ dist l33A (base33 x) := by
  have hp := abs_coord_le_dist l33A (base33 x) 1
  have hs : 0 ≤ Real.sqrt 3 / 2 := by positivity
  simp only [l33A, triangleC, base33, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_zero, abs_of_nonneg hs] at hp
  change Real.sqrt 3 / 2 ≤ dist l33A (base33 x) at hp
  unfold h33 y33
  linarith

theorem lemma33_base_C_distance {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    dist l33C (base33 x) = 1-x := by
  open MobilityMatters.Survey.EvacuationRows.Polygons in
  apply dist_of_sq (by linarith [hx.2])
  · exact dist_pt _ _ _ _
  · ring

theorem lemma33_base_D_height (x : ℝ) :
    h33/2 ≤ dist l33D (base33 x) := by
  have hp := abs_coord_le_dist l33D (base33 x) 1
  have hs : 0 ≤ Real.sqrt 3 / 4 := by positivity
  simp only [l33D, base33, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_zero, abs_of_nonneg hs] at hp
  change Real.sqrt 3 / 4 ≤ dist l33D (base33 x) at hp
  unfold h33 y33
  linarith

theorem lemma33_side_D : side33 (1/2) = l33D := by
  ext i; fin_cases i <;>
    simp [side33, l33A, l33D, triangleC, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem lemma33_line_centroid : lineDistance33 triangleCentroid = y33 := by
  unfold lineDistance33 h33 y33 triangleCentroid
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rw [abs_of_nonneg (by linarith)]
  ring

theorem lemma33_centroid_side_lower (u : ℝ) :
    y33 ≤ dist triangleCentroid (side33 u) := by
  have h := lemma33_line_side_distance triangleCentroid u
  rw [lemma33_line_centroid, dist_comm] at h
  exact h

theorem lemma33_side_B_distance {u : ℝ} (hu : 0 ≤ u) :
    dist (side33 u) l33B = u := by
  open MobilityMatters.Survey.EvacuationRows.Polygons in
  have hside : side33 u = (!₂[u/2, u*(Real.sqrt 3/2)] : E) := by
    ext i; fin_cases i <;> simp [side33, l33A, triangleC, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [hside]
  change dist (!₂[u/2, u*(Real.sqrt 3/2)] : E) !₂[0,0] = u
  apply dist_of_sq hu (dist_pt _ _ _ _)
  have hs := sqrt3_sq
  have hsu : (Real.sqrt 3)^2 * u^2 = 3*u^2 := by rw [hs]
  nlinarith

theorem lemma33_base_B_distance {x : ℝ} (hx : 0 ≤ x) :
    dist (base33 x) l33B = x := by
  open MobilityMatters.Survey.EvacuationRows.Polygons in
  apply dist_of_sq hx
  · exact dist_pt _ _ _ _
  · simp [base33, l33B, triangleA]

theorem lemma33_y_lower : (1:ℝ)/5 < y33 := by
  unfold y33
  have hs := Real.sqrt_nonneg 3
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith

theorem lemma33_height_lt_one : h33 < 1 := by
  unfold h33 y33
  have hs := Real.sqrt_nonneg 3
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith

/-- The global deadline, not the local D-visit time, forces coverage of
the entire base strictly before `1+y`. -/
theorem lemma33_base_covered_before_tau (V : VertexRuns Boundary33 2)
    (H : MidpointVertex33 V) (hT : V.T < L33) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      ∃ i t, 0 ≤ t ∧ t < tau33 ∧ V.run a33 i t = base33 x := by
  intro x hx
  let p : Boundary33 := ⟨base33 x, base33_frontier hx⟩
  have hv (q : Boundary33) : V.v q = q.val := congrFun H.exits q
  have hd : h33 ≤ dist (V.v a33) (V.v p) := by
    rw [hv a33, hv p]
    exact lemma33_apex_base_height x
  have hτ : L33 - dist (V.v a33) (V.v p) ≤ tau33 := by
    dsimp [L33, tau33, h33] at *
    linarith
  have ha : L33 - dist (V.v a33) (V.v p) ≤ V.F a33 := by
    have helo : tau33 ≤ V.F e33 := by simpa [tau33] using H.e_lower
    linarith [H.e_le]
  have hp : V.F p < L33 - dist (V.v a33) (V.v p) := by
    by_contra hn
    have hp' : L33 - dist (V.v a33) (V.v p) ≤ V.F p := le_of_not_gt hn
    have hbound := two_unvisited_lower V a33 p ha hp'
    linarith
  have hpa : V.F p ≤ V.F a33 := hp.le.trans ha
  obtain ⟨⟨i, hi⟩, -⟩ := earlier_discovery_on_last_run V a33 p hpa
  refine ⟨i, V.F p, (V.F_spec p).1, ?_, ?_⟩
  · exact hp.trans_le hτ
  · simpa [hv p, p] using hi

/-- Travel-time bounds for the ordered first visits F,C and B,D. -/
theorem lemma33_ordered_visit_times (V : VertexRuns Boundary33 2) (H : Case33 V)
    (hBD : V.F b33 ≤ V.F d33) (hFC : V.F f33 ≤ V.F c33) :
    y33+1/2 ≤ V.F c33 ∧ 2*y33+1/2 ≤ V.F d33 := by
  open MobilityMatters.Survey.EvacuationRows.Polygons
    MobilityMatters.Survey.EvacuationRows.CentroidTwo in
  have hf0 := (V.F_spec f33).1
  have hb0 := (V.F_spec b33).1
  have hF : V.run a33 0 (V.F f33) = l33F := H.hitF
  have hC : V.run a33 0 (V.F c33) = l33C := H.hitC
  have hB : V.run a33 1 (V.F b33) = l33B := H.hitB
  have hD : V.run a33 1 (V.F d33) = l33D := H.hitD
  have hoF : dist triangleCentroid l33F = y33 := by
    simpa [l33F, midAB, y33, yc] using dist_OM
  have hoB : dist triangleCentroid l33B = 2*y33 := by
    change dist triangleCentroid triangleA = _
    rw [dist_GA]
    unfold y33
    ring
  have hf1 := V.gap (a := a33) (i := 0) le_rfl hf0
  rw [V.start a33 0, H.centroid, hF, hoF] at hf1
  have hf2 := V.gap (a := a33) (i := 0) hf0 hFC
  rw [hF, hC, dist_comm, lemma33_marked_distances.2.2.2.2.2.2.1] at hf2
  have hb1 := V.gap (a := a33) (i := 1) le_rfl hb0
  rw [V.start a33 1, H.centroid, hB, hoB] at hb1
  have hb2 := V.gap (a := a33) (i := 1) hb0 hBD
  rw [hB, hD, lemma33_marked_distances.2.2.2.2.1] at hb2
  constructor <;> linarith

/-- In the C-exit run R2 agrees with the reference run through its D visit. -/
theorem lemma33_C_run_at_D (V : VertexRuns Boundary33 2) (H : Case33 V)
    (hBD : V.F b33 ≤ V.F d33) (hFC : V.F f33 ≤ V.F c33) :
    ∀ s, 0 ≤ s → s ≤ V.F d33 → V.run a33 1 s = V.run c33 1 s := by
  have hv (p : Boundary33) : V.v p = p.val := congrFun H.exits p
  have hD : V.run a33 1 (V.F d33) = l33D := H.hitD
  have htime := (lemma33_ordered_visit_times V H hBD hFC).1
  apply agree_through_visit_of_cone_gaps
    (fun i => V.speed a33 i) (fun i => V.speed c33 i)
    (fun i => (V.start a33 i).trans (V.start c33 i).symm)
    (fun j t ht he => (V.F_spec a33).2.2 j t ht he)
    (fun j t ht he => (V.F_spec c33).2.2 j t ht he)
    (V.causal a33 c33) 1 (V.F_spec d33).1 hD
  · rw [hv a33]
    change V.F d33 < V.F a33 + dist l33A l33D
    rw [lemma33_marked_distances.2.2.2.2.2.2.2.2]
    linarith [H.d_le, H.e_le]
  · rw [hv c33]
    change V.F d33 < V.F c33 + dist l33C l33D
    rw [lemma33_marked_distances.2.2.2.2.2.1]
    have he := H.e_upper
    change V.F e33 < 1/2 + 4*y33 at he
    dsimp [h33]
    linarith [H.d_le]

/-- The C-exit run must pay for travelling from D to C after the D visit. -/
theorem lemma33_D_before_tau (V : VertexRuns Boundary33 2) (H : Case33 V)
    (hT : V.T < L33) (hBD : V.F b33 ≤ V.F d33) (hFC : V.F f33 ≤ V.F c33) :
    V.F d33 + h33 ≤ V.T ∧ V.F d33 < tau33 := by
  have hv (p : Boundary33) : V.v p = p.val := congrFun H.exits p
  have hD : V.run a33 1 (V.F d33) = l33D := H.hitD
  have hDc : V.run c33 1 (V.F d33) = l33D :=
    (lemma33_C_run_at_D V H hBD hFC _ (V.F_spec d33).1 le_rfl).symm.trans hD
  obtain ⟨t, ht0, htT, ht⟩ := V.reach c33 1
  rw [hv c33] at ht
  change V.run c33 1 t = l33C at ht
  have htime := (lemma33_ordered_visit_times V H hBD hFC).1
  have hlate : V.F d33 ≤ t := by
    by_contra hn
    have hgap := V.gap (a := c33) (i := 1) ht0 (le_of_not_ge hn)
    rw [ht, hDc, lemma33_marked_distances.2.2.2.2.2.1] at hgap
    have hfirst := (V.F_spec c33).2.2 1 t ht0 (by rw [hv c33]; exact ht)
    have he := H.e_upper
    change V.F e33 < 1/2+4*y33 at he
    dsimp [h33] at hgap
    linarith [H.d_le]
  have hgap := V.gap (a := c33) (i := 1) (V.F_spec d33).1 hlate
  rw [hDc, ht, dist_comm, lemma33_marked_distances.2.2.2.2.2.1] at hgap
  have hfirst : V.F d33 + h33 ≤ V.T := by linarith
  refine ⟨hfirst, ?_⟩
  dsimp [L33] at hT
  dsimp [tau33, h33] at *
  linarith

/-- Unit-speed paths are continuous on nonnegative times. -/
theorem speed_continuousOn_nonneg {γ : ℝ → E} (h : SpeedBounded 1 γ) :
    ContinuousOn γ (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε, hε, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab
  exact lt_of_le_of_lt (lip_abs h ha hb) hab

/-- A finite nonnegative prefix of a unit-speed trajectory has a closed trace. -/
theorem speed_trace_closed {γ : ℝ → E} (h : SpeedBounded 1 γ) (t : ℝ) :
    IsClosed (γ '' Set.Icc 0 t) := by
  apply IsCompact.isClosed
  apply isCompact_Icc.image_of_continuousOn
  exact (speed_continuousOn_nonneg h).mono (fun _ hx => hx.1)

/-- Closed traces covering an interval and reaching opposite endpoints share
a point; no trace is required to cover a contiguous interval. -/
theorem lemma33_closed_cover_overlap (S T : Set ℝ) (hS : IsClosed S) (hT : IsClosed T)
    (hcover : Set.Icc (0:ℝ) (1/2) ⊆ S ∪ T) (h0 : (0:ℝ) ∈ S)
    (hhalf : (1/2:ℝ) ∈ T) :
    ∃ x ∈ Set.Icc (0:ℝ) (1/2), x ∈ S ∧ x ∈ T := by
  have hh : (0:ℝ) ≤ 1/2 := by norm_num
  obtain ⟨x, hx, hs, ht⟩ := isPreconnected_Icc_aux 0 (1/2) S T hh hS hT hcover
    ⟨⟨le_rfl, hh⟩, h0⟩ ⟨⟨hh, le_rfl⟩, hhalf⟩
  exact ⟨x, hx, hs, ht⟩

/-- The two pre-discovery traces share a point of BF. -/
theorem lemma33_shared_base_point (V : VertexRuns Boundary33 2) (H : Case33 V)
    (hT : V.T < L33) (hBD : V.F b33 ≤ V.F d33) (hFC : V.F f33 ≤ V.F c33) :
    ∃ x ∈ Set.Icc (0:ℝ) (1/2),
      ∃ s₁ ∈ Set.Icc (0:ℝ) (V.F c33),
      ∃ s₂ ∈ Set.Icc (0:ℝ) (V.F d33),
        V.run a33 0 s₁ = base33 x ∧ V.run a33 1 s₂ = base33 x := by
  let S : Set ℝ := base33 ⁻¹' (V.run a33 1 '' Set.Icc 0 (V.F d33))
  let T : Set ℝ := base33 ⁻¹' (V.run a33 0 '' Set.Icc 0 (V.F c33))
  have hcont : Continuous base33 := by
    unfold base33
    fun_prop
  have hS : IsClosed S := (speed_trace_closed (V.speed a33 1) _).preimage hcont
  have hTclosed : IsClosed T := (speed_trace_closed (V.speed a33 0) _).preimage hcont
  have htimes := lemma33_ordered_visit_times V H hBD hFC
  have hcover : Set.Icc (0:ℝ) (1/2) ⊆ S ∪ T := by
    intro x hx
    have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨i, t, ht0, htτ, hit⟩ := lemma33_base_covered_before_tau V H.toMidpointVertex33 hT x hx'
    fin_cases i
    · right
      change V.run a33 0 t = base33 x at hit
      change base33 x ∈ V.run a33 0 '' Set.Icc 0 (V.F c33)
      have htc : t ≤ V.F c33 := by
        by_contra hn
        have hct : V.F c33 ≤ t := (le_of_not_ge hn)
        have hg := V.gap (a := a33) (i := 0) (V.F_spec c33).1 hct
        have hC : V.run a33 0 (V.F c33) = l33C := H.hitC
        rw [hC, hit, lemma33_base_C_distance hx] at hg
        dsimp [tau33] at htτ
        linarith [hx.2, htimes.1]
      exact ⟨t, ⟨ht0, htc⟩, hit⟩
    · left
      change V.run a33 1 t = base33 x at hit
      change base33 x ∈ V.run a33 1 '' Set.Icc 0 (V.F d33)
      have htd : t ≤ V.F d33 := by
        by_contra hn
        have hdt : V.F d33 ≤ t := (le_of_not_ge hn)
        have hg := V.gap (a := a33) (i := 1) (V.F_spec d33).1 hdt
        have hD : V.run a33 1 (V.F d33) = l33D := H.hitD
        rw [hD, hit] at hg
        have hd := lemma33_base_D_height x
        have hy := lemma33_y_lower
        dsimp [tau33] at htτ
        dsimp [h33] at hd
        linarith [htimes.2]
      exact ⟨t, ⟨ht0, htd⟩, hit⟩
  have h0 : (0:ℝ) ∈ S := by
    change base33 0 ∈ V.run a33 1 '' Set.Icc 0 (V.F d33)
    refine ⟨V.F b33, ⟨(V.F_spec b33).1, hBD⟩, ?_⟩
    exact H.hitB
  have hhalf : (1/2:ℝ) ∈ T := by
    change base33 (1/2) ∈ V.run a33 0 '' Set.Icc 0 (V.F c33)
    refine ⟨V.F f33, ⟨(V.F_spec f33).1, hFC⟩, ?_⟩
    exact H.hitF
  obtain ⟨x, hx, hxS, hxT⟩ := lemma33_closed_cover_overlap S T hS hTclosed hcover h0 hhalf
  obtain ⟨s₂, hs₂, hs₂hit⟩ := hxS
  obtain ⟨s₁, hs₁, hs₁hit⟩ := hxT
  exact ⟨x, hx, s₁, hs₁, s₂, hs₂, hs₁hit, hs₂hit⟩

/-- The shared point also bounds the time of the C visit. -/
theorem lemma33_shared_base_time (V : VertexRuns Boundary33 2) (H : Case33 V)
    {x s : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2))
    (hs0 : 0 ≤ s) (hsc : s ≤ V.F c33) (hp : V.run a33 0 s = base33 x) :
    radius33 x + 1-x ≤ V.F c33 := by
  have hC : V.run a33 0 (V.F c33) = l33C := H.hitC
  have h1 := V.gap (a := a33) (i := 0) le_rfl hs0
  rw [V.start a33 0, H.centroid, hp] at h1
  change radius33 x ≤ s-0 at h1
  have h2 := V.gap (a := a33) (i := 0) hs0 hsc
  rw [hp, hC, dist_comm, lemma33_base_C_distance hx] at h2
  linarith

/-- The four-order path charge for a single unit-speed trajectory. -/
theorem lemma33_path_charge {γ : ℝ → E} (hspeed : SpeedBounded 1 γ)
    (hstart : γ 0 = triangleCentroid) {x u b d s q m : ℝ} {M : E}
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hu : u ∈ Set.Icc (1/2:ℝ) 1)
    (hb : 0 ≤ b) (hbd : b ≤ d) (hdm : d ≤ m)
    (hs : 0 ≤ s) (hsd : s ≤ d) (hq : 0 ≤ q) (hqm : q ≤ m)
    (hitB : γ b = l33B) (hitD : γ d = l33D)
    (hitP : γ s = base33 x) (hitQ : γ q = side33 u) (hitM : γ m = M) :
    radius33 x + x + u + lineDistance33 M ≤ m := by
  have gap {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      dist (γ a) (γ b) ≤ b-a := by
    have h := lip_le hspeed ha hab
    simpa [dist_comm] using h
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hsideB : dist (side33 u) l33B = u := lemma33_side_B_distance hu0
  have hbaseB : dist (base33 x) l33B = x := lemma33_base_B_distance hx.1
  have hlineQ := lemma33_line_side_distance M u
  have hlineD : lineDistance33 M ≤ dist l33D M := by
    have h := lemma33_line_side_distance M (1/2)
    rw [lemma33_side_D] at h
    exact h
  have hr := lemma33_radius_bounds hx
  by_cases hqb : q ≤ b
  · have h1 := gap le_rfl hq
    rw [hstart, hitQ] at h1
    have h2 := gap hq hqb
    rw [hitQ, hitB, hsideB] at h2
    have h3 := gap hb hbd
    rw [hitB, hitD, lemma33_marked_distances.2.2.2.2.1] at h3
    have h4 := gap (hb.trans hbd) hdm
    rw [hitD, hitM] at h4
    have h0 := lemma33_centroid_side_lower u
    linarith [hr.2.1]
  · have hbq : b ≤ q := le_of_not_ge hqb
    by_cases hsb : s ≤ b
    · have h1 := gap le_rfl hs
      rw [hstart, hitP] at h1
      change radius33 x ≤ s-0 at h1
      have h2 := gap hs hsb
      rw [hitP, hitB, hbaseB] at h2
      have h3 := gap hb hbq
      rw [hitB, hitQ, dist_comm, hsideB] at h3
      have h4 := gap hq hqm
      rw [hitQ, hitM] at h4
      linarith
    · have hbs : b ≤ s := le_of_not_ge hsb
      have hstartB : dist triangleCentroid l33B = 2*y33 := by
        open MobilityMatters.Survey.EvacuationRows.Polygons in
        change dist triangleCentroid triangleA = _
        rw [dist_GA]
        unfold y33
        ring
      by_cases hsq : s ≤ q
      · have h1 := gap le_rfl hb
        rw [hstart, hitB, hstartB] at h1
        have h2 := gap hb hbs
        rw [hitB, hitP, dist_comm, hbaseB] at h2
        have h3 := gap hs hsq
        rw [hitP, hitQ] at h3
        have h4 := gap hq hqm
        rw [hitQ, hitM] at h4
        have hpq := lemma33_base_side_projection x u
        linarith [hr.2.2]
      · have hqs : q ≤ s := le_of_not_ge hsq
        have h1 := gap le_rfl hb
        rw [hstart, hitB, hstartB] at h1
        have h2 := gap hb hbq
        rw [hitB, hitQ, dist_comm, hsideB] at h2
        have h3 := gap hq hqs
        rw [hitQ, hitP, dist_comm] at h3
        have h4 := gap (hb.trans hbd) hdm
        rw [hitD, hitM] at h4
        have hpq := lemma33_base_side_height x u hu.1
        have hy := lemma33_y_lower
        dsimp [h33] at hpq
        linarith [hr.2.1]

/-- Combine the shared trace with the four-order single-trajectory charge. -/
theorem lemma33_combined_charge (V : VertexRuns Boundary33 2) (H : Case33 V)
    {x u s₁ s₂ q m : ℝ} {M : E}
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hu : u ∈ Set.Icc (1/2:ℝ) 1)
    (hBD : V.F b33 ≤ V.F d33) (hDm : V.F d33 ≤ m)
    (hs₁ : s₁ ∈ Set.Icc (0:ℝ) (V.F c33))
    (hs₂ : s₂ ∈ Set.Icc (0:ℝ) (V.F d33))
    (hq : q ∈ Set.Icc (0:ℝ) m)
    (hp₁ : V.run a33 0 s₁ = base33 x) (hp₂ : V.run a33 1 s₂ = base33 x)
    (hqhit : V.run a33 1 q = side33 u) (hmhit : V.run a33 1 m = M) :
    1+2*y33+u+lineDistance33 M ≤ m+V.F c33 := by
  have ht := lemma33_shared_base_time V H hx hs₁.1 hs₁.2 hp₁
  have hp := lemma33_path_charge (V.speed a33 1)
    ((V.start a33 1).trans H.centroid) hx hu (V.F_spec b33).1 hBD hDm
    hs₂.1 hs₂.2 hq.1 hq.2 H.hitB H.hitD hp₂ hqhit hmhit
  have hr := (lemma33_radius_bounds hx).1
  linarith

/-- A common information point for the C-exit and reference runs, obtained
from the first possible divergence rather than an assumed reference meeting. -/
theorem lemma33_useful_C_divergence (V : VertexRuns Boundary33 2) (H : Case33 V)
    (hT : V.T < L33) (hBD : V.F b33 ≤ V.F d33) (hFC : V.F f33 ≤ V.F c33) :
    ∃ m M, V.F d33 < m ∧
      V.run a33 1 m = M ∧ V.run c33 1 m = M ∧
      (∀ s, 0 ≤ s → s ≤ m → V.run a33 1 s = V.run c33 1 s) ∧
      V.F c33 + dist l33C M ≤ m ∧ m + dist M l33C ≤ V.T := by
  open MobilityMatters.Survey.EvacuationRows.Polygons in
  have hv (p : Boundary33) : V.v p = p.val := congrFun H.exits p
  have hD : V.run a33 1 (V.F d33) = l33D := H.hitD
  have hDc : V.run c33 1 (V.F d33) = l33D :=
    (lemma33_C_run_at_D V H hBD hFC _ (V.F_spec d33).1 le_rfl).symm.trans hD
  have htimes := lemma33_ordered_visit_times V H hBD hFC
  have hu := H.e_upper
  change V.F e33 < 1/2+4*y33 at hu
  have hCDtime : V.F d33 < V.F c33 + h33 := by
    dsimp [h33]
    linarith [H.d_le, htimes.1]
  have hAC : dist l33A l33C = 1 := by
    change dist triangleC triangleB = 1
    rw [dist_comm, dist_BC]
  have hsmall : h33 < 1 := lemma33_height_lt_one
  obtain ⟨v, hv0, hvT, hvc⟩ := V.reach c33 1
  rw [hv c33] at hvc
  change V.run c33 1 v = l33C at hvc
  have hdv : V.F d33 ≤ v := by
    by_contra hn
    have hg := V.gap (a := c33) (i := 1) hv0 (le_of_not_ge hn)
    rw [hvc, hDc, lemma33_marked_distances.2.2.2.2.2.1] at hg
    have hf := (V.F_spec c33).2.2 1 v hv0 (by rw [hv c33]; exact hvc)
    linarith
  rcases agree_or_cone (fun i => V.speed a33 i) (fun i => V.speed c33 i)
      (fun i => (V.start a33 i).trans (V.start c33 i).symm)
      (fun j t ht he => (V.F_spec a33).2.2 j t ht he)
      (fun j t ht he => (V.F_spec c33).2.2 j t ht he)
      (V.causal a33 c33) 1 v with hagree | hcone
  · have hCa : V.run a33 1 v = l33C := (hagree v hv0 le_rfl).trans hvc
    obtain ⟨w, hw0, hwT, hwA⟩ := V.reach a33 1
    rw [hv a33] at hwA
    change V.run a33 1 w = l33A at hwA
    have hwa := (V.F_spec a33).2.2 1 w hw0 (by rw [hv a33]; exact hwA)
    have hdw : V.F d33 ≤ w := by linarith [H.d_le, H.e_le]
    rcases le_total v w with hvw | hwv
    · have h1 := V.gap (a := a33) (i := 1) (V.F_spec d33).1 hdv
      rw [hD, hCa, dist_comm, lemma33_marked_distances.2.2.2.2.2.1] at h1
      have h2 := V.gap (a := a33) (i := 1) hv0 hvw
      rw [hCa, hwA, dist_comm, hAC] at h2
      dsimp [L33, h33] at hT h1 hsmall
      linarith [htimes.2]
    · have h1 := V.gap (a := a33) (i := 1) (V.F_spec d33).1 hdw
      rw [hD, hwA, dist_comm, lemma33_marked_distances.2.2.2.2.2.2.2.2] at h1
      have h2 := V.gap (a := a33) (i := 1) hw0 hwv
      rw [hwA, hCa, hAC] at h2
      dsimp [L33, h33] at hT hsmall
      linarith [htimes.2]
  · obtain ⟨m, hm0, hmv, hagree, hcone⟩ := hcone
    let M := V.run a33 1 m
    have hMc : V.run c33 1 m = M := (hagree m hm0 le_rfl).symm
    have htail := V.gap (a := c33) (i := 1) hm0 hmv
    rw [hMc, hvc] at htail
    have htail' : m + dist M l33C ≤ V.T := by linarith
    rcases hcone with hconeA | hconeC
    · change dist M (V.v a33) ≤ m-V.F a33 at hconeA
      rw [hv a33] at hconeA
      change dist M l33A ≤ m-V.F a33 at hconeA
      have htri := dist_triangle l33A M l33C
      rw [dist_comm l33A M, hAC] at htri
      dsimp [L33, h33] at hT hsmall
      linarith [H.e_lower, H.e_le]
    · change dist M (V.v c33) ≤ m-V.F c33 at hconeC
      rw [hv c33] at hconeC
      change dist M l33C ≤ m-V.F c33 at hconeC
      have hdlt : V.F d33 < m := by
        by_contra hn
        have hg := V.gap (a := a33) (i := 1) hm0 (le_of_not_gt hn)
        change dist M (V.run a33 1 (V.F d33)) ≤ _ at hg
        rw [hD] at hg
        have htri := dist_triangle l33C M l33D
        rw [lemma33_marked_distances.2.2.2.2.2.1, dist_comm l33C M] at htri
        linarith
      refine ⟨m, M, hdlt, rfl, hMc, hagree, ?_, htail'⟩
      rw [dist_comm]
      linarith

/-- Maximum progress of R2 on AB through a useful information point. -/
theorem lemma33_max_AB_before (V : VertexRuns Boundary33 2) (H : Case33 V)
    (hT : V.T < L33) {m : ℝ} {M : E}
    (hdm : V.F d33 ≤ m) (hm : V.run a33 1 m = M)
    (htail : m + dist M l33C ≤ V.T) :
    ∃ u ∈ Set.Icc (1/2:ℝ) 1, u < 1 ∧
      (∃ s ∈ Set.Icc (0:ℝ) m, V.run a33 1 s = side33 u) ∧
      ∀ w ∈ Set.Icc (0:ℝ) 1, ∀ s,
        0 ≤ s → s ≤ m → V.run a33 1 s = side33 w → w ≤ u := by
  let K : Set ℝ := Set.Icc 0 1 ∩ side33 ⁻¹' (V.run a33 1 '' Set.Icc 0 m)
  have hc : Continuous side33 := by unfold side33; fun_prop
  have hclosed : IsClosed K := isClosed_Icc.inter ((speed_trace_closed (V.speed a33 1) m).preimage hc)
  have hcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed (Set.inter_subset_left)
  have hD : V.run a33 1 (V.F d33) = l33D := H.hitD
  have hhalf : (1/2:ℝ) ∈ K := by
    refine ⟨by norm_num, ?_⟩
    change side33 (1/2) ∈ V.run a33 1 '' Set.Icc 0 m
    refine ⟨V.F d33, ⟨(V.F_spec d33).1, hdm⟩, ?_⟩
    rw [lemma33_side_D]
    exact hD
  obtain ⟨u, hu, hmax⟩ := hcompact.exists_isGreatest ⟨1/2, hhalf⟩
  have hu0 : 1/2 ≤ u := hmax hhalf
  have hu1 : u ≤ 1 := hu.1.2
  obtain ⟨s, hs, hshit⟩ := hu.2
  have hult : u < 1 := by
    by_contra hn
    have hueq : u = 1 := le_antisymm hu1 (le_of_not_gt hn)
    have hsA : V.run a33 1 s = l33A := by simpa [hueq, side33] using hshit
    have hv : V.v a33 = l33A := by rw [H.exits]; rfl
    have hfirst := (V.F_spec a33).2.2 1 s hs.1 (by rw [hv]; exact hsA)
    have hgap := V.gap (a := a33) (i := 1) hs.1 hs.2
    rw [hsA, hm] at hgap
    have hac : dist l33A l33C = 1 := by
      open MobilityMatters.Survey.EvacuationRows.Polygons in
      change dist triangleC triangleB = 1
      rw [dist_comm, dist_BC]
    have htri := dist_triangle l33A M l33C
    rw [hac] at htri
    have hh := lemma33_height_lt_one
    dsimp [L33] at hT
    dsimp [h33] at hh
    linarith [H.e_lower, H.e_le]
  refine ⟨u, ⟨hu0, hu1⟩, hult, ⟨s, hs, hshit⟩, ?_⟩
  intro w hw s hs0 hsm hhit
  apply hmax
  refine ⟨hw, ?_⟩
  change side33 w ∈ V.run a33 1 '' Set.Icc 0 m
  exact ⟨s, ⟨hs0, hsm⟩, hhit⟩

/-- Infimum/approximate-minimiser step: any strict, continuous margin at the
infimum of a nonempty bounded-below set also holds at a member of the set.
The infimum need not itself be a member. -/
theorem strict_margin_near_infimum {S : Set ℝ} (hne : S.Nonempty) (hb : BddBelow S)
    {f : ℝ → ℝ} (hf : Continuous f) (hpos : 0 < f (sInf S)) :
    ∃ x ∈ S, 0 < f x := by
  have hclosure := csInf_mem_closure hne hb
  have hopen : IsOpen {x | 0 < f x} := isOpen_lt continuous_const hf
  obtain ⟨x, hxpos, hxS⟩ := mem_closure_iff.mp hclosure _ hopen hpos
  exact ⟨x, hxS, hxpos⟩

/-- An actual member can be chosen within any prescribed positive distance
above the infimum while preserving a strict continuous margin. -/
theorem strict_margin_approximate_minimiser {S : Set ℝ}
    (hne : S.Nonempty) (hb : BddBelow S) {f : ℝ → ℝ} (hf : Continuous f)
    (hpos : 0 < f (sInf S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ S, sInf S ≤ x ∧ x < sInf S + ε ∧ 0 < f x := by
  have hclosure := csInf_mem_closure hne hb
  have hopen : IsOpen {x | x < sInf S + ε ∧ 0 < f x} :=
    (isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const hf)
  have hin : sInf S ∈ {x | x < sInf S + ε ∧ 0 < f x} := ⟨by linarith, hpos⟩
  obtain ⟨x, hx, hxS⟩ := mem_closure_iff.mp hclosure _ hopen hin
  exact ⟨x, hxS, csInf_le hb hxS, hx.1, hx.2⟩

/-- The paper's midpoint `F` of `BC`. -/
noncomputable def paperF : E := !₂[3 / 4, Real.sqrt 3 / 4]

/-- The strict geometric margin used in Lemma 3.2 holds for every point of
the line through `AB`, and hence for every point on its segment `BD`. -/
theorem lemma32_distance_margin (t : ℝ) :
    1 + 4 * (Real.sqrt 3 / 6) <
      dist triangleCentroid (!₂[t, 0] : E) + dist (!₂[t, 0] : E) triangleB +
        dist triangleB paperF + dist paperF (!₂[t, 0] : E) +
        dist triangleA (!₂[t, 0] : E) := by
  open MobilityMatters.Survey.EvacuationRows.Polygons in
  have h₁ : Real.sqrt 3 / 6 ≤ dist triangleCentroid (!₂[t, 0] : E) := by
    apply le_dist_of_sq
    simp only [triangleCentroid, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero]
    nlinarith [sq_nonneg (1 / 2 - t)]
  have h₂ : Real.sqrt 3 / 4 ≤ dist paperF (!₂[t, 0] : E) := by
    apply le_dist_of_sq
    simp only [paperF, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero]
    nlinarith [sq_nonneg (3 / 4 - t)]
  have h₃ : dist triangleB paperF = 1 / 2 := by
    apply dist_of_sq (by norm_num)
    · exact dist_pt _ _ _ _
    · nlinarith [sqrt3_sq]
  have h₄ := dist_triangle triangleA (!₂[t, 0] : E) triangleB
  rw [dist_AB] at h₄
  have hs : Real.sqrt 3 < 2 := by
    have := sqrt3_sq
    have := Real.sqrt_nonneg 3
    nlinarith
  linarith

/-- Instantiate causal runs for any family of triangle-boundary exits whose
distance from the centroid has a common positive lower bound. -/
theorem triangle_boundary_runs {ι : Type} (v : ι → E) (ρ : ℝ)
    (hρ : 0 < ρ) (hexit : ∀ a, TriangleExit (v a))
    (hfar : ∀ a, ρ ≤ dist triangleCentroid (v a))
    (A : MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.Algo)
    (hsol : ∀ w, MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.admits A w →
      MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.Solves A w) :
    ∃ V : VertexRuns ι A.val.k,
      V.v = v ∧ V.ρ = ρ ∧ V.T = A.val.T ∧ V.c = triangleCentroid := by
  open MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose MobilityMatters.Assemble.Search.Assumptions MobilityMatters.Survey.EvacuationRows.Polygons in
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := A.property
  let inst : ι → SearchInstance := fun a =>
    polyInstance .triangle A.val.k triangleCentroid (v a)
  have hwf : ∀ a, WellFormed MobilityMatters.Survey.Evacuation.Models.parts_triangle_two_f2f
      (inst a) := fun a =>
    polyInstance_wf (P := MobilityMatters.Survey.Evacuation.Models.parts_triangle_two_f2f)
      (Or.inl rfl) rfl hk (by first | exact hk | (change _ = _ at hk; omega)) ⟨hexit a, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
      (fun h => nomatch h)
  have hreach : ∀ a i, ∃ t, 0 ≤ t ∧ t ≤ A.val.T ∧
      A.val.γ (inst a) A.val.coins i t = v a := by
    intro a i
    have h : ∀ i : Fin A.val.k, i.val ∉ (inst a).faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T ∧
          ∃ e ∈ (inst a).exits, A.val.γ (inst a) A.val.coins i t = e :=
      hsol ⟨inst a, hwf a⟩ rfl
    obtain ⟨t, ht0, htT, e, he, het⟩ := h i (by simp [inst, polyInstance, instanceOf])
    have : e = v a := by simpa [inst, polyInstance] using he
    exact ⟨t, ht0, htT, het.trans this⟩
  refine ⟨⟨v, triangleCentroid, ρ, A.val.T, fun a => A.val.γ (inst a) A.val.coins,
    fun a i => hspeed _ (hwf a) i, fun a i => hstart _ (hwf a) _ i, hfar, hρ,
    fun a b => F2FCausal.of_sameRun fun i s hne =>
      hcomm _ _ (hwf a) (hwf b) (polyInstance_sameShape _ _ _ _ _) A.val.coins i s hne,
    hreach, ?_⟩, rfl, rfl, rfl, rfl⟩
  rw [hk]
  decide

/-- Conditional bridge to the generated row. The premise is the still
unproved geometric and causal case analysis over all boundary exits; this
theorem does not assert that premise. -/
theorem triangle_two_row_of_boundary_lower
    (hgeometry : ∀ {k : ℕ} (V : VertexRuns {p : E // TriangleExit p} k),
      k = 2 → V.v = (fun p => p.val) → V.c = triangleCentroid →
        1 + 2 / Real.sqrt 3 ≤ V.T) :
    Claims.evacuation.obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0
        MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f
        MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f_assumptions := by
  open MobilityMatters.Assemble.Search MobilityMatters.Formalization
    MobilityMatters.Survey.EvacuationRows.Polygons in
  change RNeeds MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f
    (1 + 2 / Real.sqrt 3)
  refine RNeeds.of_attained ?_
  intro A hsol
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp triangleCentroid_mem_interior)
  have hfar : ∀ a : {p : E // TriangleExit p}, ρ ≤ dist triangleCentroid a.val := by
    intro a
    by_contra h
    have hlt : dist a.val triangleCentroid < ρ := by rw [dist_comm]; linarith
    have hin : a.val ∈ interior unitTriangle :=
      interior_maximal hball Metric.isOpen_ball (Metric.mem_ball.mpr hlt)
    exact (Set.disjoint_left.mp disjoint_interior_frontier) hin a.property
  obtain ⟨V, hv, -, hT, hc⟩ := triangle_boundary_runs (fun p : {p : E // TriangleExit p} => p.val)
    ρ hρ (fun p => p.property) hfar A hsol
  let w : MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.World :=
    ⟨polyInstance .triangle A.val.k triangleCentroid triangleA,
      polyInstance_wf (P := MobilityMatters.Survey.Evacuation.Models.parts_triangle_two_f2f)
        (Or.inl rfl) rfl A.property.1
        (show 1 ≤ A.val.k by have h : A.val.k = 2 := A.property.1; omega)
        ⟨triangleVertex_mem_frontier.1, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
        (fun h => nomatch h)⟩
  refine ⟨w, ?_⟩
  change 1 + 2 / Real.sqrt 3 ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const, ← hT]
  exact hgeometry V A.property.1 hv hc

/-- A triangle perimeter tour is a solver in the very same two-robot model. -/
theorem triangle_two_tour :
    ∃ A : MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.Algo,
      (∀ w, MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.admits A w →
        MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.Solves A w) := by
  open MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose MobilityMatters.Assemble.Search.Assumptions MobilityMatters.Survey.EvacuationRows.Polygons in
  exact ⟨⟨polyTour 2 triLegs 4, polyTour_admissible
    (P := MobilityMatters.Survey.Evacuation.Models.parts_triangle_two_f2f) rfl
    (show 2 = 2 from rfl) triLegs 4 convex_unitTriangle triLegs_mem (tri_facts rfl) rfl (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩,
    fun w _ => polyTour_solves_all
      (P := MobilityMatters.Survey.Evacuation.Models.parts_triangle_two_f2f)
      rfl rfl rfl rfl (show 2 = 2 from rfl) convex_unitTriangle
      triLegs_mem (tri_facts rfl) (tri_cover rfl) rfl (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree w⟩

/-- Cost zero is represented by an admitted strategy and world in the target
model.  This idle strategy is not claimed to solve evacuation. -/
theorem triangle_two_smaller_cost :
    ∃ A : MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.Algo,
      ∃ w, MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.admits A w ∧
        MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.cost A w = 0 := by
  open MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose MobilityMatters.Assemble.Search.Assumptions MobilityMatters.Survey.EvacuationRows.Polygons in
  let A : MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.Algo :=
    ⟨idleStrategy 2, idleStrategy_admissible MobilityMatters.Survey.Evacuation.Models.parts_triangle_two_f2f (show 2 = 2 from rfl) rfl
        (Or.inl rfl) triangle_startIn (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩
  let w : MobilityMatters.Survey.Evacuation.Models.model_triangle_two_f2f.World :=
    ⟨polyInstance .triangle 2 triangleCentroid triangleA,
      polyInstance_wf (P := MobilityMatters.Survey.Evacuation.Models.parts_triangle_two_f2f)
        (Or.inl rfl) rfl rfl (by norm_num)
        ⟨triangleVertex_mem_frontier.1, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
      (fun h => nomatch h)⟩
  refine ⟨A, w, rfl, ?_⟩
  change (idleStrategy 2).dist.expect (fun _ => (idleStrategy 2).T) = 0
  rw [SearchDistribution.expect_const]
  rfl

end MobilityMatters.Survey.EvacuationRows.TriangleTwoLower
