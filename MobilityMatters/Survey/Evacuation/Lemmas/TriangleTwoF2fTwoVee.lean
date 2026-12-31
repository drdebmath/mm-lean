module

public import MobilityMatters.Survey.Evacuation.Lemmas.TriangleTwoF2fPursuit
public import MobilityMatters.Techniques.Trajectories.Polyline
public import MobilityMatters.Techniques.Trajectories.TriangleFrontier

@[expose] public section

/-!
# Two face-to-face robots in the equilateral triangle: a two-detour meeting plan

Hub task #439, subtask: the certificate. A variant of the Equal-Travel with Detours algorithm of
[Chuangpishit2020Triangles] §3.2.2 (Thm 3.3, 3.4, PDF pp. 13-15) with two V-shaped detours per
robot; numerically its worst case is about 2.310 (< 2.3367).
-/

namespace MobilityMatters.Survey.Evacuation.TriangleTwoF2f

/-- A point of the plane by its coordinates. -/
noncomputable def tvPt (x y : ℝ) : TriPoint := !₂[x, y]

/-- The first coordinate of `tvPt x y` is `x`: the constructor reads back its first argument. -/
theorem tvPt_zero (x y : ℝ) : tvPt x y 0 = x := rfl
/-- The second coordinate of `tvPt x y` is `y`: the constructor reads back its second argument. -/
theorem tvPt_one (x y : ℝ) : tvPt x y 1 = y := rfl

/-- Every point `p` is the `tvPt` of its two coordinates, so `tvPt` and coordinate extraction are inverse to each other. -/
theorem tvPt_eta (p : TriPoint) : p = tvPt (p 0) (p 1) := by
  ext i; fin_cases i <;> rfl

/-- Congruence for `tvPt`: if the first coordinates agree (`h1`) and the second coordinates agree (`h2`), the two points are equal. -/
theorem tvPt_congr {a b c d : ℝ} (h1 : a = c) (h2 : b = d) : tvPt a b = tvPt c d := by
  rw [h1, h2]

/-- Affine interpolation between `tvPt a b` and `tvPt c d` is coordinatewise linear interpolation: at parameter `θ` the point is `tvPt (a + θ * (c - a)) (b + θ * (d - b))`, with no restriction on `θ`. -/
theorem tvPt_lineMap (a b c d θ : ℝ) :
    AffineMap.lineMap (tvPt a b) (tvPt c d) θ = tvPt (a + θ * (c - a)) (b + θ * (d - b)) := by
  ext i; fin_cases i <;> simp [tvPt, AffineMap.lineMap_apply_module] <;> ring

/-- The Euclidean distance between `tvPt a b` and `tvPt c d` is the usual square root of the sum of the squared coordinate differences. -/
theorem tvPt_dist (a b c d : ℝ) :
    dist (tvPt a b) (tvPt c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [tvPt, Real.dist_eq, sq_abs]

/-- A bound on the squared coordinate difference gives a distance bound: given `hr : 0 ≤ r` and `h` saying the squared difference between `tvPt a b` and `tvPt c d` is at most `r ^ 2`, the distance itself is at most `r`. -/
theorem tvPt_dist_le {a b c d r : ℝ} (hr : 0 ≤ r) (h : (a - c) ^ 2 + (b - d) ^ 2 ≤ r ^ 2) :
    dist (tvPt a b) (tvPt c d) ≤ r := by
  rw [tvPt_dist]
  exact Real.sqrt_le_iff.mpr ⟨hr, h⟩

/-- The mirror `x ↦ 1 - x` of the triangle. -/
noncomputable def tvMir (p : TriPoint) : TriPoint := tvPt (1 - p 0) (p 1)

/-- Mirroring a point given by coordinates reflects only the first coordinate: `tvMir (tvPt x y)` is `tvPt (1 - x) y`, with the second coordinate unchanged. -/
theorem tvMir_pt (x y : ℝ) : tvMir (tvPt x y) = tvPt (1 - x) y := rfl

/-- Mirroring is an involution: mirroring `p` twice returns `p`, since reflecting `x ↦ 1 - x` twice is the identity. -/
theorem tvMir_mir (p : TriPoint) : tvMir (tvMir p) = p := by
  conv_rhs => rw [tvPt_eta p]
  unfold tvMir; rw [tvPt_zero, tvPt_one]; congr 1; ring

/-- Mirroring preserves distance: the distance between the mirrors of `p` and `q` equals the distance between `p` and `q` (reflecting the first coordinate does not change coordinate differences up to sign). -/
theorem tvMir_dist (p q : TriPoint) : dist (tvMir p) (tvMir q) = dist p q := by
  rw [tvPt_eta p, tvPt_eta q, tvMir_pt, tvMir_pt, tvPt_dist, tvPt_dist]
  congr 1; ring

/-- The unit triangle is invariant under mirroring: if `p` lies in `Search.unitTriangle` (hypothesis `hp`), so does its mirror `tvMir p`. -/
theorem tvMir_mem {p : TriPoint} (hp : p ∈ Search.unitTriangle) : tvMir p ∈ Search.unitTriangle := by
  have h0 := EvacuationPolygons.unitTriangle_subset_above p hp
  have h1 := EvacuationPolygons.unitTriangle_subset_left p hp
  have h2 := EvacuationPolygons.unitTriangle_subset_right p hp
  refine EvacuationPolygons.mem_unitTriangle_of_halfplanes ?_ ?_ ?_ <;>
    simp only [tvMir, tvPt_zero, tvPt_one]
  · exact h0
  · exact h2
  · rw [sub_sub_cancel]; exact h1

/-- `Real.sqrt 3 * Real.sqrt 3 = 3`, using nonnegativity of `3` for the square-root self-multiplication identity. -/
theorem tv_s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
/-- A rational lower bound for `Real.sqrt 3`: `1.7320508 < Real.sqrt 3`, proved by squaring, using `Real.lt_sqrt`. -/
theorem tv_s3_lo : (17320508 : ℝ) / 10000000 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
/-- A rational upper bound for `Real.sqrt 3`: `Real.sqrt 3 < 1.7320509`, proved by squaring, using `Real.sqrt_lt'`. -/
theorem tv_s3_hi : Real.sqrt 3 < (17320509 : ℝ) / 10000000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The waypoints of robot `0` (robot `1` walks their mirror images): the centroid `O`. -/
noncomputable def tvO : TriPoint := tvPt (1/2) (Real.sqrt 3 / 6)
/-- The midpoint `M` of the base `AB` of the unit triangle, at coordinates `(1/2, 0)`: robot `0`'s first waypoint after the centroid `tvO`. -/
noncomputable def tvM : TriPoint := tvPt (1/2) 0
/-- The vertex `A` of the unit triangle, at coordinates `(0, 0)`: robot `0`'s second waypoint. -/
noncomputable def tvA : TriPoint := tvPt 0 0
/-- The waypoint `Q` on the side `AC`, at `(5/16, (5/16) * Real.sqrt 3)`, i.e. at fraction `5/8` from `A` towards `C`: robot `0` goes from `A` to `Q` and later returns to `Q` from `R`. -/
noncomputable def tvQ : TriPoint := tvPt (5/16) (5/16 * Real.sqrt 3)
/-- The detour waypoint `R` at `(169/400, (21/80) * Real.sqrt 3)`, near `Q`: robot `0` makes the first V-shaped detour `Q -> R -> Q`. -/
noncomputable def tvR : TriPoint := tvPt (169/400) (21/80 * Real.sqrt 3)
/-- The waypoint `Q2` on the side `AC`, at `(7/16, (7/16) * Real.sqrt 3)`, i.e. at fraction `7/8` from `A` towards `C`: robot `0` goes from `Q` to `Q2` and later returns to `Q2` from `R2`. -/
noncomputable def tvQ2 : TriPoint := tvPt (7/16) (7/16 * Real.sqrt 3)
/-- The detour waypoint `R2` at `(19/40, (67/160) * Real.sqrt 3)`, near `Q2`: robot `0` makes the second V-shaped detour `Q2 -> R2 -> Q2`. -/
noncomputable def tvR2 : TriPoint := tvPt (19/40) (67/160 * Real.sqrt 3)
/-- The vertex `C` of the unit triangle, at `(1/2, (1/2) * Real.sqrt 3)`: robot `0`'s final waypoint, reached from `Q2`. -/
noncomputable def tvC : TriPoint := tvPt (1/2) (1/2 * Real.sqrt 3)

/-- The legs of robot `0` with their rational time budgets. -/
noncomputable def tvLegs : List (TriPoint × ℝ) :=
  [(tvM, 2887/10000), (tvA, 1/2), (tvQ, 5/8), (tvR, 7/50), (tvQ, 7/50), (tvQ2, 1/4),
    (tvR2, 497/10000), (tvQ2, 497/10000), (tvC, 1/8)]

/-- Robot `0`'s base trajectory at time `t`: the polyline `EvacuationRows.Polyline.poly tvO tvLegs t` starting at the centroid `tvO` and following the waypoint-and-budget legs `tvLegs`. -/
noncomputable def tvBase0 (t : ℝ) : TriPoint := EvacuationRows.Polyline.poly tvO tvLegs t

/-- The two robots' base trajectories at time `t`: robot `0` (index `0`) walks `tvBase0 t`, and every other index walks the mirror image `tvMir (tvBase0 t)`, so robot `1` traces the mirror of robot `0`'s plan. -/
noncomputable def tvBase (i : Fin 2) (t : ℝ) : TriPoint :=
  if i = 0 then tvBase0 t else tvMir (tvBase0 t)

/-- Legality of `tvLegs` from `tvO`: each leg's rational time budget is at least the Euclidean distance between its successive waypoints (starting at `tvO`), so the polyline `tvBase0` never moves faster than speed `1`. Uses the rational bounds `tv_s3_lo` and `tv_s3_hi` for `Real.sqrt 3`. -/
theorem tvLegs_legal : EvacuationRows.Polyline.Legal tvO tvLegs := by
  have h := tv_s3; have hl := tv_s3_lo; have hh := tv_s3_hi
  refine ⟨by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_,
    by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, trivial⟩ <;>
  · simp only [tvO, tvM, tvA, tvQ, tvR, tvQ2, tvR2, tvC]
    apply tvPt_dist_le (by norm_num)
    nlinarith

/-- Every first component `x.1` of a leg `x ∈ tvLegs` lies in `Search.unitTriangle`. This checks each waypoint of `tvLegs` — `tvM`, `tvA`, `tvQ`, `tvR` and `tvQ2`, `tvR2`, `tvC` — against the half-planes defining the unit triangle. -/
theorem tvLegs_mem : ∀ x ∈ tvLegs, x.1 ∈ Search.unitTriangle := by
  have h := tv_s3; have hl := tv_s3_lo; have hh := tv_s3_hi
  intro x hx
  simp only [tvLegs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [tvM, tvA, tvQ, tvR, tvQ2, tvR2, tvC]
    apply EvacuationPolygons.mem_unitTriangle_of_halfplanes <;>
      simp only [tvPt_zero, tvPt_one] <;> nlinarith

/-- The starting point `tvO` of `tvBase0` lies in `Search.unitTriangle`: `tvO` is the centroid `EvacuationPolygons.triangleCentroid`. -/
theorem tvO_mem : tvO ∈ Search.unitTriangle := by
  have : tvO = EvacuationPolygons.triangleCentroid := rfl
  rw [this]; exact EvacuationPolygons.triangleCentroid_mem_unitTriangle

/-- Once the first leg `(q, d)` of a polyline from `p` has been traversed, the position at time `d + t` is the position of the remaining polyline from `q` at time `t`. The hypotheses are `hd : 0 < d` (the first leg has positive duration), `hrest : EvacuationRows.Polyline.Legal q rest` (the remaining legs are legal from `q`), and `ht : 0 ≤ t`. -/
theorem poly_after {p q : TriPoint} {d t : ℝ} {rest : List (TriPoint × ℝ)} (hd : 0 < d)
    (hrest : EvacuationRows.Polyline.Legal q rest) (ht : 0 ≤ t) :
    EvacuationRows.Polyline.poly p ((q, d) :: rest) (d + t) =
      EvacuationRows.Polyline.poly q rest t :=
  EvacuationRows.Polyline.poly_hits_tail hd hrest ht rfl

/-- During the first leg `(q, d)` of a polyline from `p`, at time `f * d` the polyline is at the affine interpolation `AffineMap.lineMap p q f` between `p` and `q`. The hypotheses are `hd : 0 < d`, `h0 : 0 ≤ f` and `h1 : f ≤ 1`, so `f` is a fraction along the leg; the remaining legs `rest` do not affect the position yet. -/
theorem poly_at {p q : TriPoint} {d f : ℝ} {rest : List (TriPoint × ℝ)} (hd : 0 < d)
    (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    EvacuationRows.Polyline.poly p ((q, d) :: rest) (f * d) = AffineMap.lineMap p q f := by
  have had : f * d ≤ d := by nlinarith
  simp only [EvacuationRows.Polyline.poly, ite_eq_left had, EvacuationRows.Polyline.legPos]
  rw [mul_div_assoc, div_self hd.ne', mul_one, EvacuationRows.Polyline.clampUnit_of_mem h0 h1]


/-- Robot `0`’s leg from `tvM` to `tvA` (the second entry of `tvLegs`, with time budget `1/2`): at time `2887/10000 + f * (1/2)`, for `h0 : 0 ≤ f` and `h1 : f ≤ 1`, `tvBase0` is at `AffineMap.lineMap tvM tvA f`. -/
theorem tvBase0_leg1 {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    tvBase0 (2887/10000 + f * (1/2)) = AffineMap.lineMap tvM tvA f := by
  have hL := tvLegs_legal
  unfold tvBase0 tvLegs at *
  rw [poly_after (by norm_num) hL.2.2 (by positivity), poly_at (by norm_num) h0 h1]

/-- Robot `0`’s leg from `tvA` to `tvQ` (the third entry of `tvLegs`, with time budget `5/8`): at time `7887/10000 + f * (5/8)`, for `h0 : 0 ≤ f` and `h1 : f ≤ 1`, `tvBase0` is at `AffineMap.lineMap tvA tvQ f`. -/
theorem tvBase0_leg2 {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    tvBase0 (7887/10000 + f * (5/8)) = AffineMap.lineMap tvA tvQ f := by
  have hL := tvLegs_legal
  unfold tvBase0 tvLegs at *
  rw [show (7887/10000 : ℝ) + f * (5/8) = 2887/10000 + (1/2 + f * (5/8)) by ring,
    poly_after (by norm_num) hL.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2 (by positivity), poly_at (by norm_num) h0 h1]

/-- Robot `0`’s return leg from `tvR` to `tvQ` (the fifth entry of `tvLegs`, with time budget `7/50`): at time `15537/10000 + f * (7/50)`, for `h0 : 0 ≤ f` and `h1 : f ≤ 1`, `tvBase0` is at `AffineMap.lineMap tvR tvQ f`. -/
theorem tvBase0_leg4 {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    tvBase0 (15537/10000 + f * (7/50)) = AffineMap.lineMap tvR tvQ f := by
  have hL := tvLegs_legal
  unfold tvBase0 tvLegs at *
  rw [show (15537/10000 : ℝ) + f * (7/50) =
      2887/10000 + (1/2 + (5/8 + (7/50 + f * (7/50)))) by ring,
    poly_after (by norm_num) hL.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2 (by positivity), poly_at (by norm_num) h0 h1]

/-- Robot `0`’s leg from `tvQ` to `tvQ2` (the sixth entry of `tvLegs`, with time budget `1/4`): at time `16937/10000 + f * (1/4)`, for `h0 : 0 ≤ f` and `h1 : f ≤ 1`, `tvBase0` is at `AffineMap.lineMap tvQ tvQ2 f`. -/
theorem tvBase0_leg5 {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    tvBase0 (16937/10000 + f * (1/4)) = AffineMap.lineMap tvQ tvQ2 f := by
  have hL := tvLegs_legal
  unfold tvBase0 tvLegs at *
  rw [show (16937/10000 : ℝ) + f * (1/4) =
      2887/10000 + (1/2 + (5/8 + (7/50 + (7/50 + f * (1/4))))) by ring,
    poly_after (by norm_num) hL.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2.2.2 (by positivity), poly_at (by norm_num) h0 h1]

/-- Robot `0`’s return leg from `tvR2` to `tvQ2` (the eighth entry of `tvLegs`, with time budget `497/10000`): at time `19934/10000 + f * (497/10000)`, for `h0 : 0 ≤ f` and `h1 : f ≤ 1`, `tvBase0` is at `AffineMap.lineMap tvR2 tvQ2 f`. -/
theorem tvBase0_leg7 {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    tvBase0 (19934/10000 + f * (497/10000)) = AffineMap.lineMap tvR2 tvQ2 f := by
  have hL := tvLegs_legal
  unfold tvBase0 tvLegs at *
  rw [show (19934/10000 : ℝ) + f * (497/10000) =
      2887/10000 + (1/2 + (5/8 + (7/50 + (7/50 + (1/4 + (497/10000 + f * (497/10000))))))) by ring,
    poly_after (by norm_num) hL.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by positivity),
    poly_at (by norm_num) h0 h1]

/-- Robot `0`’s final leg from `tvQ2` to `tvC` (the ninth entry of `tvLegs`, with time budget `1/8`): at time `20431/10000 + f * (1/8)`, for `h0 : 0 ≤ f` and `h1 : f ≤ 1`, `tvBase0` is at `AffineMap.lineMap tvQ2 tvC f`. -/
theorem tvBase0_leg8 {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    tvBase0 (20431/10000 + f * (1/8)) = AffineMap.lineMap tvQ2 tvC f := by
  have hL := tvLegs_legal
  unfold tvBase0 tvLegs at *
  rw [show (20431/10000 : ℝ) + f * (1/8) =
      2887/10000 + (1/2 + (5/8 + (7/50 + (7/50 + (1/4 + (497/10000 + (497/10000 +
        f * (1/8)))))))) by ring,
    poly_after (by norm_num) hL.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by positivity),
    poly_after (by norm_num) hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by positivity),
    poly_at (by norm_num) h0 h1]

/-- Convexity of the distance along a segment against an affine bound. -/
theorem tv_conv {a b X : TriPoint} {f1 f2 f α β : ℝ} (h1 : f1 ≤ f) (h2 : f ≤ f2)
    (h12 : f1 < f2) (e1 : dist (AffineMap.lineMap a b f1) X ≤ α + β * f1)
    (e2 : dist (AffineMap.lineMap a b f2) X ≤ α + β * f2) :
    dist (AffineMap.lineMap a b f) X ≤ α + β * f := by
  have hd : 0 < f2 - f1 := by linarith
  set θ := (f - f1) / (f2 - f1) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hd]; linarith
  have hf : f = (1 - θ) * f1 + θ * f2 := by rw [hθ]; field_simp; ring
  have heq : AffineMap.lineMap a b f =
      (1 - θ) • AffineMap.lineMap a b f1 + θ • AffineMap.lineMap a b f2 := by
    rw [tvPt_eta a, tvPt_eta b]
    simp only [tvPt_lineMap]
    ext i; fin_cases i <;> simp [tvPt] <;> rw [hf] <;> ring
  rw [heq]
  have hc := (convexOn_dist X (convex_univ (𝕜 := ℝ) (E := TriPoint))).2 (Set.mem_univ
    (AffineMap.lineMap a b f1)) (Set.mem_univ (AffineMap.lineMap a b f2))
    (by linarith : (0:ℝ) ≤ 1 - θ) hθ0 (by ring)
  calc _ ≤ (1 - θ) * dist (AffineMap.lineMap a b f1) X + θ * dist (AffineMap.lineMap a b f2) X := hc
    _ ≤ (1 - θ) * (α + β * f1) + θ * (α + β * f2) := by
        have := mul_le_mul_of_nonneg_left e1 (by linarith : (0:ℝ) ≤ 1 - θ)
        have := mul_le_mul_of_nonneg_left e2 hθ0
        linarith
    _ = α + β * f := by rw [hf]; ring

/-- The exit `p` is found by robot `0` at `s` and robot `1` is met at `m` in time. -/
def TvGood (p : TriPoint) : Prop :=
  ∃ s m : ℝ, 0 ≤ s ∧ tvBase0 s = p ∧ dist p (tvMir (tvBase0 m)) ≤ m - s ∧
    m + dist p (tvMir (tvBase0 m)) ≤ 23367 / 10000

/-- One piece: constant meeting time `m`, the four checks at the endpoints. -/
theorem tv_piece {a b : TriPoint} {t0 d m f1 f2 f : ℝ} (h1 : f1 ≤ f) (h2 : f ≤ f2)
    (h12 : f1 < f2) (ht0 : 0 ≤ t0) (hd : 0 ≤ d) (hf1 : 0 ≤ f1)
    (hpos : tvBase0 (t0 + f * d) = AffineMap.lineMap a b f)
    (e1 : dist (AffineMap.lineMap a b f1) (tvMir (tvBase0 m)) ≤ m - (t0 + f1 * d))
    (e2 : dist (AffineMap.lineMap a b f2) (tvMir (tvBase0 m)) ≤ m - (t0 + f2 * d))
    (g1 : dist (AffineMap.lineMap a b f1) (tvMir (tvBase0 m)) ≤ 23367/10000 - m)
    (g2 : dist (AffineMap.lineMap a b f2) (tvMir (tvBase0 m)) ≤ 23367/10000 - m) :
    TvGood (AffineMap.lineMap a b f) := by
  refine ⟨t0 + f * d, m, ?_, hpos, ?_, ?_⟩
  · have : 0 ≤ f * d := mul_nonneg (by linarith) hd
    linarith
  · have := tv_conv (a := a) (b := b) (X := tvMir (tvBase0 m)) (α := m - t0) (β := -d) h1 h2 h12 (by linarith) (by linarith)
    linarith
  · have := tv_conv (a := a) (b := b) (X := tvMir (tvBase0 m)) (α := 23367/10000 - m) (β := 0) h1 h2 h12 (by linarith) (by linarith)
    linarith

/-- Every point on the segment from `tvM` to `tvA` is a good exit: for `h1 : 0 ≤ f` and `h2 : f ≤ 1`, `TvGood (AffineMap.lineMap tvM tvA f)` holds. -/
theorem tv_piece1 {f : ℝ} (h1 : 0 ≤ f) (h2 : f ≤ 1) :
    TvGood (AffineMap.lineMap tvM tvA f) := by
  have hX : tvBase0 (15541/10000) = AffineMap.lineMap tvR tvQ ((1/350 : ℝ)) := by
    rw [show (15541/10000 : ℝ) = 15537/10000 + 1/350 * (7/50) by norm_num]
    exact tvBase0_leg4 (by norm_num) (by norm_num)
  have h3 := tv_s3; have hl := tv_s3_lo; have hh := tv_s3_hi
  refine tv_piece (t0 := 2887/10000) (d := 1/2) (m := 15541/10000) (f1 := 0) (f2 := 1) h1 h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tvBase0_leg1 (by linarith) (by linarith)) ?_ ?_ ?_ ?_ <;>
  · rw [hX]; simp only [tvM, tvA, tvQ, tvR, tvPt_lineMap, tvMir_pt]
    apply tvPt_dist_le (by norm_num)
    nlinarith

/-- The initial part of the segment from `tvA` to `tvQ` consists of good exits: for `h1 : 0 ≤ f` and `h2 : f ≤ 21/50`, `TvGood (AffineMap.lineMap tvA tvQ f)` holds. -/
theorem tv_piece2a {f : ℝ} (h1 : 0 ≤ f) (h2 : f ≤ 21/50) :
    TvGood (AffineMap.lineMap tvA tvQ f) := by
  have hX : tvBase0 (15766/10000) = AffineMap.lineMap tvR tvQ ((229/1400 : ℝ)) := by
    rw [show (15766/10000 : ℝ) = 15537/10000 + 229/1400 * (7/50) by norm_num]
    exact tvBase0_leg4 (by norm_num) (by norm_num)
  have h3 := tv_s3; have hl := tv_s3_lo; have hh := tv_s3_hi
  refine tv_piece (t0 := 7887/10000) (d := 5/8) (m := 15766/10000) (f1 := 0) (f2 := 21/50) h1 h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tvBase0_leg2 (by linarith) (by linarith)) ?_ ?_ ?_ ?_ <;>
  · rw [hX]; simp only [tvA, tvQ, tvR, tvPt_lineMap, tvMir_pt]
    apply tvPt_dist_le (by norm_num)
    nlinarith

theorem tv_piece2b {f : ℝ} (h1 : 21/50 ≤ f) (h2 : f ≤ 47/100) :
    TvGood (AffineMap.lineMap tvA tvQ f) := by
  have hX : tvBase0 (16962/10000) = AffineMap.lineMap tvQ tvQ2 ((1/100 : ℝ)) := by
    rw [show (16962/10000 : ℝ) = 16937/10000 + 1/100 * (1/4) by norm_num]
    exact tvBase0_leg5 (by norm_num) (by norm_num)
  have h3 := tv_s3; have hl := tv_s3_lo; have hh := tv_s3_hi
  refine tv_piece (t0 := 7887/10000) (d := 5/8) (m := 16962/10000) (f1 := 21/50) (f2 := 47/100) h1 h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tvBase0_leg2 (by linarith) (by linarith)) ?_ ?_ ?_ ?_ <;>
  · rw [hX]; simp only [tvA, tvQ, tvQ2, tvPt_lineMap, tvMir_pt]
    apply tvPt_dist_le (by norm_num)
    nlinarith

theorem tv_piece2c {f : ℝ} (h1 : 47/100 ≤ f) (h2 : f ≤ 73/100) :
    TvGood (AffineMap.lineMap tvA tvQ f) := by
  have hX : tvBase0 (17233/10000) = AffineMap.lineMap tvQ tvQ2 ((74/625 : ℝ)) := by
    rw [show (17233/10000 : ℝ) = 16937/10000 + 74/625 * (1/4) by norm_num]
    exact tvBase0_leg5 (by norm_num) (by norm_num)
  have h3 := tv_s3; have hl := tv_s3_lo; have hh := tv_s3_hi
  refine tv_piece (t0 := 7887/10000) (d := 5/8) (m := 17233/10000) (f1 := 47/100) (f2 := 73/100) h1 h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tvBase0_leg2 (by linarith) (by linarith)) ?_ ?_ ?_ ?_ <;>
  · rw [hX]; simp only [tvA, tvQ, tvQ2, tvPt_lineMap, tvMir_pt]
    apply tvPt_dist_le (by norm_num)
    nlinarith

theorem tv_piece2d {f : ℝ} (h1 : 73/100 ≤ f) (h2 : f ≤ 1) :
    TvGood (AffineMap.lineMap tvA tvQ f) := by
  have hX : tvBase0 (18063/10000) = AffineMap.lineMap tvQ tvQ2 ((563/1250 : ℝ)) := by
    rw [show (18063/10000 : ℝ) = 16937/10000 + 563/1250 * (1/4) by norm_num]
    exact tvBase0_leg5 (by norm_num) (by norm_num)
  have h3 := tv_s3; have hl := tv_s3_lo; have hh := tv_s3_hi
  refine tv_piece (t0 := 7887/10000) (d := 5/8) (m := 18063/10000) (f1 := 73/100) (f2 := 1) h1 h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tvBase0_leg2 (by linarith) (by linarith)) ?_ ?_ ?_ ?_ <;>
  · rw [hX]; simp only [tvA, tvQ, tvQ2, tvPt_lineMap, tvMir_pt]
    apply tvPt_dist_le (by norm_num)
    nlinarith

theorem tv_piece5a {f : ℝ} (h1 : 0 ≤ f) (h2 : f ≤ 63/100) :
    TvGood (AffineMap.lineMap tvQ tvQ2 f) := by
  have hX : tvBase0 (20235/10000) = AffineMap.lineMap tvR2 tvQ2 ((43/71 : ℝ)) := by
    rw [show (20235/10000 : ℝ) = 19934/10000 + 43/71 * (497/10000) by norm_num]
    exact tvBase0_leg7 (by norm_num) (by norm_num)
  have h3 := tv_s3; have hl := tv_s3_lo; have hh := tv_s3_hi
  refine tv_piece (t0 := 16937/10000) (d := 1/4) (m := 20235/10000) (f1 := 0) (f2 := 63/100) h1 h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tvBase0_leg5 (by linarith) (by linarith)) ?_ ?_ ?_ ?_ <;>
  · rw [hX]; simp only [tvQ, tvQ2, tvR2, tvPt_lineMap, tvMir_pt]
    apply tvPt_dist_le (by norm_num)
    nlinarith

theorem tv_piece5b {f : ℝ} (h1 : 63/100 ≤ f) (h2 : f ≤ 1) :
    TvGood (AffineMap.lineMap tvQ tvQ2 f) := by
  have hX : tvBase0 (20983/10000) = AffineMap.lineMap tvQ2 tvC ((276/625 : ℝ)) := by
    rw [show (20983/10000 : ℝ) = 20431/10000 + 276/625 * (1/8) by norm_num]
    exact tvBase0_leg8 (by norm_num) (by norm_num)
  have h3 := tv_s3; have hl := tv_s3_lo; have hh := tv_s3_hi
  refine tv_piece (t0 := 16937/10000) (d := 1/4) (m := 20983/10000) (f1 := 63/100) (f2 := 1) h1 h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tvBase0_leg5 (by linarith) (by linarith)) ?_ ?_ ?_ ?_ <;>
  · rw [hX]; simp only [tvQ, tvQ2, tvC, tvPt_lineMap, tvMir_pt]
    apply tvPt_dist_le (by norm_num)
    nlinarith

theorem tv_piece8 {f : ℝ} (h1 : 0 ≤ f) (h2 : f ≤ 1) :
    TvGood (AffineMap.lineMap tvQ2 tvC f) := by
  have hX : tvBase0 (21681/10000) = AffineMap.lineMap tvQ2 tvC ((1 : ℝ)) := by
    rw [show (21681/10000 : ℝ) = 20431/10000 + 1 * (1/8) by norm_num]
    exact tvBase0_leg8 (by norm_num) (by norm_num)
  have h3 := tv_s3; have hl := tv_s3_lo; have hh := tv_s3_hi
  refine tv_piece (t0 := 20431/10000) (d := 1/8) (m := 21681/10000) (f1 := 0) (f2 := 1) h1 h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tvBase0_leg8 (by linarith) (by linarith)) ?_ ?_ ?_ ?_ <;>
  · rw [hX]; simp only [tvQ2, tvC, tvPt_lineMap, tvMir_pt]
    apply tvPt_dist_le (by norm_num)
    nlinarith

/-- The exits of the half `[M, A]` of the side `AB`. -/
theorem tv_good_AB {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1/2) : TvGood (tvPt u 0) := by
  have e : tvPt u 0 = AffineMap.lineMap tvM tvA (1 - 2 * u) := by
    simp only [tvM, tvA, tvPt_lineMap]; apply tvPt_congr <;> ring
  rw [e]; exact tv_piece1 (by linarith) (by linarith)

/-- The exits of the side `AC`, at `v ∈ [0, 1]` from `A`. -/
theorem tv_good_CA {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    TvGood (tvPt (v/2) (v/2 * Real.sqrt 3)) := by
  rcases le_or_gt v (21/80) with ha | ha
  · rw [show tvPt (v/2) (v/2 * Real.sqrt 3) = AffineMap.lineMap tvA tvQ (8 * v / 5) by
      simp only [tvA, tvQ, tvPt_lineMap]; apply tvPt_congr <;> ring]
    exact tv_piece2a (by linarith) (by linarith)
  rcases le_or_gt v (47/160) with hb | hb
  · rw [show tvPt (v/2) (v/2 * Real.sqrt 3) = AffineMap.lineMap tvA tvQ (8 * v / 5) by
      simp only [tvA, tvQ, tvPt_lineMap]; apply tvPt_congr <;> ring]
    exact tv_piece2b (by linarith) (by linarith)
  rcases le_or_gt v (73/160) with hc | hc
  · rw [show tvPt (v/2) (v/2 * Real.sqrt 3) = AffineMap.lineMap tvA tvQ (8 * v / 5) by
      simp only [tvA, tvQ, tvPt_lineMap]; apply tvPt_congr <;> ring]
    exact tv_piece2c (by linarith) (by linarith)
  rcases le_or_gt v (5/8) with hd | hd
  · rw [show tvPt (v/2) (v/2 * Real.sqrt 3) = AffineMap.lineMap tvA tvQ (8 * v / 5) by
      simp only [tvA, tvQ, tvPt_lineMap]; apply tvPt_congr <;> ring]
    exact tv_piece2d (by linarith) (by linarith)
  rcases le_or_gt v (313/400) with he | he
  · rw [show tvPt (v/2) (v/2 * Real.sqrt 3) = AffineMap.lineMap tvQ tvQ2 (4 * v - 5/2) by
      simp only [tvQ, tvQ2, tvPt_lineMap]; apply tvPt_congr <;> ring]
    exact tv_piece5a (by linarith) (by linarith)
  rcases le_or_gt v (7/8) with hf | hf
  · rw [show tvPt (v/2) (v/2 * Real.sqrt 3) = AffineMap.lineMap tvQ tvQ2 (4 * v - 5/2) by
      simp only [tvQ, tvQ2, tvPt_lineMap]; apply tvPt_congr <;> ring]
    exact tv_piece5b (by linarith) (by linarith)
  · rw [show tvPt (v/2) (v/2 * Real.sqrt 3) = AffineMap.lineMap tvQ2 tvC (8 * v - 7) by
      simp only [tvQ2, tvC, tvPt_lineMap]; apply tvPt_congr <;> ring]
    exact tv_piece8 (by linarith) (by linarith)

theorem tvBase_zero (t : ℝ) : tvBase 0 t = tvBase0 t := rfl
theorem tvBase_one (t : ℝ) : tvBase 1 t = tvMir (tvBase0 t) := rfl

theorem tv_side0 {p : TriPoint} (h : TvGood p) :
    ∃ i j : Fin 2, i ≠ j ∧ ∃ s m : ℝ, 0 ≤ s ∧ tvBase i s = p ∧
      dist p (tvBase j m) ≤ m - s ∧ m + dist p (tvBase j m) ≤ 23367 / 10000 := by
  obtain ⟨s, m, hs, hp, hd, hT⟩ := h
  exact ⟨0, 1, by decide, s, m, hs, hp, hd, hT⟩

theorem tv_side1 {p : TriPoint} (h : TvGood (tvMir p)) :
    ∃ i j : Fin 2, i ≠ j ∧ ∃ s m : ℝ, 0 ≤ s ∧ tvBase i s = p ∧
      dist p (tvBase j m) ≤ m - s ∧ m + dist p (tvBase j m) ≤ 23367 / 10000 := by
  obtain ⟨s, m, hs, hp, hd, hT⟩ := h
  have e : dist p (tvBase 0 m) = dist (tvMir p) (tvMir (tvBase0 m)) := by
    rw [tvMir_dist, tvBase_zero]
  refine ⟨1, 0, by decide, s, m, hs, ?_, ?_, ?_⟩
  · rw [tvBase_one, hp, tvMir_mir]
  · rw [e]; exact hd
  · rw [e]; exact hT

/-- Every exit is picked up in time. -/
theorem tv_pickup (p : TriPoint) (hp : Search.TriangleExit p) :
    ∃ i j : Fin 2, i ≠ j ∧ ∃ s m : ℝ, 0 ≤ s ∧ tvBase i s = p ∧
      dist p (tvBase j m) ≤ m - s ∧ m + dist p (tvBase j m) ≤ 23367 / 10000 := by
  have hA : EvacuationPolygons.triangleA = tvPt 0 0 := rfl
  have hB : EvacuationPolygons.triangleB = tvPt 1 0 := rfl
  have hC : EvacuationPolygons.triangleC = tvPt (1/2) (Real.sqrt 3 / 2) := rfl
  rcases EvacuationRows.Polygons.triangle_frontier_edges hp with h | h | h <;>
    rw [segment_eq_image_lineMap] at h <;> obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := h <;>
    simp only [hA, hB, hC, tvPt_lineMap]
  · rcases le_or_gt t (1/2) with ht | ht
    · apply tv_side0
      rw [show tvPt (0 + t * (1 - 0)) (0 + t * (0 - 0)) = tvPt t 0 by
        apply tvPt_congr <;> ring]
      exact tv_good_AB ht0 ht
    · apply tv_side1
      rw [tvMir_pt, show tvPt (1 - (0 + t * (1 - 0))) (0 + t * (0 - 0)) = tvPt (1 - t) 0 by
        apply tvPt_congr <;> ring]
      exact tv_good_AB (by linarith) (by linarith)
  · apply tv_side1
    rw [tvMir_pt, show tvPt (1 - (1 + t * (1 / 2 - 1))) (0 + t * (Real.sqrt 3 / 2 - 0)) =
        tvPt (t/2) (t/2 * Real.sqrt 3) by apply tvPt_congr <;> ring]
    exact tv_good_CA ht0 ht1
  · apply tv_side0
    rw [show tvPt (1 / 2 + t * (0 - 1 / 2)) (Real.sqrt 3 / 2 + t * (0 - Real.sqrt 3 / 2)) =
        tvPt ((1 - t)/2) ((1 - t)/2 * Real.sqrt 3) by apply tvPt_congr <;> ring]
    exact tv_good_CA (by linarith) (by linarith)

/-- **The two-V plan** (status table of this file).

| source | Lean name | status |
|---|---|---|
| [Chuangpishit2020Triangles] Thm 3.4, upper bound 2.3367 (two face-to-face robots from the centroid) | `two_vee_plan` (a `TrianglePlan (23367/10000)`) | PROVED by a two-V variant, not the paper's own detour |

The bound is proved by **this two-V variant** of Equal-Travel with Detours, not by the paper's
algorithm: robot `1` walks `O → M → B → q → r → q → q₂ → r₂ → q₂ → C` with `z = 5/8`,
`λ = 21/25`, `z' = 7/8`, `μ = 3/20` (task #634), robot `0` its mirror image `x ↦ 1 - x`
(`tvMir`). The legs have the rational time budgets of `tvLegs` (at least their lengths), so the
end time is `2.1681`. The exits of robot `0`'s half of the boundary are cut into eight pieces
(`tv_piece1` … `tv_piece8`); on each, a constant meeting time `m` works because the distance to
the meeting point is convex along the piece (`tv_conv`), so the four endpoint inequalities,
squared, are checked exactly in `ℚ(√3)` with `1.7320508 < √3 < 1.7320509`. Robot `1`'s half
follows by the mirror symmetry (`tv_side1`). Worst case about `2.3098`. -/
noncomputable def tvPlan : TrianglePlan ((23367 : ℝ) / 10000) where
  base := tvBase
  start i := by
    have h0 : tvBase0 0 = EvacuationPolygons.triangleCentroid :=
      EvacuationRows.Polyline.poly_zero _ _ tvLegs_legal
    fin_cases i
    · exact h0
    · show tvMir (tvBase0 0) = _
      rw [h0]
      show tvMir (tvPt (1/2) (Real.sqrt 3 / 6)) = tvPt (1/2) (Real.sqrt 3 / 6)
      rw [tvMir_pt]; apply tvPt_congr <;> norm_num
  speed i := by
    intro s t _ hst
    have h := EvacuationRows.Polyline.poly_speed _ _ tvLegs_legal s t hst
    rw [one_mul]
    fin_cases i
    · exact h
    · show dist (tvMir (tvBase0 s)) (tvMir (tvBase0 t)) ≤ t - s
      rw [tvMir_dist]; exact h
  inside i t _ := by
    have h : tvBase0 t ∈ Search.unitTriangle :=
      EvacuationRows.Polyline.poly_mem EvacuationPolygons.convex_unitTriangle _ _ tvO_mem
        tvLegs_mem t
    fin_cases i
    · exact h
    · exact tvMir_mem h
  pickup := tv_pickup


/-- **A meeting plan with deadline `2.3367`** (the bound of [Chuangpishit2020Triangles] Thm 3.4). -/
theorem two_vee_plan : Nonempty (TrianglePlan ((23367 : ℝ) / 10000)) := by
  exact ⟨tvPlan⟩

end MobilityMatters.Survey.Evacuation.TriangleTwoF2f
