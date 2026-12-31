module

public import MobilityMatters.Survey.Evacuation.Models.Assumptions.SquareTwoF2f
public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Techniques.Trajectories.UnitSpeed
public import MobilityMatters.Survey.Evacuation.Lemmas.F2fPlan
public import MobilityMatters.Assemble.Search.ComposeFacts

@[expose] public section

/-!
# Two face-to-face robots evacuating the unit square: the upper bound `3.4645`

Hub task #438, over the generated model `Models.model_square_two_f2f` (audit #229, accepted at
commit `41411915`; its rulings are the reading below). Source: [Chuangpishit2020Triangles]
(arXiv 1812.10162v1 = Comput. Geom. 89 (2020) 101624, as the audit reads it), §4.2.1,
Equal-Travel with Detour for two robots, Thm 4.2 and Lemma 4.1, PDF pp. 19-22; the survey's
`3.4645` is the abstract's rounding of Thm 4.2's `3.4644`.

| Source | Lean name | Status |
|---|---|---|
| [Chuangpishit2020Triangles] Thm 4.2 p. 22, `E_A(S,2) ≤ 3.4644` (survey: 3.4645) | `obligation_Chuangpishit2020Triangles_square_two_f2f_0` | PROVED |

**The proof.**
* `SquarePlan T` and `upper_of_square_plan`: the face-to-face pursuit-and-return protocol, the
  square instance of the generic `Lemmas/F2fPlan.lean` (hub #650; before that a port to the square
  of `TriangleTwoF2f.upper_of_triangle_plan`, hub #633). The robots follow exit-independent
  baselines; the robot that finds the exit `p` at the time `s` walks to the point `X` where the
  other robot is at the time `m` (`dist p X ≤ m - s`), waits there, and both walk back to `p`, by
  the time `m + dist p X`. The strategy is admissible in the generated model (face to face: a
  robot leaves its baseline only after it met the finder, after the discovery).
* The baselines are the paper's (Fig. 12): both robots go from the centre `O` to the midpoint
  `F` of the bottom side; `R1` explores `F → D → A → E`, makes the detour `E → G → I → E` towards
  the other robot, and explores `E → M`; `R2` is the mirror image (`x ↦ 1 - x`). The data are
  rational and close to the paper's optimum (`p = |AE| = 0.1556`, `q = |CJ| ≈ 0.5010`):
  `E = (0.1556, 1)`, `G = (0.205027, 0.941465)`, `I = (0.282715, 0.898421)`, with extra waypoints
  on the detour and on `EM` as meeting points. On the boundary each segment is walked at unit
  speed; each detour segment in a rational duration at most `10⁻⁸` above its length (`R1` is a
  polyline, `poly`, through 14 segments).
* The certificate (`Good`, `good_of_exit`): by the mirror symmetry it suffices to serve the right
  half of the boundary, found by `R2`. It is cut into nine pieces (bottom `[1/2, 1]`; the right
  side at `y = 0.0072, 0.465, 0.5045, 0.53, 0.73`; the top before and after `R2`'s detour), each
  with one fixed meeting waypoint of `R1`. Along a piece the finder's time is affine and the
  distance to the meeting point convex (`aff_piece`), so the two conditions hold on the piece once
  they hold at its two ends: 36 exact rational inequalities, checked by `norm_num`. The tightest
  is the corner `C = (1, 0)` (evacuation time about `3.46442`).

**Not the paper's computation.** The paper evaluates the critical points numerically and states
`3.4644`; here the bound `3.4645` is proved for a rational version of the same algorithm by the
piecewise certificate above, with no appeal to Lemma 4.1 or to the paper's numerical search.

**Declared deviations of audit #229 that the proof relies on.** The declared EF2 deviation is
relied upon: the deadline scored is the absolute time `alg.T` (the `RBound.atMost T` of `RClaim`,
proved here through `expect_const`), not the realised evacuation time. The model is otherwise
FAITHFUL (contract items 1-3, coordinator ruling of 19 Nov 2026): centre start
(`Family/Domain/Square.lean` l. 22-24); with two robots the one-hop face-to-face rule
(SE-f2f-hop) does not bind.
-/

namespace MobilityMatters.Survey.Evacuation.RowsSquareTwoF2f

open MobilityMatters.Formalization MobilityMatters.Search
open MobilityMatters.Survey.Evacuation.Lemmas.F2fPlan

/-- Points of the plane, as the Euclidean space `ℝ²` indexed by `Fin 2`: a point is a pair of
real coordinates, written with `pt` below. This is the type of the waypoints `w0` to `w14`, of
the start `squareCentroid` and of every exit `p` in this file. -/
abbrev SqPoint := EuclideanSpace ℝ (Fin 2)

/-- A **meeting plan** for two face-to-face robots in the unit square, from its centre, with
the absolute deadline `T` (the square instance of `F2fPlan.Plan`, hub #650; the square analogue of
`TriangleTwoF2f.TrianglePlan`, hub #633): exit-independent unit-speed baselines inside the square,
and for every exit `p` of the boundary a robot `i` at `p` at the time `s` and a time `m` at which
the other robot `j`, still on its baseline, can be reached from `p` (`dist ≤ m - s`) early enough
that both walk back to `p` by `T`. -/
abbrev SquarePlan (T : ℝ) :=
  Plan unitSquare SquareExit MobilityMatters.Survey.EvacuationPolygons.squareCentroid T

/-- The instance with the exit at the vertex `A`. -/
noncomputable def planInstance : Assemble.Search.SearchInstance :=
  { Assemble.Search.Compose.instanceOf .square .one 2 with
    start := EvacuationPolygons.squareCentroid, hidden := !₂[0, 0],
    exits := {!₂[0, 0]} }

/-- The witness world for `upper_of_square_plan`: the world of `planInstance`, i.e. two robots starting at the square's centre `squareCentroid`, with the single exit at the vertex `A = !₂[0, 0]` and no faults. The second component is the proof that this instance is a world of `model_square_two_f2f` (in particular, `A` is a square exit and the exit set has one element). -/
noncomputable def planWorld : Models.model_square_two_f2f.World :=
  ⟨planInstance, by
    refine ⟨rfl, ?_, ⟨EvacuationPolygons.squareCorner_exit, rfl,
      Finset.mem_singleton_self _, rfl⟩, by decide, by decide, ?_, trivial, fun h => nomatch h⟩
    · show ({!₂[0, 0]} : Finset SqPoint).card = 1; simp
    · show (∅ : Finset ℕ).card ≤ _; simp⟩

/-- **The pursuit protocol.** The robots follow their baselines; the robot `i` of `pickup p`, at
`p` at the time `s`, walks to the point `base j m`, waits there until `m` (face-to-face meeting),
and both walk back to `p`. The strategy is admissible in `model_square_two_f2f` and meets the
deadline `T` on every instance (the generic theorem `F2fPlan.pursuit_and_return`). -/
theorem upper_of_square_plan {T : ℝ} (plan : SquarePlan T) :
    RClaim Models.model_square_two_f2f Bound.finite Bound.finite Bound.finite (RBound.atMost T) := by
  obtain ⟨hadm, hgoal⟩ := pursuit_and_return (D := unitSquare) (Exit := SquareExit)
    (s₀ := EvacuationPolygons.squareCentroid) EvacuationPolygons.convex_unitSquare
    (fun hp => hp.1) plan (P := Models.parts_square_two_f2f) (fun w hw => hw.2.2.1)
    rfl rfl rfl (show 2 = 2 from rfl) rfl
    Assemble.Search.Assumptions.Model.Algorithm.Deterministic.admitsCoinFree
  let A : Models.model_square_two_f2f.Algo := ⟨planStrategy plan, hadm⟩
  refine ⟨A, trivial, trivial, trivial, fun w => ?_, ⟨planWorld, rfl⟩, fun w _ => ?_⟩
  · change (planStrategy plan).dist.expect (fun _ => T) ≤ T
    rw [Assemble.Search.SearchDistribution.expect_const]
  · exact hgoal w.1 w.2

/-! ## Points, distances and the mirror `x ↦ 1 - x` -/

/-- The point `(x, y)` of the plane. -/
noncomputable abbrev pt (x y : ℝ) : SqPoint := !₂[x, y]

/-- Extensionality for coordinate-built points: if the first coordinates agree (`h1 : a = c`) and the second coordinates agree (`h2 : b = d`), then `pt a b = pt c d`. Used to identify points given by equal coordinates, without unfolding `pt`. -/
theorem pt_ext {a b c d : ℝ} (h1 : a = c) (h2 : b = d) : pt a b = pt c d := by rw [h1, h2]

/-- The Euclidean distance between two coordinate-built points is the square root of the sum of the squared coordinate differences: `dist (pt a b) (pt c d) = Real.sqrt ((a - c)^2 + (b - d)^2)`. This is the coordinate form used to turn distance goals into rational arithmetic. -/
theorem dist_pt (a b c d : ℝ) : dist (pt a b) (pt c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [pt, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- A sufficient bound for the distance between coordinate-built points: if the bound `r` is nonnegative (`hr : 0 ≤ r`) and the squared coordinate difference is at most `r^2` (`h`), then `dist (pt a b) (pt c d) ≤ r`. The hypothesis is on the squared difference, so callers discharge it by `norm_num` for rational coordinates. -/
theorem dist_pt_le {a b c d r : ℝ} (hr : 0 ≤ r) (h : (a - c) ^ 2 + (b - d) ^ 2 ≤ r ^ 2) :
    dist (pt a b) (pt c d) ≤ r := by
  rw [dist_pt]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hr)

/-- The exact distance between coordinate-built points, when the squared coordinate difference equals `r^2`: if `r` is nonnegative (`hr : 0 ≤ r`) and `(a - c)^2 + (b - d)^2 = r^2` (`h`), then `dist (pt a b) (pt c d) = r`. Used to fix the length `L` of a segment before applying `go_pt`. -/
theorem dist_pt_eq {a b c d r : ℝ} (hr : 0 ≤ r) (h : (a - c) ^ 2 + (b - d) ^ 2 = r ^ 2) :
    dist (pt a b) (pt c d) = r := by
  rw [dist_pt, h, Real.sqrt_sq hr]

/-- Every point `p` of the plane is the coordinate-built point from its own coordinates: `p = pt (p 0) (p 1)`. This lets a statement about an arbitrary point be rewritten in the coordinate form handled by `dist_pt`, `mir_pt`, and the other coordinate lemmas. -/
theorem pt_coords (p : SqPoint) : p = pt (p 0) (p 1) := by
  ext i; fin_cases i <;> rfl

/-- The affine interpolation `AffineMap.lineMap (pt a b) (pt c d) μ` between two coordinate-built points is again coordinate-built, with coordinates interpolated by the same parameter: `pt (a + μ * (c - a)) (b + μ * (d - b))`. No hypothesis on `μ` is needed; the formula holds for every real `μ`. -/
theorem lineMap_pt (a b c d μ : ℝ) :
    AffineMap.lineMap (pt a b) (pt c d) μ = pt (a + μ * (c - a)) (b + μ * (d - b)) := by
  ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> ring

/-- The straight walk along a segment of length `d`, at the time `u ≤ d`. -/
theorem go_pt {a b c d L u : ℝ} (hL : dist (pt a b) (pt c d) = L) (hL0 : 0 < L) (hu0 : 0 ≤ u)
    (hu1 : u ≤ L) : EvacuationRows.Split.go (pt a b) (pt c d) u = pt (a + u / L * (c - a)) (b + u / L * (d - b)) := by
  unfold EvacuationRows.Split.go
  rw [hL]
  have hc : EvacuationRows.Polyline.clampUnit (u / L) = u / L := by
    unfold EvacuationRows.Polyline.clampUnit
    have h1 : u / L ≤ 1 := (div_le_one hL0).mpr hu1
    have h0 : 0 ≤ u / L := div_nonneg hu0 hL0.le
    simp [h0, h1]
  rw [hc, lineMap_pt]

/-- The mirror `(x, y) ↦ (1 - x, y)` of the square. -/
noncomputable def mir (p : SqPoint) : SqPoint := pt (1 - p 0) (p 1)

/-- The mirror of a coordinate-built point is coordinate-built with the first coordinate reflected: `mir (pt x y) = pt (1 - x) y`. The second coordinate `y` is unchanged; this is the coordinate form of `mir`, used together with `pt_coords` to compute with the mirror. -/
theorem mir_pt (x y : ℝ) : mir (pt x y) = pt (1 - x) y := rfl

/-- Mirroring twice restores the point: `mir (mir p) = p` for every point `p`. The first coordinate satisfies `1 - (1 - p 0) = p 0`, and the second coordinate is never changed. -/
theorem mir_mir (p : SqPoint) : mir (mir p) = p := by
  rw [pt_coords p, mir_pt, mir_pt]; exact pt_ext (by ring) rfl

/-- The mirror is an isometry: mirroring both endpoints does not change their distance, `dist (mir p) (mir q) = dist p q`. The first-coordinate differences change sign, which disappears under squaring in `dist_pt`. -/
theorem dist_mir (p q : SqPoint) : dist (mir p) (mir q) = dist p q := by
  rw [pt_coords p, pt_coords q, mir_pt, mir_pt, dist_pt, dist_pt]
  congr 1; ring

/-- The mirror preserves the unit square: if `p ∈ unitSquare` (both coordinates in `[0, 1]`), then `mir p ∈ unitSquare`. Reflecting the first coordinate sends `[0, 1]` to itself, and the second coordinate is unchanged. -/
theorem mir_mem {p : SqPoint} (hp : p ∈ unitSquare) : mir p ∈ unitSquare := by
  have h0 := hp 0
  have h1 := hp 1
  intro i
  fin_cases i
  · show 1 - p 0 ∈ Set.Icc (0:ℝ) 1
    exact ⟨by linarith [h0.2], by linarith [h0.1]⟩
  · exact h1

/-- The mirror preserves exits: if `p` is a square exit (`SquareExit p`: `p ∈ unitSquare` and some coordinate is `0` or `1`), then `mir p` is a square exit. Membership in the square follows from `mir_mem`; a first coordinate of `0` or `1` is swapped to `1` or `0`, and a second coordinate is unchanged. -/
theorem mir_exit {p : SqPoint} (hp : SquareExit p) : SquareExit (mir p) := by
  obtain ⟨hm, i, hi⟩ := hp
  refine ⟨mir_mem hm, i, ?_⟩
  fin_cases i
  · show 1 - p 0 = 0 ∨ 1 - p 0 = 1
    rcases hi with h | h
    · right; simp only [Fin.zero_eta] at h; rw [h]; ring
    · left; simp only [Fin.zero_eta] at h; rw [h]; ring
  · exact hi

/-- The square's centre `EvacuationPolygons.squareCentroid` is fixed by the mirror `mir`
(`x ↦ 1 - x`): its first coordinate is `1/2`, and `1 - 1/2 = 1/2`, while `mir` never changes
the second coordinate. -/
theorem mir_centroid : mir EvacuationPolygons.squareCentroid = EvacuationPolygons.squareCentroid := by
  rw [pt_coords EvacuationPolygons.squareCentroid, mir_pt, EvacuationPolygons.squareCentroid_coord,
    EvacuationPolygons.squareCentroid_coord]
  exact pt_ext (by norm_num) rfl

/-- Distance to a fixed point `X` is convex along a segment: for the interpolation
`AffineMap.lineMap P0 P1 μ`, with `μ` between `0` (`h0`) and `1` (`h1`), the distance to `X`
is at most the same convex combination `(1 - μ) * dist P0 X + μ * dist P1 X` of the endpoint
distances. Used by `aff_piece` to propagate endpoint bounds to interior points. -/
theorem dist_lineMap_conv (P0 P1 X : SqPoint) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    dist (AffineMap.lineMap P0 P1 μ) X ≤ (1 - μ) * dist P0 X + μ * dist P1 X := by
  have e : AffineMap.lineMap P0 P1 μ - X = (1 - μ) • (P0 - X) + μ • (P1 - X) := by
    rw [AffineMap.lineMap_apply_module]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [dist_eq_norm, e, dist_eq_norm, dist_eq_norm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]

/-- **A piece of the certificate**: the finder walks along a segment at unit speed (the time is
affine in the parameter `v`), the meeting point `X` is fixed; the two conditions are convex in `v`,
so they hold on the piece once they hold at its ends. -/
theorem aff_piece {ax bx ay by' as bs v0 v1 m T : ℝ} {X : SqPoint} (hv : v0 < v1)
    (h0 : dist (pt (ax + bx * v0) (ay + by' * v0)) X ≤ m - (as + bs * v0))
    (h1 : dist (pt (ax + bx * v1) (ay + by' * v1)) X ≤ m - (as + bs * v1))
    (c0 : dist (pt (ax + bx * v0) (ay + by' * v0)) X ≤ T - m)
    (c1 : dist (pt (ax + bx * v1) (ay + by' * v1)) X ≤ T - m)
    {v : ℝ} (hv0 : v0 ≤ v) (hv1 : v ≤ v1) :
    dist (pt (ax + bx * v) (ay + by' * v)) X ≤ m - (as + bs * v) ∧
      m + dist (pt (ax + bx * v) (ay + by' * v)) X ≤ T := by
  set μ := (v - v0) / (v1 - v0) with hμ
  have hpos : 0 < v1 - v0 := by linarith
  have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hpos.le
  have hμ1 : μ ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hv' : v = v0 + μ * (v1 - v0) := by rw [hμ]; field_simp; ring
  have hP : pt (ax + bx * v) (ay + by' * v) =
      AffineMap.lineMap (pt (ax + bx * v0) (ay + by' * v0)) (pt (ax + bx * v1) (ay + by' * v1)) μ := by
    rw [lineMap_pt]; exact pt_ext (by rw [hv']; ring) (by rw [hv']; ring)
  have hc := dist_lineMap_conv (pt (ax + bx * v0) (ay + by' * v0)) (pt (ax + bx * v1) (ay + by' * v1)) X
    hμ0 hμ1
  rw [← hP] at hc
  have k1 := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - μ)
  have k2 := mul_le_mul_of_nonneg_left h1 hμ0
  have k3 := mul_le_mul_of_nonneg_left c0 (by linarith : 0 ≤ 1 - μ)
  have k4 := mul_le_mul_of_nonneg_left c1 hμ0
  constructor
  · rw [hv'] at hc ⊢; nlinarith
  · nlinarith

/-! ## Polylines -/

/-- The polyline from `a` through the waypoints of `L`, each segment walked in its duration. -/
noncomputable def poly : List (ℝ × SqPoint) → SqPoint → ℝ → SqPoint
  | [], a => fun _ => a
  | (d, b) :: L, a => EvacuationRows.Split.glue d (EvacuationRows.Split.go a b) (poly L b)

/-- Every segment is at most as long as its duration. -/
def Valid : List (ℝ × SqPoint) → SqPoint → Prop
  | [], _ => True
  | (d, b) :: L, a => dist a b ≤ d ∧ Valid L b

/-- Every waypoint lies in `D`. -/
def AllIn (D : Set SqPoint) : List (ℝ × SqPoint) → Prop
  | [] => True
  | (_, b) :: L => b ∈ D ∧ AllIn D L

/-- At time `0`, a polyline `poly L a` starts at its initial point `a`. The hypothesis
`Valid L a` says every segment of `L` is at most as long as its duration, so the first
segment is still in its initial phase at time `0`. -/
theorem poly_zero : ∀ (L : List (ℝ × SqPoint)) (a : SqPoint), Valid L a → poly L a 0 = a
  | [], _, _ => rfl
  | (d, b) :: L, a, h => by
      show EvacuationRows.Split.glue d (EvacuationRows.Split.go a b) (poly L b) 0 = a
      rw [EvacuationRows.Split.glue_before _ _ (dist_nonneg.trans h.1), EvacuationRows.Split.go_zero]

/-- The special case of `poly_zero` for a given time `t` known to be `0` (`ht`): under
`Valid L a`, `poly L a t = a`. -/
theorem poly_start {L : List (ℝ × SqPoint)} {a : SqPoint} (h : Valid L a) {t : ℝ} (ht : t = 0) :
    poly L a t = a := by rw [ht]; exact poly_zero L a h

/-- After the first segment of a polyline: if the first segment `(d, b)` of `(d, b) :: L`
has duration `d` and `t ≥ d` (`ht`), and the whole list is `Valid` from `a` (`h`, so the
first segment is short enough to be finished by time `d` and the tail is valid from `b`),
then `poly ((d, b) :: L) a t` is the tail polyline `poly L b` at the elapsed time `t - d`. -/
theorem poly_cons_sub {d t : ℝ} {a b : SqPoint} {L : List (ℝ × SqPoint)}
    (h : Valid ((d, b) :: L) a) (ht : d ≤ t) : poly ((d, b) :: L) a t = poly L b (t - d) := by
  show EvacuationRows.Split.glue d (EvacuationRows.Split.go a b) (poly L b) t = _
  have e : t = d + (t - d) := by ring
  conv_lhs => rw [e]
  rw [EvacuationRows.Split.glue_after]
  · rw [poly_zero L b h.2, EvacuationRows.Split.go_reach _ _ h.1]
  · linarith

/-- While the first segment of a polyline is still being walked: if `t ≤ d` (`ht`), where
`(d, b)` is the first segment from `a`, then `poly ((d, b) :: L) a t` is just the straight
walk `EvacuationRows.Split.go a b t` along that segment; no validity hypothesis is needed. -/
theorem poly_cons_le {d t : ℝ} {a b : SqPoint} {L : List (ℝ × SqPoint)} (ht : t ≤ d) :
    poly ((d, b) :: L) a t = EvacuationRows.Split.go a b t :=
  EvacuationRows.Split.glue_before _ _ ht

/-- A valid polyline is `1`-Lipschitz on times `≥ 0`: under `Valid L a` (each segment is
at most as long as its duration), for `0 ≤ s ≤ t` the position moves at most `t - s`,
i.e. `dist (poly L a s) (poly L a t) ≤ t - s`. This is the unit-speed bound for the
baseline. -/
theorem poly_lip : ∀ (L : List (ℝ × SqPoint)) (a : SqPoint), Valid L a →
    EvacuationRows.Split.Lip1 (poly L a)
  | [], a, _ => fun s t _ hst => by
      show dist a a ≤ t - s
      rw [dist_self]; linarith
  | (d, b) :: L, a, h =>
      EvacuationRows.Split.glue_lip (dist_nonneg.trans h.1) (EvacuationRows.Split.go_lip1 a b)
        (poly_lip L b h.2) (by rw [poly_zero L b h.2, EvacuationRows.Split.go_reach _ _ h.1])

/-- A polyline stays in a convex set `D` (`hD`) when it starts in `D` and all its
waypoints are in `D`: if `a ∈ D` and `AllIn D L` (every waypoint `b` of every segment of
`L` is in `D`), then `poly L a t ∈ D` for every time `t`. Each segment walk stays in `D`
by convexity, and the tail is handled inductively. -/
theorem poly_mem {D : Set SqPoint} (hD : Convex ℝ D) :
    ∀ (L : List (ℝ × SqPoint)) (a : SqPoint), a ∈ D → AllIn D L → ∀ t, poly L a t ∈ D
  | [], _, ha, _, _ => ha
  | (d, b) :: L, a, ha, h, t => by
      show EvacuationRows.Split.glue d (EvacuationRows.Split.go a b) (poly L b) t ∈ D
      unfold EvacuationRows.Split.glue
      split_ifs
      · exact EvacuationRows.Split.go_mem hD ha h.1 _
      · exact poly_mem hD L b h.1 h.2 _

/-- A coordinate-built point `pt x y` lies in the unit square `unitSquare` exactly when
both coordinates lie in `[0, 1]`: `hx0`, `hx1` for `x` and `hy0`, `hy1` for `y`. -/
theorem pt_mem {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    pt x y ∈ unitSquare := by
  intro i
  fin_cases i
  · exact ⟨hx0, hx1⟩
  · exact ⟨hy0, hy1⟩

/-- `aff_piece` for a point `p` and a time `s` given by their parametrisations. -/
theorem aff_piece' {ax bx ay by' as bs v0 v1 m T v s : ℝ} {X p : SqPoint}
    (hp : p = pt (ax + bx * v) (ay + by' * v)) (hs : s = as + bs * v) (hv : v0 < v1)
    (h0 : dist (pt (ax + bx * v0) (ay + by' * v0)) X ≤ m - (as + bs * v0))
    (h1 : dist (pt (ax + bx * v1) (ay + by' * v1)) X ≤ m - (as + bs * v1))
    (c0 : dist (pt (ax + bx * v0) (ay + by' * v0)) X ≤ T - m)
    (c1 : dist (pt (ax + bx * v1) (ay + by' * v1)) X ≤ T - m)
    (hv0 : v0 ≤ v) (hv1 : v ≤ v1) :
    dist p X ≤ m - s ∧ m + dist p X ≤ T := by
  rw [hp, hs]; exact aff_piece hv h0 h1 c0 c1 hv0 hv1


/-! ## The baseline of the robot `R1` (the robot `R2` is its mirror image) -/

/-- Waypoint 0 of `R1`. -/
noncomputable def w0 : SqPoint := pt (1 / 2 : ℝ) (1 / 2 : ℝ)

/-- Waypoint 1 of `R1`. -/
noncomputable def w1 : SqPoint := pt (1 / 2 : ℝ) (0 : ℝ)

/-- Waypoint 2 of `R1`. -/
noncomputable def w2 : SqPoint := pt (0 : ℝ) (0 : ℝ)

/-- Waypoint 3 of `R1`. -/
noncomputable def w3 : SqPoint := pt (0 : ℝ) (1 : ℝ)

/-- Waypoint 4 of `R1`: the point `E`, the start of the detour and of the last top piece. -/
noncomputable def w4 : SqPoint := pt (389 / 2500 : ℝ) (1 : ℝ)

/-- Waypoint 5 of `R1`. -/
noncomputable def w5 : SqPoint := pt (205027 / 1000000 : ℝ) (188293 / 200000 : ℝ)

/-- Waypoint 6 of `R1`. -/
noncomputable def w6 : SqPoint := pt (5145097 / 25000000 : ℝ) (2940733 / 3125000 : ℝ)

/-- Waypoint 7 of `R1`. -/
noncomputable def w7 : SqPoint := pt (1374731 / 5000000 : ℝ) (4513627 / 5000000 : ℝ)

/-- Waypoint 8 of `R1`. -/
noncomputable def w8 : SqPoint := pt (56543 / 200000 : ℝ) (898421 / 1000000 : ℝ)

/-- Waypoint 9 of `R1`. -/
noncomputable def w9 : SqPoint := pt (336623 / 2000000 : ℝ) (9898421 / 10000000 : ℝ)

/-- Waypoint 11 of `R1`. -/
noncomputable def w11 : SqPoint := pt (20311 / 125000 : ℝ) (1 : ℝ)

/-- Waypoint 12 of `R1`. -/
noncomputable def w12 : SqPoint := pt (1403 / 6250 : ℝ) (1 : ℝ)

/-- Waypoint 13 of `R1`. -/
noncomputable def w13 : SqPoint := pt (1132 / 3125 : ℝ) (1 : ℝ)

/-- Waypoint 14 of `R1`. -/
noncomputable def w14 : SqPoint := pt (1 / 2 : ℝ) (1 : ℝ)

/-- The tail of the waypoint list of `R1` after the waypoint 14. -/
noncomputable def L14 : List (ℝ × SqPoint) := []

/-- The last segment of `R1`'s waypoint list: the segment from `w13` to the final
waypoint `w14 = (1/2, 1)`, of duration `861/6250`, followed by the empty tail `L14`.
Starting from `w13`, `poly L13 w13` walks this segment and then stays at `w14`. -/
noncomputable def L13 : List (ℝ × SqPoint) := ((861 / 6250 : ℝ), w14) :: L14

/-- The tail of `R1`'s waypoint list from `w12`: the segment from `w12` to `w13`, of
duration `861/6250`, followed by `L13` (the segment `w13 → w14`). Starting from `w12`,
`poly L12 w12` walks these two final segments. -/
noncomputable def L12 : List (ℝ × SqPoint) := ((861 / 6250 : ℝ), w13) :: L13

/-- The tail of `R1`'s waypoint list from `w11`: the segment from `w11` to `w12`, of
duration `7749/125000`, followed by `L12` (the segments `w12 → w13 → w14`). Starting from
`w11`, `poly L11 w11` walks the last three segments of `R1`. -/
noncomputable def L11 : List (ℝ × SqPoint) := ((7749 / 125000 : ℝ), w12) :: L12

/-- The tail of `R1`'s waypoint list from `w4` (the point `E`): the segment from `w4` to
`w11`, of duration `861/125000`, followed by `L11` (the segments `w11 → w12 → w13 → w14`).
Starting from `w4`, `poly L10 w4` walks these four final segments. -/
noncomputable def L10 : List (ℝ × SqPoint) := ((861 / 125000 : ℝ), w11) :: L11

/-- The tail of `R1`'s waypoint list from `w9`: the detour-closing segment from `w9` back to
`w4` (the point `E`), of duration `1627161/100000000`, followed by `L10` (the segments
`w4 → w11 → w12 → w13 → w14`). Starting from `w9`, `poly L9 w9` walks these five segments. -/
noncomputable def L9 : List (ℝ × SqPoint) := ((1627161 / 100000000 : ℝ), w4) :: L10

/-- The tail of `R1`'s waypoint list from `w8`: the detour segment from `w8` to `w9`, of
duration `7322223/50000000`, followed by `L9` (the segments `w9 → w4 → w11 → w12 → w13 → w14`).
Starting from `w8`, `poly L8 w8` walks these six segments. -/
noncomputable def L8 : List (ℝ × SqPoint) := ((7322223 / 50000000 : ℝ), w9) :: L9

/-- The tail of `R1`'s waypoint list from `w7`: the detour segment from `w7` to `w8`, of
duration `888157/100000000`, followed by `L8` (the segments `w8 → w9 → w4 → w11 → w12 → w13 → w14`).
Starting from `w7`, `poly L7 w7` walks these seven segments. -/
noncomputable def L7 : List (ℝ × SqPoint) := ((888157 / 100000000 : ℝ), w8) :: L8

/-- The tail of `R1`'s waypoint list from `w6`: the detour segment from `w6` to `w7`, of
duration `7904589/100000000`, followed by `L7` (the segments `w7 → w8 → w9 → w4 → w11 → w12 → w13 → w14`).
Starting from `w6`, `poly L6 w6` walks these eight segments. -/
noncomputable def L6 : List (ℝ × SqPoint) := ((7904589 / 100000000 : ℝ), w7) :: L7

/-- The tail of `R1`'s waypoint list from `w5`: the detour segment from `w5` to `w6`, of
duration `5551/6250000`, followed by `L6` (the segments `w6 → w7 → w8 → w9 → w4 → w11 → w12 → w13 → w14`).
Starting from `w5`, `poly L5 w5` walks these nine segments. -/
noncomputable def L5 : List (ℝ × SqPoint) := ((5551 / 6250000 : ℝ), w6) :: L6

/-- The tail of `R1`'s waypoint list from `w4` (the point `E`): the first detour segment
from `w4` to `w5`, of duration `1532237/20000000`, followed by `L5` (the segments
`w5 → w6 → w7 → w8 → w9 → w4 → w11 → w12 → w13 → w14`). Starting from `w4`, `poly L4 w4`
walks these ten segments, closing the detour back at `w4`. -/
noncomputable def L4 : List (ℝ × SqPoint) := ((1532237 / 20000000 : ℝ), w5) :: L5

/-- The tail of `R1`'s waypoint list from `w3`: the segment from `w3` to `w4` (the point `E`),
of duration `389/2500`, followed by `L4` (the detour and the final top pieces, ending at `w14`).
Starting from `w3`, `poly L3 w3` walks these eleven segments. -/
noncomputable def L3 : List (ℝ × SqPoint) := ((389 / 2500 : ℝ), w4) :: L4

/-- The tail of `R1`'s waypoint list from `w2`: the left-side segment from `w2` to `w3`, of
duration `1`, followed by `L3` (the segments `w3 → w4` and onwards to `w14`). Starting from
`w2`, `poly L2 w2` walks these twelve segments. -/
noncomputable def L2 : List (ℝ × SqPoint) := ((1 : ℝ), w3) :: L3

/-- The tail of `R1`'s waypoint list from `w1`: the bottom segment from `w1` to `w2`, of
duration `1/2`, followed by `L2` (the segments `w2 → w3` and onwards to `w14`). Starting from
`w1`, `poly L1 w1` walks these thirteen segments. -/
noncomputable def L1 : List (ℝ × SqPoint) := ((1 / 2 : ℝ), w2) :: L2

/-- The full waypoint list of `R1`, starting from `w0` (the square's centre): the first
segment from `w0` to `w1` (the midpoint `F` of the bottom side), of duration `1/2`,
followed by `L1` (the segments `w1 → w2` and onwards to `w14`). Starting from `w0`,
`poly L0 w0` walks the whole baseline of `R1`. -/
noncomputable def L0 : List (ℝ × SqPoint) := ((1 / 2 : ℝ), w1) :: L1

/-- The base case of the validity chain for `R1`'s baseline: `L14` is the empty list, so
`Valid L14 w14` unfolds to `True` and imposes no distance condition on `w14`; it is the
starting point from which `V13`, `V12`, … climb back to `V0`. -/
theorem V14 : Valid L14 w14 := trivial

/-- Validity of the last tail of R1's baseline, starting at w13: the final segment w13 to w14 has length at most its duration 861/6250, checked by norm_num after unfolding w13 and w14 and applying dist_pt_le, and the remaining tail L14 is valid by V14. -/
theorem V13 : Valid L13 w13 :=
  show dist w13 w14 ≤ (861 / 6250 : ℝ) ∧ Valid L14 w14 from
    ⟨by unfold w13 w14; exact dist_pt_le (by norm_num) (by norm_num), V14⟩

/-- Validity of the tail of R1's baseline starting at w12: the segment w12 to w13 has length at most its duration 861/6250, checked by norm_num after unfolding w12 and w13 and applying dist_pt_le, and the remaining tail L13 is valid by V13. -/
theorem V12 : Valid L12 w12 :=
  show dist w12 w13 ≤ (861 / 6250 : ℝ) ∧ Valid L13 w13 from
    ⟨by unfold w12 w13; exact dist_pt_le (by norm_num) (by norm_num), V13⟩

/-- Validity of the tail of R1's baseline starting at w11: the segment w11 to w12 has length at most its duration 7749/125000, checked by norm_num after unfolding w11 and w12 and applying dist_pt_le, and the remaining tail L12 is valid by V12. -/
theorem V11 : Valid L11 w11 :=
  show dist w11 w12 ≤ (7749 / 125000 : ℝ) ∧ Valid L12 w12 from
    ⟨by unfold w11 w12; exact dist_pt_le (by norm_num) (by norm_num), V12⟩

/-- Validity of the tail of R1's baseline starting at w4 (the point E): the segment w4 to w11 has length at most its duration 861/125000, checked by norm_num after unfolding w4 and w11 and applying dist_pt_le, and the remaining tail L11 is valid by V11. -/
theorem V10 : Valid L10 w4 :=
  show dist w4 w11 ≤ (861 / 125000 : ℝ) ∧ Valid L11 w11 from
    ⟨by unfold w4 w11; exact dist_pt_le (by norm_num) (by norm_num), V11⟩

/-- Validity of the tail of R1's baseline starting at w9: the detour-closing segment w9 to w4 has length at most its duration 1627161/100000000, checked by norm_num after unfolding w9 and w4 and applying dist_pt_le, and the remaining tail L10 is valid by V10. -/
theorem V9 : Valid L9 w9 :=
  show dist w9 w4 ≤ (1627161 / 100000000 : ℝ) ∧ Valid L10 w4 from
    ⟨by unfold w9 w4; exact dist_pt_le (by norm_num) (by norm_num), V10⟩

/-- Validity of the tail of R1's baseline starting at w8: the detour segment w8 to w9 has length at most its duration 7322223/50000000, checked by norm_num after unfolding w8 and w9 and applying dist_pt_le, and the remaining tail L9 is valid by V9. -/
theorem V8 : Valid L8 w8 :=
  show dist w8 w9 ≤ (7322223 / 50000000 : ℝ) ∧ Valid L9 w9 from
    ⟨by unfold w8 w9; exact dist_pt_le (by norm_num) (by norm_num), V9⟩

/-- Validity of the tail of R1's baseline starting at w7: the detour segment w7 to w8 has length at most its duration 888157/100000000, checked by norm_num after unfolding w7 and w8 and applying dist_pt_le, and the remaining tail L8 is valid by V7. -/
theorem V7 : Valid L7 w7 :=
  show dist w7 w8 ≤ (888157 / 100000000 : ℝ) ∧ Valid L8 w8 from
    ⟨by unfold w7 w8; exact dist_pt_le (by norm_num) (by norm_num), V8⟩

/-- Validity of the tail of R1's baseline starting at w6: the detour segment w6 to w7 has length at most its duration 7904589/100000000, checked by norm_num after unfolding w6 and w7 and applying dist_pt_le, and the remaining tail L7 is valid by V7. -/
theorem V6 : Valid L6 w6 :=
  show dist w6 w7 ≤ (7904589 / 100000000 : ℝ) ∧ Valid L7 w7 from
    ⟨by unfold w6 w7; exact dist_pt_le (by norm_num) (by norm_num), V7⟩

/-- Validity of the tail of R1's baseline starting at w5: the detour segment w5 to w6 has length at most its duration 5551/6250000, checked by norm_num after unfolding w5 and w6 and applying dist_pt_le, and the remaining tail L6 is valid by V6. -/
theorem V5 : Valid L5 w5 :=
  show dist w5 w6 ≤ (5551 / 6250000 : ℝ) ∧ Valid L6 w6 from
    ⟨by unfold w5 w6; exact dist_pt_le (by norm_num) (by norm_num), V6⟩

/-- Validity of the tail of R1's baseline starting at w4 (the point E): the first detour segment w4 to w5 has length at most its duration 1532237/20000000, checked by norm_num after unfolding w4 and w5 and applying dist_pt_le, and the remaining tail L5 is valid by V5. -/
theorem V4 : Valid L4 w4 :=
  show dist w4 w5 ≤ (1532237 / 20000000 : ℝ) ∧ Valid L5 w5 from
    ⟨by unfold w4 w5; exact dist_pt_le (by norm_num) (by norm_num), V5⟩

/-- Validity of the tail of R1's baseline starting at w3: the top segment w3 to w4 (the point E) has length at most its duration 389/2500, checked by norm_num after unfolding w3 and w4 and applying dist_pt_le, and the remaining tail L4 is valid by V4. -/
theorem V3 : Valid L3 w3 :=
  show dist w3 w4 ≤ (389 / 2500 : ℝ) ∧ Valid L4 w4 from
    ⟨by unfold w3 w4; exact dist_pt_le (by norm_num) (by norm_num), V4⟩

/-- Validity of the tail of R1's baseline starting at w2: the left-side segment w2 to w3 has length at most its duration 1, checked by norm_num after unfolding w2 and w3 and applying dist_pt_le, and the remaining tail L3 is valid by V3. -/
theorem V2 : Valid L2 w2 :=
  show dist w2 w3 ≤ (1 : ℝ) ∧ Valid L3 w3 from
    ⟨by unfold w2 w3; exact dist_pt_le (by norm_num) (by norm_num), V3⟩

/-- Validity of the tail of R1's baseline starting at w1: the segment w1 to w2 has length at most its duration 1/2, checked by norm_num after unfolding w1 and w2 and applying dist_pt_le, and the remaining tail L2 is valid by V2. -/
theorem V1 : Valid L1 w1 :=
  show dist w1 w2 ≤ (1 / 2 : ℝ) ∧ Valid L2 w2 from
    ⟨by unfold w1 w2; exact dist_pt_le (by norm_num) (by norm_num), V2⟩

/-- Validity of the full waypoint list L0 of R1's baseline starting at w0: the first segment w0 to w1 has length at most its duration 1/2, checked by norm_num after unfolding w0 and w1 and applying dist_pt_le, and the remaining tail L1 is valid by V1. -/
theorem V0 : Valid L0 w0 :=
  show dist w0 w1 ≤ (1 / 2 : ℝ) ∧ Valid L1 w1 from
    ⟨by unfold w0 w1; exact dist_pt_le (by norm_num) (by norm_num), V1⟩

/-- After the first segment of R1's full waypoint list: if t >= 1/2 (ht), where the first segment of L0 goes from w0 to w1 with duration 1/2, then poly L0 w0 t is the tail polyline poly L1 w1 at the elapsed time t - 1/2. An instance of poly_cons_sub with V0. -/
theorem S0 {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) : poly L0 w0 t = poly L1 w1 (t - (1 / 2 : ℝ)) :=
  poly_cons_sub (L := L1) V0 ht

/-- After the first segment of L1: if t >= 1/2 (ht), where the first segment goes from w1 to w2 with duration 1/2, then poly L1 w1 t is the tail polyline poly L2 w2 at the elapsed time t - 1/2. An instance of poly_cons_sub with V1. -/
theorem S1 {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) : poly L1 w1 t = poly L2 w2 (t - (1 / 2 : ℝ)) :=
  poly_cons_sub (L := L2) V1 ht

/-- While the first segment of L1 is still being walked: if t <= 1/2 (ht), where the first segment goes from w1 to w2 with duration 1/2, then poly L1 w1 t is just the straight walk EvacuationRows.Split.go w1 w2 t along that segment. An instance of poly_cons_le; no validity hypothesis is needed. -/
theorem G1 {t : ℝ} (ht : t ≤ (1 / 2 : ℝ)) : poly L1 w1 t = EvacuationRows.Split.go w1 w2 t :=
  poly_cons_le (L := L2) ht

/-- After the first segment of L2: if t >= 1 (ht), where the first segment goes from w2 to w3 with duration 1, then poly L2 w2 t is the tail polyline poly L3 w3 at the elapsed time t - 1. An instance of poly_cons_sub with V2. -/
theorem S2 {t : ℝ} (ht : (1 : ℝ) ≤ t) : poly L2 w2 t = poly L3 w3 (t - (1 : ℝ)) :=
  poly_cons_sub (L := L3) V2 ht

/-- While the first segment of L2 is still being walked: if t <= 1 (ht), where the first segment goes from w2 to w3 with duration 1, then poly L2 w2 t is just the straight walk EvacuationRows.Split.go w2 w3 t along that segment. An instance of poly_cons_le; no validity hypothesis is needed. -/
theorem G2 {t : ℝ} (ht : t ≤ (1 : ℝ)) : poly L2 w2 t = EvacuationRows.Split.go w2 w3 t :=
  poly_cons_le (L := L3) ht

/-- After the first segment of L3: if t >= 389/2500 (ht), where the first segment goes from w3 to w4 (the point E) with duration 389/2500, then poly L3 w3 t is the tail polyline poly L4 w4 at the elapsed time t - 389/2500. An instance of poly_cons_sub with V3. -/
theorem S3 {t : ℝ} (ht : (389 / 2500 : ℝ) ≤ t) : poly L3 w3 t = poly L4 w4 (t - (389 / 2500 : ℝ)) :=
  poly_cons_sub (L := L4) V3 ht

/-- While the first segment of L3 is still being walked: if t <= 389/2500 (ht), where the first segment goes from w3 to w4 (the point E) with duration 389/2500, then poly L3 w3 t is just the straight walk EvacuationRows.Split.go w3 w4 t along that segment. An instance of poly_cons_le; no validity hypothesis is needed. -/
theorem G3 {t : ℝ} (ht : t ≤ (389 / 2500 : ℝ)) : poly L3 w3 t = EvacuationRows.Split.go w3 w4 t :=
  poly_cons_le (L := L4) ht

/-- After the first detour segment of L4: if t >= 1532237/20000000 (ht), where the first segment goes from w4 (the point E) to w5 with duration 1532237/20000000, then poly L4 w4 t is the tail polyline poly L5 w5 at the elapsed time t - 1532237/20000000. An instance of poly_cons_sub with V4. -/
theorem S4 {t : ℝ} (ht : (1532237 / 20000000 : ℝ) ≤ t) : poly L4 w4 t = poly L5 w5 (t - (1532237 / 20000000 : ℝ)) :=
  poly_cons_sub (L := L5) V4 ht

/-- After the first segment of L5: if t >= 5551/6250000 (ht), where the first segment goes from w5 to w6 with duration 5551/6250000, then poly L5 w5 t is the tail polyline poly L6 w6 at the elapsed time t - 5551/6250000. An instance of poly_cons_sub with V5. -/
theorem S5 {t : ℝ} (ht : (5551 / 6250000 : ℝ) ≤ t) : poly L5 w5 t = poly L6 w6 (t - (5551 / 6250000 : ℝ)) :=
  poly_cons_sub (L := L6) V5 ht

/-- After the first segment of L6: if t >= 7904589/100000000 (ht), where the first segment goes from w6 to w7 with duration 7904589/100000000, then poly L6 w6 t is the tail polyline poly L7 w7 at the elapsed time t - 7904589/100000000. An instance of poly_cons_sub with V6. -/
theorem S6 {t : ℝ} (ht : (7904589 / 100000000 : ℝ) ≤ t) : poly L6 w6 t = poly L7 w7 (t - (7904589 / 100000000 : ℝ)) :=
  poly_cons_sub (L := L7) V6 ht

/-- After the first segment of L7: if t >= 888157/100000000 (ht), where the first segment goes from w7 to w8 with duration 888157/100000000, then poly L7 w7 t is the tail polyline poly L8 w8 at the elapsed time t - 888157/100000000. An instance of poly_cons_sub with V7. -/
theorem S7 {t : ℝ} (ht : (888157 / 100000000 : ℝ) ≤ t) : poly L7 w7 t = poly L8 w8 (t - (888157 / 100000000 : ℝ)) :=
  poly_cons_sub (L := L8) V7 ht

/-- After the first segment of L8: if t >= 7322223/50000000 (ht), where the first segment goes from w8 to w9 with duration 7322223/50000000, then poly L8 w8 t is the tail polyline poly L9 w9 at the elapsed time t - 7322223/50000000. An instance of poly_cons_sub with V8. -/
theorem S8 {t : ℝ} (ht : (7322223 / 50000000 : ℝ) ≤ t) : poly L8 w8 t = poly L9 w9 (t - (7322223 / 50000000 : ℝ)) :=
  poly_cons_sub (L := L9) V8 ht

/-- After the first segment of L9: if t >= 1627161/100000000 (ht), where the first segment goes from w9 back to w4 (the point E), closing the detour, with duration 1627161/100000000, then poly L9 w9 t is the tail polyline poly L10 w4 at the elapsed time t - 1627161/100000000. An instance of poly_cons_sub with V9. -/
theorem S9 {t : ℝ} (ht : (1627161 / 100000000 : ℝ) ≤ t) : poly L9 w9 t = poly L10 w4 (t - (1627161 / 100000000 : ℝ)) :=
  poly_cons_sub (L := L10) V9 ht

/-- After the first segment of L10: if t >= 861/125000 (ht), where the first segment goes from w4 (the point E) to w11 with duration 861/125000, then poly L10 w4 t is the tail polyline poly L11 w11 at the elapsed time t - 861/125000. An instance of poly_cons_sub with V10. -/
theorem S10 {t : ℝ} (ht : (861 / 125000 : ℝ) ≤ t) : poly L10 w4 t = poly L11 w11 (t - (861 / 125000 : ℝ)) :=
  poly_cons_sub (L := L11) V10 ht

/-- While the first segment of L10 is still being walked: if t <= 861/125000 (ht), where the first segment goes from w4 (the point E) to w11 with duration 861/125000, then poly L10 w4 t is just the straight walk EvacuationRows.Split.go w4 w11 t along that segment. An instance of poly_cons_le; no validity hypothesis is needed. -/
theorem G10 {t : ℝ} (ht : t ≤ (861 / 125000 : ℝ)) : poly L10 w4 t = EvacuationRows.Split.go w4 w11 t :=
  poly_cons_le (L := L11) ht

/-- After the first segment of L11: if t >= 7749/125000 (ht), where the first segment goes from w11 to w12 with duration 7749/125000, then poly L11 w11 t is the tail polyline poly L12 w12 at the elapsed time t - 7749/125000. An instance of poly_cons_sub with V11. -/
theorem S11 {t : ℝ} (ht : (7749 / 125000 : ℝ) ≤ t) : poly L11 w11 t = poly L12 w12 (t - (7749 / 125000 : ℝ)) :=
  poly_cons_sub (L := L12) V11 ht

/-- While the first segment of L11 is still being walked: if t <= 7749/125000 (ht), where the first segment goes from w11 to w12 with duration 7749/125000, then poly L11 w11 t is just the straight walk EvacuationRows.Split.go w11 w12 t along that segment. An instance of poly_cons_le; no validity hypothesis is needed. -/
theorem G11 {t : ℝ} (ht : t ≤ (7749 / 125000 : ℝ)) : poly L11 w11 t = EvacuationRows.Split.go w11 w12 t :=
  poly_cons_le (L := L12) ht

/-- After the first segment of L12: if t >= 861/6250 (ht), where the first segment goes from w12 to w13 with duration 861/6250, then poly L12 w12 t is the tail polyline poly L13 w13 at the elapsed time t - 861/6250. An instance of poly_cons_sub with V12. -/
theorem S12 {t : ℝ} (ht : (861 / 6250 : ℝ) ≤ t) : poly L12 w12 t = poly L13 w13 (t - (861 / 6250 : ℝ)) :=
  poly_cons_sub (L := L13) V12 ht

/-- While the first segment of L12 is still being walked: if t <= 861/6250 (ht), where the first segment goes from w12 to w13 with duration 861/6250, then poly L12 w12 t is just the straight walk EvacuationRows.Split.go w12 w13 t along that segment. An instance of poly_cons_le; no validity hypothesis is needed. -/
theorem G12 {t : ℝ} (ht : t ≤ (861 / 6250 : ℝ)) : poly L12 w12 t = EvacuationRows.Split.go w12 w13 t :=
  poly_cons_le (L := L13) ht

/-- After the first segment of L13: if t >= 861/6250 (ht), where the first segment goes from w13 to w14 with duration 861/6250, then poly L13 w13 t is the tail polyline poly L14 w14 at the elapsed time t - 861/6250. An instance of poly_cons_sub with V13. -/
theorem S13 {t : ℝ} (ht : (861 / 6250 : ℝ) ≤ t) : poly L13 w13 t = poly L14 w14 (t - (861 / 6250 : ℝ)) :=
  poly_cons_sub (L := L14) V13 ht

/-- While the first segment of L13 is still being walked: if t <= 861/6250 (ht), where the first segment goes from w13 to w14 with duration 861/6250, then poly L13 w13 t is just the straight walk EvacuationRows.Split.go w13 w14 t along that segment. An instance of poly_cons_le; no validity hypothesis is needed. -/
theorem G13 {t : ℝ} (ht : t ≤ (861 / 6250 : ℝ)) : poly L13 w13 t = EvacuationRows.Split.go w13 w14 t :=
  poly_cons_le (L := L14) ht

/-- **The baseline of `R1`**: centre, `F`, `D`, `A`, `E`, the detour `G … I … E`, then `E` to `M`. -/
noncomputable def R1 : ℝ → SqPoint := poly L0 w0

/-- Arrival time at `w5`: at time `44644237 / 20000000`, the baseline `R1` (the polyline `poly L0 w0`) is at the detour waypoint `w5`. The proof rewrites through the segment steps `S0`–`S4` to `poly L5 w5` at elapsed time `0` and finishes with `poly_start V5`. -/
theorem R1_w5 : R1 (44644237 / 20000000 : ℝ) = w5 := by
  unfold R1
  rw [S0 (by norm_num), S1 (by norm_num), S2 (by norm_num), S3 (by norm_num), S4 (by norm_num)]
  exact poly_start V5 (by norm_num)

/-- Arrival time at `w6`: at time `223310001 / 100000000`, the baseline `R1` is at the detour waypoint `w6`. The proof rewrites through the segment steps `S0`–`S5` to `poly L6 w6` at elapsed time `0` and finishes with `poly_start V6`. -/
theorem R1_w6 : R1 (223310001 / 100000000 : ℝ) = w6 := by
  unfold R1
  rw [S0 (by norm_num), S1 (by norm_num), S2 (by norm_num), S3 (by norm_num), S4 (by norm_num), S5 (by norm_num)]
  exact poly_start V6 (by norm_num)

/-- Arrival time at `w7`: at time `23121459 / 10000000`, the baseline `R1` is at the detour waypoint `w7`. The proof rewrites through the segment steps `S0`–`S6` to `poly L7 w7` at elapsed time `0` and finishes with `poly_start V7`. -/
theorem R1_w7 : R1 (23121459 / 10000000 : ℝ) = w7 := by
  unfold R1
  rw [S0 (by norm_num), S1 (by norm_num), S2 (by norm_num), S3 (by norm_num), S4 (by norm_num), S5 (by norm_num), S6 (by norm_num)]
  exact poly_start V7 (by norm_num)

/-- Arrival time at `w9`: at time `246747193 / 100000000`, the baseline `R1` is at the detour waypoint `w9`. The proof rewrites through the segment steps `S0`–`S8` to `poly L9 w9` at elapsed time `0` and finishes with `poly_start V9`. -/
theorem R1_w9 : R1 (246747193 / 100000000 : ℝ) = w9 := by
  unfold R1
  rw [S0 (by norm_num), S1 (by norm_num), S2 (by norm_num), S3 (by norm_num), S4 (by norm_num), S5 (by norm_num), S6 (by norm_num), S7 (by norm_num), S8 (by norm_num)]
  exact poly_start V9 (by norm_num)

/-- Arrival time at `w11`: at time `124531577 / 50000000`, the baseline `R1` is at the first waypoint `w11` of the final top piece, after the detour has returned to `w4` (the point `E`). The proof rewrites through the segment steps `S0`–`S10` to `poly L11 w11` at elapsed time `0` and finishes with `poly_start V11`. -/
theorem R1_w11 : R1 (124531577 / 50000000 : ℝ) = w11 := by
  unfold R1
  rw [S0 (by norm_num), S1 (by norm_num), S2 (by norm_num), S3 (by norm_num), S4 (by norm_num), S5 (by norm_num), S6 (by norm_num), S7 (by norm_num), S8 (by norm_num), S9 (by norm_num), S10 (by norm_num)]
  exact poly_start V11 (by norm_num)

/-- Arrival time at `w12`: at time `127631177 / 50000000`, the baseline `R1` is at the waypoint `w12` on the final top piece. The proof rewrites through the segment steps `S0`–`S11` to `poly L12 w12` at elapsed time `0` and finishes with `poly_start V12`. -/
theorem R1_w12 : R1 (127631177 / 50000000 : ℝ) = w12 := by
  unfold R1
  rw [S0 (by norm_num), S1 (by norm_num), S2 (by norm_num), S3 (by norm_num), S4 (by norm_num), S5 (by norm_num), S6 (by norm_num), S7 (by norm_num), S8 (by norm_num), S9 (by norm_num), S10 (by norm_num), S11 (by norm_num)]
  exact poly_start V12 (by norm_num)

/-- Arrival time at `w13`: at time `134519177 / 50000000`, the baseline `R1` is at the waypoint `w13` on the final top piece. The proof rewrites through the segment steps `S0`–`S12` to `poly L13 w13` at elapsed time `0` and finishes with `poly_start V13`. -/
theorem R1_w13 : R1 (134519177 / 50000000 : ℝ) = w13 := by
  unfold R1
  rw [S0 (by norm_num), S1 (by norm_num), S2 (by norm_num), S3 (by norm_num), S4 (by norm_num), S5 (by norm_num), S6 (by norm_num), S7 (by norm_num), S8 (by norm_num), S9 (by norm_num), S10 (by norm_num), S11 (by norm_num), S12 (by norm_num)]
  exact poly_start V13 (by norm_num)

/-- Arrival time at `w14`: at time `141407177 / 50000000`, the baseline `R1` reaches its final waypoint `w14 = (1/2, 1)`. The proof rewrites through the segment steps `S0`–`S13` to `poly L14 w14` at elapsed time `0` and finishes with `poly_start V14`. -/
theorem R1_w14 : R1 (141407177 / 50000000 : ℝ) = w14 := by
  unfold R1
  rw [S0 (by norm_num), S1 (by norm_num), S2 (by norm_num), S3 (by norm_num), S4 (by norm_num), S5 (by norm_num), S6 (by norm_num), S7 (by norm_num), S8 (by norm_num), S9 (by norm_num), S10 (by norm_num), S11 (by norm_num), S12 (by norm_num), S13 (by norm_num)]
  exact poly_start V14 (by norm_num)

/-- Base case of the membership chain for `R1`'s baseline: `L14` is the empty list, so `AllIn unitSquare L14` unfolds to `True` and imposes no condition on any waypoint. -/
theorem A14 : AllIn unitSquare L14 := trivial

/-- Every waypoint of `L13` lies in `unitSquare`: `L13` consists of the single segment `w13 → w14` (followed by `L14`), and `w14` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L14` is handled by `A14`. -/
theorem A13 : AllIn unitSquare L13 :=
  show w14 ∈ unitSquare ∧ AllIn unitSquare L14 from
    ⟨by unfold w14; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A14⟩

/-- Every waypoint of `L12` lies in `unitSquare`: `L12` begins with the segment `w12 → w13` (followed by `L13`), and `w13` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L13` is handled by `A13`. -/
theorem A12 : AllIn unitSquare L12 :=
  show w13 ∈ unitSquare ∧ AllIn unitSquare L13 from
    ⟨by unfold w13; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A13⟩

/-- Every waypoint of `L11` lies in `unitSquare`: `L11` begins with the segment `w11 → w12` (followed by `L12`), and `w12` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L12` is handled by `A12`. -/
theorem A11 : AllIn unitSquare L11 :=
  show w12 ∈ unitSquare ∧ AllIn unitSquare L12 from
    ⟨by unfold w12; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A12⟩

/-- Every waypoint of `L10` lies in `unitSquare`: `L10` begins with the segment `w4 → w11` (followed by `L11`), and `w11` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L11` is handled by `A11`. -/
theorem A10 : AllIn unitSquare L10 :=
  show w11 ∈ unitSquare ∧ AllIn unitSquare L11 from
    ⟨by unfold w11; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A11⟩

/-- Every waypoint of `L9` lies in `unitSquare`: `L9` begins with the segment `w9 → w4` (followed by `L10`), and `w4` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L10` is handled by `A10`. -/
theorem A9 : AllIn unitSquare L9 :=
  show w4 ∈ unitSquare ∧ AllIn unitSquare L10 from
    ⟨by unfold w4; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A10⟩

/-- Every waypoint of `L8` lies in `unitSquare`: `L8` begins with the segment `w8 → w9` (followed by `L9`), and `w9` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L9` is handled by `A9`. -/
theorem A8 : AllIn unitSquare L8 :=
  show w9 ∈ unitSquare ∧ AllIn unitSquare L9 from
    ⟨by unfold w9; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A9⟩

/-- Every waypoint of `L7` lies in `unitSquare`: `L7` begins with the segment `w7 → w8` (followed by `L8`), and `w8` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L8` is handled by `A8`. -/
theorem A7 : AllIn unitSquare L7 :=
  show w8 ∈ unitSquare ∧ AllIn unitSquare L8 from
    ⟨by unfold w8; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A8⟩

/-- Every waypoint of `L6` lies in `unitSquare`: `L6` begins with the segment `w6 → w7` (followed by `L7`), and `w7` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L7` is handled by `A7`. -/
theorem A6 : AllIn unitSquare L6 :=
  show w7 ∈ unitSquare ∧ AllIn unitSquare L7 from
    ⟨by unfold w7; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A7⟩

/-- Every waypoint of `L5` lies in `unitSquare`: `L5` begins with the segment `w5 → w6` (followed by `L6`), and `w6` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L6` is handled by `A6`. -/
theorem A5 : AllIn unitSquare L5 :=
  show w6 ∈ unitSquare ∧ AllIn unitSquare L6 from
    ⟨by unfold w6; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A6⟩

/-- Every waypoint of `L4` lies in `unitSquare`: `L4` begins with the segment `w4 → w5` (followed by `L5`), and `w5` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L5` is handled by `A5`. -/
theorem A4 : AllIn unitSquare L4 :=
  show w5 ∈ unitSquare ∧ AllIn unitSquare L5 from
    ⟨by unfold w5; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A5⟩

/-- Every waypoint of `L3` lies in `unitSquare`: `L3` begins with the segment `w3 → w4` (followed by `L4`), and `w4` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L4` is handled by `A4`. -/
theorem A3 : AllIn unitSquare L3 :=
  show w4 ∈ unitSquare ∧ AllIn unitSquare L4 from
    ⟨by unfold w4; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A4⟩

/-- Every waypoint of `L2` lies in `unitSquare`: `L2` begins with the segment `w2 → w3` (followed by `L3`), and `w3` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L3` is handled by `A3`. -/
theorem A2 : AllIn unitSquare L2 :=
  show w3 ∈ unitSquare ∧ AllIn unitSquare L3 from
    ⟨by unfold w3; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A3⟩

/-- Every waypoint of `L1` lies in `unitSquare`: `L1` begins with the segment `w1 → w2` (followed by `L2`), and `w2` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L2` is handled by `A2`. -/
theorem A1 : AllIn unitSquare L1 :=
  show w2 ∈ unitSquare ∧ AllIn unitSquare L2 from
    ⟨by unfold w2; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A2⟩

/-- Every waypoint of `L0` lies in `unitSquare`: `L0` begins with the segment `w0 → w1` (followed by `L1`), and `w1` is in `unitSquare` by `pt_mem` applied to its coordinates, while the remaining tail `L1` is handled by `A1`. -/
theorem A0 : AllIn unitSquare L0 :=
  show w1 ∈ unitSquare ∧ AllIn unitSquare L1 from
    ⟨by unfold w1; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), A1⟩



/-! ## Where `R1` explores the boundary -/

/-- `R1` walks the bottom side from `F` to `D` during `[1/2, 1]`. -/
theorem R1_bot {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) : R1 x = mir (pt x 0) := by
  unfold R1
  rw [S0 (by linarith), G1 (by linarith), mir_pt]
  unfold w1 w2
  rw [go_pt (L := (1 / 2 : ℝ)) (dist_pt_eq (by norm_num) (by norm_num)) (by norm_num)
    (by linarith) (by linarith)]
  exact pt_ext (by field_simp; ring) (by ring)

/-- `R1` walks the left side from `D` to `A` during `[1, 2]`; the conclusion is written as
`mir (pt 1 y) = pt 0 y`, the mirror of `R2`'s right-side statement (hence the name). -/
theorem R1_right {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : R1 (1 + y) = mir (pt 1 y) := by
  unfold R1
  rw [S0 (by linarith), S1 (by linarith), G2 (by linarith), mir_pt]
  unfold w2 w3
  rw [go_pt (L := (1 : ℝ)) (dist_pt_eq (by norm_num) (by norm_num)) (by norm_num)
    (by linarith) (by linarith)]
  exact pt_ext (by ring) (by ring)

/-- `R1` walks the top side from `A` to `E` during `[2, 2 + 389/2500]`. -/
theorem R1_top1 {x : ℝ} (h0 : 1 - 389 / 2500 ≤ x) (h1 : x ≤ 1) : R1 (3 - x) = mir (pt x 1) := by
  unfold R1
  rw [S0 (by linarith), S1 (by linarith), S2 (by linarith), G3 (by linarith), mir_pt]
  unfold w3 w4
  rw [go_pt (L := (389 / 2500 : ℝ)) (dist_pt_eq (by norm_num) (by norm_num)) (by norm_num)
    (by linarith) (by linarith)]
  exact pt_ext (by field_simp; ring) (by ring)

/-- During the first top segment after the detour, from `w4` (the point `E`) to `w11`: for `X` with `389 / 2500 ≤ X` (`h0`) and `X ≤ 20311 / 125000` (`h1`), `R1` at time `124187177 / 50000000 + (X - 389 / 2500)` is at `pt X 1`, i.e. on the top side `y = 1` at first coordinate `X`. The proof rewrites through the segment steps `S0`–`S9` and then `G10` for the `w4 → w11` segment. -/
theorem R1_seg10 {X : ℝ} (h0 : (389 / 2500 : ℝ) ≤ X) (h1 : X ≤ (20311 / 125000 : ℝ)) :
    R1 ((124187177 / 50000000 : ℝ) + (X - (389 / 2500 : ℝ))) = pt X 1 := by
  unfold R1
  rw [S0 (by linarith), S1 (by linarith), S2 (by linarith), S3 (by linarith), S4 (by linarith), S5 (by linarith), S6 (by linarith), S7 (by linarith), S8 (by linarith), S9 (by linarith), G10 (by linarith)]
  unfold w4 w11
  rw [go_pt (L := (861 / 125000 : ℝ)) (dist_pt_eq (by norm_num) (by norm_num)) (by norm_num)
    (by linarith) (by linarith)]
  exact pt_ext (by field_simp; ring) (by ring)

theorem R1_seg11 {X : ℝ} (h0 : (20311 / 125000 : ℝ) ≤ X) (h1 : X ≤ (1403 / 6250 : ℝ)) :
    R1 ((124531577 / 50000000 : ℝ) + (X - (20311 / 125000 : ℝ))) = pt X 1 := by
  unfold R1
  rw [S0 (by linarith), S1 (by linarith), S2 (by linarith), S3 (by linarith), S4 (by linarith), S5 (by linarith), S6 (by linarith), S7 (by linarith), S8 (by linarith), S9 (by linarith), S10 (by linarith), G11 (by linarith)]
  unfold w11 w12
  rw [go_pt (L := (7749 / 125000 : ℝ)) (dist_pt_eq (by norm_num) (by norm_num)) (by norm_num)
    (by linarith) (by linarith)]
  exact pt_ext (by field_simp; ring) (by ring)

theorem R1_seg12 {X : ℝ} (h0 : (1403 / 6250 : ℝ) ≤ X) (h1 : X ≤ (1132 / 3125 : ℝ)) :
    R1 ((127631177 / 50000000 : ℝ) + (X - (1403 / 6250 : ℝ))) = pt X 1 := by
  unfold R1
  rw [S0 (by linarith), S1 (by linarith), S2 (by linarith), S3 (by linarith), S4 (by linarith), S5 (by linarith), S6 (by linarith), S7 (by linarith), S8 (by linarith), S9 (by linarith), S10 (by linarith), S11 (by linarith), G12 (by linarith)]
  unfold w12 w13
  rw [go_pt (L := (861 / 6250 : ℝ)) (dist_pt_eq (by norm_num) (by norm_num)) (by norm_num)
    (by linarith) (by linarith)]
  exact pt_ext (by field_simp; ring) (by ring)

theorem R1_seg13 {X : ℝ} (h0 : (1132 / 3125 : ℝ) ≤ X) (h1 : X ≤ (1 / 2 : ℝ)) :
    R1 ((134519177 / 50000000 : ℝ) + (X - (1132 / 3125 : ℝ))) = pt X 1 := by
  unfold R1
  rw [S0 (by linarith), S1 (by linarith), S2 (by linarith), S3 (by linarith), S4 (by linarith), S5 (by linarith), S6 (by linarith), S7 (by linarith), S8 (by linarith), S9 (by linarith), S10 (by linarith), S11 (by linarith), S12 (by linarith), G13 (by linarith)]
  unfold w13 w14
  rw [go_pt (L := (861 / 6250 : ℝ)) (dist_pt_eq (by norm_num) (by norm_num)) (by norm_num)
    (by linarith) (by linarith)]
  exact pt_ext (by field_simp; ring) (by ring)

/-- `R1` walks the top side from `E` to `M` after its detour. -/
theorem R1_top2 {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1 - 389 / 2500) :
    R1 ((166407177 / 50000000 : ℝ) + -1 * x) = mir (pt x 1) := by
  rw [mir_pt]
  rcases le_or_gt (1 - x) (20311 / 125000 : ℝ) with h10 | h10
  · have e : ((166407177 / 50000000 : ℝ) + -1 * x) = (124187177 / 50000000 : ℝ) + ((1 - x) - (389 / 2500 : ℝ)) := by norm_num; ring
    rw [e]; exact R1_seg10 (by linarith) h10
  rcases le_or_gt (1 - x) (1403 / 6250 : ℝ) with h11 | h11
  · have e : ((166407177 / 50000000 : ℝ) + -1 * x) = (124531577 / 50000000 : ℝ) + ((1 - x) - (20311 / 125000 : ℝ)) := by norm_num; ring
    rw [e]; exact R1_seg11 (by linarith) h11
  rcases le_or_gt (1 - x) (1132 / 3125 : ℝ) with h12 | h12
  · have e : ((166407177 / 50000000 : ℝ) + -1 * x) = (127631177 / 50000000 : ℝ) + ((1 - x) - (1403 / 6250 : ℝ)) := by norm_num; ring
    rw [e]; exact R1_seg12 (by linarith) h12
  · have e : ((166407177 / 50000000 : ℝ) + -1 * x) = (134519177 / 50000000 : ℝ) + ((1 - x) - (1132 / 3125 : ℝ)) := by norm_num; ring
    rw [e]; exact R1_seg13 (by linarith) (by linarith)

/-! ## The certificate -/

/-- A point `p` of the right half of the boundary is **served**: `R2` (the mirror of `R1`) is at
`p` at the time `s`, and `R1` is at a point within `m - s` of `p` at the time `m`, early enough
that both walk back to `p` by `3.4645`. -/
def Good (p : SqPoint) : Prop :=
  ∃ s m : ℝ, 0 ≤ s ∧ R1 s = mir p ∧ dist p (R1 m) ≤ m - s ∧
    m + dist p (R1 m) ≤ (34645 / 10000 : ℝ)


theorem good_bot {v : ℝ} (h0 : (1 / 2 : ℝ) ≤ v) (h1 : v ≤ (1 : ℝ)) : Good (pt v 0) := by
  refine ⟨_, (44644237 / 20000000 : ℝ), ?_, R1_bot (by linarith) (by linarith), ?_⟩
  · linarith
  rw [R1_w5]
  exact aff_piece' (ax := 0) (bx := 1) (ay := 0) (by' := 0) (as := 0) (bs := 1)
    (v0 := (1 / 2 : ℝ)) (v1 := (1 : ℝ)) (T := (34645 / 10000 : ℝ)) (pt_ext (by ring) (by ring)) (by ring) (by norm_num)
    (by unfold w5; apply dist_pt_le <;> norm_num)
    (by unfold w5; apply dist_pt_le <;> norm_num)
    (by unfold w5; apply dist_pt_le <;> norm_num)
    (by unfold w5; apply dist_pt_le <;> norm_num)
    h0 h1

theorem good_right0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (9 / 1250 : ℝ)) : Good (pt 1 v) := by
  refine ⟨_, (223310001 / 100000000 : ℝ), ?_, R1_right (by linarith) (by linarith), ?_⟩
  · linarith
  rw [R1_w6]
  exact aff_piece' (ax := 1) (bx := 0) (ay := 0) (by' := 1) (as := 1) (bs := 1)
    (v0 := (0 : ℝ)) (v1 := (9 / 1250 : ℝ)) (T := (34645 / 10000 : ℝ)) (pt_ext (by ring) (by ring)) (by ring) (by norm_num)
    (by unfold w6; apply dist_pt_le <;> norm_num)
    (by unfold w6; apply dist_pt_le <;> norm_num)
    (by unfold w6; apply dist_pt_le <;> norm_num)
    (by unfold w6; apply dist_pt_le <;> norm_num)
    h0 h1

theorem good_right1 {v : ℝ} (h0 : (9 / 1250 : ℝ) ≤ v) (h1 : v ≤ (93 / 200 : ℝ)) : Good (pt 1 v) := by
  refine ⟨_, (23121459 / 10000000 : ℝ), ?_, R1_right (by linarith) (by linarith), ?_⟩
  · linarith
  rw [R1_w7]
  exact aff_piece' (ax := 1) (bx := 0) (ay := 0) (by' := 1) (as := 1) (bs := 1)
    (v0 := (9 / 1250 : ℝ)) (v1 := (93 / 200 : ℝ)) (T := (34645 / 10000 : ℝ)) (pt_ext (by ring) (by ring)) (by ring) (by norm_num)
    (by unfold w7; apply dist_pt_le <;> norm_num)
    (by unfold w7; apply dist_pt_le <;> norm_num)
    (by unfold w7; apply dist_pt_le <;> norm_num)
    (by unfold w7; apply dist_pt_le <;> norm_num)
    h0 h1

theorem good_right2 {v : ℝ} (h0 : (93 / 200 : ℝ) ≤ v) (h1 : v ≤ (1009 / 2000 : ℝ)) : Good (pt 1 v) := by
  refine ⟨_, (246747193 / 100000000 : ℝ), ?_, R1_right (by linarith) (by linarith), ?_⟩
  · linarith
  rw [R1_w9]
  exact aff_piece' (ax := 1) (bx := 0) (ay := 0) (by' := 1) (as := 1) (bs := 1)
    (v0 := (93 / 200 : ℝ)) (v1 := (1009 / 2000 : ℝ)) (T := (34645 / 10000 : ℝ)) (pt_ext (by ring) (by ring)) (by ring) (by norm_num)
    (by unfold w9; apply dist_pt_le <;> norm_num)
    (by unfold w9; apply dist_pt_le <;> norm_num)
    (by unfold w9; apply dist_pt_le <;> norm_num)
    (by unfold w9; apply dist_pt_le <;> norm_num)
    h0 h1

theorem good_right3 {v : ℝ} (h0 : (1009 / 2000 : ℝ) ≤ v) (h1 : v ≤ (53 / 100 : ℝ)) : Good (pt 1 v) := by
  refine ⟨_, (124531577 / 50000000 : ℝ), ?_, R1_right (by linarith) (by linarith), ?_⟩
  · linarith
  rw [R1_w11]
  exact aff_piece' (ax := 1) (bx := 0) (ay := 0) (by' := 1) (as := 1) (bs := 1)
    (v0 := (1009 / 2000 : ℝ)) (v1 := (53 / 100 : ℝ)) (T := (34645 / 10000 : ℝ)) (pt_ext (by ring) (by ring)) (by ring) (by norm_num)
    (by unfold w11; apply dist_pt_le <;> norm_num)
    (by unfold w11; apply dist_pt_le <;> norm_num)
    (by unfold w11; apply dist_pt_le <;> norm_num)
    (by unfold w11; apply dist_pt_le <;> norm_num)
    h0 h1

theorem good_right4 {v : ℝ} (h0 : (53 / 100 : ℝ) ≤ v) (h1 : v ≤ (73 / 100 : ℝ)) : Good (pt 1 v) := by
  refine ⟨_, (127631177 / 50000000 : ℝ), ?_, R1_right (by linarith) (by linarith), ?_⟩
  · linarith
  rw [R1_w12]
  exact aff_piece' (ax := 1) (bx := 0) (ay := 0) (by' := 1) (as := 1) (bs := 1)
    (v0 := (53 / 100 : ℝ)) (v1 := (73 / 100 : ℝ)) (T := (34645 / 10000 : ℝ)) (pt_ext (by ring) (by ring)) (by ring) (by norm_num)
    (by unfold w12; apply dist_pt_le <;> norm_num)
    (by unfold w12; apply dist_pt_le <;> norm_num)
    (by unfold w12; apply dist_pt_le <;> norm_num)
    (by unfold w12; apply dist_pt_le <;> norm_num)
    h0 h1

theorem good_right5 {v : ℝ} (h0 : (73 / 100 : ℝ) ≤ v) (h1 : v ≤ (1 : ℝ)) : Good (pt 1 v) := by
  refine ⟨_, (134519177 / 50000000 : ℝ), ?_, R1_right (by linarith) (by linarith), ?_⟩
  · linarith
  rw [R1_w13]
  exact aff_piece' (ax := 1) (bx := 0) (ay := 0) (by' := 1) (as := 1) (bs := 1)
    (v0 := (73 / 100 : ℝ)) (v1 := (1 : ℝ)) (T := (34645 / 10000 : ℝ)) (pt_ext (by ring) (by ring)) (by ring) (by norm_num)
    (by unfold w13; apply dist_pt_le <;> norm_num)
    (by unfold w13; apply dist_pt_le <;> norm_num)
    (by unfold w13; apply dist_pt_le <;> norm_num)
    (by unfold w13; apply dist_pt_le <;> norm_num)
    h0 h1

theorem good_top1 {v : ℝ} (h0 : (2111 / 2500 : ℝ) ≤ v) (h1 : v ≤ (1 : ℝ)) : Good (pt v 1) := by
  refine ⟨_, (134519177 / 50000000 : ℝ), ?_, R1_top1 (by linarith) (by linarith), ?_⟩
  · linarith
  rw [R1_w13]
  exact aff_piece' (ax := 0) (bx := 1) (ay := 1) (by' := 0) (as := 3) (bs := -1)
    (v0 := (2111 / 2500 : ℝ)) (v1 := (1 : ℝ)) (T := (34645 / 10000 : ℝ)) (pt_ext (by ring) (by ring)) (by ring) (by norm_num)
    (by unfold w13; apply dist_pt_le <;> norm_num)
    (by unfold w13; apply dist_pt_le <;> norm_num)
    (by unfold w13; apply dist_pt_le <;> norm_num)
    (by unfold w13; apply dist_pt_le <;> norm_num)
    h0 h1

theorem good_top2 {v : ℝ} (h0 : (1 / 2 : ℝ) ≤ v) (h1 : v ≤ (2111 / 2500 : ℝ)) : Good (pt v 1) := by
  refine ⟨_, (141407177 / 50000000 : ℝ), ?_, R1_top2 (x := v) (by linarith) (by linarith), ?_⟩
  · linarith
  rw [R1_w14]
  exact aff_piece' (ax := 0) (bx := 1) (ay := 1) (by' := 0) (as := (166407177 / 50000000 : ℝ)) (bs := -1)
    (v0 := (1 / 2 : ℝ)) (v1 := (2111 / 2500 : ℝ)) (T := (34645 / 10000 : ℝ)) (pt_ext (by ring) (by ring)) (by ring) (by norm_num)
    (by unfold w14; apply dist_pt_le <;> norm_num)
    (by unfold w14; apply dist_pt_le <;> norm_num)
    (by unfold w14; apply dist_pt_le <;> norm_num)
    (by unfold w14; apply dist_pt_le <;> norm_num)
    h0 h1


theorem good_right {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Good (pt 1 y) := by
  rcases le_or_gt y (9 / 1250) with a | a
  · exact good_right0 h0 a
  rcases le_or_gt y (93 / 200) with b | b
  · exact good_right1 (by norm_num at a ⊢; linarith) (by norm_num at b ⊢; linarith)
  rcases le_or_gt y (1009 / 2000) with c | c
  · exact good_right2 (by norm_num at b ⊢; linarith) (by norm_num at c ⊢; linarith)
  rcases le_or_gt y (53 / 100) with d | d
  · exact good_right3 (by norm_num at c ⊢; linarith) (by norm_num at d ⊢; linarith)
  rcases le_or_gt y (73 / 100) with f | f
  · exact good_right4 (by norm_num at d ⊢; linarith) (by norm_num at f ⊢; linarith)
  · exact good_right5 (by norm_num at f ⊢; linarith) h1

theorem good_top {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) : Good (pt x 1) := by
  rcases le_or_gt x (1 - 389 / 2500) with a | a
  · exact good_top2 (by norm_num at h0 ⊢; linarith) (by norm_num at a ⊢; linarith)
  · exact good_top1 (by norm_num at a ⊢; linarith) h1

/-- **Every exit of the right half of the boundary is served.** -/
theorem good_of_exit {p : SqPoint} (hp : SquareExit p) (hx : 1 / 2 ≤ p 0) : Good p := by
  obtain ⟨hm, i, hi⟩ := hp
  have h0 := hm 0
  have h1 := hm 1
  rw [pt_coords p]
  fin_cases i
  · have hi' : p 0 = 0 ∨ p 0 = 1 := hi
    rcases hi' with h | h
    · linarith
    · rw [h]; exact good_right h1.1 h1.2
  · have hi' : p 1 = 0 ∨ p 1 = 1 := hi
    rcases hi' with h | h
    · rw [h]; exact good_bot (by norm_num at hx ⊢; linarith) h0.2
    · rw [h]; exact good_top hx h0.2

/-- The baselines: `R1`, and its mirror image `R2`. -/
noncomputable def theBase (i : Fin 2) (t : ℝ) : SqPoint := if i = 0 then R1 t else mir (R1 t)

theorem R1_lip : EvacuationRows.Split.Lip1 R1 := poly_lip L0 w0 V0

theorem R1_mem (t : ℝ) : R1 t ∈ unitSquare :=
  poly_mem EvacuationPolygons.convex_unitSquare L0 w0
    (by unfold w0; exact pt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)) A0 t

theorem R1_start : R1 0 = EvacuationPolygons.squareCentroid := by
  unfold R1
  rw [poly_start V0 rfl, pt_coords EvacuationPolygons.squareCentroid,
    EvacuationPolygons.squareCentroid_coord, EvacuationPolygons.squareCentroid_coord]
  unfold w0; exact pt_ext (by norm_num) (by norm_num)

/-- **The meeting plan** with the deadline `3.4645`. -/
noncomputable def thePlan : SquarePlan ((34645 : ℝ) / 10000) where
  base := theBase
  start := fun i => by
    unfold theBase
    split_ifs
    · exact R1_start
    · rw [R1_start, mir_centroid]
  speed := fun i => by
    apply EvacuationRows.Split.Lip1.speedBounded
    unfold theBase
    split_ifs
    · exact R1_lip
    · intro s t hs hst
      show dist (mir (R1 s)) (mir (R1 t)) ≤ t - s
      rw [dist_mir]; exact R1_lip s t hs hst
  inside := fun i t _ => by
    unfold theBase
    split_ifs
    · exact R1_mem t
    · exact mir_mem (R1_mem t)
  pickup := fun p hp => by
    by_cases hx : 1 / 2 ≤ p 0
    · obtain ⟨s, m, hs, hR, hd, hT⟩ := good_of_exit hp hx
      refine ⟨1, 0, by decide, s, m, hs, ?_, ?_, ?_⟩
      · show (if (1 : Fin 2) = 0 then R1 s else mir (R1 s)) = p
        rw [ite_eq_right (by decide), hR, mir_mir]
      · show dist p (if (0 : Fin 2) = 0 then R1 m else mir (R1 m)) ≤ m - s
        rw [ite_eq_left rfl]; exact hd
      · show m + dist p (if (0 : Fin 2) = 0 then R1 m else mir (R1 m)) ≤ 34645 / 10000
        rw [ite_eq_left rfl]; linarith
    · have hq : 1 / 2 ≤ (mir p) 0 := by
        show 1 / 2 ≤ 1 - p 0
        linarith
      obtain ⟨s, m, hs, hR, hd, hT⟩ := good_of_exit (mir_exit hp) hq
      have hd' : dist p (mir (R1 m)) = dist (mir p) (R1 m) := by
        rw [← dist_mir, mir_mir]
      refine ⟨0, 1, by decide, s, m, hs, ?_, ?_, ?_⟩
      · show (if (0 : Fin 2) = 0 then R1 s else mir (R1 s)) = p
        rw [ite_eq_left rfl, hR, mir_mir]
      · show dist p (if (1 : Fin 2) = 0 then R1 m else mir (R1 m)) ≤ m - s
        rw [ite_eq_right (by decide), hd']; exact hd
      · show m + dist p (if (1 : Fin 2) = 0 then R1 m else mir (R1 m)) ≤ 34645 / 10000
        rw [ite_eq_right (by decide), hd']; linarith

/-- **[Chuangpishit2020Triangles] Thm 4.2**: two face-to-face robots evacuate the unit square
from its centre by the time `3.4645`, over the generated model. -/
theorem obligation_Chuangpishit2020Triangles_square_two_f2f_0 :
    Claims.evacuation.obligation_Chuangpishit2020Triangles_square_two_f2f_0
      Models.model_square_two_f2f Models.model_square_two_f2f_assumptions :=
  upper_of_square_plan thePlan


end MobilityMatters.Survey.Evacuation.RowsSquareTwoF2f
