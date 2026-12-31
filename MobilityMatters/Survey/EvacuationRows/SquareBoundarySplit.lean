module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.TriangleBoundarySplit
public import MobilityMatters.Survey.EvacuationRows.Shared.FirsthitSpec
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.SquareBoundaryTwoWireless

@[expose] public section

/-!
# Two wireless robots starting on the boundary of the square: `1 + x + √(1+(1−2x)²)`

(11 Nov 2026.)  [Czyzowicz2015Wireless] Theorem 6, upper bound: two robots that start together
at a point `s` of the boundary of the unit square, at distance `x ≤ 1/2` from the nearest
corner `A`, evacuate in time `1 + x + d`, `d = √(1 + (1−2x)²)`.

**The frame.**  Label the square `A, B, C, D` with `s` on `[A, B]` at distance `x` from `A`,
`C` above `A` and `D` above `B`: in the frame `f` (one of eight, `frameOf s`) the corner
`(a, b)` of the frame is `pt f a b`, so `A = pt f 0 0`, `B = pt f 1 0`, `C = pt f 0 1`,
`D = pt f 1 1` and `s = pt f x 0` (`frame_start`).  Distances in the frame are Euclidean
(`dist_pt`).

**The strategy** (`sqs`).  Robot `0` walks `s → A → C → D`, robot `1` walks `s → B → D → C`,
at unit speed; at the first time `F` some robot is at the exit it broadcasts, and both walk
straight to it.  In the frame the walkers are at

* `t ≤ x`:           `(x − t, 0)` and `(x + t, 0)`, apart `2t`;
* `x ≤ t ≤ 1 − x`:    `(0, t − x)` and `(x + t, 0)`, apart at most `d`;
* `1 − x ≤ t ≤ 1 + x`: `(0, t − x)` and `(1, t − 1 + x)`, apart exactly `d`;
* `1 + x ≤ t ≤ 2 − x`: `(u, 1)` and `(1, 2x + u)`, `u = t − 1 − x`, apart at most `d − u`
  (`3a² ≤ 4a` for `a = 1 − 2x`);
* `2 − x ≤ t ≤ 2`:    `(t − 1 − x, 1)` and `(3 − x − t, 1)`, apart `4 − 2t`;

so at the time `t ≤ 2` they are at most `1 + x + d − t` apart (`walkers_close`), and every
point of the boundary is reached by the time `2` (`covered`).  Every robot is at the exit by
`1 + x + d`, the strategy's `startBound`.
-/

namespace MobilityMatters.Survey.EvacuationRows.SquareBoundarySplit

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.Polygons
open MobilityMatters.Survey.EvacuationRows.Split
open MobilityMatters.Survey.EvacuationRows.Polyline (clampUnit clampUnit_of_mem)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. The eight frames of the square -/

/-- The corner `A` of the frame, its first coordinate. -/
def ax : Fin 8 → ℝ := ![0, 1, 0, 1, 0, 0, 1, 1]
/-- The corner `A` of the frame, its second coordinate. -/
def ay : Fin 8 → ℝ := ![0, 0, 1, 1, 0, 1, 0, 1]
/-- The direction `A → B` of the frame. -/
def ux : Fin 8 → ℝ := ![1, -1, 1, -1, 0, 0, 0, 0]
/-- The direction `A → B` of the frame `f`, its second coordinate. -/
def uy : Fin 8 → ℝ := ![0, 0, 0, 0, 1, -1, 1, -1]
/-- The direction `A → C` of the frame (inwards). -/
def vx : Fin 8 → ℝ := ![0, 0, 0, 0, 1, 1, -1, -1]
/-- The direction `A → C` of the frame `f` (inwards), its second coordinate. -/
def vy : Fin 8 → ℝ := ![1, 1, -1, -1, 0, 0, 0, 0]

/-- The point of coordinates `(a, b)` in the frame `f`. -/
noncomputable def pt (f : Fin 8) (a b : ℝ) : E :=
  !₂[ax f + a * ux f + b * vx f, ay f + a * uy f + b * vy f]

/-- The frame directions are orthonormal: the `A → B` direction `(ux f, uy f)` and the `A → C` direction `(vx f, vy f)` are both unit vectors and are orthogonal to each other. -/
theorem frame_orth (f : Fin 8) :
    ux f ^ 2 + uy f ^ 2 = 1 ∧ vx f ^ 2 + vy f ^ 2 = 1 ∧ ux f * vx f + uy f * vy f = 0 := by
  fin_cases f <;> norm_num [ux, uy, vx, vy]

/-- The coordinate rows of the frame `f` are orthonormal: `(ux f, vx f)` and `(uy f, vy f)` are both unit vectors and are orthogonal to each other. -/
theorem frame_rows (f : Fin 8) :
    ux f ^ 2 + vx f ^ 2 = 1 ∧ uy f ^ 2 + vy f ^ 2 = 1 ∧ ux f * uy f + vx f * vy f = 0 := by
  fin_cases f <;> norm_num [ux, uy, vx, vy]

/-- **Distances in the frame are Euclidean.** -/
theorem dist_pt (f : Fin 8) (a b a' b' : ℝ) :
    dist (pt f a b) (pt f a' b') = Real.sqrt ((a - a') ^ 2 + (b - b') ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := frame_orth f
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  simp
  linear_combination (a - a') ^ 2 * h1 + (b - b') ^ 2 * h2 + 2 * (a - a') * (b - b') * h3

/-- If `L` is nonnegative and the squared difference of the frame coordinates `(a, b)` and `(a', b')` equals `L ^ 2`, then the Euclidean distance from `pt f a b` to `pt f a' b'` is `L`. -/
theorem dist_pt_eq (f : Fin 8) {a b a' b' L : ℝ} (hL : 0 ≤ L)
    (h : (a - a') ^ 2 + (b - b') ^ 2 = L ^ 2) : dist (pt f a b) (pt f a' b') = L := by
  rw [dist_pt, h, Real.sqrt_sq hL]

/-- Affine interpolation in the frame is interpolation of frame coordinates: the point at parameter `θ` on the segment from `pt f a b` to `pt f a' b'` is `pt f` at `(a + θ * (a' - a), b + θ * (b' - b))`. -/
theorem lineMap_pt (f : Fin 8) (a b a' b' θ : ℝ) :
    AffineMap.lineMap (pt f a b) (pt f a' b') θ = pt f (a + θ * (a' - a)) (b + θ * (b' - b)) := by
  ext j
  fin_cases j <;> simp [pt, AffineMap.lineMap_apply_module] <;> ring

/-- A straight walk in the frame. -/
theorem go_pt (f : Fin 8) {a b a' b' L t : ℝ} (hL : 0 < L)
    (h : (a - a') ^ 2 + (b - b') ^ 2 = L ^ 2) (ht0 : 0 ≤ t) (htL : t ≤ L) :
    go (pt f a b) (pt f a' b') t = pt f (a + t / L * (a' - a)) (b + t / L * (b' - b)) := by
  unfold go
  rw [dist_pt_eq f hL.le h, clampUnit_of_mem (div_nonneg ht0 hL.le) ((div_le_one hL).mpr htL),
    lineMap_pt]

/-- A walk of length `1` along a side, in the frame. -/
theorem go_side (f : Fin 8) {a b a' b' t : ℝ} (h : (a - a') ^ 2 + (b - b') ^ 2 = 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    go (pt f a b) (pt f a' b') t = pt f (a + t * (a' - a)) (b + t * (b' - b)) := by
  rw [go_pt f one_pos (by rw [h]; norm_num) ht0 ht1, div_one]

/-- If `0 ≤ a ≤ 1` and `0 ≤ b ≤ 1`, then the point `pt f a b` of frame coordinates `(a, b)` lies in `unitSquare`. -/
theorem pt_mem (f : Fin 8) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    pt f a b ∈ unitSquare := by
  intro i
  fin_cases i <;> fin_cases f <;> simp [pt, ax, ay, ux, uy, vx, vy] <;>
    constructor <;> linarith

/-- The first coordinate of `p` in the frame. -/
def ca (f : Fin 8) (p : E) : ℝ := (p 0 - ax f) * ux f + (p 1 - ay f) * uy f
/-- The second coordinate of `p` in the frame. -/
def cb (f : Fin 8) (p : E) : ℝ := (p 0 - ax f) * vx f + (p 1 - ay f) * vy f

/-- Every point `p` is reconstructed from its frame coordinates: `p = pt f (ca f p) (cb f p)`, where `ca f p` and `cb f p` are the first and second frame coordinates of `p`. -/
theorem pt_coords (f : Fin 8) (p : E) : p = pt f (ca f p) (cb f p) := by
  obtain ⟨h1, h2, h3⟩ := frame_rows f
  ext j
  fin_cases j
  · simp [pt, ca, cb]
    linear_combination (-(p 0 - ax f)) * h1 - (p 1 - ay f) * h3
  · simp [pt, ca, cb]
    linear_combination (-(p 1 - ay f)) * h2 - (p 0 - ax f) * h3

/-- The corners of the square. -/
def corners : Set E := {!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]}

/-- **The corners of the square are the corners of every frame.** -/
theorem corner_pt (f : Fin 8) {c : E} (hc : c ∈ corners) :
    (ca f c = 0 ∨ ca f c = 1) ∧ (cb f c = 0 ∨ cb f c = 1) := by
  rcases hc with rfl | rfl | rfl | rfl <;> fin_cases f <;>
    norm_num [ca, cb, ax, ay, ux, uy, vx, vy]

/-- The frame origin `pt f 0 0`, the corner `A` of the frame `f`, is one of the corners of the square. -/
theorem A_corner (f : Fin 8) : pt f 0 0 ∈ corners := by
  fin_cases f <;> simp [corners, pt, ax, ay, ux, uy, vx, vy]

/-- **Every point of the boundary is on a side of the frame.** -/
theorem cover_pt (f : Fin 8) {e : E} (he : SquareExit e) :
    0 ≤ ca f e ∧ ca f e ≤ 1 ∧ 0 ≤ cb f e ∧ cb f e ≤ 1 ∧
      (ca f e = 0 ∨ ca f e = 1 ∨ cb f e = 0 ∨ cb f e = 1) := by
  obtain ⟨hmem, i, hi⟩ := he
  have h0 := hmem 0
  have h1 := hmem 1
  simp only [Set.mem_Icc] at h0 h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · fin_cases f <;> simp [ca, ax, ay, ux, uy] <;> linarith
  · fin_cases f <;> simp [ca, ax, ay, ux, uy] <;> linarith
  · fin_cases f <;> simp [cb, ax, ay, vx, vy] <;> linarith
  · fin_cases f <;> simp [cb, ax, ay, vx, vy] <;> linarith
  · fin_cases i <;> rcases hi with hi | hi <;> fin_cases f <;>
      simp at hi <;> norm_num [ca, cb, ax, ay, ux, uy, vx, vy, hi]

/-! ## 2. The frame of a start -/

open Classical in
/-- The frame of the start `s`: its side, and its nearest corner on that side. -/
noncomputable def frameOf (s : E) : Fin 8 :=
  if s 1 = 0 then (if s 0 ≤ 1 / 2 then 0 else 1)
  else if s 1 = 1 then (if s 0 ≤ 1 / 2 then 2 else 3)
  else if s 0 = 0 then (if s 1 ≤ 1 / 2 then 4 else 5)
  else (if s 1 ≤ 1 / 2 then 6 else 7)

set_option linter.unusedSimpArgs false in
/-- **A start on the boundary is at `(x, 0)` of its frame**, with `x ≤ 1/2`. -/
theorem frame_start {s : E} (hs : SquareExit s) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 / 2 ∧ s = pt (frameOf s) x 0 := by
  obtain ⟨hmem, i, hi⟩ := hs
  have h0 := hmem 0
  have h1 := hmem 1
  simp only [Set.mem_Icc] at h0 h1
  have key : ∀ f : Fin 8, cb f s = 0 → 0 ≤ ca f s → ca f s ≤ 1 / 2 →
      ∃ x, 0 ≤ x ∧ x ≤ 1 / 2 ∧ s = pt f x 0 := fun f hb h0 h1 =>
    ⟨ca f s, h0, h1, by conv_lhs => rw [pt_coords f s, hb]⟩
  unfold frameOf
  split_ifs with c1 c2 c3 c4 c5 c6 c7
  all_goals apply key
  all_goals try (simp [ca, cb, ax, ay, ux, uy, vx, vy]; linarith)
  all_goals
    have hs0 : s 0 = 1 := by
      fin_cases i <;> rcases hi with hi | hi <;> simp at hi <;> first | exact hi | (exfalso; tauto)
    simp [ca, cb, ax, ay, ux, uy, vx, vy]
    linarith

/-! ## 3. Walks of three legs -/

/-- To `P`, then along `[P, Q]` (of length `1`), then to `R`. -/
noncomputable def walk (s P Q R : E) : ℝ → E :=
  glue (dist s P) (go s P) (glue 1 (go P Q) (go Q R))

/-- If `dist P Q ≤ 1`, the two legs of `walk` meet at `Q`: the start of the `Q → R` leg, `go Q R 0`, equals the end of the `P → Q` leg, `go P Q 1`. -/
theorem walk_inner_join {P Q R : E} (hPQ : dist P Q ≤ 1) : go Q R 0 = go P Q 1 := by
  rw [go_zero, go_reach _ _ hPQ]

/-- The joined second and third legs of `walk s P Q R` start where the first leg ends: at time `0` the glue of `go P Q` and `go Q R` is at `P`, the same point as `go s P (dist s P)`. -/
theorem walk_join (s P Q R : E) : glue 1 (go P Q) (go Q R) 0 = go s P (dist s P) := by
  rw [glue_before _ _ zero_le_one, go_zero, go_reach _ _ le_rfl]

/-- If `dist P Q ≤ 1`, then `walk s P Q R` is `1`-Lipschitz (`Lip1`): each of its three legs is a unit-speed walk, and the joins at `P` and `Q` agree. -/
theorem walk_lip (s : E) {P Q R : E} (hPQ : dist P Q ≤ 1) : Lip1 (walk s P Q R) :=
  glue_lip dist_nonneg (go_lip1 _ _)
    (glue_lip zero_le_one (go_lip1 _ _) (go_lip1 _ _) (walk_inner_join hPQ)) (walk_join s P Q R)

/-- At time `0`, `walk s P Q R` is at its start `s`, before any of its three legs has moved. -/
theorem walk_zero (s P Q R : E) : walk s P Q R 0 = s := by
  unfold walk; rw [glue_before _ _ dist_nonneg, go_zero]

/-- If `D` is convex (`hD`) and all four points `s`, `P`, `Q` and `R` lie in `D`, then every point of the walk `walk s P Q R` at a nonnegative time `t` (`ht`) lies in `D`, since each leg is a straight `go` between points of `D`. -/
theorem walk_mem {D : Set E} (hD : Convex ℝ D) {s P Q R : E} (hs : s ∈ D) (hP : P ∈ D)
    (hQ : Q ∈ D) (hR : R ∈ D) (t : ℝ) (ht : 0 ≤ t) : walk s P Q R t ∈ D :=
  glue_mem (fun t _ => go_mem hD hs hP t)
    (glue_mem (fun t _ => go_mem hD hP hQ t) (fun t _ => go_mem hD hQ hR t)) t ht

/-- While `t ≤ dist s P` (`ht`), the walk `walk s P Q R` is still on its first leg, so it is at `go s P t`. -/
theorem walk_first (s P Q R : E) {t : ℝ} (ht : t ≤ dist s P) : walk s P Q R t = go s P t := by
  unfold walk; rw [glue_before _ _ ht]

/-- At time `dist s P + τ`, with `0 ≤ τ ≤ 1` (`h0`, `h1`), the walk `walk s P Q R` is on its second leg from `P` to `Q`, so it is at `go P Q τ`. The hypothesis `_hPQ : dist P Q ≤ 1` says that this leg has length at most `1`; the proof does not use it. -/
theorem walk_second (s P Q R : E) (_hPQ : dist P Q ≤ 1) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    walk s P Q R (dist s P + τ) = go P Q τ := by
  unfold walk
  rw [glue_after (walk_join s P Q R) h0, glue_before _ _ h1]

/-- At time `dist s P + (1 + σ)`, with `σ ≥ 0` (`h0`), the walk `walk s P Q R` is on its third leg from `Q` to `R`, so it is at `go Q R σ`. The hypothesis `hPQ : dist P Q ≤ 1` makes the second leg fit in the unit interval used by the join in `walk`. -/
theorem walk_third (s P Q R : E) (hPQ : dist P Q ≤ 1) {σ : ℝ} (h0 : 0 ≤ σ) :
    walk s P Q R (dist s P + (1 + σ)) = go Q R σ := by
  unfold walk
  rw [glue_after (walk_join s P Q R) (by linarith), glue_after (walk_inner_join hPQ) h0]

/-! ## 4. The two walkers in the frame -/

/-- Robot `0`: `s → A → C → D`. -/
noncomputable def W0 (s : E) : ℝ → E :=
  walk s (pt (frameOf s) 0 0) (pt (frameOf s) 0 1) (pt (frameOf s) 1 1)

/-- Robot `1`: `s → B → D → C`. -/
noncomputable def W1 (s : E) : ℝ → E :=
  walk s (pt (frameOf s) 1 0) (pt (frameOf s) 1 1) (pt (frameOf s) 0 1)

section positions

variable {s : E} {f : Fin 8} {x : ℝ} (hf : frameOf s = f) (hs : s = pt f x 0)
  (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
include hf hs hx0

omit hf in
/-- Given `hs : s = pt f x 0` and `hx0 : 0 ≤ x`, the distance from the start `s` to the frame corner `A = pt f 0 0` is `x`. -/
theorem dA : dist s (pt f 0 0) = x := by
  rw [hs]; exact dist_pt_eq f hx0 (by ring)

/-- Given `hf : frameOf s = f`, `hs : s = pt f x 0` and `hx0 : 0 ≤ x`, robot `0`'s walk `W0 s` on its first leg, for `0 ≤ t ≤ x` (`ht0`, `htx`), is at the frame point `pt f (x - t) 0`: it moves from `s` towards `A = pt f 0 0` along the bottom side. -/
theorem W0_a {t : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ x) : W0 s t = pt f (x - t) 0 := by
  have hd := dA hs hx0
  unfold W0; rw [hf, walk_first _ _ _ _ (by rw [hd]; exact htx), hs]
  rcases hx0.eq_or_lt with h | h
  · subst h
    have : t = 0 := by linarith
    subst this
    rw [go_zero]; norm_num
  · rw [go_pt f h (by ring) ht0 htx]
    congr 1 <;> field_simp <;> ring

/-- Given `hf : frameOf s = f`, `hs : s = pt f x 0` and `hx0 : 0 ≤ x`, at time `x + τ` with `0 ≤ τ ≤ 1` (`h0`, `h1`), robot `0`'s walk `W0 s` is on its second leg from `A = pt f 0 0` to `C = pt f 0 1`, at the frame point `pt f 0 τ`. -/
theorem W0_b {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : W0 s (x + τ) = pt f 0 τ := by
  have hd := dA hs hx0
  unfold W0; rw [hf, ← hd, walk_second _ _ _ _ (dist_pt_eq f zero_le_one (by ring)).le h0 h1,
    go_side f (by ring) h0 h1]
  congr 1 <;> ring

/-- Given `hf : frameOf s = f`, `hs : s = pt f x 0` and `hx0 : 0 ≤ x`, at time `x + (1 + σ)` with `0 ≤ σ ≤ 1` (`h0`, `h1`), robot `0`'s walk `W0 s` is on its third leg from `C = pt f 0 1` to `D = pt f 1 1`, at the frame point `pt f σ 1`. -/
theorem W0_c {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : W0 s (x + (1 + σ)) = pt f σ 1 := by
  have hd := dA hs hx0
  unfold W0; rw [hf, ← hd, walk_third _ _ _ _ (dist_pt_eq f zero_le_one (by ring)).le h0,
    go_side f (by ring) h0 h1]
  congr 1 <;> ring

include hx1

omit hf hx0 in
/-- Given `hs : s = pt f x 0` and `hx1 : x ≤ 1 / 2`, the distance from the start `s` to the frame corner `B = pt f 1 0` is `1 - x`. -/
theorem dB : dist s (pt f 1 0) = 1 - x := by
  rw [hs]; exact dist_pt_eq f (by linarith) (by ring)

omit hx0 in
/-- Given `hf : frameOf s = f`, `hs : s = pt f x 0` and `hx1 : x ≤ 1 / 2`, robot `1`'s walk `W1 s` on its first leg, for `0 ≤ t ≤ 1 - x` (`ht0`, `htx`), is at the frame point `pt f (x + t) 0`: it moves from `s` towards `B = pt f 1 0` along the bottom side. -/
theorem W1_a {t : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ 1 - x) : W1 s t = pt f (x + t) 0 := by
  have hd := dB hs hx1
  unfold W1; rw [hf, walk_first _ _ _ _ (by rw [hd]; exact htx), hs,
    go_pt f (by linarith : (0:ℝ) < 1 - x) (by ring) ht0 htx]
  have hne : (1 - x) ≠ 0 := (by linarith : (0:ℝ) < 1 - x).ne'
  congr 1
  · field_simp
  · ring

omit hx0 in
/-- Given `hf : frameOf s = f`, `hs : s = pt f x 0` and `hx1 : x ≤ 1 / 2`, at time `(1 - x) + τ` with `0 ≤ τ ≤ 1` (`h0`, `h1`), robot `1`'s walk `W1 s` is on its second leg from `B = pt f 1 0` to `D = pt f 1 1`, at the frame point `pt f 1 τ`. -/
theorem W1_b {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : W1 s ((1 - x) + τ) = pt f 1 τ := by
  have hd := dB hs hx1
  unfold W1; rw [hf, ← hd, walk_second _ _ _ _ (dist_pt_eq f zero_le_one (by ring)).le h0 h1,
    go_side f (by ring) h0 h1]
  congr 1 <;> ring

omit hx0 in
theorem W1_c {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    W1 s ((1 - x) + (1 + σ)) = pt f (1 - σ) 1 := by
  have hd := dB hs hx1
  unfold W1; rw [hf, ← hd, walk_third _ _ _ _ (dist_pt_eq f zero_le_one (by ring)).le h0,
    go_side f (by ring) h0 h1]
  congr 1 <;> ring

end positions

/-- The diagonal `d = √(1 + (1 − 2x)²)` of the source. -/
noncomputable def dd (x : ℝ) : ℝ := Real.sqrt (1 + (1 - 2 * x) ^ 2)

theorem dd_facts {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 ≤ dd x ∧ dd x ^ 2 = 1 + (1 - 2 * x) ^ 2 ∧ 2 * dd x ≤ 2 + (1 - 2 * x) := by
  refine ⟨?_, Real.sq_sqrt (by positivity), ?_⟩
  · rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · have h : dd x ≤ (2 + (1 - 2 * x)) / 2 := by
      unfold dd
      rw [show (2 + (1 - 2 * x)) / 2 = Real.sqrt (((2 + (1 - 2 * x)) / 2) ^ 2) by
        rw [Real.sqrt_sq (by linarith)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith

theorem sqrt_le_of {X Y : ℝ} (hY : 0 ≤ Y) (h : X ≤ Y ^ 2) : Real.sqrt X ≤ Y :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hY)

/-- **The two walkers are close**: at the time `t ≤ 2` they are at most `1 + x + d − t` apart. -/
theorem walkers_close {s : E} {f : Fin 8} {x : ℝ} (hf : frameOf s = f) (hs : s = pt f x 0)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    dist (W0 s t) (W1 s t) ≤ 1 + x + dd x - t := by
  obtain ⟨hd1, hdsq, hd2⟩ := dd_facts hx0 hx1
  rcases le_total t x with h1 | h1
  · rw [W0_a hf hs hx0 ht0 h1, W1_a hf hs hx1 ht0 (by linarith), dist_pt]
    apply sqrt_le_of (by linarith)
    have hY : 2 * t ≤ 1 + x + dd x - t := by linarith
    nlinarith
  rcases le_total t (1 - x) with h2 | h2
  · have e0 := W0_b hf hs hx0 (τ := t - x) (by linarith) (by linarith)
    rw [show x + (t - x) = t by ring] at e0
    rw [e0, W1_a hf hs hx1 ht0 h2, dist_pt]
    apply sqrt_le_of (by linarith)
    have hX : (0 - (x + t)) ^ 2 + (t - x - 0) ^ 2 ≤ dd x ^ 2 := by
      rw [hdsq]; nlinarith
    have hY : dd x ≤ 1 + x + dd x - t := by linarith
    nlinarith
  rcases le_total t (1 + x) with h3 | h3
  · have e0 := W0_b hf hs hx0 (τ := t - x) (by linarith) (by linarith)
    rw [show x + (t - x) = t by ring] at e0
    have e1 := W1_b hf hs hx1 (τ := t - (1 - x)) (by linarith) (by linarith)
    rw [show (1 - x) + (t - (1 - x)) = t by ring] at e1
    rw [e0, e1, dist_pt]
    apply sqrt_le_of (by linarith)
    have hY : dd x ≤ 1 + x + dd x - t := by linarith
    have hX : (0 - 1) ^ 2 + (t - x - (t - (1 - x))) ^ 2 = dd x ^ 2 := by rw [hdsq]; ring
    nlinarith
  rcases le_total t (2 - x) with h4 | h4
  · have e0 := W0_c hf hs hx0 (σ := t - 1 - x) (by linarith) (by linarith)
    rw [show x + (1 + (t - 1 - x)) = t by ring] at e0
    have e1 := W1_b hf hs hx1 (τ := t - (1 - x)) (by linarith) (by linarith)
    rw [show (1 - x) + (t - (1 - x)) = t by ring] at e1
    rw [e0, e1, dist_pt]
    apply sqrt_le_of (by linarith)
    have hσ : 0 ≤ t - 1 - x := by linarith
    have hgap : 0 ≤ 2 + 2 * (1 - 2 * x) - 2 * dd x - (t - 1 - x) := by linarith
    nlinarith [mul_nonneg hσ hgap]
  · have e0 := W0_c hf hs hx0 (σ := t - 1 - x) (by linarith) (by linarith)
    rw [show x + (1 + (t - 1 - x)) = t by ring] at e0
    have e1 := W1_c hf hs hx1 (σ := t - 2 + x) (by linarith) (by linarith)
    rw [show (1 - x) + (1 + (t - 2 + x)) = t by ring] at e1
    rw [e0, e1, dist_pt]
    apply sqrt_le_of (by linarith)
    have hY : 4 - 2 * t ≤ 1 + x + dd x - t := by linarith
    have h0 : 0 ≤ 4 - 2 * t := by linarith
    nlinarith

/-- **Every point of the boundary is reached by a walker** by the time `2`. -/
theorem covered {s : E} {f : Fin 8} {x : ℝ} (hf : frameOf s = f) (hs : s = pt f x 0)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) {e : E} (he : SquareExit e) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ 2 ∧ (W0 s τ = e ∨ W1 s τ = e) := by
  obtain ⟨ha0, ha1, hb0, hb1, hside⟩ := cover_pt f he
  have hpe := pt_coords f e
  set a := ca f e
  set b := cb f e
  rcases hside with h | h | h | h
  · refine ⟨x + b, by linarith, by linarith, Or.inl ?_⟩
    rw [W0_b hf hs hx0 hb0 hb1, hpe, h]
  · refine ⟨(1 - x) + b, by linarith, by linarith, Or.inr ?_⟩
    rw [W1_b hf hs hx1 hb0 hb1, hpe, h]
  · rcases le_total a x with h' | h'
    · refine ⟨x - a, by linarith, by linarith, Or.inl ?_⟩
      rw [W0_a hf hs hx0 (by linarith) (by linarith), hpe, h]
      congr 1; ring
    · refine ⟨a - x, by linarith, by linarith, Or.inr ?_⟩
      rw [W1_a hf hs hx1 (by linarith) (by linarith), hpe, h]
      congr 1; ring
  · rcases le_total a (1 - x) with h' | h'
    · refine ⟨x + (1 + a), by linarith, by linarith, Or.inl ?_⟩
      rw [W0_c hf hs hx0 ha0 (by linarith), hpe, h]
    · refine ⟨(1 - x) + (1 + (1 - a)), by linarith, by linarith, Or.inr ?_⟩
      rw [W1_c hf hs hx1 (by linarith) (by linarith), hpe, h]
      congr 1; ring

/-! ## 5. The strategy -/

/-- The time to the corner `A`: the offset `x` of a start on the boundary. -/
noncomputable def xs (s : E) : ℝ := dist s (pt (frameOf s) 0 0)

theorem xs_eq {s : E} {x : ℝ} (hs : s = pt (frameOf s) x 0) (hx0 : 0 ≤ x) : xs s = x :=
  dA hs hx0

/-- The exploration of robot `i`: `W1` for robot `1`, `W0` for every other robot. -/
noncomputable def base (k : ℕ) (s : E) (i : Fin k) : ℝ → E := if i.val = 1 then W1 s else W0 s

theorem base_lip (k : ℕ) (s : E) (i : Fin k) : Lip1 (base k s i) := by
  unfold base
  split_ifs
  · exact walk_lip s (dist_pt_eq _ zero_le_one (by ring)).le
  · exact walk_lip s (dist_pt_eq _ zero_le_one (by ring)).le

theorem base_zero (k : ℕ) (s : E) (i : Fin k) : base k s i 0 = s := by
  unfold base; split_ifs <;> exact walk_zero _ _ _ _

theorem base_mem (k : ℕ) {s : E} (hs : s ∈ unitSquare) (i : Fin k) (t : ℝ) (ht : 0 ≤ t) :
    base k s i t ∈ unitSquare := by
  have h := fun a b (ha : a = (0:ℝ) ∨ a = 1) (hb : b = (0:ℝ) ∨ b = 1) =>
    pt_mem (frameOf s) (a := a) (b := b) (by rcases ha with rfl | rfl <;> norm_num)
      (by rcases ha with rfl | rfl <;> norm_num) (by rcases hb with rfl | rfl <;> norm_num)
      (by rcases hb with rfl | rfl <;> norm_num)
  unfold base
  split_ifs
  · exact walk_mem convex_unitSquare hs (h 1 0 (by norm_num) (by norm_num))
      (h 1 1 (by norm_num) (by norm_num)) (h 0 1 (by norm_num) (by norm_num)) t ht
  · exact walk_mem convex_unitSquare hs (h 0 0 (by norm_num) (by norm_num))
      (h 0 1 (by norm_num) (by norm_num)) (h 1 1 (by norm_num) (by norm_num)) t ht

/-- The hit times of `e`. -/
def hitSet (k : ℕ) (s e : E) : Set ℝ := {t | 0 ≤ t ∧ ∃ i, base k s i t = e}

/-- The first discovery of `e`. -/
noncomputable def firstHit (k : ℕ) (s e : E) : ℝ := sInf (hitSet k s e)

theorem firstHit_nonneg (k : ℕ) (s e : E) : 0 ≤ firstHit k s e :=
  Real.sInf_nonneg (fun _ ht => ht.1)

theorem firstHit_spec {k : ℕ} {s e : E} (hne : (hitSet k s e).Nonempty) :
    (∃ j, base k s j (firstHit k s e) = e) ∧ ∀ t ∈ hitSet k s e, firstHit k s e ≤ t := by
  exact MobilityMatters.Survey.EvacuationRows.Shared.team_firstHit_spec
    (fun i => (base_lip k s i).speedBounded) hne

/-- **Every boundary point is found by the time `2`** (two robots at least). -/
theorem hit_le {k : ℕ} (hk : 2 ≤ k) {s e : E} {x : ℝ} (hs : s = pt (frameOf s) x 0)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (he : SquareExit e) :
    (hitSet k s e).Nonempty ∧ firstHit k s e ≤ 2 := by
  obtain ⟨τ, hτ0, hτ2, h0 | h1⟩ := covered rfl hs hx0 hx1 he
  · have hmem : τ ∈ hitSet k s e := ⟨hτ0, ⟨0, by omega⟩, by simpa [base] using h0⟩
    exact ⟨⟨_, hmem⟩, ((firstHit_spec ⟨_, hmem⟩).2 _ hmem).trans hτ2⟩
  · have hmem : τ ∈ hitSet k s e := ⟨hτ0, ⟨1, by omega⟩, by simpa [base] using h1⟩
    exact ⟨⟨_, hmem⟩, ((firstHit_spec ⟨_, hmem⟩).2 _ hmem).trans hτ2⟩

/-- Robot `i` explores until the first discovery of `e`, then walks straight to it. -/
noncomputable def wRun (k : ℕ) (s e : E) (i : Fin k) : ℝ → E :=
  glue (firstHit k s e) (base k s i) (go (base k s i (firstHit k s e)) e)

/-- **Every robot reaches the exit by `1 + x + d`.** -/
theorem wRun_reach {k : ℕ} (hk : 2 ≤ k) {s e : E} (hs : SquareExit s) (he : SquareExit e)
    (i : Fin k) : ∃ t, 0 ≤ t ∧ t ≤ 1 + xs s + dd (xs s) ∧ wRun k s e i t = e := by
  obtain ⟨x, hx0, hx1, hsx⟩ := frame_start hs
  rw [xs_eq hsx hx0]
  obtain ⟨hd1, -, -⟩ := dd_facts hx0 hx1
  obtain ⟨hne, hF⟩ := hit_le hk hsx hx0 hx1 he
  obtain ⟨⟨j, hj⟩, -⟩ := firstHit_spec hne
  set F := firstHit k s e with hFdef
  have hF0 := firstHit_nonneg k s e
  refine ⟨F + dist (base k s i F) e, by positivity, ?_, glue_go_reach _ _ _⟩
  have hclose := walkers_close rfl hsx hx0 hx1 hF0 hF
  have hd : dist (base k s i F) e ≤ 1 + x + dd x - F := by
    rw [← hj]
    unfold base
    split_ifs
    · rw [dist_self]; linarith
    · rw [dist_comm]; exact hclose
    · exact hclose
    · rw [dist_self]; linarith
  linarith

/-- **The strategy** of `k` robots, claiming `1 + x + √(1 + (1 − 2x)²)`. -/
noncomputable def sqs (k : ℕ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => wRun k w.start w.hidden i t
  T := 3
  startBound := fun s => 1 + xs s + dd (xs s)
  reports := fun w i t => if wRun k w.start w.hidden i t = w.hidden then some w.hidden else none

theorem wRun_lip (k : ℕ) (s e : E) (i : Fin k) : Lip1 (wRun k s e i) :=
  glue_lip (firstHit_nonneg k s e) (base_lip k s i) (go_lip1 _ _) (go_zero _ _)

theorem wRun_zero (k : ℕ) (s e : E) (i : Fin k) : wRun k s e i 0 = s := by
  unfold wRun; rw [glue_before _ _ (firstHit_nonneg k s e), base_zero]

/-- The facts of a well-formed instance on the boundary of the square. -/
theorem sqFacts {P : Parts} (hd : P.domain = Family.Domain.SquareBoundary.meaning)
    {w : SearchInstance} (hw : WellFormed P w) :
    SquareExit w.start ∧ SquareExit w.hidden ∧ w.domain = unitSquare ∧ w.hidden ∈ w.exits := by
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨⟨hs, he⟩, hD, hmem⟩ := hdom
  exact ⟨hs, he, hD, hmem⟩

/-- **The strategy is admissible** in a wireless, fault-free variant on the boundary of the
square. -/
theorem sqs_admissible {P : Parts} (hd : P.domain = Family.Domain.SquareBoundary.meaning)
    (hc : P.communication = Model.Communication.Wireless.meaning)
    (hf : P.faults = Model.Faults.None.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    {k : ℕ} (hk : P.robots.ok k) (hk2 : 2 ≤ k)
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (sqs k) := by
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    exact wRun_zero k _ _ i
  · intro w _
    rw [hs]
    exact fun i => (wRun_lip k _ _ i).speedBounded
  · intro w hw r i t ht
    obtain ⟨hst, he, hD, -⟩ := sqFacts hd hw
    rw [hD]
    exact glue_mem (fun t ht => base_mem k hst.1 i t ht)
      (fun t _ => go_mem convex_unitSquare (base_mem k hst.1 i _ (firstHit_nonneg k _ _)) he.1 t)
      t ht
  · intro w w' hw hw'
    unfold Compose.CommOk
    rw [hf, hc]
    intro hshape r i s hne
    obtain ⟨-, -, -, -, hstart', -⟩ := hshape
    have hne' : wRun k w.start w.hidden i s ≠ wRun k w'.start w'.hidden i s := hne
    have key : ∀ (v : SearchInstance), WellFormed P v → firstHit k v.start v.hidden < s →
        ∃ j, 0 ≤ firstHit k v.start v.hidden ∧ firstHit k v.start v.hidden ≤ s ∧
          wRun k v.start v.hidden j (firstHit k v.start v.hidden) = v.hidden := by
      intro v hv hlt
      obtain ⟨hsv, he, -, -⟩ := sqFacts hd hv
      obtain ⟨x, hx0, hx1, hsx⟩ := frame_start hsv
      obtain ⟨hne, -⟩ := hit_le hk2 hsx hx0 hx1 he
      obtain ⟨⟨j, hj⟩, -⟩ := firstHit_spec hne
      refine ⟨j, firstHit_nonneg k _ _, hlt.le, ?_⟩
      unfold wRun
      rw [glue_before _ _ le_rfl, hj]
    by_cases h1 : s ≤ firstHit k w.start w.hidden
    · by_cases h2 : s ≤ firstHit k w'.start w'.hidden
      · exact absurd (by unfold wRun; rw [glue_before _ _ h1, glue_before _ _ h2, hstart']) hne'
      · obtain ⟨j, hF0, hFs, hj⟩ := key w' hw' (lt_of_not_ge h2)
        exact ⟨j, _, hF0, hFs, Or.inr ⟨hFs, _, hF0, le_rfl, hj⟩⟩
    · obtain ⟨j, hF0, hFs, hj⟩ := key w hw (lt_of_not_ge h1)
      exact ⟨j, _, hF0, hFs, Or.inl ⟨hFs, _, hF0, le_rfl, hj⟩⟩
  · intro w _
    rw [hf]
    intro i
    exact reports_reliable (fun _ _ => rfl) i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rw [hs]
    intro _ i
    rfl

/-! ## 6. The row -/

/-- The strategy solves every admitted instance of a wireless square-boundary variant. -/
theorem sqs_solves {axes : SearchAxes} {P : Parts}
    (hd : P.domain = Family.Domain.SquareBoundary.meaning)
    (hc : P.communication = Model.Communication.Wireless.meaning)
    (hf : P.faults = Model.Faults.None.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    (hg : P.goal = Family.Evacuation.Goal.All.meaning)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning)
    (hr : P.algorithm = Model.Algorithm.Deterministic.meaning) {k : ℕ} (hk : P.robots.ok k)
    (hk2 : 2 ≤ k) (w : (assemble axes evacuationGoal P).World) :
    (assemble axes evacuationGoal P).Solves
      ⟨sqs k, sqs_admissible hd hc hf hs hk hk2 (TriangleBoundarySplit.startOk_of_all hg)
        (TriangleBoundarySplit.coins_of_det hr)⟩ w := by
  obtain ⟨hst, he, -, hmem⟩ := sqFacts hd w.2
  change P.movement.constrain P.domain.closedFence (sqs k) w.1
    (P.goal.within P.algorithm
      (withDeadline (sqs k) (P.goal.deadline P.domain P.speeds (sqs k) w.1)) w.1)
  rw [hmv, hd, hg]
  intro i _
  obtain ⟨t, ht0, htT, ht⟩ := wRun_reach hk2 hst he i
  exact ⟨t, ht0, htT, w.1.hidden, hmem, ht⟩

/-- The square is not the triangle. -/
theorem unitSquare_ne_unitTriangle : unitSquare ≠ unitTriangle := by
  intro h
  have h11 : (!₂[1, 1] : E) ∈ unitTriangle := by
    rw [← h]; intro i; fin_cases i <;> simp
  have hA : triangleA ∈ unitTriangle := triangleVertices_mem_unitTriangle.1
  have hle := tri_diam _ h11 _ hA
  rw [EuclideanSpace.dist_eq] at hle
  simp [triangleA, Fin.sum_univ_two] at hle
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num at hle

/-- **The offset of the start is the distance to the corner of its frame.** -/
theorem startOffset_eq {w : SearchInstance} (hD : w.domain = unitSquare)
    (hs : SquareExit w.start) : startOffsetOf w = xs w.start := by
  obtain ⟨x, hx0, hx1, hsx⟩ := frame_start hs
  unfold startOffsetOf
  simp only [hD, unitSquare_ne_unitTriangle, ↓reduceIte]
  change Metric.infDist w.start corners = _
  apply le_antisymm (Metric.infDist_le_dist_of_mem (A_corner _))
  rw [Metric.le_infDist ⟨_, A_corner (frameOf w.start)⟩]
  intro c hc
  rw [show dist w.start (pt (frameOf w.start) 0 0) = x from xs_eq hsx hx0]
  obtain ⟨ha, hb⟩ := corner_pt (frameOf w.start) hc
  have hdist : dist w.start c = Real.sqrt ((x - ca (frameOf w.start) c) ^ 2 +
      (0 - cb (frameOf w.start) c) ^ 2) := by
    rw [← dist_pt, ← hsx, ← pt_coords]
  rw [hdist]
  conv_lhs => rw [← Real.sqrt_sq hx0]
  apply Real.sqrt_le_sqrt
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> nlinarith

/-- **The instance of the boundary of the square meets its domain condition** (the reference
engine's case `squareBoundary` of `wellFormed_instanceOf`). -/
theorem sqb_ok_instanceOf (k : ℕ) :
    Family.Domain.SquareBoundary.meaning.ok (instanceOf .squareBoundary .one k) := by
  have hsq : SquareExit (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) := by
    refine ⟨?_, ?_⟩
    · simp [unitSquare]
    · refine ⟨0, Or.inl ?_⟩
      rfl
  exact ⟨⟨hsq, hsq⟩, rfl, mem_exitsOf SearchDomain.squareBoundary .one⟩

theorem sqs_cost {axes : SearchAxes} {P : Parts}
    (hd : P.domain = Family.Domain.SquareBoundary.meaning)
    (hm : P.goal.measure = Family.Evacuation.measure) {k : ℕ}
    (A : (assemble axes evacuationGoal P).Algo) (hA : A.1 = sqs k)
    (w : (assemble axes evacuationGoal P).World) :
    (assemble axes evacuationGoal P).cost A w =
      1 + (assemble axes evacuationGoal P).realParam .startOffset w +
        Real.sqrt (1 + (1 - 2 * (assemble axes evacuationGoal P).realParam .startOffset w) ^ 2) := by
  obtain ⟨hst, -, hD, -⟩ := sqFacts hd w.2
  show A.1.dist.expect (fun _ => P.goal.measure P.domain P.speeds A.1 w.1) =
    1 + startOffsetOf w.1 + Real.sqrt (1 + (1 - 2 * startOffsetOf w.1) ^ 2)
  rw [SearchDistribution.expect_const, startOffset_eq hD hst]
  have : P.goal.measure P.domain P.speeds A.1 w.1 = A.1.startBound w.1.start := by
    rw [hm, hd]; rfl
  rw [this, hA]
  rfl

/-- **[Czyzowicz2015Wireless] Theorem 6 (upper bound), `square-boundary-two-wireless`** —
`1 + x + √(1 + (1 − 2x)²)`, exactly as generated. -/
theorem obligation_Czyzowicz2015Wireless_square_boundary_two_wireless_0 :
    Claims.evacuation.obligation_Czyzowicz2015Wireless_square_boundary_two_wireless_0
      Models.model_square_boundary_two_wireless
      Models.model_square_boundary_two_wireless_assumptions := by
  have hk : Models.parts_square_boundary_two_wireless.robots.ok 2 := (rfl : 2 = 2)
  let A : Models.model_square_boundary_two_wireless.Algo :=
    ⟨sqs 2, sqs_admissible (P := Models.parts_square_boundary_two_wireless) rfl rfl rfl rfl hk le_rfl
      rfl Model.Algorithm.Deterministic.admitsCoinFree⟩
  obtain ⟨w0, hw0⟩ := admits_instanceOf_one _ _ A .squareBoundary hk (show 1 ≤ 2 by norm_num) rfl
    (sqb_ok_instanceOf _) trivial (fun h => nomatch h)
  refine ⟨A, trivial, trivial, trivial, ⟨w0, hw0, trivial⟩, fun w _ _ =>
    ⟨sqs_solves (P := Models.parts_square_boundary_two_wireless) rfl rfl rfl rfl rfl rfl rfl hk le_rfl w,
      ?_⟩⟩
  have hc := sqs_cost (P := Models.parts_square_boundary_two_wireless) rfl rfl A rfl w
  exact le_of_eq hc

#print axioms obligation_Czyzowicz2015Wireless_square_boundary_two_wireless_0

end MobilityMatters.Survey.EvacuationRows.SquareBoundarySplit
