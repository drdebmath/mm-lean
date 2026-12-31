module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.Cone
public import MobilityMatters.Survey.Evacuation.Models.SquareTwoF2f
public import MobilityMatters.Survey.Evacuation.Models.TriangleManyF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.SquareTwoF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.TriangleManyF2f

@[expose] public section

/-!
# Face-to-face lower bounds in the triangle and the square

Two rows of [Chuangpishit2020Triangles], over the generated models (`Assemble/Search.lean`),
both from the cone lemma of `Cone.lean` (face-to-face news travels at unit speed from the
place and the time of a discovery).

* **`triangle-many-f2f`, any team: `√3`** ([Chuangpishit2020Triangles] Theorem 3.1).  Let
  `x = √3/3` (centroid to vertex).  Put the exit at a vertex; let `a₁` be the vertex found
  first in its own run, at the time `F₁ ≥ x`, by the robot `R`, and `b`, `c` the other two.
  The runs agree up to the first discoveries, so `R` is at `a₁` at `F₁` in the runs of `b`
  and `c` too, and reaches `b` (`c`) only after `F₁ + 1 > 2x`.  Compare the runs of `b` and
  `c` on `R` up to `2x`:
  - if `R` moves the same way up to `2x`, its common position `Q` is within `x` of `a₁`,
    and `|Qb| + |Qc| ≥ √3 - |Qa₁| ≥ 2x` (`fermat`: the three distances to the vertices
    sum to at least `√3`); so one of the exits is `≥ x` away at `2x`;
  - otherwise, at its first divergence `D ≤ 2x` its common position `Q` is in the cone of
    `b` or of `c` (`agree_or_cone`): `D ≥ x + |Qb|` (say), and `D ≥ x + |Qa₁|`, while
    `T ≥ D + |Qb|`, `T ≥ D + |Qc|`; the elementary `two_max` with `fermat` gives
    `(D - x) + (T - D) ≥ 2x`.
  In both cases `T ≥ 3x = √3`.  (The paper's own proof compares the runs at the time `2x`
  only, and does not treat a meeting after the second discovery; the cone lemma does.)

* **`square-two-f2f`: `3.118`**, through the paper's `1 + 3√2/2 ≈ 3.1213` (Theorem 4.1),
  with `r = √2/2` (centre to corner).  Let `y` be the corner found last; in the run of `y`
  the other three corners are found by their finders at their own first-discovery times,
  and with two robots one robot `P` finds two of them, `u` and then `w`, so `F_w ≥ r + 1`.
  If `F_w ≥ 3r`, `P` still has to walk `≥ 1` to `y`.  Otherwise, let `z` be the corner
  opposite `w`: in the run of `z`, `P` moves as in the run of `y` up to `F_w` (a divergence
  before `F_w` would put `P` in the cone of `z`, so `F_w ≥ F_z + |zQ| + |Qw| ≥ r + √2`, or in
  the cone of `y`, found after `F_w`), so `P` is at `w` at `F_w` and still has to walk the
  diagonal `√2`: `T ≥ 1 + r + 2r`.  This is the paper's argument, with the "meeting lemma"
  replaced by the cone lemma.

Non-vacuity: the polygon tours of `Polygons.lean` solve every instance of both variants
(`triangle_f2f_tour`, `square_f2f_tour`), and the idle algorithm, of cost `0`, is admitted
(`f2f_smaller_cost_admitted`).
-/

namespace MobilityMatters.Survey.EvacuationRows.FaceToFaceLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.Polyline
open MobilityMatters.Survey.EvacuationRows.Polygons
open MobilityMatters.Survey.EvacuationRows.Cone

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## Geometry of the triangle -/

/-- A linear lower bound of a distance (Cauchy–Schwarz against a unit vector). -/
theorem le_dist_of_sq {p q : E} {L : ℝ} (h : L ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) :
    L ≤ dist p q := by
  rw [pt_eta p, pt_eta q, dist_pt]
  exact (le_abs_self L).trans (Real.abs_le_sqrt h)

/-- **The Fermat point of the equilateral triangle is its centroid**: the three distances
from any point to the vertices sum to at least `√3`. -/
theorem fermat (p : E) :
    Real.sqrt 3 ≤ dist p triangleA + dist p triangleB + dist p triangleC := by
  have h3 := sqrt3_sq
  have hA : Real.sqrt 3 / 2 * p 0 + p 1 / 2 ≤ dist p triangleA := by
    apply le_dist_of_sq
    simp only [triangleA, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero]
    nlinarith [sq_nonneg (p 0 / 2 - Real.sqrt 3 / 2 * p 1)]
  have hB : Real.sqrt 3 / 2 - Real.sqrt 3 / 2 * p 0 + p 1 / 2 ≤ dist p triangleB := by
    apply le_dist_of_sq
    simp only [triangleB, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero]
    nlinarith [sq_nonneg ((1 - p 0) / 2 - Real.sqrt 3 / 2 * p 1)]
  have hC : Real.sqrt 3 / 2 - p 1 ≤ dist p triangleC := by
    apply le_dist_of_sq
    simp only [triangleC, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (p 0 - 1 / 2)]
  linarith

/-- The Fermat bound of `fermat`, restated for the vertices `triV a`, `triV (a + 1)`, `triV (a + 2)` of the triangle indexed by `Fin 3`: for every point `p` and every index `a`, the three distances from `p` to the vertices sum to at least `√3`. -/
theorem fermat_triV (p : E) (a : Fin 3) :
    Real.sqrt 3 ≤ dist p (triV a) + dist p (triV (a + 1)) + dist p (triV (a + 2)) := by
  have := fermat p
  fin_cases a <;> simp [triV] <;> linarith

/-- **Two maxima.**  If `p + q + r ≥ 3x`, `d₁ ≥ p, q` and `d₂ ≥ q, r`, then
`d₁ + d₂ ≥ 2x`. -/
theorem two_max {p q r d₁ d₂ x : ℝ} (hsum : 3 * x ≤ p + q + r) (h1 : p ≤ d₁) (h2 : q ≤ d₁)
    (h3 : q ≤ d₂) (h4 : r ≤ d₂) : 2 * x ≤ d₁ + d₂ := by
  by_cases hq : x ≤ q
  · linarith
  · linarith

/-- In `Fin 3`, the successor `a + 1` of an index differs from `a`, so the vertex `triV (a + 1)` is a different vertex from `triV a`. -/
theorem triV_ne_succ (a : Fin 3) : a + 1 ≠ a := by fin_cases a <;> decide
/-- In `Fin 3`, the index `a + 2` differs from `a`, so the vertex `triV (a + 2)` is a different vertex from `triV a`. -/
theorem triV_ne_succ2 (a : Fin 3) : a + 2 ≠ a := by fin_cases a <;> decide
/-- In `Fin 3`, the indices `a + 1` and `a + 2` differ, so the two vertices other than `triV a` are distinct. -/
theorem triV_succ_ne (a : Fin 3) : a + 1 ≠ a + 2 := by fin_cases a <;> decide

/-! ## The runs of the vertex instances -/

/-- The data of a lower bound over the instances with the exit at the vertices `v a` of a
polygon, seen from a start `c` at distance at least `ρ` from each: the runs, unit speed, the
common start, the face-to-face causality, and every robot reaching the exit by `T`. -/
structure VertexRuns (ι : Type) (k : ℕ) where
  v : ι → E
  c : E
  ρ : ℝ
  T : ℝ
  run : ι → Fin k → ℝ → E
  speed : ∀ a i, SpeedBounded 1 (run a i)
  start : ∀ a i, run a i 0 = c
  far : ∀ a, ρ ≤ dist c (v a)
  ρ_pos : 0 < ρ
  causal : ∀ a b, F2FCausal (run a) (run b) (v a) (v b)
  reach : ∀ a i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run a i t = v a
  k_pos : 0 < k

namespace VertexRuns

variable {ι : Type} {k : ℕ} (V : VertexRuns ι k)

/-- The first discovery of every exit in its own run. -/
theorem first (a : ι) : ∃ F : ℝ, 0 ≤ F ∧ (∃ i, V.run a i F = V.v a) ∧
    ∀ i t, 0 ≤ t → V.run a i t = V.v a → F ≤ t :=
  team_hit_spec V.k_pos (V.speed a) (fun i => by
    obtain ⟨t, ht0, -, ht⟩ := V.reach a i
    exact ⟨t, ht0, ht⟩)

/-- The first-discovery times. -/
noncomputable def F (a : ι) : ℝ := (V.first a).choose

/-- The specification of the first-discovery time `V.F a`: it is nonnegative, some robot is at the exit `V.v a` at that time in the run of `a`, and no robot is at `V.v a` at any earlier nonnegative time. -/
theorem F_spec (a : ι) : 0 ≤ V.F a ∧ (∃ i, V.run a i (V.F a) = V.v a) ∧
    ∀ i t, 0 ≤ t → V.run a i t = V.v a → V.F a ≤ t := by
  exact (V.first a).choose_spec

/-- No exit is discovered before `V.ρ`: the first-discovery time `V.F a` is at least `V.ρ`, since robots start at the common start `V.c`, move at speed at most `1`, and `V.c` is at distance at least `V.ρ` from `V.v a`. -/
theorem ρ_le_F (a : ι) : V.ρ ≤ V.F a := by
  obtain ⟨-, ⟨i, hi⟩, -⟩ := V.F_spec a
  have h := V.speed a i 0 (V.F a) le_rfl (V.F_spec a).1
  rw [V.start a i, hi, one_mul, sub_zero] at h
  exact (V.far a).trans h

/-- A robot that is at the point `p` at the time `s` and at `q` at the later time `t`. -/
theorem gap {a : ι} {i : Fin k} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (V.run a i s) (V.run a i t) ≤ t - s := by
  have := V.speed a i s t hs hst
  linarith

/-- **The runs agree up to the earlier first discovery.** -/
theorem agree (a b : ι) (i : Fin k) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ min (V.F a) (V.F b)) :
    V.run a i t = V.run b i t :=
  agree_before (fun i => V.speed a i) (fun i => V.speed b i)
    (fun i => (V.start a i).trans (V.start b i).symm)
    (fun j h hh hv => (V.F_spec a).2.2 j h hh hv)
    (fun j h hh hv => (V.F_spec b).2.2 j h hh hv) (V.causal a b)
    (lt_min (V.ρ_pos.trans_le (V.ρ_le_F a)) (V.ρ_pos.trans_le (V.ρ_le_F b))) i ht0 ht

/-- **A robot that is at the point `p` at the time `σ`, and that cannot have reached the
exit of its run before `σ`, still needs `|p v|`.** -/
theorem tail (a : ι) (i : Fin k) {σ : ℝ} (hσ : 0 ≤ σ)
    (hlate : ∀ t, 0 ≤ t → t ≤ σ → V.run a i t ≠ V.v a) :
    dist (V.run a i σ) (V.v a) ≤ V.T - σ := by
  obtain ⟨t, ht0, htT, ht⟩ := V.reach a i
  have hσt : σ < t := by
    by_contra h
    push Not at h
    exact hlate t ht0 h ht
  have := V.gap (a := a) (i := i) hσ hσt.le
  rw [ht] at this
  linarith

end VertexRuns

/-! ## The triangle: `√3` for any team -/

/-- **[Chuangpishit2020Triangles] Theorem 3.1, abstract form**: the vertex runs of the
triangle seen from its centroid need `√3`. -/
theorem triangle_vertex_lower {k : ℕ} (V : VertexRuns (Fin 3) k)
    (hv : V.v = triV) (hρ : V.ρ = Real.sqrt 3 / 3) : Real.sqrt 3 ≤ V.T := by
  classical
  set x := Real.sqrt 3 / 3 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    have : Real.sqrt 3 < 3 := by nlinarith [sqrt3_sq, Real.sqrt_nonneg 3]
    linarith
  have h3x : Real.sqrt 3 = 3 * x := by rw [hx]; ring
  -- the vertex found first
  obtain ⟨a₁, -, hmin⟩ := Finset.univ.exists_min_image V.F Finset.univ_nonempty
  set b := a₁ + 1
  set c := a₁ + 2
  have hFx : ∀ a, x ≤ V.F a := fun a => hρ ▸ V.ρ_le_F a
  obtain ⟨hF0, ⟨R, hR⟩, -⟩ := V.F_spec a₁
  have hdist : ∀ a a' : Fin 3, a ≠ a' → dist (V.v a) (V.v a') = 1 := by
    intro a a' h; rw [hv]; exact triV_dist a a' h
  -- `R` is at `a₁` at `F₁` in every run
  have hRat : ∀ a, V.run a R (V.F a₁) = V.v a₁ := by
    intro a
    rw [← V.agree a₁ a R hF0 (le_min le_rfl (hmin a (Finset.mem_univ _)))]
    exact hR
  -- `R` reaches the exit of `b` (of `c`) only after `F₁ + 1`
  have hlate : ∀ a, a ≠ a₁ → ∀ t, 0 ≤ t → V.run a R t = V.v a → V.F a₁ + 1 ≤ t := by
    intro a ha t ht0 ht
    have hFt : V.F a₁ ≤ t :=
      (hmin a (Finset.mem_univ _)).trans ((V.F_spec a).2.2 R t ht0 ht)
    have := V.gap (a := a) (i := R) hF0 hFt
    rw [hRat a, ht, hdist a₁ a (Ne.symm ha)] at this
    linarith
  have hT1 : V.F a₁ + 1 ≤ V.T := by
    obtain ⟨t, ht0, htT, ht⟩ := V.reach b R
    linarith [hlate b (triV_ne_succ a₁) t ht0 ht]
  by_cases hF1 : 3 * x ≤ V.F a₁ + 1
  · linarith
  push Not at hF1
  -- the runs of `b` and `c`, on the robot `R`, up to `2x`
  have hFb : ∀ j h, 0 ≤ h → V.run b j h = V.v b → V.F b ≤ h := (V.F_spec b).2.2
  have hFc : ∀ j h, 0 ≤ h → V.run c j h = V.v c → V.F c ≤ h := (V.F_spec c).2.2
  have htail : ∀ a, a ≠ a₁ → ∀ σ, 0 ≤ σ → σ ≤ 2 * x →
      dist (V.run a R σ) (V.v a) ≤ V.T - σ := by
    intro a ha σ hσ0 hσ
    apply V.tail a R hσ0
    intro t ht0 htσ ht
    have := hlate a ha t ht0 ht
    linarith [hFx a₁]
  have hfer : ∀ q : E, 3 * x ≤ dist q (V.v a₁) + dist q (V.v b) + dist q (V.v c) := by
    intro q; rw [hv, ← h3x]; exact fermat_triV q a₁
  rcases agree_or_cone (fun i => V.speed b i) (fun i => V.speed c i)
      (fun i => (V.start b i).trans (V.start c i).symm) hFb hFc (V.causal b c) R (2 * x)
    with hag | ⟨D, hD0, hD2x, hag, hcone⟩
  · -- `R` moves the same way up to `2x`
    have h2x0 : 0 ≤ 2 * x := by linarith
    set Q := V.run b R (2 * x)
    have hQc : V.run c R (2 * x) = Q := (hag _ h2x0 le_rfl).symm
    have hQa : dist Q (V.v a₁) ≤ x := by
      have := V.gap (a := b) (i := R) hF0 (show V.F a₁ ≤ 2 * x by linarith)
      rw [hRat b, dist_comm] at this
      exact this.trans (by linarith [hFx a₁])
    have hb := htail b (triV_ne_succ a₁) (2 * x) h2x0 le_rfl
    have hc := htail c (triV_ne_succ2 a₁) (2 * x) h2x0 le_rfl
    rw [hQc] at hc
    have := hfer Q
    rw [h3x]
    linarith
  · -- the first divergence of `R`, in a cone
    set Q := V.run b R D
    have hQc : V.run c R D = Q := (hag _ hD0 le_rfl).symm
    have hb := htail b (triV_ne_succ a₁) D hD0 hD2x
    have hc := htail c (triV_ne_succ2 a₁) D hD0 hD2x
    rw [hQc] at hc
    have hFD : V.F a₁ ≤ D := by
      rcases hcone with h | h
      · linarith [dist_nonneg (x := Q) (y := V.v b), hmin b (Finset.mem_univ _)]
      · linarith [dist_nonneg (x := Q) (y := V.v c), hmin c (Finset.mem_univ _)]
    have hQa : dist Q (V.v a₁) ≤ D - x := by
      have := V.gap (a := b) (i := R) hF0 hFD
      rw [hRat b, dist_comm] at this
      exact this.trans (by linarith [hFx a₁])
    have hfQ := hfer Q
    rcases hcone with h | h
    · have := two_max (x := x) (p := dist Q (V.v a₁)) (q := dist Q (V.v b))
        (r := dist Q (V.v c)) (d₁ := D - x) (d₂ := V.T - D) hfQ hQa
        (by linarith [hFx b]) hb hc
      rw [h3x]; linarith
    · have := two_max (x := x) (p := dist Q (V.v a₁)) (q := dist Q (V.v c))
        (r := dist Q (V.v b)) (d₁ := D - x) (d₂ := V.T - D) (by linarith) hQa
        (by linarith [hFx c]) hc hb
      rw [h3x]; linarith


/-! ## The square: `1 + 3√2/2` for two robots -/

/-- Two distinct corners `sqV a` and `sqV b` of the unit square are at distance at least `1`. -/
theorem sqV_dist_ge (a b : Fin 4) (h : a ≠ b) : 1 ≤ dist (sqV a) (sqV b) := by
  apply le_dist_of_sq
  fin_cases a <;> fin_cases b <;> simp at h <;>
    simp [sqV, sq0, sq1, sq2, sq3] <;> norm_num

/-- In `Fin 4`, the index `a + 2` of the corner opposite to `sqV a` differs from `a`. -/
theorem sqV_ne_opp (a : Fin 4) : a + 2 ≠ a := by fin_cases a <;> decide

/-- **[Chuangpishit2020Triangles] Theorem 4.1, abstract form**: the corner runs of the
square seen from its centre need `1 + 3√2/2` with two robots. -/
theorem square_vertex_lower {k : ℕ} (hk2 : k = 2) (V : VertexRuns (Fin 4) k)
    (hv : V.v = sqV) (hρ : V.ρ = Real.sqrt 2 / 2) : 1 + 3 * (Real.sqrt 2 / 2) ≤ V.T := by
  classical
  subst hk2
  set r := Real.sqrt 2 / 2 with hr
  have hr0 : 0 < r := by positivity
  have hdist1 : ∀ a b : Fin 4, a ≠ b → 1 ≤ dist (V.v a) (V.v b) := by
    intro a b h; rw [hv]; exact sqV_dist_ge a b h
  have hopp : ∀ a : Fin 4, dist (V.v a) (V.v (a + 2)) = 2 * r := by
    intro a; rw [hv, sqV_opposite a, hr]; ring
  have hFr : ∀ a, r ≤ V.F a := fun a => hρ ▸ V.ρ_le_F a
  -- the corner found last
  obtain ⟨y, -, hmax⟩ := Finset.univ.exists_max_image V.F Finset.univ_nonempty
  have hFy : ∀ a, V.F a ≤ V.F y := fun a => hmax a (Finset.mem_univ _)
  -- the finders, and where they are in the run of `y`
  choose R hR using fun a => (V.F_spec a).2.1
  have hRy : ∀ a, V.run y (R a) (V.F a) = V.v a := by
    intro a
    rw [← V.agree a y (R a) (V.F_spec a).1 (le_min le_rfl (hFy a))]
    exact hR a
  have hFminy : ∀ j t, 0 ≤ t → V.run y j t = V.v y → V.F y ≤ t := (V.F_spec y).2.2
  -- **the claim**: a robot that, in the run of `y`, is at a corner `w ≠ y` at `F_w ≥ 1 + r`
  have claim : ∀ (w : Fin 4) (P : Fin 2), w ≠ y → V.run y P (V.F w) = V.v w →
      1 + r ≤ V.F w → 1 + 3 * r ≤ V.T := by
    intro w P hwy hPw hFw1
    have hFw0 : 0 ≤ V.F w := (V.F_spec w).1
    -- in the run of `y`, `P` reaches `y` after `F_w`, and walks at least `d`
    have hy : ∀ d, d ≤ dist (V.v w) (V.v y) → V.F w + d ≤ V.T := by
      intro d hd
      obtain ⟨t, ht0, htT, ht⟩ := V.reach y P
      have hwt : V.F w ≤ t := (hFy w).trans (hFminy P t ht0 ht)
      have := V.gap (a := y) (i := P) hFw0 hwt
      rw [hPw, ht] at this
      linarith
    by_cases h3 : 3 * r ≤ V.F w
    · linarith [hy 1 (hdist1 w y hwy)]
    push Not at h3
    by_cases hzy : w + 2 = y
    · have := hy (2 * r) (by rw [← hzy, hopp w])
      linarith
    set z := w + 2
    have hFz : ∀ j h, 0 ≤ h → V.run z j h = V.v z → V.F z ≤ h := (V.F_spec z).2.2
    rcases agree_or_cone (fun i => V.speed z i) (fun i => V.speed y i)
        (fun i => (V.start z i).trans (V.start y i).symm) hFz hFminy (V.causal z y) P (V.F w)
      with hag | ⟨D, hD0, hDw, hag, hcone⟩
    · -- `P` is at `w` at `F_w` in the run of `z` too
      have hPz : V.run z P (V.F w) = V.v w := (hag _ hFw0 le_rfl).trans hPw
      obtain ⟨t, ht0, htT, ht⟩ := V.reach z P
      rcases le_total t (V.F w) with htw | hwt
      · have := V.gap (a := z) (i := P) ht0 htw
        rw [ht, hPz, dist_comm, hopp w] at this
        have := (V.F_spec z).2.2 P t ht0 ht
        linarith [hFr z]
      · have := V.gap (a := z) (i := P) hFw0 hwt
        rw [ht, hPz, hopp w] at this
        linarith
    · -- a first divergence before `F_w` is impossible
      exfalso
      have hQ : V.run z P D = V.run y P D := hag _ hD0 le_rfl
      have hgap := V.gap (a := y) (i := P) hD0 hDw
      rw [hPw, dist_comm] at hgap
      rcases hcone with h | h
      · rw [hQ] at h
        have := dist_triangle (V.v w) (V.run y P D) (V.v z)
        rw [hopp w] at this
        linarith [hFr z]
      · rw [hQ] at h
        have := dist_triangle (V.v w) (V.run y P D) (V.v y)
        linarith [hdist1 w y hwy, hFy w]
  -- two of the three other corners have the same finder
  have hpair : ∃ u w : Fin 4, u ≠ w ∧ u ≠ y ∧ w ≠ y ∧ R u = R w := by
    have h1 : y + 1 ≠ y := by fin_cases y <;> decide
    have h2 : y + 2 ≠ y := by fin_cases y <;> decide
    have h3 : y + 3 ≠ y := by fin_cases y <;> decide
    have h12 : y + 1 ≠ y + 2 := by fin_cases y <;> decide
    have h13 : y + 1 ≠ y + 3 := by fin_cases y <;> decide
    have h23 : y + 2 ≠ y + 3 := by fin_cases y <;> decide
    have hv1 := (R (y + 1)).isLt
    have hv2 := (R (y + 2)).isLt
    have hv3 := (R (y + 3)).isLt
    by_cases e12 : R (y + 1) = R (y + 2)
    · exact ⟨_, _, h12, h1, h2, e12⟩
    by_cases e13 : R (y + 1) = R (y + 3)
    · exact ⟨_, _, h13, h1, h3, e13⟩
    refine ⟨_, _, h23, h2, h3, ?_⟩
    rw [Fin.ext_iff] at e12 e13 ⊢
    omega
  obtain ⟨u, w, huw, huy, hwy, hRuw⟩ := hpair
  -- the later of the two
  have later : ∀ u w : Fin 4, u ≠ w → w ≠ y → R u = R w → V.F u ≤ V.F w →
      1 + 3 * r ≤ V.T := by
    intro u w huw hwy hRuw hle
    have := V.gap (a := y) (i := R w) (V.F_spec u).1 hle
    rw [← hRuw, hRy u, hRuw, hRy w] at this
    exact claim w (R w) hwy (hRy w) (by linarith [hdist1 u w huw, hFr u])
  rcases le_total (V.F u) (V.F w) with hle | hle
  · exact later u w huw hwy hRuw hle
  · exact later w u (Ne.symm huw) huy hRuw.symm hle


/-! ## Over the generated models -/

/-- The vertex runs of an algorithm of `triangle-many-f2f`, on the instances with the exit
at a vertex and the start at the centroid. -/
theorem triangle_runs (A : Models.model_triangle_many_f2f.Algo)
    (hsol : ∀ w : Models.model_triangle_many_f2f.World,
      Models.model_triangle_many_f2f.admits A w → Models.model_triangle_many_f2f.Solves A w) :
    ∃ V : VertexRuns (Fin 3) A.val.k, V.v = triV ∧ V.ρ = Real.sqrt 3 / 3 ∧ V.T = A.val.T := by
  have hadmOld : Admissible Models.parts_triangle_many_f2f A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  let inst : Fin 3 → SearchInstance := fun a =>
    polyInstance .triangle A.val.k triangleCentroid (triV a)
  have hwf : ∀ a, WellFormed Models.parts_triangle_many_f2f (inst a) := fun a =>
    polyInstance_wf (P := Models.parts_triangle_many_f2f) (Or.inl rfl) rfl hk hk
      ⟨triV_frontier a, rfl, Finset.mem_singleton_self _, rfl⟩ trivial (fun h => nomatch h)
  have hreach : ∀ a i, ∃ t, 0 ≤ t ∧ t ≤ A.val.T ∧
      A.val.γ (inst a) A.val.coins i t = triV a := by
    intro a i
    have h : ∀ i : Fin A.val.k, i.val ∉ (inst a).faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T ∧
          ∃ e ∈ (inst a).exits, A.val.γ (inst a) A.val.coins i t = e :=
      hsol ⟨inst a, hwf a⟩ rfl
    obtain ⟨t, ht0, htT, e, he, het⟩ := h i (by simp [inst, polyInstance, instanceOf])
    have : e = triV a := by simpa [inst, polyInstance] using he
    exact ⟨t, ht0, htT, het.trans this⟩
  exact ⟨⟨triV, triangleCentroid, Real.sqrt 3 / 3, A.val.T, fun a => A.val.γ (inst a) A.val.coins,
    fun a i => hspeed _ (hwf a) i, fun a i => hstart _ (hwf a) _ i, triV_dist_centroid, by positivity,
    fun a b => F2FCausal.of_sameRun fun i s hne =>
      hcomm _ _ (hwf a) (hwf b) (polyInstance_sameShape _ _ _ _ _) A.val.coins i s hne,
    hreach, hk⟩, rfl, rfl, rfl⟩

/-- The corner runs of an algorithm of `square-two-f2f`. -/
theorem square_runs (A : Models.model_square_two_f2f.Algo)
    (hsol : ∀ w : Models.model_square_two_f2f.World,
      Models.model_square_two_f2f.admits A w → Models.model_square_two_f2f.Solves A w) :
    ∃ V : VertexRuns (Fin 4) A.val.k, V.v = sqV ∧ V.ρ = Real.sqrt 2 / 2 ∧ V.T = A.val.T := by
  have hadmOld : Admissible Models.parts_square_two_f2f A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  let inst : Fin 4 → SearchInstance := fun a =>
    polyInstance .square A.val.k squareCentroid (sqV a)
  have hwf : ∀ a, WellFormed Models.parts_square_two_f2f (inst a) := fun a =>
    polyInstance_wf (P := Models.parts_square_two_f2f) (Or.inr rfl) rfl hk
      (show 1 ≤ A.val.k by have h : A.val.k = 2 := hk; omega)
      ⟨sqV_exit a, rfl, Finset.mem_singleton_self _, rfl⟩ trivial (fun h => nomatch h)
  have hreach : ∀ a i, ∃ t, 0 ≤ t ∧ t ≤ A.val.T ∧
      A.val.γ (inst a) A.val.coins i t = sqV a := by
    intro a i
    have h : ∀ i : Fin A.val.k, i.val ∉ (inst a).faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T ∧
          ∃ e ∈ (inst a).exits, A.val.γ (inst a) A.val.coins i t = e :=
      hsol ⟨inst a, hwf a⟩ rfl
    obtain ⟨t, ht0, htT, e, he, het⟩ := h i (by simp [inst, polyInstance, instanceOf])
    have : e = sqV a := by simpa [inst, polyInstance] using he
    exact ⟨t, ht0, htT, het.trans this⟩
  exact ⟨⟨sqV, squareCentroid, Real.sqrt 2 / 2, A.val.T, fun a => A.val.γ (inst a) A.val.coins,
    fun a i => hspeed _ (hwf a) i, fun a i => hstart _ (hwf a) _ i, sqV_dist_centre, by positivity,
    fun a b => F2FCausal.of_sameRun fun i s hne =>
      hcomm _ _ (hwf a) (hwf b) (polyInstance_sameShape _ _ _ _ _) A.val.coins i s hne,
    hreach, show 1 ≤ A.val.k by have h : A.val.k = 2 := hk; omega⟩, rfl, rfl, rfl⟩

/-- The centroid instance of the triangle with the exit at `A`, for a team of `k`. -/
noncomputable def triF2FWorld (k : ℕ) (hk : 1 ≤ k) : Models.model_triangle_many_f2f.World :=
  ⟨polyInstance .triangle k triangleCentroid triangleA,
    polyInstance_wf (P := Models.parts_triangle_many_f2f) (Or.inl rfl) rfl hk hk
      ⟨triangleVertex_mem_frontier.1, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
      (fun h => nomatch h)⟩

/-- The centre instance of the square with the exit at `(0,0)`, for a team of `2`. -/
noncomputable def sqF2FWorld (k : ℕ) (hk : k = 2) : Models.model_square_two_f2f.World :=
  ⟨polyInstance .square k squareCentroid sq0,
    polyInstance_wf (P := Models.parts_square_two_f2f) (Or.inr rfl) rfl hk (by omega)
      ⟨sqV_exit 0, rfl, Finset.mem_singleton_self _, rfl⟩ trivial (fun h => nomatch h)⟩

/-- **`obligation_lb_Chuangpishit2020Triangles_triangle_many_f2f_0`**: any number of
face-to-face robots need `√3` in the triangle, over the generated model. -/
theorem Chuangpishit2020Triangles_triangle_many_f2f_lower :
    Claims.evacuation.obligation_lb_Chuangpishit2020Triangles_triangle_many_f2f_0
      Models.model_triangle_many_f2f Models.model_triangle_many_f2f_assumptions := by
  change RNeeds Models.model_triangle_many_f2f (Real.sqrt 3)
  refine RNeeds.of_attained ?_
  intro A hsol
  refine ⟨triF2FWorld A.val.k A.property.1, ?_⟩
  change Real.sqrt 3 ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  obtain ⟨V, hv, hρ, hT⟩ := triangle_runs A hsol
  rw [← hT]
  exact triangle_vertex_lower V hv hρ

/-- **Two face-to-face robots need `1 + 3√2/2` in the square** ([Chuangpishit2020Triangles]
Theorem 4.1), over the generated model: the strong form of the row below. -/
theorem square_two_f2f_lower_strong :
    RNeeds.attained Models.model_square_two_f2f (1 + 3 * (Real.sqrt 2 / 2)) := by
  intro A hsol
  refine ⟨sqF2FWorld A.val.k A.property.1, ?_⟩
  change 1 + 3 * (Real.sqrt 2 / 2) ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  obtain ⟨V, hv, hρ, hT⟩ := square_runs A hsol
  rw [← hT]
  exact square_vertex_lower A.property.1 V hv hρ

/-- **`obligation_lb_Chuangpishit2020Triangles_square_two_f2f_0`**: two face-to-face robots
need `3.118` in the square (the survey's rounding of `1 + 3√2/2 ≈ 3.1213`). -/
theorem Chuangpishit2020Triangles_square_two_f2f_lower :
    Claims.evacuation.obligation_lb_Chuangpishit2020Triangles_square_two_f2f_0
      Models.model_square_two_f2f Models.model_square_two_f2f_assumptions := by
  change RNeeds Models.model_square_two_f2f ((3118 : ℝ) / 1000)
  refine RNeeds.of_attained ?_
  intro A hsol
  obtain ⟨w, hw⟩ := square_two_f2f_lower_strong A hsol
  refine ⟨w, le_trans ?_ hw⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-! ## Non-vacuity -/

/-- **The triangle tour of every team `k ≥ 1`** solves every instance of
`triangle-many-f2f` it admits. -/
theorem triangle_f2f_tour (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : Models.model_triangle_many_f2f.Algo,
      Models.model_triangle_many_f2f.agents A = k ∧ ∀ w,
        Models.model_triangle_many_f2f.admits A w →
          Models.model_triangle_many_f2f.Solves A w :=
  ⟨⟨polyTour k triLegs 4, polyTour_admissible (P := Models.parts_triangle_many_f2f) rfl hk
      triLegs 4 convex_unitTriangle triLegs_mem (tri_facts rfl) rfl (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩, rfl,
    fun w _ => polyTour_solves_all (P := Models.parts_triangle_many_f2f)
      rfl rfl rfl rfl hk convex_unitTriangle triLegs_mem (tri_facts rfl)
      (tri_cover rfl) rfl (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree w⟩

/-- **The square tour of two robots** solves every instance of `square-two-f2f`. -/
theorem square_f2f_tour :
    ∃ A : Models.model_square_two_f2f.Algo,
      Models.model_square_two_f2f.agents A = 2 ∧ ∀ w,
        Models.model_square_two_f2f.admits A w →
          Models.model_square_two_f2f.Solves A w :=
  ⟨⟨polyTour 2 sqLegs 6, polyTour_admissible (P := Models.parts_square_two_f2f) rfl
      (show 2 = 2 from rfl) sqLegs 6 convex_unitSquare sqLegs_mem (sq_facts rfl) rfl (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩, rfl,
    fun w _ => polyTour_solves_all (P := Models.parts_square_two_f2f)
      rfl rfl rfl rfl (show 2 = 2 from rfl) convex_unitSquare sqLegs_mem
      (sq_facts rfl) (sq_cover rfl) rfl (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree w⟩

/-- Smaller values exist in the two lower-bound models: the idle algorithm, of cost `0`, is
admitted on every instance of its team. -/
theorem f2f_smaller_cost_admitted (k : ℕ) (hk : 1 ≤ k) :
    (∃ A : Models.model_triangle_many_f2f.Algo, ∀ w, w.1.k = k →
      Models.model_triangle_many_f2f.admits A w ∧
        Models.model_triangle_many_f2f.cost A w = 0) ∧
    (∃ A : Models.model_square_two_f2f.Algo, ∀ w, w.1.k = 2 →
      Models.model_square_two_f2f.admits A w ∧
        Models.model_square_two_f2f.cost A w = 0) := by
  refine ⟨⟨⟨idleStrategy k, idleStrategy_admissible Models.parts_triangle_many_f2f hk rfl
        (Or.inl rfl) triangle_startIn (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩,
      fun w hw => ⟨hw, ?_⟩⟩,
    ⟨⟨idleStrategy 2, idleStrategy_admissible Models.parts_square_two_f2f
        (show 2 = 2 from rfl) rfl (Or.inl rfl) square_startIn (Or.inl rfl)
        Model.Algorithm.Deterministic.admitsCoinFree⟩,
      fun w hw => ⟨hw, ?_⟩⟩⟩ <;>
  · exact SearchDistribution.expect_const _ _

end MobilityMatters.Survey.EvacuationRows.FaceToFaceLower
