module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupLteReflectFix
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLockedGeom
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteDotNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteReflectInvol

@[expose] public section

/-!
# Six points with three reflection pairs: the hexagon target of the walker next to `U` lies on `ℓ'`

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 p. 69 (the `n = 6` alternative of
the Bi-aperiodic locked case), with the fourth branch of the target definition §4.1 pp. 25–26
(axis, no point on an axis, regular hexagon symmetric about the axis). Subtask of #1081.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 69, §4.1 fourth case (the target of `a` is the point of `ℓ'` on `a`'s side) | `mllbs_hex_target` | PROVED |

Proof: the reflection in the axis commutes with `τ'` (`hxt_cut`, a wrapper for the
`lte_cut` proved once in `AsyncCircleLockedGeom`), it reverses the clockwise cycle of `S`, so `a` and its mirror image are opposite in
the cycle and `τ' a` is a hexagon vertex whose mirror image is its antipode, i.e. on `ℓ'`. A
point of `S` nearest to the axis goes to a vertex on its own side (squared-distance gap); the
neighbours of `a` lie on `a`'s side (clockwise-successor arguments through the cross product),
and the neighbours of a vertex on `ℓ'` lie on its side at half its distance from the axis.
Axioms: propext, Classical.choice, Quot.sound. Eleven helpers (`hxt_dist_sq`, `hxt_lagrange`, `hxt_poly_seq`,
`hxt_refl_cross`, `hxt_reflect_invol`, `hxt_ref_det`, `hxt_anchor`, `hxt_refl_gap`, `hxt_pt_eq`,
`hxt_near_unique`, `hxt_cut`) are applications of the `lte_*` lemmas of the same name, proved once in
`AsyncCircleLockedGeom`; the other `hxt_*` lemmas are proved here.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-! ## Helpers (`hxt_*`; eleven apply the `lte_*` lemmas of `AsyncCircleLockedGeom`) -/

/-- Squared distance between `a` and `b`, written in the `ofLp` coordinates of the two points. -/
theorem hxt_dist_sq (a b : P) :
    dist a b ^ 2 = (a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2 := lte_dist_sq a b
/-- A point at positive distance `r` from `c`, with `hr : 0 < r` and `h : ‖x - c‖ = r`, is not `c` itself. -/
theorem hxt_ne {c x : P} {r : ℝ} (hr : 0 < r) (h : ‖x - c‖ = r) : x ≠ c := by
  rintro rfl
  rw [sub_self, norm_zero] at h
  linarith

/-- The dot product of a nonzero vector `v` with itself is nonzero. -/
theorem hxt_dot_ne {v : P} (hv : v ≠ 0) : dot v v ≠ 0 := by
  exact ucf_dot_self_ne hv

/-- The Lagrange identity for `w` and `v`: the squared dot product and the squared cross product sum to the product of the squared lengths. -/
theorem hxt_lagrange (w v : P) : dot w v ^ 2 + cross v w ^ 2 = dot v v * dot w w := lte_lagrange w v
/-- The `ofLp` coordinates of the point `!₂[x, y] : P` are `x` in coordinate `0` and `y` in coordinate `1`. -/
theorem hxt_vec (x y : ℝ) : (!₂[x, y] : P).ofLp 0 = x ∧ (!₂[x, y] : P).ofLp 1 = y := by
  constructor <;> simp


/-- The `k`-th clockwise successor of a vertex of a regular polygon. -/
theorem hxt_poly_seq (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {a k : ℕ} (ha : a < n) (hk : k < n) :
    cwSeq ((Finset.range n).image (polyVertex c r φ n)) (polyVertex c r φ n a) k =
      polyVertex c r φ n ((a + n - k) % n) := lte_poly_seq c hr φ hn ha hk
/-! ## Reflections in coordinates -/

/-- Reflection in the line through `c` with direction `v` negates the cross product of `v` with the displacement from `c`: the reflected point `reflect c v t` lies on the opposite side of that line from `t`. -/
theorem hxt_refl_cross (c v t : P) : cross v (reflect c v t - c) = -cross v (t - c) := lte_refl_cross c v t
/-- Reflecting twice in the line through `c` with direction `v` returns the starting point `y`. The hypothesis `hs : dot v v ≠ 0` says the direction `v` is nonzero, so the reflection is defined by division by `dot v v`. -/
theorem hxt_reflect_invol {c v : P} (hs : dot v v ≠ 0) (y : P) :
    reflect c v (reflect c v y) = y := lte_reflect_invol hs y
/-- A point `x` on the line through `c` with direction `v`, i.e. `h : OnLine c v x` (equivalently `cross v (x - c) = 0`), is fixed by reflection in that line. The hypothesis `hs : dot v v ≠ 0` says `v` is nonzero. -/
theorem hxt_reflect_fix {c v x : P} (hs : dot v v ≠ 0) (h : OnLine c v x) :
    reflect c v x = x :=
  ucf_reflect_fix hs h


/-- The determinant of the reflection matrix `mlgRef v v` is not positive: reflecting in the direction `v` itself reverses orientation, so the determinant is non-positive (it is `-1` when `v ≠ 0`). -/
theorem hxt_ref_det (v : P) : ¬ 0 < (mlgRef v v).det := lte_ref_det v
/-- If a reflection symmetry of both sets commutes with an order isomorphism at one point, it
commutes everywhere. -/
theorem hxt_anchor {S T : Finset P} (hC : ¬ IsCoRadial S) (hCT : ¬ IsCoRadial T)
    {g : P → P} (hg : IsOrderIso S T g) (G : Frame) (hGS : S.image G.toLocal = S)
    (hGT : T.image G.toLocal = T) (hd : ¬ 0 < G.R.det)
    (hinv : ∀ y, G.toLocal (G.toLocal y) = y) {x : P} (hx : x ∈ S)
    (hax : g (G.toLocal x) = G.toLocal (g x)) :
    ∀ z ∈ S, g (G.toLocal z) = G.toLocal (g z) := lte_anchor hC hCT hg G hGS hGT hd hinv hx hax
/-- The squared-distance gap between a target and its mirror image. -/
theorem hxt_refl_gap (c v x t : P) (hs : dot v v ≠ 0) :
    dot v v * (dist x (reflect c v t) ^ 2 - dist x t ^ 2) =
      4 * cross v (x - c) * cross v (t - c) := lte_refl_gap c v x t hs
/-- Two points `a` and `b` with the same dot product and the same cross product with the nonzero direction `v` (relative to `c`), given by `h1` and `h2`, coincide: the dot and cross coordinates against `v` determine a point. -/
theorem hxt_pt_eq {c v a b : P} (hs : dot v v ≠ 0) (h1 : dot (a - c) v = dot (b - c) v)
    (h2 : cross v (a - c) = cross v (b - c)) : a = b := lte_pt_eq hs h1 h2
/-- Among targets of equal distance from the axis, closed under the reflection, the nearest one
to a point off the axis and off its perpendicular is unique. -/
theorem hxt_near_unique {c v x t1 t2 : P} (hs : dot v v ≠ 0) (M : Finset P)
    (hM : ∀ t ∈ M, reflect c v t ∈ M) (h1 : t1 ∈ M) (h2 : t2 ∈ M)
    (hn1 : ∀ t ∈ M, dist x t1 ≤ dist x t) (hn2 : ∀ t ∈ M, dist x t2 ≤ dist x t)
    (hl : |cross v (t1 - c)| = |cross v (t2 - c)|) (hb1 : cross v (t1 - c) ≠ 0)
    (hbx : cross v (x - c) ≠ 0) (hax : dot (x - c) v ≠ 0)
    (hw : dot (t1 - c) (t1 - c) = dot (t2 - c) (t2 - c)) : t1 = t2 := lte_near_unique hs M hM h1 h2 hn1 hn2 hl hb1 hbx hax hw
/-- Fourth guard: the reflection in the guard's (unoccupied) axis commutes with the target map. -/
theorem hxt_cut {S T : Finset P} {c v : P} {R2 : ℝ} (hC : ¬ IsCoRadial S)
    (hCT : ¬ IsCoRadial T) {g : P → P} (hg : IsOrderIso S T g) (hs : dot v v ≠ 0)
    (hSs : S.image (reflect c v) = S) (hTs : T.image (reflect c v) = T)
    (hSo : ∀ x ∈ S, ¬ OnLine c v x) (hTo : ∀ t ∈ T, ¬ OnLine c v t)
    (hSn : ∀ x ∈ S, dot (x - c) (x - c) = R2) (hTn : ∀ t ∈ T, dot (t - c) (t - c) = R2)
    (hcard : 2 < S.card)
    (hmin : ∀ x ∈ S, (∀ y ∈ S, lineDist c v x ≤ lineDist c v y) →
      g x ∈ T.filter (fun t => ∀ u ∈ T, lineDist c v t ≤ lineDist c v u) ∧
      ∀ t ∈ T.filter (fun t => ∀ u ∈ T, lineDist c v t ≤ lineDist c v u),
        dist x (g x) ≤ dist x t) :
    ∀ z ∈ S, g (reflect c v z) = reflect c v (g z) := lte_cut hC hCT hg hs hSs hTs hSo hTo hSn hTn hcard hmin
/-! ## Signs, clockwise angles and the cross product -/

/-- Scaling the first argument of `dot` by a real scalar `t` scales the dot product by `t`. -/
theorem hxt_dot_smul (t : ℝ) (v w : P) : dot (t • v) w = t * dot v w := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Reflection in the line through `c` with direction `v` preserves the dot product with `v`: the displacement of `reflect c v z` from `c` has the same dot product with `v` as the displacement of `z` from `c`. The hypothesis `hs : dot v v ≠ 0` says `v` is nonzero. -/
theorem hxt_refl_dot {c v : P} (hs : dot v v ≠ 0) (z : P) :
    dot v (reflect c v z - c) = dot v (z - c) := by
  have hK : 2 * dot (z - c) v / dot v v * dot v v = 2 * dot (z - c) v := div_mul_cancel₀ _ hs
  simp only [reflect]
  generalize 2 * dot (z - c) v / dot v v = K at hK ⊢
  simp only [dot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hK ⊢
  linear_combination hK

theorem hxt_unscale {t A B : ℝ} (h : 0 < t * A * (t * B)) : 0 < A * B := by
  by_contra hc
  push Not at hc
  have e : t * A * (t * B) = t ^ 2 * (A * B) := by ring
  have := mul_le_mul_of_nonneg_left hc (sq_nonneg t)
  rw [mul_zero] at this
  linarith

theorem hxt_sign {A B C : ℝ} (h1 : 0 < A * B) (h2 : 0 < B * C) : 0 < A * C := by
  have h3 := mul_pos h1 h2
  have hB : B ≠ 0 := by
    rintro rfl
    simp at h1
  have hb : 0 < B ^ 2 := lt_of_le_of_ne (sq_nonneg B) (Ne.symm (pow_ne_zero 2 hB))
  by_contra hc
  push Not at hc
  have e : A * B * (B * C) = A * C * B ^ 2 := by ring
  rw [e] at h3
  nlinarith

/-- A negative cross product means a clockwise angle strictly between `0` and `π`. -/
theorem hxt_cw_lt {c y w : P} (hy : y ≠ c) (hw : w ≠ c) (h : cross (y - c) (w - c) < 0) :
    0 < cw c y w ∧ cw c y w < Real.pi := by
  have hs := ft_sin_cw hy hw
  rw [mlg_cplx_norm, mlg_cplx_norm] at hs
  have hn : 0 < ‖y - c‖ * ‖w - c‖ :=
    mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hy)) (norm_pos_iff.2 (sub_ne_zero.2 hw))
  have hsin : 0 < Real.sin (cw c y w) := by
    by_contra h'
    push Not at h'
    nlinarith
  obtain ⟨h0, h2⟩ := fc_cw_mem c y w
  refine ⟨lt_of_le_of_ne h0 ?_, ?_⟩
  · intro he
    rw [← he, Real.sin_zero] at hsin
    exact lt_irrefl 0 hsin
  · by_contra hp
    push Not at hp
    have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (x := cw c y w - Real.pi) (by linarith)
      (by linarith)
    rw [Real.sin_sub_pi] at h3
    linarith

/-- A positive cross product means a clockwise angle strictly above `π`. -/
theorem hxt_cw_gt {c y w : P} (hy : y ≠ c) (hw : w ≠ c) (h : 0 < cross (y - c) (w - c)) :
    Real.pi < cw c y w := by
  have hs := ft_sin_cw hy hw
  rw [mlg_cplx_norm, mlg_cplx_norm] at hs
  have hn : 0 < ‖y - c‖ * ‖w - c‖ :=
    mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hy)) (norm_pos_iff.2 (sub_ne_zero.2 hw))
  have hsin : Real.sin (cw c y w) < 0 := by
    by_contra h'
    push Not at h'
    nlinarith
  obtain ⟨h0, -⟩ := fc_cw_mem c y w
  by_contra hp
  push Not at hp
  have := Real.sin_nonneg_of_nonneg_of_le_pi h0 hp
  linarith

/-- No point of `S` lies strictly inside the two short clockwise turns `y → w → z` when `z` is
the clockwise successor of `y`. -/
theorem hxt_two_hop {S : Finset P} {y w z : P} (hw : w ∈ S) (hnext : cwNext S y = z)
    (hyc : y ≠ center S) (hwc : w ≠ center S) (hzc : z ≠ center S)
    (h1 : cross (y - center S) (w - center S) < 0)
    (h2 : cross (w - center S) (z - center S) < 0) : False := by
  have hwy : w ≠ y := by
    rintro rfl
    have : cross (w - center S) (w - center S) = 0 := by unfold cross; ring
    linarith
  have hne : (S.erase y).Nonempty := ⟨w, Finset.mem_erase.2 ⟨hwy, hw⟩⟩
  have hmin := (su_next_spec hne).2 w (Finset.mem_erase.2 ⟨hwy, hw⟩)
  rw [hnext] at hmin
  obtain ⟨hA0, hA1⟩ := hxt_cw_lt hyc hwc h1
  obtain ⟨hB0, hB1⟩ := hxt_cw_lt hwc hzc h2
  have htr := fc_cw_trans (center S) y w z
  have hC0 := (fc_cw_mem (center S) y z).1
  rcases lt_or_eq_of_le hmin with hlt | heq
  · rw [fc_tm_neg (by linarith) (by linarith)] at htr
    linarith
  · rw [heq, sub_self, fc_tm_zero] at htr
    linarith

/-- The clockwise successor `z` of `y` cannot lie beyond `π` while some `w` lies within `π`. -/
theorem hxt_one_hop {S : Finset P} {y w z : P} (hw : w ∈ S) (hnext : cwNext S y = z)
    (hyc : y ≠ center S) (hwc : w ≠ center S) (hzc : z ≠ center S)
    (h1 : cross (y - center S) (w - center S) < 0)
    (h2 : 0 < cross (y - center S) (z - center S)) : False := by
  have hwy : w ≠ y := by
    rintro rfl
    have : cross (w - center S) (w - center S) = 0 := by unfold cross; ring
    linarith
  have hne : (S.erase y).Nonempty := ⟨w, Finset.mem_erase.2 ⟨hwy, hw⟩⟩
  have hmin := (su_next_spec hne).2 w (Finset.mem_erase.2 ⟨hwy, hw⟩)
  rw [hnext] at hmin
  have := (hxt_cw_lt hyc hwc h1).2
  have := hxt_cw_gt hyc hzc h2
  linarith

/-- Two points of one circle with zero cross product and positive dot product coincide. -/
theorem hxt_eq_of_cross {c y w : P} (hn : dot (y - c) (y - c) = dot (w - c) (w - c))
    (hcr : cross (y - c) (w - c) = 0) (hd : 0 < dot (y - c) (w - c)) : y = w := by
  suffices h : y.ofLp 0 - c.ofLp 0 = w.ofLp 0 - c.ofLp 0 ∧
      y.ofLp 1 - c.ofLp 1 = w.ofLp 1 - c.ofLp 1 by
    exact mlg_pt_ext (by linarith [h.1]) (by linarith [h.2])
  simp only [dot, cross, PiLp.sub_apply] at hn hcr hd
  generalize y.ofLp 0 - c.ofLp 0 = p0 at hn hcr hd ⊢
  generalize y.ofLp 1 - c.ofLp 1 = p1 at hn hcr hd ⊢
  generalize w.ofLp 0 - c.ofLp 0 = s0 at hn hcr hd ⊢
  generalize w.ofLp 1 - c.ofLp 1 = s1 at hn hcr hd ⊢
  have hpp : 0 ≤ p0 * p0 + p1 * p1 := by nlinarith [mul_self_nonneg p0, mul_self_nonneg p1]
  have h1 : (p0 * s0 + p1 * s1) ^ 2 = (p0 * p0 + p1 * p1) ^ 2 := by
    linear_combination (-(p0 * p0 + p1 * p1)) * hn - (p0 * s1 - p1 * s0) * hcr
  have h2 : p0 * s0 + p1 * s1 = p0 * p0 + p1 * p1 := by
    have h3 : (p0 * s0 + p1 * s1 - (p0 * p0 + p1 * p1)) *
        (p0 * s0 + p1 * s1 + (p0 * p0 + p1 * p1)) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  have h4 : (p0 - s0) ^ 2 + (p1 - s1) ^ 2 = 0 := by linear_combination (-2) * h2 - hn
  have e0 : (p0 - s0) ^ 2 = 0 := by nlinarith [sq_nonneg (p0 - s0), sq_nonneg (p1 - s1)]
  have e1 : (p1 - s1) ^ 2 = 0 := by nlinarith [sq_nonneg (p0 - s0), sq_nonneg (p1 - s1)]
  have f0 := (pow_eq_zero_iff two_ne_zero).1 e0
  have f1 := (pow_eq_zero_iff two_ne_zero).1 e1
  exact ⟨by linarith, by linarith⟩

/-! ## The regular hexagon in coordinates -/

theorem hxt_pv_c (c : P) (R φ : ℝ) (i : ℕ) :
    (polyVertex c R φ 6 i - c).ofLp 0 = R * Real.cos (φ + 2 * Real.pi * i / 6) ∧
      (polyVertex c R φ 6 i - c).ofLp 1 = R * Real.sin (φ + 2 * Real.pi * i / 6) := by
  constructor <;> simp [polyVertex]

theorem hxt_shift (φ : ℝ) (j k : ℕ) (hk : k ≤ 6) : ∃ m : ℤ,
    φ + 2 * Real.pi * (((j + 6 - k) % 6 : ℕ) : ℝ) / 6 =
      φ + 2 * Real.pi * (j : ℝ) / 6 - (k : ℝ) * Real.pi / 3 + m * (2 * Real.pi) := by
  have e : (j + 6 - k) % 6 + 6 * ((j + 6 - k) / 6) + k = j + 6 := by omega
  generalize (j + 6 - k) % 6 = A at e ⊢
  generalize (j + 6 - k) / 6 = B at e
  have e' : (A : ℝ) + 6 * (B : ℝ) + (k : ℝ) = (j : ℝ) + 6 := by exact_mod_cast e
  refine ⟨1 - (B : ℤ), ?_⟩
  push_cast
  linear_combination (2 * Real.pi / 6) * e'

theorem hxt_pv_k (c : P) (R φ : ℝ) (j k : ℕ) (hk : k ≤ 6) :
    (polyVertex c R φ 6 ((j + 6 - k) % 6) - c).ofLp 0 =
        R * Real.cos (φ + 2 * Real.pi * (j : ℝ) / 6 - (k : ℝ) * Real.pi / 3) ∧
      (polyVertex c R φ 6 ((j + 6 - k) % 6) - c).ofLp 1 =
        R * Real.sin (φ + 2 * Real.pi * (j : ℝ) / 6 - (k : ℝ) * Real.pi / 3) := by
  obtain ⟨m, hm⟩ := hxt_shift φ j k hk
  obtain ⟨h0, h1⟩ := hxt_pv_c c R φ ((j + 6 - k) % 6)
  rw [h0, h1, hm, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

theorem hxt_hex1 (c v : P) (R φ : ℝ) (j : ℕ) :
    cross v (polyVertex c R φ 6 ((j + 6 - 1) % 6) - c) =
      cross v (polyVertex c R φ 6 j - c) / 2 -
        Real.sqrt 3 / 2 * dot v (polyVertex c R φ 6 j - c) := by
  obtain ⟨h0, h1⟩ := hxt_pv_k c R φ j 1 (by norm_num)
  obtain ⟨g0, g1⟩ := hxt_pv_c c R φ j
  have e : φ + 2 * Real.pi * (j : ℝ) / 6 - ((1 : ℕ) : ℝ) * Real.pi / 3 =
      (φ + 2 * Real.pi * (j : ℝ) / 6) - Real.pi / 3 := by push_cast; ring
  rw [e, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h0
  rw [e, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h1
  unfold cross dot
  rw [h0, h1, g0, g1]
  ring

theorem hxt_hex5 (c v : P) (R φ : ℝ) (j : ℕ) :
    cross v (polyVertex c R φ 6 ((j + 6 - 5) % 6) - c) =
      cross v (polyVertex c R φ 6 j - c) / 2 +
        Real.sqrt 3 / 2 * dot v (polyVertex c R φ 6 j - c) := by
  obtain ⟨h0, h1⟩ := hxt_pv_k c R φ j 5 (by norm_num)
  obtain ⟨g0, g1⟩ := hxt_pv_c c R φ j
  have e : φ + 2 * Real.pi * (j : ℝ) / 6 - ((5 : ℕ) : ℝ) * Real.pi / 3 =
      ((φ + 2 * Real.pi * (j : ℝ) / 6) + Real.pi / 3) - 2 * Real.pi := by push_cast; ring
  rw [e, Real.cos_sub_two_pi, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three] at h0
  rw [e, Real.sin_sub_two_pi, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three] at h1
  unfold cross dot
  rw [h0, h1, g0, g1]
  ring

theorem hxt_hex3 (c : P) (R φ : ℝ) (j : ℕ) :
    (polyVertex c R φ 6 ((j + 6 - 3) % 6) - c).ofLp 0 = -(polyVertex c R φ 6 j - c).ofLp 0 ∧
      (polyVertex c R φ 6 ((j + 6 - 3) % 6) - c).ofLp 1 =
        -(polyVertex c R φ 6 j - c).ofLp 1 := by
  obtain ⟨h0, h1⟩ := hxt_pv_k c R φ j 3 (by norm_num)
  obtain ⟨g0, g1⟩ := hxt_pv_c c R φ j
  have e : φ + 2 * Real.pi * (j : ℝ) / 6 - ((3 : ℕ) : ℝ) * Real.pi / 3 =
      (φ + 2 * Real.pi * (j : ℝ) / 6) - Real.pi := by push_cast; ring
  rw [e, Real.cos_sub_pi] at h0
  rw [e, Real.sin_sub_pi] at h1
  rw [h0, h1, g0, g1]
  constructor <;> ring

/-- A point whose mirror image is its antipode lies on the perpendicular to the axis. -/
theorem hxt_dot_zero {c v w w' : P} (hs : dot v v ≠ 0) (h : reflect c v w = w')
    (h0 : (w' - c).ofLp 0 = -(w - c).ofLp 0) (h1 : (w' - c).ofLp 1 = -(w - c).ofLp 1) :
    dot v (w - c) = 0 := by
  subst h
  have hK : 2 * dot (w - c) v / dot v v * dot v v = 2 * dot (w - c) v := div_mul_cancel₀ _ hs
  simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  generalize 2 * dot (w - c) v / dot v v = K at hK h0 h1
  simp only [dot, PiLp.sub_apply] at hK ⊢
  have a0 : K * v.ofLp 0 = 0 := by linarith
  have a1 : K * v.ofLp 1 = 0 := by linarith
  linear_combination (1 / 2) * v.ofLp 0 * a0 + (1 / 2) * v.ofLp 1 * a1 - (1 / 2) * hK

/-! ## The six points of `S` -/

/-- `q` lies strictly on the negative side of `ℓ'`, else `S` would be a Half-disk. -/
theorem hxt_xq {S : Finset P} (hS : IsValid S) {v : P} (hs : dot v v ≠ 0) {t : ℝ} (htne : t ≠ 0)
    {q : P} (hpos : ∀ x ∈ S, x ≠ q → x ≠ reflect (center S) v q → 0 < t * dot v (x - (center S)))
    (hneg : t * dot v (q - (center S)) ≤ 0) : t * dot v (q - (center S)) < 0 := by
  rcases lt_or_eq_of_le hneg with h | h
  · exact h
  exfalso
  apply hS.2.2.1
  obtain ⟨f0, f1⟩ := hxt_vec (-(t * v.ofLp 1)) (t * v.ofLp 0)
  refine ⟨!₂[-(t * v.ofLp 1), t * v.ofLp 0], ?_, ?_⟩
  · intro h0
    have e : dot (!₂[-(t * v.ofLp 1), t * v.ofLp 0] : P) (!₂[-(t * v.ofLp 1), t * v.ofLp 0]) =
        t ^ 2 * dot v v := by
      rw [dot, f0, f1]
      simp only [dot]
      ring
    rw [h0] at e
    have e2 : dot (0 : P) 0 = 0 := by simp [dot]
    rw [e2] at e
    exact mul_ne_zero (pow_ne_zero 2 htne) hs e.symm
  · intro x hx
    have e : cross (!₂[-(t * v.ofLp 1), t * v.ofLp 0] : P) (x - (center S)) = -(t * dot v (x - (center S))) := by
      rw [cross, f0, f1]
      simp only [dot]
      ring
    rw [e]
    by_cases hxq : x = q
    · rw [hxq]
      linarith
    by_cases hxr : x = reflect (center S) v q
    · rw [hxr, hxt_refl_dot hs]
      linarith
    linarith [hpos x hx hxq hxr]

/-- The clockwise cycle of the six points: `q`, `a` consecutive, the reflection reverses the
cycle and sends `a` to the opposite point. -/
theorem hxt_cycle {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hcard : S.card = 6) {v : P} (hax : IsAxis S v)
    (hoff : ∀ x ∈ S, reflect (center S) v x ≠ x) {t : ℝ} {q a : P} (hq : q ∈ S) (ha : a ∈ S)
    (hqa : Consecutive S q a) (hap : a ≠ reflect (center S) v q)
    (hpos : ∀ x ∈ S, x ≠ q → x ≠ reflect (center S) v q → 0 < t * dot v (x - (center S)))
    (hneg : t * dot v (q - (center S)) ≤ 0) :
    ((cwNext S q = a ∧ cwSeq S a 5 = q ∧ cwSeq S a 4 = reflect (center S) v q) ∨
      (cwNext S a = q ∧ cwNext S q = reflect (center S) v q)) ∧
    cwSeq S a 2 = reflect (center S) v (cwSeq S a 1) ∧ cwSeq S a 3 = reflect (center S) v a ∧
    cwSeq S a 4 = reflect (center S) v (cwSeq S a 5) ∧ cwSeq S a 6 = a ∧
    ∀ i k : ℕ, i < 6 → k < 6 → i ≠ k → cwSeq S a i ≠ cwSeq S a k := by
  have hC : ¬ IsCoRadial S := hS.2.1
  have hs : dot v v ≠ 0 := hxt_dot_ne hax.1
  have hne : S.Nonempty := ⟨a, ha⟩
  have hrS : ∀ z ∈ S, reflect (center S) v z ∈ S := fun z hz => by
    have h := Finset.mem_image_of_mem (reflect (center S) v) hz
    rwa [hax.2] at h
  have hrq : reflect (center S) v q ∈ S := hrS q hq
  have hra : reflect (center S) v a ∈ S := hrS a ha
  have hqrq : q ≠ reflect (center S) v q := fun h => hoff q hq h.symm
  have hqr : Consecutive S q (reflect (center S) v q) := by
    refine lcl_pair_consec (d := t • v) hS hsec hq hrq hqrq ?_ ?_ ?_
    · intro x hx h1 h2
      rw [hxt_dot_smul]
      exact hpos x hx h1 h2
    · rw [hxt_dot_smul]
      exact hneg
    · rw [hxt_dot_smul, hxt_refl_dot hs]
      exact hneg
  have hsm : ∀ k, cwSeq S a k ∈ S := fun k => fc_seq_mem ha k
  have hs6 : cwSeq S a 6 = a := by simpa [hcard] using lcl_seq_mul hC ha 1
  have hsucc : ∀ k, cwSeq S a (k + 1) = cwNext S (cwSeq S a k) := fun k => fc_seq_succ S a k
  have hN : ∀ y ∈ S, ∀ z ∈ S, cwNext S y = cwNext S z → y = z := by
    have e : ∀ x ∈ S, cwSeq S (cwNext S x) 5 = x := by
      intro x hx
      have h6 : cwSeq S x 6 = x := by simpa [hcard] using lcl_seq_mul hC hx 1
      exact h6
    intro y hy z hz h
    rw [← e y hy, ← e z hz, h]
  have hinj : Set.InjOn (cwSeq S a) (Finset.range 6 : Set ℕ) := by
    have hsub : S ⊆ (Finset.range 6).image (cwSeq S a) := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mlg_seq_surj hC ha hz
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
    have h1 := Finset.card_le_card hsub
    have h2 : ((Finset.range 6).image (cwSeq S a)).card = (Finset.range 6).card :=
      le_antisymm Finset.card_image_le (by rw [Finset.card_range]; omega)
    exact Finset.card_image_iff.1 h2
  have hsne : ∀ i k : ℕ, i < 6 → k < 6 → i ≠ k → cwSeq S a i ≠ cwSeq S a k :=
    fun i k hi hk hik h =>
      hik (hinj (Finset.mem_coe.2 (Finset.mem_range.2 hi))
        (Finset.mem_coe.2 (Finset.mem_range.2 hk)) h)
  have hrev : ∀ y ∈ S, cwNext S (reflect (center S) v (cwNext S y)) = reflect (center S) v y := by
    intro y hy
    have hGf : (mlgFrame (center S) (mlgRef v v) (mlgRef_orth hs rfl)).toLocal = reflect (center S) v :=
      funext (mlgRef_reflect hs)
    have h := fc_next_refl (mlgFrame (center S) (mlgRef v v) (mlgRef_orth hs rfl)) hne hC
      (hxt_ref_det v) hy
    rw [hGf, hax.2] at h
    exact h
  have hcase : (cwNext S q = a ∧ cwSeq S a 5 = q ∧ cwSeq S a 4 = reflect (center S) v q) ∨
      (cwNext S a = q ∧ cwNext S q = reflect (center S) v q) := by
    rcases hqa.2 with h1 | h1
    · left
      have h2 : cwNext S (reflect (center S) v q) = q := by
        rcases hqr.2 with h | h
        · exact absurd (h1.symm.trans h) hap
        · exact h
      have h5 : cwSeq S a 5 = q :=
        hN _ (hsm 5) _ hq (by rw [← hsucc]; exact hs6.trans h1.symm)
      have h4 : cwSeq S a 4 = reflect (center S) v q :=
        hN _ (hsm 4) _ hrq (by rw [← hsucc, h2]; exact h5)
      exact ⟨h1, h5, h4⟩
    · right
      refine ⟨h1, ?_⟩
      rcases hqr.2 with h | h
      · exact h
      · exact absurd (hN _ ha _ hrq (h1.trans h.symm)) hap
  have hs3 : cwSeq S a 3 = reflect (center S) v a := by
    rcases hcase with ⟨h1, -, h4⟩ | ⟨h1, h2⟩
    · have hra' := hrev q hq
      rw [h1] at hra'
      exact hN _ (hsm 3) _ hra (by rw [← hsucc, hra']; exact h4)
    · have hra' := hrev a ha
      rw [h1] at hra'
      show cwNext S (cwNext S (cwNext S a)) = _
      rw [h1, h2, hra']
  have hs2 : cwSeq S a 2 = reflect (center S) v (cwSeq S a 1) := by
    have h := hrev a ha
    symm
    apply hN _ (hrS _ (hsm 1)) _ (hsm 2)
    rw [show cwSeq S a 1 = cwNext S a from rfl, h, ← hsucc]
    exact hs3.symm
  have hs4 : cwSeq S a 4 = reflect (center S) v (cwSeq S a 5) := by
    have h := hrev _ (hsm 5)
    rw [← hsucc, show cwSeq S a (5 + 1) = a from hs6, ← hs3, ← hsucc] at h
    exact h
  exact ⟨hcase, hs2, hs3, hs4, hs6, hsne⟩

/-- Case `cwNext q = a`: both neighbours of `a` lie on its side of the axis. -/
theorem hxt_side_i {S : Finset P} {v : P} {t : ℝ} {q a : P} (hq : q ∈ S) (ha : a ∈ S)
    (hrS : ∀ z ∈ S, reflect (center S) v z ∈ S) (hSc : ∀ z ∈ S, z ≠ (center S))
    (hSn : ∀ z ∈ S, dot (z - (center S)) (z - (center S)) = (radius S) ^ 2)
    (hpos : ∀ x ∈ S, x ≠ q → x ≠ reflect (center S) v q → 0 < t * dot v (x - (center S)))
    (hXq : t * dot v (q - (center S)) < 0) (hXa : 0 < t * dot v (a - (center S)))
    (hYne : ∀ z ∈ S, t * cross v (z - (center S)) ≠ 0)
    (hXr' : ∀ z, t * dot v (reflect (center S) v z - (center S)) = t * dot v (z - (center S)))
    (hYr' : ∀ z, t * cross v (reflect (center S) v z - (center S)) = -(t * cross v (z - (center S))))
    (hngt : ∀ y w : P, t * dot v (y - (center S)) * (t * cross v (w - (center S))) -
      t * cross v (y - (center S)) * (t * dot v (w - (center S))) < 0 → cross (y - (center S)) (w - (center S)) < 0)
    (hpst : ∀ y w : P, 0 < t * dot v (y - (center S)) * (t * cross v (w - (center S))) -
      t * cross v (y - (center S)) * (t * dot v (w - (center S))) → 0 < cross (y - (center S)) (w - (center S)))
    (hanti : ∀ y w : P, cross (w - (center S)) (y - (center S)) = -cross (y - (center S)) (w - (center S)))
    (hdpos : ∀ y w : P, 0 < t * dot v (y - (center S)) * (t * dot v (w - (center S))) +
      t * cross v (y - (center S)) * (t * cross v (w - (center S))) → 0 < dot (y - (center S)) (w - (center S)))
    (hsne : ∀ i k : ℕ, i < 6 → k < 6 → i ≠ k → cwSeq S a i ≠ cwSeq S a k)
    (hs2 : cwSeq S a 2 = reflect (center S) v (cwSeq S a 1))
    (h1 : cwNext S q = a) (h5 : cwSeq S a 5 = q) (h4 : cwSeq S a 4 = reflect (center S) v q) :
    0 < cross v (a - (center S)) * cross v (cwSeq S a 1 - (center S)) ∧
      0 < cross v (a - (center S)) * cross v (cwSeq S a 5 - (center S)) := by
  have hrq : reflect (center S) v q ∈ S := hrS q hq
  have hra : reflect (center S) v a ∈ S := hrS a ha
  have hYq : 0 < t * cross v (q - (center S)) := by
    rcases lt_or_gt_of_ne (hYne q hq) with hYq | hYq
    · exfalso
      rcases lt_or_gt_of_ne (hYne a ha) with hYa | hYa
      · refine hxt_one_hop hrq h1 (hSc q hq) (hSc _ hrq) (hSc a ha) ?_ ?_
        · apply hngt
          rw [hXr', hYr']
          linarith [mul_pos_of_neg_of_neg hXq hYq]
        · apply hpst
          linarith [mul_pos_of_neg_of_neg hXq hYa, mul_pos (neg_pos.2 hYq) hXa]
      · refine hxt_two_hop hrq h1 (hSc q hq) (hSc _ hrq) (hSc a ha) ?_ ?_
        · apply hngt
          rw [hXr', hYr']
          linarith [mul_pos_of_neg_of_neg hXq hYq]
        · apply hngt
          rw [hXr', hYr']
          linarith [mul_pos (neg_pos.2 hXq) hYa, mul_pos (neg_pos.2 hYq) hXa]
    · exact hYq
  have hYa : 0 < t * cross v (a - (center S)) := by
    rcases lt_or_gt_of_ne (hYne a ha) with hYa | hYa
    · exfalso
      refine hxt_two_hop hra h1 (hSc q hq) (hSc _ hra) (hSc a ha) ?_ ?_
      · apply hngt
        rw [hXr', hYr']
        linarith [mul_pos_of_neg_of_neg hXq hYa, mul_pos hYq hXa]
      · apply hngt
        rw [hXr', hYr']
        linarith [mul_pos hXa (neg_pos.2 hYa)]
    · exact hYa
  have hn1S : cwSeq S a 1 ∈ S := fc_seq_mem ha 1
  have hXn : 0 < t * dot v (cwSeq S a 1 - (center S)) := by
    refine hpos _ hn1S ?_ ?_
    · rw [← h5]
      exact hsne 1 5 (by norm_num) (by norm_num) (by norm_num)
    · rw [← h4]
      exact hsne 1 4 (by norm_num) (by norm_num) (by norm_num)
  have hYn : 0 < t * cross v (cwSeq S a 1 - (center S)) := by
    rcases lt_or_gt_of_ne (hYne _ hn1S) with hYn | hYn
    · exfalso
      have hm : reflect (center S) v (cwSeq S a 1) ∈ S := hrS _ hn1S
      rcases lt_trichotomy (cross (a - (center S)) (reflect (center S) v (cwSeq S a 1) - (center S))) 0 with
        hlt | heq | hgt
      · refine hxt_two_hop (y := a) (z := cwSeq S a 1) hm
          (show cwNext S a = cwSeq S a 1 from rfl) (hSc a ha) (hSc _ hm) (hSc _ hn1S) hlt ?_
        apply hngt
        rw [hXr', hYr']
        linarith [mul_pos hXn (neg_pos.2 hYn)]
      · have hd := hdpos a (reflect (center S) v (cwSeq S a 1)) (by
          rw [hXr', hYr']
          linarith [mul_pos hXa hXn, mul_pos hYa (neg_pos.2 hYn)])
        have he := hxt_eq_of_cross (by rw [hSn a ha, hSn _ hm]) heq hd
        exact hsne 0 2 (by norm_num) (by norm_num) (by norm_num) (by rw [hs2]; exact he)
      · refine hxt_two_hop hm h1 (hSc q hq) (hSc _ hm) (hSc a ha) ?_ ?_
        · apply hngt
          rw [hXr', hYr']
          linarith [mul_pos_of_neg_of_neg hXq hYn, mul_pos hYq hXn]
        · rw [hanti a]
          linarith
    · exact hYn
  refine ⟨hxt_unscale (mul_pos hYa hYn), ?_⟩
  rw [h5]
  exact hxt_unscale (mul_pos hYa hYq)

/-- Case `cwNext a = q`: both neighbours of `a` lie on its side of the axis. -/
theorem hxt_side_ii {S : Finset P} {v : P} {t : ℝ} {q a : P} (hq : q ∈ S) (ha : a ∈ S)
    (hrS : ∀ z ∈ S, reflect (center S) v z ∈ S) (hSc : ∀ z ∈ S, z ≠ (center S))
    (hSn : ∀ z ∈ S, dot (z - (center S)) (z - (center S)) = (radius S) ^ 2)
    (hpos : ∀ x ∈ S, x ≠ q → x ≠ reflect (center S) v q → 0 < t * dot v (x - (center S)))
    (hXq : t * dot v (q - (center S)) < 0) (hXa : 0 < t * dot v (a - (center S)))
    (hYne : ∀ z ∈ S, t * cross v (z - (center S)) ≠ 0)
    (hXr' : ∀ z, t * dot v (reflect (center S) v z - (center S)) = t * dot v (z - (center S)))
    (hYr' : ∀ z, t * cross v (reflect (center S) v z - (center S)) = -(t * cross v (z - (center S))))
    (hngt : ∀ y w : P, t * dot v (y - (center S)) * (t * cross v (w - (center S))) -
      t * cross v (y - (center S)) * (t * dot v (w - (center S))) < 0 → cross (y - (center S)) (w - (center S)) < 0)
    (hpst : ∀ y w : P, 0 < t * dot v (y - (center S)) * (t * cross v (w - (center S))) -
      t * cross v (y - (center S)) * (t * dot v (w - (center S))) → 0 < cross (y - (center S)) (w - (center S)))
    (hanti : ∀ y w : P, cross (w - (center S)) (y - (center S)) = -cross (y - (center S)) (w - (center S)))
    (hdpos : ∀ y w : P, 0 < t * dot v (y - (center S)) * (t * dot v (w - (center S))) +
      t * cross v (y - (center S)) * (t * cross v (w - (center S))) → 0 < dot (y - (center S)) (w - (center S)))
    (hsne : ∀ i k : ℕ, i < 6 → k < 6 → i ≠ k → cwSeq S a i ≠ cwSeq S a k)
    (hs4 : cwSeq S a 4 = reflect (center S) v (cwSeq S a 5)) (hs6 : cwSeq S a 6 = a)
    (h1 : cwNext S a = q) (h2 : cwNext S q = reflect (center S) v q) :
    0 < cross v (a - (center S)) * cross v (cwSeq S a 1 - (center S)) ∧
      0 < cross v (a - (center S)) * cross v (cwSeq S a 5 - (center S)) := by
  have hrq : reflect (center S) v q ∈ S := hrS q hq
  have hra : reflect (center S) v a ∈ S := hrS a ha
  have hs1 : cwSeq S a 1 = q := h1
  have hs2' : cwSeq S a 2 = reflect (center S) v q := by
    show cwNext S (cwNext S a) = _
    rw [h1, h2]
  have hYa : t * cross v (a - (center S)) < 0 := by
    rcases lt_or_gt_of_ne (hYne a ha) with hYa | hYa
    · exact hYa
    · exfalso
      rcases lt_or_gt_of_ne (hYne q hq) with hYq | hYq
      · refine hxt_two_hop hra h1 (hSc a ha) (hSc _ hra) (hSc q hq) ?_ ?_
        · apply hngt
          rw [hXr', hYr']
          linarith [mul_pos hXa hYa]
        · apply hngt
          rw [hXr', hYr']
          linarith [mul_pos hXa (neg_pos.2 hYq), mul_pos hYa (neg_pos.2 hXq)]
      · refine hxt_one_hop hra h1 (hSc a ha) (hSc _ hra) (hSc q hq) ?_ ?_
        · apply hngt
          rw [hXr', hYr']
          linarith [mul_pos hXa hYa]
        · apply hpst
          linarith [mul_pos hXa hYq, mul_pos hYa (neg_pos.2 hXq)]
  have hYq : t * cross v (q - (center S)) < 0 := by
    rcases lt_or_gt_of_ne (hYne q hq) with hYq | hYq
    · exact hYq
    · exfalso
      refine hxt_two_hop hrq h1 (hSc a ha) (hSc _ hrq) (hSc q hq) ?_ ?_
      · apply hngt
        rw [hXr', hYr']
        linarith [mul_pos hXa hYq, mul_pos_of_neg_of_neg hYa hXq]
      · apply hngt
        rw [hXr', hYr']
        linarith [mul_pos (neg_pos.2 hXq) hYq]
  refine ⟨by rw [hs1]; exact hxt_unscale (mul_pos_of_neg_of_neg hYa hYq), ?_⟩
  have hpS : cwSeq S a 5 ∈ S := fc_seq_mem ha 5
  have hnp : cwNext S (cwSeq S a 5) = a := by
    rw [← fc_seq_succ]
    exact hs6
  have hXp : 0 < t * dot v (cwSeq S a 5 - (center S)) := by
    refine hpos _ hpS ?_ ?_
    · rw [← hs1]
      exact hsne 5 1 (by norm_num) (by norm_num) (by norm_num)
    · rw [← hs2']
      exact hsne 5 2 (by norm_num) (by norm_num) (by norm_num)
  have hYp : t * cross v (cwSeq S a 5 - (center S)) < 0 := by
    rcases lt_or_gt_of_ne (hYne _ hpS) with hYp | hYp
    · exact hYp
    · exfalso
      have hm : reflect (center S) v (cwSeq S a 5) ∈ S := hrS _ hpS
      rcases lt_trichotomy (cross (reflect (center S) v (cwSeq S a 5) - (center S)) (a - (center S))) 0 with
        hlt | heq | hgt
      · refine hxt_two_hop hm hnp (hSc _ hpS) (hSc _ hm) (hSc a ha) ?_ hlt
        apply hngt
        rw [hXr', hYr']
        linarith [mul_pos hXp hYp]
      · have hd := hdpos (reflect (center S) v (cwSeq S a 5)) a (by
          rw [hXr', hYr']
          linarith [mul_pos hXp hXa, mul_pos hYp (neg_pos.2 hYa)])
        have he := hxt_eq_of_cross (by rw [hSn _ hm, hSn a ha]) heq hd
        exact hsne 4 0 (by norm_num) (by norm_num) (by norm_num) (by rw [hs4]; exact he)
      · refine hxt_two_hop hm h1 (hSc a ha) (hSc _ hm) (hSc q hq) ?_ ?_
        · rw [hanti]
          linarith
        · apply hngt
          rw [hXr', hYr']
          linarith [mul_pos hXp (neg_pos.2 hYq), mul_pos hYp (neg_pos.2 hXq)]
  exact hxt_unscale (mul_pos_of_neg_of_neg hYa hYp)

/-- Fourth branch of the target definition for the six-point configuration: if `τ'` is an order
isomorphism onto a regular hexagon symmetric about the axis `v` with no vertex on it, sending each
point nearest to the axis to a nearest vertex among those nearest to the axis, then `τ' a` lies on
`ℓ'` (perpendicular to `v` at the centre) on the same side of the axis as `a`. -/
theorem mllbs_hex_target {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hcard : S.card = 6) {v : P} (hax : IsAxis S v)
    (hoff : ∀ x ∈ S, reflect (center S) v x ≠ x) {t : ℝ} {q a : P} (hq : q ∈ S) (ha : a ∈ S)
    (hqa : Consecutive S q a) (hap : a ≠ reflect (center S) v q)
    (hpos : ∀ x ∈ S, x ≠ q → x ≠ reflect (center S) v q → 0 < t * dot v (x - center S))
    (hneg : t * dot v (q - center S) ≤ 0) {φ : ℝ} {τ' : P → P}
    (hiso : IsOrderIso S
      ((Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)) τ')
    (hsym : ((Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)).image
      (reflect (center S) v) =
        (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card))
    (hnon : ∀ w ∈ (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card),
      ¬ OnLine (center S) v w)
    (hnear : ∀ x ∈ S, (∀ y ∈ S, lineDist (center S) v x ≤ lineDist (center S) v y) →
      τ' x ∈ ((Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)).filter
          (fun w => ∀ u ∈ (Finset.range S.card).image
            (polyVertex (center S) (radius S) φ S.card),
            lineDist (center S) v w ≤ lineDist (center S) v u) ∧
        ∀ w ∈ ((Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)).filter
          (fun w => ∀ u ∈ (Finset.range S.card).image
            (polyVertex (center S) (radius S) φ S.card),
            lineDist (center S) v w ≤ lineDist (center S) v u),
          dist x (τ' x) ≤ dist x w) :
    dot v (τ' a - center S) = 0 ∧ 0 < cross v (a - center S) * cross v (τ' a - center S) := by
  have hC : ¬ IsCoRadial S := hS.2.1
  have hr : 0 < (radius S) := ft_radius_pos hS
  have hs : dot v v ≠ 0 := hxt_dot_ne hax.1
  have hvv : 0 < dot v v := lt_of_le_of_ne
    (by unfold dot; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Ne.symm hs)
  have hne : S.Nonempty := ⟨a, ha⟩
  obtain ⟨hcase, hs2, hs3, hs4, hs6, hsne⟩ :=
    hxt_cycle hS hsec hcard hax hoff hq ha hqa hap hpos hneg
  rw [hcard] at hiso hsym hnon hnear
  have hrS : ∀ z ∈ S, reflect (center S) v z ∈ S := fun z hz => by
    have h := Finset.mem_image_of_mem (reflect (center S) v) hz
    rwa [hax.2] at h
  have hXr : ∀ z, dot v (reflect (center S) v z - (center S)) = dot v (z - (center S)) := fun z => hxt_refl_dot hs z
  have hYr : ∀ z, cross v (reflect (center S) v z - (center S)) = -cross v (z - (center S)) :=
    fun z => hxt_refl_cross (center S) v z
  have hnorm : ∀ z ∈ S, ‖z - (center S)‖ = (radius S) := fun z hz => by
    rw [← dist_eq_norm]
    exact hsec z hz
  have hSn : ∀ z ∈ S, dot (z - (center S)) (z - (center S)) = (radius S) ^ 2 := fun z hz => by
    rw [← mlg_norm_sq, hnorm z hz]
  have hSc : ∀ z ∈ S, z ≠ (center S) := fun z hz h => by
    have := hnorm z hz
    rw [h, sub_self, norm_zero] at this
    linarith
  have hTn : ∀ w ∈ (Finset.range 6).image (polyVertex (center S) (radius S) φ 6),
      dot (w - (center S)) (w - (center S)) = (radius S) ^ 2 := by
    intro w hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    rw [← mlg_norm_sq, acc_poly_norm (center S) hr.le φ 6 j]
  have hSoff : ∀ z ∈ S, cross v (z - (center S)) ≠ 0 := fun z hz h => hoff z hz (hxt_reflect_fix hs h)
  have hcomm : ∀ z ∈ S, τ' (reflect (center S) v z) = reflect (center S) v (τ' z) :=
    hxt_cut hC (acc_poly_noCoRad (center S) hr φ (by norm_num)) hiso hs hax.2 hsym
      (fun x hx => hSoff x hx) hnon hSn hTn (by omega) hnear
  have htne : t ≠ 0 := by
    rintro rfl
    have := hpos a ha hqa.1.symm hap
    simp at this
  have ht2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 htne))
  have hk : 0 < t ^ 2 * dot v v := mul_pos ht2 hvv
  have hXa : 0 < t * dot v (a - (center S)) := hpos a ha hqa.1.symm hap
  have hXq : t * dot v (q - (center S)) < 0 := hxt_xq hS hs htne hpos hneg
  have hcr : ∀ y w : P, cross (y - (center S)) (w - (center S)) * (t ^ 2 * dot v v) =
      t * dot v (y - (center S)) * (t * cross v (w - (center S))) - t * cross v (y - (center S)) * (t * dot v (w - (center S))) := by
    intro y w
    simp only [cross, dot, PiLp.sub_apply]
    ring
  have hdt : ∀ y w : P, dot (y - (center S)) (w - (center S)) * (t ^ 2 * dot v v) =
      t * dot v (y - (center S)) * (t * dot v (w - (center S))) + t * cross v (y - (center S)) * (t * cross v (w - (center S))) := by
    intro y w
    simp only [cross, dot, PiLp.sub_apply]
    ring
  have hngt : ∀ y w : P, t * dot v (y - (center S)) * (t * cross v (w - (center S))) -
      t * cross v (y - (center S)) * (t * dot v (w - (center S))) < 0 → cross (y - (center S)) (w - (center S)) < 0 := by
    intro y w h
    by_contra h'
    push Not at h'
    linarith [hcr y w, mul_nonneg h' hk.le]
  have hpst : ∀ y w : P, 0 < t * dot v (y - (center S)) * (t * cross v (w - (center S))) -
      t * cross v (y - (center S)) * (t * dot v (w - (center S))) → 0 < cross (y - (center S)) (w - (center S)) := by
    intro y w h
    by_contra h'
    push Not at h'
    linarith [hcr y w, mul_nonpos_iff.2 (Or.inr ⟨h', hk.le⟩)]
  have hdpos : ∀ y w : P, 0 < t * dot v (y - (center S)) * (t * dot v (w - (center S))) +
      t * cross v (y - (center S)) * (t * cross v (w - (center S))) → 0 < dot (y - (center S)) (w - (center S)) := by
    intro y w h
    by_contra h'
    push Not at h'
    linarith [hdt y w, mul_nonpos_iff.2 (Or.inr ⟨h', hk.le⟩)]
  have hanti : ∀ y w : P, cross (w - (center S)) (y - (center S)) = -cross (y - (center S)) (w - (center S)) := fun y w => by
    simp only [cross]
    ring
  have hYne : ∀ z ∈ S, t * cross v (z - (center S)) ≠ 0 := fun z hz => mul_ne_zero htne (hSoff z hz)
  have hYr' : ∀ z, t * cross v (reflect (center S) v z - (center S)) = -(t * cross v (z - (center S))) := fun z => by
    rw [hYr]
    ring
  have hXr' : ∀ z, t * dot v (reflect (center S) v z - (center S)) = t * dot v (z - (center S)) := fun z => by rw [hXr]
  have hfin : 0 < cross v (a - (center S)) * cross v (cwSeq S a 1 - (center S)) ∧
      0 < cross v (a - (center S)) * cross v (cwSeq S a 5 - (center S)) := by
    rcases hcase with ⟨h1, h5, h4⟩ | ⟨h1, h2⟩
    · exact hxt_side_i hq ha hrS hSc hSn hpos hXq hXa hYne hXr' hYr' hngt hpst hanti hdpos hsne
        hs2 h1 h5 h4
    · exact hxt_side_ii hq ha hrS hSc hSn hpos hXq hXa hYne hXr' hYr' hngt hpst hanti hdpos hsne
        hs4 hs6 h1 h2
  have hsm : ∀ k, cwSeq S a k ∈ S := fun k => fc_seq_mem ha k
  -- the hexagon side
  obtain ⟨j, hj, hwj⟩ :=
    Finset.mem_image.1 (Finset.mem_coe.1 (hiso.1.mapsTo (Finset.mem_coe.2 ha)))
  have hj6 : j < 6 := Finset.mem_range.1 hj
  have hseqT : ∀ k, k < 6 → τ' (cwSeq S a k) = polyVertex (center S) (radius S) φ 6 ((j + 6 - k) % 6) := by
    intro k hk6
    rw [mlg_seq_iso hiso ha k, ← hwj, hxt_poly_seq (center S) hr φ (by norm_num) hj6 hk6]
  have hw3 : reflect (center S) v (τ' a) = polyVertex (center S) (radius S) φ 6 ((j + 6 - 3) % 6) := by
    rw [← hcomm a ha, ← hs3, hseqT 3 (by norm_num)]
  have h3c := hxt_hex3 (center S) (radius S) φ j
  rw [hwj] at h3c
  have hD : dot v (τ' a - (center S)) = 0 := hxt_dot_zero hs hw3 h3c.1 h3c.2
  have hC1 : cross v (τ' (cwSeq S a 1) - (center S)) = cross v (τ' a - (center S)) / 2 := by
    rw [hseqT 1 (by norm_num), hxt_hex1, hwj, hD]
    ring
  have hC5 : cross v (τ' (cwSeq S a 5) - (center S)) = cross v (τ' a - (center S)) / 2 := by
    rw [hseqT 5 (by norm_num), hxt_hex5, hwj, hD]
    ring
  -- a point of `S` nearest to the axis goes to a vertex on its own side
  obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image S (lineDist (center S) v) hne
  have hsign : 0 < cross v (x0 - (center S)) * cross v (τ' x0 - (center S)) := by
    obtain ⟨hmem, hclose⟩ := hnear x0 hx0 hmin
    obtain ⟨hT0, hTmin⟩ := Finset.mem_filter.1 hmem
    have hrT : reflect (center S) v (τ' x0) ∈ (Finset.range 6).image (polyVertex (center S) (radius S) φ 6) := by
      have h := Finset.mem_image_of_mem (reflect (center S) v) hT0
      rwa [hsym] at h
    have hrmem : reflect (center S) v (τ' x0) ∈ ((Finset.range 6).image (polyVertex (center S) (radius S) φ 6)).filter
        (fun w => ∀ u ∈ (Finset.range 6).image (polyVertex (center S) (radius S) φ 6),
          lineDist (center S) v w ≤ lineDist (center S) v u) := by
      refine Finset.mem_filter.2 ⟨hrT, fun u hu => ?_⟩
      have := hTmin u hu
      unfold lineDist at this ⊢
      rw [hYr, abs_neg]
      exact this
    have hd := hclose _ hrmem
    have hg := hxt_refl_gap (center S) v x0 (τ' x0) hs
    rw [pow_two, pow_two] at hg
    have hsq := mul_self_le_mul_self dist_nonneg hd
    have h0 : 0 ≤ cross v (x0 - (center S)) * cross v (τ' x0 - (center S)) := by
      linarith [mul_nonneg hvv.le (sub_nonneg.2 hsq)]
    exact lt_of_le_of_ne h0 (Ne.symm (mul_ne_zero (hSoff x0 hx0) (hnon _ hT0)))
  refine ⟨hD, ?_⟩
  obtain ⟨i, hi, rfl⟩ := mlg_seq_surj hC ha hx0
  rw [hcard] at hi
  interval_cases i
  · exact hsign
  · rw [hC1] at hsign
    exact hxt_sign hfin.1 (by linarith)
  · rw [hs2, hcomm _ (hsm 1), hYr, hYr, hC1] at hsign
    exact hxt_sign hfin.1 (by linarith)
  · rw [hs3, hcomm a ha, hYr, hYr, neg_mul_neg] at hsign
    exact hsign
  · rw [hs4, hcomm _ (hsm 5), hYr, hYr, hC5] at hsign
    exact hxt_sign hfin.2 (by linarith)
  · rw [hC5] at hsign
    exact hxt_sign hfin.2 (by linarith)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
