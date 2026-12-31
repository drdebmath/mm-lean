module

public import MobilityMatters.Survey.SegmentSearch.Lemmas.ShorelineTwoLower
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-!
# Two robots, shoreline at known distance: the lower bound `1 + √3 + π/6` (task #6828)

[Dobrev2020Shoreline] Theorem 3 (p. 89): two robots of speed at most one that start at `O` and look
for a line at known distance `d` need time at least `(1 + √3 + π/6) d`. This file proves the Prop
`ShorelineTwoLower` of `Lemmas/ShorelineTwoLower.lean`, with no hypothesis.

| Source | Lean name | Status |
|---|---|---|
| Lemma 3 (p. 85), three points of one colour at right angles | `ShorelineTwo.three_quarters` | PROVED |
| Lemma 4 (p. 86), the arc `uu'` and the tangents at `x`, `z` | `ShorelineTwo.PlanePath.arc` | PROVED (lower bound; other proof) |
| Lemma 5 (p. 87), the tangents of a balanced right triangle | `ShorelineTwo.PlanePath.balanced` | PROVED (bound `3.3 > 1 + √3 + π/6`; other proof) |
| Lemma 6 (p. 89), a red point in the arc | `ShorelineTwo.PlanePath.red_point` | PROVED (combined with Lemma 5) |
| Theorem 3 (p. 89), `d = 1` | `ShorelineTwo.shoreline_two` | PROVED |
| Theorem 3 (p. 89) = [Kranakis2026Segment] Theorem 2.4 (p. 6), every `d > 0` | `shorelineTwoLower` | PROVED |

## Deviations from the source proofs (no statement changes)

The proofs of Lemmas 4 and 5 differ from those of the source. No error in the source is claimed.

* Lemma 4. The source cites the key step and the optimal angle from its references [6] and [4].
  Here, for `φ ∈ [0, π/2]`, let `N φ (x, y) = max (sin φ |x|) (cos φ |y|)`. The integral of `N φ w`
  over `φ` is at most `‖w‖` (`integral_max_le`), so the integral of the `N φ`-lengths of the path is
  at most its length (`integral_wlength_le`). With `K = max 0 (f T + 1)`, where `f` is the
  coordinate along `x`, the `N φ`-length is at least `(3 + K) sin φ` for every `φ`, and at least
  `1 + (1 - K) sin φ` for `φ ≤ π/6`, in whatever order the arc is covered. Integration gives
  `1 + √3 + π/6 + K (√3 - 1)`.
* Lemma 5. The source compares six shortest paths in a figure. Here each order of the three
  tangents has an explicit dual certificate (`three_hits` and the lemmas `order_*`).
* Colours are closed sets of normals of touched tangents (`tangents`), so a point may have both.
-/

namespace MobilityMatters.Assemble.SegmentSearch
open Set MeasureTheory
open scoped RealInnerProductSpace

namespace ShorelineTwo

/-- The coordinates `(f, g)` of a path of speed at most one that starts at the origin. -/
structure PlanePath (f g : ℝ → ℝ) : Prop where
  zero_fst : f 0 = 0
  zero_snd : g 0 = 0
  speed : ∀ s t, (f t - f s) ^ 2 + (g t - g s) ^ 2 ≤ (t - s) ^ 2

/-- The path `(f, g)` touches the tangent with normal `(p, q)` during `[0, T]`. -/
def Hits (f g : ℝ → ℝ) (T p q : ℝ) : Prop := ∃ s ∈ Icc (0 : ℝ) T, p * f s + q * g s = 1

namespace PlanePath
variable {f g : ℝ → ℝ}

/-- Reflection in the second axis. -/
theorem neg (h : PlanePath f g) : PlanePath (fun t => -f t) g :=
  ⟨by simp [h.1], h.2, fun s t => by have := h.3 s t; ring_nf at this ⊢; exact this⟩

/-- A linear functional of norm at most `r` grows at rate at most `r` along the path. -/
theorem lin_le (h : PlanePath f g) {v w r : ℝ} (hr : 0 ≤ r) (hv : v ^ 2 + w ^ 2 ≤ r ^ 2) {s t : ℝ}
    (hst : s ≤ t) : v * (f t - f s) + w * (g t - g s) ≤ r * (t - s) := by
  have h1 := h.3 s t
  refine le_of_sq_le_sq ?_ (mul_nonneg hr (sub_nonneg.2 hst))
  have := mul_le_mul hv h1 (by positivity) (by positivity)
  nlinarith [sq_nonneg (v * (g t - g s) - w * (f t - f s))]

/-- Three tangents touched in a given order: a dual certificate for the length. -/
theorem three_hits (h : PlanePath f g) {s₁ s₂ s₃ T a a' b b' c c' l m n : ℝ} (h0 : 0 ≤ s₁)
    (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) (h3 : s₃ ≤ T)
    (ha : a * f s₁ + a' * g s₁ = 1) (hb : b * f s₂ + b' * g s₂ = 1)
    (hc : c * f s₃ + c' * g s₃ = 1)
    (hn : (n * c) ^ 2 + (n * c') ^ 2 ≤ 1)
    (hm : (n * c + m * b) ^ 2 + (n * c' + m * b') ^ 2 ≤ 1)
    (hl : (n * c + m * b + l * a) ^ 2 + (n * c' + m * b' + l * a') ^ 2 ≤ 1) :
    l + m + n ≤ T := by
  have e1 := h.lin_le zero_le_one (by simpa using hl) h0
  have e2 := h.lin_le zero_le_one (by simpa using hm) h12
  have e3 := h.lin_le zero_le_one (by simpa using hn) h23
  rw [h.1, h.2] at e1
  have : l + m + n = l * (a * f s₁ + a' * g s₁) + m * (b * f s₂ + b' * g s₂) +
      n * (c * f s₃ + c' * g s₃) := by rw [ha, hb, hc]; ring
  rw [this]; linarith

/-- A unit combination of the orthonormal pair `(a, a')`, `(-a', a)` is a unit vector. -/
theorem frame_le {a a' : ℝ} (ha : a ^ 2 + a' ^ 2 = 1) (α β v w : ℝ) (hv : v = α * a - β * a')
    (hw : w = α * a' + β * a) (hh : α ^ 2 + β ^ 2 = 1) : v ^ 2 + w ^ 2 ≤ 1 := by
  subst hv hw
  exact le_of_eq (by linear_combination (α ^ 2 + β ^ 2) * ha + hh)

/-- Order `a, b, c`: time at least `2A + 2B + 1`. -/
theorem order_abc (h : PlanePath f g) {T a a' c c' s t r A B : ℝ}
    (ha : a ^ 2 + a' ^ 2 = 1) (hc1 : c = -(A * a) + B * a') (hc2 : c' = -(A * a') - B * a)
    (hAB : A ^ 2 + B ^ 2 = 1) (hs : a * f s + a' * g s = 1) (ht : -a' * f t + a * g t = 1)
    (hr : c * f r + c' * g r = 1)
    (h0 : 0 ≤ s) (h1 : s ≤ t) (h2 : t ≤ r) (h3 : r ≤ T) :
    2 * A + 2 * B + 1 ≤ T :=
  h.three_hits h0 h1 h2 h3 hs ht hr
    (frame_le ha (-A) (-B) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination hAB))
    (frame_le ha (-A) (B) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination hAB))
    (frame_le ha (A) (B) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination hAB))

/-- Order `b, a, c`: time at least `2B + 2A + 1`. -/
theorem order_bac (h : PlanePath f g) {T a a' c c' s t r A B : ℝ}
    (ha : a ^ 2 + a' ^ 2 = 1) (hc1 : c = -(A * a) + B * a') (hc2 : c' = -(A * a') - B * a)
    (hAB : A ^ 2 + B ^ 2 = 1) (hs : a * f s + a' * g s = 1) (ht : -a' * f t + a * g t = 1)
    (hr : c * f r + c' * g r = 1)
    (h0 : 0 ≤ t) (h1 : t ≤ s) (h2 : s ≤ r) (h3 : r ≤ T) :
    2 * B + 2 * A + 1 ≤ T :=
  h.three_hits h0 h1 h2 h3 ht hs hr
    (frame_le ha (-A) (-B) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination hAB))
    (frame_le ha (A) (-B) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination hAB))
    (frame_le ha (A) (B) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination hAB))

/-- Order `a, c, b`: time at least `4AB + 2B + 1`. -/
theorem order_acb (h : PlanePath f g) {T a a' c c' s t r A B : ℝ}
    (ha : a ^ 2 + a' ^ 2 = 1) (hc1 : c = -(A * a) + B * a') (hc2 : c' = -(A * a') - B * a)
    (hAB : A ^ 2 + B ^ 2 = 1) (hs : a * f s + a' * g s = 1) (ht : -a' * f t + a * g t = 1)
    (hr : c * f r + c' * g r = 1)
    (h0 : 0 ≤ s) (h1 : s ≤ r) (h2 : r ≤ t) (h3 : t ≤ T) :
    4 * (A * B) + 2 * B + 1 ≤ T :=
  h.three_hits h0 h1 h2 h3 hs hr ht
    (frame_le ha (0) (1) _ _ (by subst hc1; ring) (by subst hc2; ring) (by ring))
    (frame_le ha (-(2 * (A * B))) (1 - 2 * B ^ 2) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination 4 * B ^ 2 * hAB))
    (frame_le ha (2 * (A * B)) (1 - 2 * B ^ 2) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination 4 * B ^ 2 * hAB))

/-- Order `b, c, a`: time at least `4AB + 2A + 1`. -/
theorem order_bca (h : PlanePath f g) {T a a' c c' s t r A B : ℝ}
    (ha : a ^ 2 + a' ^ 2 = 1) (hc1 : c = -(A * a) + B * a') (hc2 : c' = -(A * a') - B * a)
    (hAB : A ^ 2 + B ^ 2 = 1) (hs : a * f s + a' * g s = 1) (ht : -a' * f t + a * g t = 1)
    (hr : c * f r + c' * g r = 1)
    (h0 : 0 ≤ t) (h1 : t ≤ r) (h2 : r ≤ s) (h3 : s ≤ T) :
    4 * (A * B) + 2 * A + 1 ≤ T :=
  h.three_hits h0 h1 h2 h3 ht hr hs
    (frame_le ha (1) (0) _ _ (by subst hc1; ring) (by subst hc2; ring) (by ring))
    (frame_le ha (1 - 2 * A ^ 2) (-(2 * (A * B))) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination 4 * A ^ 2 * hAB))
    (frame_le ha (1 - 2 * A ^ 2) (2 * (A * B)) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination 4 * A ^ 2 * hAB))

/-- Order `c, a, b`: time at least `√2 (1 + A + B)`. -/
theorem order_cab (h : PlanePath f g) {T a a' c c' s t r A B k : ℝ}
    (ha : a ^ 2 + a' ^ 2 = 1) (hc1 : c = -(A * a) + B * a') (hc2 : c' = -(A * a') - B * a)
    (hAB : A ^ 2 + B ^ 2 = 1) (hs : a * f s + a' * g s = 1) (ht : -a' * f t + a * g t = 1)
    (hr : c * f r + c' * g r = 1)
    (hk : 2 * k ^ 2 = 1)
    (h0 : 0 ≤ r) (h1 : r ≤ s) (h2 : s ≤ t) (h3 : t ≤ T) :
    2 * k * (A + B) + k + k ≤ T :=
  h.three_hits h0 h1 h2 h3 hr hs ht
    (le_trans (le_of_eq (show (k * -a') ^ 2 + (k * a) ^ 2 = k ^ 2 * (a ^ 2 + a' ^ 2) by ring))
      (by rw [ha]; linarith [sq_nonneg k]))
    (frame_le ha (k) (k) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination hk))
    (frame_le ha (k - 2 * k * (A + B) * A) (k - 2 * k * (A + B) * B) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination hk + 4 * k ^ 2 * (A + B) ^ 2 * hAB))

/-- Order `c, b, a`: time at least `√2 (1 + A + B)`. -/
theorem order_cba (h : PlanePath f g) {T a a' c c' s t r A B k : ℝ}
    (ha : a ^ 2 + a' ^ 2 = 1) (hc1 : c = -(A * a) + B * a') (hc2 : c' = -(A * a') - B * a)
    (hAB : A ^ 2 + B ^ 2 = 1) (hs : a * f s + a' * g s = 1) (ht : -a' * f t + a * g t = 1)
    (hr : c * f r + c' * g r = 1)
    (hk : 2 * k ^ 2 = 1)
    (h0 : 0 ≤ r) (h1 : r ≤ t) (h2 : t ≤ s) (h3 : s ≤ T) :
    2 * k * (A + B) + k + k ≤ T :=
  h.three_hits h0 h1 h2 h3 hr ht hs
    (le_trans (le_of_eq (show (k * a) ^ 2 + (k * a') ^ 2 = k ^ 2 * (a ^ 2 + a' ^ 2) by ring))
      (by rw [ha]; linarith [sq_nonneg k]))
    (frame_le ha (k) (k) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination hk))
    (frame_le ha (k - 2 * k * (A + B) * A) (k - 2 * k * (A + B) * B) _ _ (by subst hc1; ring) (by subst hc2; ring) (by linear_combination hk + 4 * k ^ 2 * (A + B) ^ 2 * hAB))

/-- [Dobrev2020Shoreline] Lemma 5 (p. 87): the three tangents of a balanced right triangle. -/
theorem balanced (h : PlanePath f g) {T a a' c c' : ℝ} (ha : a ^ 2 + a' ^ 2 = 1)
    (hc : c ^ 2 + c' ^ 2 = 1) (hac : a * c + a' * c' ≤ -1 / 2) (hbc : -a' * c + a * c' ≤ -1 / 2)
    (Ha : Hits f g T a a') (Hb : Hits f g T (-a') a) (Hc : Hits f g T c c') : 3.3 ≤ T := by
  obtain ⟨s, ⟨hs0, hsT⟩, hs⟩ := Ha
  obtain ⟨t, ⟨ht0, htT⟩, ht⟩ := Hb
  obtain ⟨r, ⟨hr0, hrT⟩, hr⟩ := Hc
  obtain ⟨A, hA⟩ : ∃ A, A = -(a * c + a' * c') := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = -(-a' * c + a * c') := ⟨_, rfl⟩
  have hA2 : 1 / 2 ≤ A := by linarith
  have hB2 : 1 / 2 ≤ B := by linarith
  have hAB : A ^ 2 + B ^ 2 = 1 := by
    rw [hA, hB]; linear_combination (c ^ 2 + c' ^ 2) * ha + hc
  have hc1 : c = -(A * a) + B * a' := by rw [hA, hB]; linear_combination (-c) * ha
  have hc2 : c' = -(A * a') - B * a := by rw [hA, hB]; linear_combination (-c') * ha
  have hP : 0.433 ≤ A * B := by
    have : 0 ≤ (A ^ 2 - 1 / 4) * (B ^ 2 - 1 / 4) := mul_nonneg (by nlinarith) (by nlinarith)
    have : 3 / 16 ≤ (A * B) ^ 2 := by nlinarith
    refine le_of_sq_le_sq (by norm_num; linarith) (by positivity)
  have hS : 1.36 ≤ A + B := le_of_sq_le_sq (by nlinarith) (by positivity)
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0.707 ≤ k ∧ 2 * k ^ 2 = 1 := by
    refine ⟨√(1 / 2), Real.le_sqrt_of_sq_le (by norm_num), ?_⟩
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hkS : 3.3 ≤ 2 * k * (A + B) + k + k := by nlinarith
  rcases le_total s t with h1 | h1
  · rcases le_total t r with h2 | h2
    · linarith [h.order_abc ha hc1 hc2 hAB hs ht hr hs0 h1 h2 hrT]
    · rcases le_total s r with h3 | h3
      · linarith [h.order_acb ha hc1 hc2 hAB hs ht hr hs0 h3 h2 htT]
      · linarith [h.order_cab ha hc1 hc2 hAB hs ht hr hk hr0 h3 h1 htT]
  · rcases le_total s r with h2 | h2
    · linarith [h.order_bac ha hc1 hc2 hAB hs ht hr ht0 h1 h2 hrT]
    · rcases le_total t r with h3 | h3
      · linarith [h.order_bca ha hc1 hc2 hAB hs ht hr ht0 h3 h2 hsT]
      · linarith [h.order_cba ha hc1 hc2 hAB hs ht hr hk hr0 h3 h1 hsT]

/-- The first coordinate is 1-Lipschitz. -/
theorem lipschitz_fst (h : PlanePath f g) : LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul fun t s => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact sq_le_sq.1 (by nlinarith [h.3 s t, sq_nonneg (g t - g s)])

/-- The second coordinate is 1-Lipschitz. -/
theorem lipschitz_snd (h : PlanePath f g) : LipschitzWith 1 g :=
  LipschitzWith.of_dist_le_mul fun t s => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact sq_le_sq.1 (by nlinarith [h.3 s t, sq_nonneg (f t - f s)])

/-- The first velocity coordinate is at most one. -/
theorem abs_deriv_fst (h : PlanePath f g) (t : ℝ) : |deriv f t| ≤ 1 := by
  simpa using norm_deriv_le_of_lipschitz (x₀ := t) h.lipschitz_fst

/-- The second velocity coordinate is at most one. -/
theorem abs_deriv_snd (h : PlanePath f g) (t : ℝ) : |deriv g t| ≤ 1 := by
  simpa using norm_deriv_le_of_lipschitz (x₀ := t) h.lipschitz_snd

/-- The velocity has norm at most one. -/
theorem deriv_sq_le (h : PlanePath f g) (t : ℝ) : deriv f t ^ 2 + deriv g t ^ 2 ≤ 1 := by
  by_cases hf : DifferentiableAt ℝ f t
  swap
  · rw [deriv_zero_of_not_differentiableAt hf]
    have := (sq_le_one_iff_abs_le_one _).2 (h.abs_deriv_snd t)
    linarith
  by_cases hg : DifferentiableAt ℝ g t
  swap
  · rw [deriv_zero_of_not_differentiableAt hg]
    have := (sq_le_one_iff_abs_le_one _).2 (h.abs_deriv_fst t)
    linarith
  set u := deriv f t
  set v := deriv g t
  have hr : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = u ^ 2 + v ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hr⟩
  have hd : HasDerivAt (fun t => u * f t + v * g t) (u * u + v * v) t :=
    (hf.hasDerivAt.const_mul u).add (hg.hasDerivAt.const_mul v)
  have hL : LipschitzWith (Real.toNNReal r) (fun t => u * f t + v * g t) := by
    refine LipschitzWith.of_le_add_mul _ fun a b => ?_
    rw [Real.coe_toNNReal _ hr0, Real.dist_eq]
    rcases le_total b a with hab | hab
    · rw [abs_of_nonneg (by linarith)]
      linarith [h.lin_le hr0 hr2.ge hab]
    · rw [abs_of_nonpos (by linarith)]
      have := h.lin_le (v := -u) (w := -v) hr0 (by rw [hr2]; ring_nf; rfl) hab
      linarith
  have := norm_deriv_le_of_lipschitz (x₀ := t) hL
  rw [hd.deriv, Real.coe_toNNReal _ hr0, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)] at this
  nlinarith

/-- The speed of the path in the norm `max (sin φ |x|) (cos φ |y|)`. -/
noncomputable def wspeed (f g : ℝ → ℝ) (φ t : ℝ) : ℝ :=
  max (Real.sin φ * |deriv f t|) (Real.cos φ * |deriv g t|)

/-- The weighted speed is jointly measurable. -/
theorem measurable_wspeed (f g : ℝ → ℝ) : Measurable (Function.uncurry (wspeed f g)) := by
  unfold wspeed Function.uncurry
  have h1 := measurable_deriv f
  have h2 := measurable_deriv g
  fun_prop

/-- The weighted speed is at most one. -/
theorem abs_wspeed_le (h : PlanePath f g) (φ t : ℝ) : |wspeed f g φ t| ≤ 1 := by
  have a1 := h.abs_deriv_fst t
  have a2 := h.abs_deriv_snd t
  have b1 := Real.abs_sin_le_one φ
  have b2 := Real.abs_cos_le_one φ
  refine (abs_max_le_max_abs_abs).trans (max_le ?_ ?_) <;>
  · rw [abs_mul, abs_abs]; nlinarith [abs_nonneg (Real.sin φ), abs_nonneg (Real.cos φ),
      abs_nonneg (deriv f t), abs_nonneg (deriv g t)]

/-- The weighted speed is integrable in time. -/
theorem integrable_wspeed (h : PlanePath f g) (φ a b : ℝ) :
    IntervalIntegrable (wspeed f g φ) volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by simp [uIoc]⟩
  exact Integrable.of_bound ((measurable_wspeed f g).comp measurable_prodMk_left).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun t => by simpa using h.abs_wspeed_le φ t)

/-- The weighted length bounds the weighted change of the first coordinate. -/
theorem sin_mul_le (h : PlanePath f g) {φ s t : ℝ} (hφ : 0 ≤ Real.sin φ) (hst : s ≤ t) :
    Real.sin φ * |f t - f s| ≤ ∫ r in s..t, wspeed f g φ r := by
  have hac := (h.lipschitz_fst.lipschitzOnWith (s := uIcc s t)).absolutelyContinuousOnInterval
  rw [← hac.integral_deriv_eq_sub]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hst) hφ).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hst (hac.intervalIntegrable_deriv.abs.const_mul _)
    (h.integrable_wspeed _ _ _) fun r _ => le_max_left _ _

/-- The weighted length bounds the weighted change of the second coordinate. -/
theorem cos_mul_le (h : PlanePath f g) {φ s t : ℝ} (hφ : 0 ≤ Real.cos φ) (hst : s ≤ t) :
    Real.cos φ * |g t - g s| ≤ ∫ r in s..t, wspeed f g φ r := by
  have hac := (h.lipschitz_snd.lipschitzOnWith (s := uIcc s t)).absolutelyContinuousOnInterval
  rw [← hac.integral_deriv_eq_sub]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hst) hφ).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hst (hac.intervalIntegrable_deriv.abs.const_mul _)
    (h.integrable_wspeed _ _ _) fun r _ => le_max_right _ _

/-- `∫ max (sin φ |x|) (cos φ |y|) dφ` over a quarter turn is at most the Euclidean norm. -/
theorem integral_max_le {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), max (Real.sin φ * |x|) (Real.cos φ * |y|) ≤ 1 := by
  have hx1 : |x| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg y])
  obtain ⟨α, hα⟩ : ∃ α, α = Real.arccos |x| := ⟨_, rfl⟩
  have h0 : 0 ≤ α := hα ▸ Real.arccos_nonneg _
  have h1 : α ≤ Real.pi / 2 := hα ▸ Real.arccos_le_pi_div_two.2 (abs_nonneg _)
  have hc : |x| = Real.cos α := by
    rw [hα, Real.cos_arccos (by linarith [abs_nonneg x]) hx1]
  have hs : |y| ≤ Real.sin α := by
    rw [hα, Real.sin_arccos, sq_abs]
    exact Real.abs_le_sqrt (by linarith)
  have hcont : Continuous fun φ => max (Real.sin φ * |x|) (Real.cos φ * |y|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 α)
    (hcont.intervalIntegrable α _)]
  have e1 : ∫ φ in (0 : ℝ)..α, max (Real.sin φ * |x|) (Real.cos φ * |y|) ≤
      ∫ φ in (0 : ℝ)..α, Real.cos φ * Real.sin α := by
    refine intervalIntegral.integral_mono_on h0 (hcont.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun φ hφ => max_le ?_ ?_
    · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := α - φ) (by linarith [hφ.2])
        (by linarith [hφ.1, Real.pi_pos])
      rw [Real.sin_sub] at this
      rw [hc]; linarith
    · exact mul_le_mul_of_nonneg_left hs (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith [hφ.1, Real.pi_pos]) (by linarith [hφ.2]))
  have e2 : ∫ φ in α..(Real.pi / 2), max (Real.sin φ * |x|) (Real.cos φ * |y|) ≤
      ∫ φ in α..(Real.pi / 2), Real.sin φ * Real.cos α := by
    refine intervalIntegral.integral_mono_on h1 (hcont.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun φ hφ => max_le ?_ ?_
    · rw [hc]
    · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := φ - α) (by linarith [hφ.1])
        (by linarith [hφ.2, Real.pi_pos])
      rw [Real.sin_sub] at this
      have := mul_le_mul_of_nonneg_left hs (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (x := φ) (by linarith [hφ.1, Real.pi_pos]) hφ.2)
      linarith
  rw [intervalIntegral.integral_mul_const, integral_cos] at e1
  rw [intervalIntegral.integral_mul_const, integral_sin] at e2
  simp only [Real.sin_zero, Real.cos_pi_div_two] at e1 e2
  nlinarith [Real.sin_sq_add_cos_sq α]

/-- The Euclidean length bounds the average over `φ` of the lengths in the norms of `wspeed`. -/
theorem integral_wlength_le (h : PlanePath f g) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun φ => ∫ t in (0 : ℝ)..T, wspeed f g φ t) volume 0 (Real.pi / 2) ∧
    ∫ φ in (0 : ℝ)..(Real.pi / 2), ∫ t in (0 : ℝ)..T, wspeed f g φ t ≤ T := by
  have : IsFiniteMeasure (volume.restrict (uIoc 0 (Real.pi / 2))) := ⟨by simp [uIoc]⟩
  have : IsFiniteMeasure (volume.restrict (uIoc 0 T)) := ⟨by simp [uIoc]⟩
  have hint : Integrable (Function.uncurry (wspeed f g))
      ((volume.restrict (uIoc 0 (Real.pi / 2))).prod (volume.restrict (uIoc 0 T))) :=
    Integrable.of_bound (measurable_wspeed f g).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => h.abs_wspeed_le z.1 z.2)
  have hint2 := hint
  rw [uIoc_of_le hT] at hint2
  constructor
  · rw [intervalIntegrable_iff]
    simp_rw [intervalIntegral.integral_of_le hT]
    exact hint2.integral_prod_left
  · rw [intervalIntegral_intervalIntegral_swap
      (by rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hint)]
    have : ∫ t in (0 : ℝ)..T, ∫ φ in (0 : ℝ)..(Real.pi / 2), wspeed f g φ t ≤
        ∫ _t in (0 : ℝ)..T, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hT ?_ intervalIntegrable_const
        fun t _ => integral_max_le (h.deriv_sq_le t)
      rw [intervalIntegrable_iff]
      simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ Real.pi / 2 by positivity)]
      rw [uIoc_of_le (show (0 : ℝ) ≤ Real.pi / 2 by positivity)] at hint
      exact hint.integral_prod_right
    simpa using this

/-- [Dobrev2020Shoreline] Lemma 4 (p. 86), with the tangent `x = 1` touched before `x = -1`. -/
theorem arc_ordered (h : PlanePath f g) {T s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ T)
    (h1 : f s₁ = 1) (hm : f s₂ = -1)
    (harc : ∀ φ ∈ Icc 0 (Real.pi / 6), Hits f g T (Real.sin φ) (Real.cos φ)) :
    1 + √3 + Real.pi / 6 ≤ T := by
  have hpi := Real.pi_pos
  have hT : 0 ≤ T := by linarith
  obtain ⟨hI, hle⟩ := h.integral_wlength_le hT
  obtain ⟨K, hK0, hK1, hK2⟩ : ∃ K : ℝ, 0 ≤ K ∧ f T + 1 ≤ K ∧ K ≤ |f T + 1| :=
    ⟨max 0 (f T + 1), le_max_left _ _, le_max_right _ _, max_le (abs_nonneg _) (le_abs_self _)⟩
  have hadd : ∀ φ a b c, (∫ t in a..b, wspeed f g φ t) + ∫ t in b..c, wspeed f g φ t =
      ∫ t in a..c, wspeed f g φ t := fun φ a b c =>
    intervalIntegral.integral_add_adjacent_intervals (h.integrable_wspeed _ _ _)
      (h.integrable_wspeed _ _ _)
  have L1 : ∀ φ ∈ Icc (Real.pi / 6) (Real.pi / 2),
      (3 + K) * Real.sin φ ≤ ∫ t in (0 : ℝ)..T, wspeed f g φ t := by
    intro φ hφ
    have hs : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2])
    have a1 := h.sin_mul_le hs h0
    have a2 := h.sin_mul_le hs h12
    have a3 := h.sin_mul_le hs h2
    rw [h1, h.1] at a1
    rw [h1, hm] at a2
    rw [hm, sub_neg_eq_add] at a3
    norm_num at a1 a2
    have := mul_le_mul_of_nonneg_left hK2 hs
    rw [← hadd φ 0 s₂ T, ← hadd φ 0 s₁ s₂]
    linarith
  have L2 : ∀ φ ∈ Icc 0 (Real.pi / 6),
      1 + (1 - K) * Real.sin φ ≤ ∫ t in (0 : ℝ)..T, wspeed f g φ t := by
    intro φ hφ
    have hs : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2])
    have hc : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hφ.1]) (by linarith [hφ.2])
    obtain ⟨t, ⟨ht0, htT⟩, ht⟩ := harc φ hφ
    have b1 := h.cos_mul_le hc ht0
    rw [h.2, sub_zero] at b1
    have b1' := mul_le_mul_of_nonneg_left (le_abs_self (g t)) hc
    rcases le_total t s₂ with hts | hts
    · have b2 := h.sin_mul_le hs hts
      have b3 := h.sin_mul_le hs h2
      have b2' := mul_le_mul_of_nonneg_left (neg_abs_le (f s₂ - f t)) hs
      have b3' : 0 ≤ Real.sin φ * |f T - f s₂| := by positivity
      rw [hm] at b2 b2'
      rw [← hadd φ 0 s₂ T, ← hadd φ 0 t s₂]
      have := mul_nonneg hK0 hs
      linarith
    · have b2 := h.sin_mul_le hs htT
      have b2' := mul_le_mul_of_nonneg_left (neg_abs_le (f T - f t)) hs
      rw [← hadd φ 0 t T]
      have := mul_le_mul_of_nonneg_left hK1 hs
      linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hI.mono_set (a := 0) (b := Real.pi / 2) (c := 0) (d := Real.pi / 6) (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc le_rfl (by linarith)))
    (hI.mono_set (a := 0) (b := Real.pi / 2) (c := Real.pi / 6) (d := Real.pi / 2) (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) le_rfl))
  have I1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (0 : ℝ) ≤ Real.pi / 6)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hI.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc le_rfl (by linarith))) L2
  have I2 := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith : Real.pi / 6 ≤ Real.pi / 2)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hI.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) le_rfl)) L1
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_sin, intervalIntegral.integral_const] at I1
  rw [intervalIntegral.integral_const_mul, integral_sin] at I2
  simp only [Real.cos_zero, Real.cos_pi_div_six, Real.cos_pi_div_two, smul_eq_mul] at I1 I2
  have h3 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  nlinarith [mul_nonneg hK0 (sub_nonneg.2 h3)]

/-- [Dobrev2020Shoreline] Lemma 4 (p. 86): the tangents `x = 1`, `x = -1` and the arc of `60°`. -/
theorem arc (h : PlanePath f g) {T : ℝ} (h1 : Hits f g T 1 0) (hm : Hits f g T (-1) 0)
    (harc : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → √3 / 2 ≤ q → Hits f g T p q) :
    1 + √3 + Real.pi / 6 ≤ T := by
  obtain ⟨s, ⟨hs0, hsT⟩, hs⟩ := h1
  obtain ⟨t, ⟨ht0, htT⟩, ht⟩ := hm
  have hcos : ∀ φ ∈ Icc 0 (Real.pi / 6), √3 / 2 ≤ Real.cos φ := fun φ hφ => by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ.1 (by linarith [Real.pi_pos]) hφ.2
  rcases le_total s t with hst | hst
  · exact h.arc_ordered hs0 hst htT (by linarith) (by linarith) fun φ hφ =>
      harc _ _ (Real.sin_sq_add_cos_sq φ) (hcos φ hφ)
  · refine h.neg.arc_ordered ht0 hst hsT (by linarith) (by linarith) fun φ hφ => ?_
    obtain ⟨r, hr, e⟩ := harc (-Real.sin φ) (Real.cos φ)
      (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq φ) (hcos φ hφ)
    exact ⟨r, hr, by linarith⟩

variable {f' g' : ℝ → ℝ}

/-- The bound of Theorem 3 is below the bound of Lemma 5. -/
theorem bound_lt : 1 + √3 + Real.pi / 6 ≤ 3.3 := by
  have h3 : √3 ≤ 1.74 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith [Real.pi_lt_d2]

/-- [Dobrev2020Shoreline] Lemma 6 (p. 89) with Lemma 5, for a red point in the right half arc. -/
theorem red_point (h : PlanePath f g) (h' : PlanePath f' g') {T : ℝ} (h1 : Hits f g T 1 0)
    (h0 : Hits f g T 0 1) (hm : Hits f g T (-1) 0)
    (hcov : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → Hits f g T p q ∨ Hits f' g' T p q)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ^ 2 + q ^ 2 = 1) (hq : √3 / 2 ≤ q) (hred : Hits f' g' T p q) :
    3.3 ≤ T := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3' : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have hp2 : p ≤ 1 / 2 := le_of_sq_le_sq (by nlinarith) (by norm_num)
  rcases hcov (-(√3 / 2)) (-(1 / 2)) (by linear_combination h3 / 4) with hb | hr
  · exact h.balanced (a := 1) (a' := 0) (by norm_num) (by linear_combination h3 / 4)
      (by linarith) (by linarith) h1 (by simpa using h0) hb
  rcases hcov (1 / 2) (-(√3 / 2)) (by linear_combination h3 / 4) with hb | hs
  · exact h.balanced (a := 0) (a' := 1) (by norm_num) (by linear_combination h3 / 4)
      (by linarith) (by linarith) h0 (by simpa using hm) hb
  refine h'.balanced (by linear_combination h3 / 4) hpq ?_ ?_ hr (by simpa using hs) hred
  · nlinarith [mul_nonneg hp (Real.sqrt_nonneg 3)]
  · nlinarith

/-- A path that touches three tangents at right angles needs the time of Theorem 3, if a second path
touches every tangent that it misses. -/
theorem mono (h : PlanePath f g) (h' : PlanePath f' g') {T : ℝ} (h1 : Hits f g T 1 0)
    (h0 : Hits f g T 0 1) (hm : Hits f g T (-1) 0)
    (hcov : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → Hits f g T p q ∨ Hits f' g' T p q) :
    1 + √3 + Real.pi / 6 ≤ T := by
  by_cases harc : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → √3 / 2 ≤ q → Hits f g T p q
  · exact h.arc h1 hm harc
  push Not at harc
  obtain ⟨p, q, hpq, hq, hn⟩ := harc
  have hred := (hcov p q hpq).resolve_left hn
  refine bound_lt.trans ?_
  rcases le_total 0 p with hp | hp
  · exact h.red_point h' h1 h0 hm hcov hp hpq hq hred
  · have flip : ∀ {f g : ℝ → ℝ} {p q : ℝ}, Hits f g T p q → Hits (fun t => -f t) g T (-p) q :=
      fun ⟨s, hs, e⟩ => ⟨s, hs, by linarith⟩
    refine h.neg.red_point h'.neg (by simpa using flip hm) (by simpa using flip h0) (flip h1)
      (fun a b hab => ?_) (neg_nonneg.2 hp) (by rw [neg_sq]; exact hpq) hq (flip hred)
    rcases hcov (-a) b (by rw [neg_sq]; exact hab) with h | h
    · exact Or.inl (by simpa using flip h)
    · exact Or.inr (by simpa using flip h)

end PlanePath

/-! ### Colouring the circle -/

/-- The quarter turn of the plane. -/
noncomputable def quarter (y : P) : P := !₂[y 1, -y 0]

/-- The inner product in coordinates. -/
theorem inner_coords (x y : P) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The squared norm in coordinates. -/
theorem norm_sq_coords (x : P) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coords]; ring

/-- The coordinates of a unit vector. -/
theorem coords_of_unit {x : P} (hx : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [← norm_sq_coords, hx, one_pow]

/-- A vector with squared coordinates summing to one is a unit vector. -/
theorem unit_of_coords {x : P} (hx : x 0 ^ 2 + x 1 ^ 2 = 1) : ‖x‖ = 1 := by
  rw [← norm_sq_coords] at hx
  nlinarith [norm_nonneg x]

/-- A quarter turn keeps unit vectors. -/
theorem norm_quarter {y : P} (hy : ‖y‖ = 1) : ‖quarter y‖ = 1 :=
  unit_of_coords (by simp [quarter]; linarith [coords_of_unit hy])

/-- Two quarter turns are a half turn. -/
theorem quarter_quarter (y : P) : quarter (quarter y) = -y := by
  ext i; fin_cases i <;> simp [quarter]

/-- The quarter turn commutes with negation. -/
theorem quarter_neg (y : P) : quarter (-y) = -quarter y := by
  ext i; fin_cases i <;> simp [quarter]

/-- [Dobrev2020Shoreline] Lemma 3 (p. 85): two closed colours that cover the circle give three
points `y`, `±quarter y` of one colour. -/
theorem three_quarters {A B : Set P} (hA : IsClosed A) (hB : IsClosed B)
    (h : ∀ u : P, ‖u‖ = 1 → u ∈ A ∨ u ∈ B) :
    ∃ y : P, ‖y‖ = 1 ∧ ((y ∈ A ∧ quarter y ∈ A ∧ -quarter y ∈ A) ∨
      (y ∈ B ∧ quarter y ∈ B ∧ -quarter y ∈ B)) := by
  have he : ‖(!₂[1, 0] : P)‖ = 1 := unit_of_coords (by simp)
  by_cases h1 : ∀ u : P, ‖u‖ = 1 → u ∈ A
  · exact ⟨_, he, Or.inl ⟨h1 _ he, h1 _ (norm_quarter he),
      h1 _ (by rw [norm_neg]; exact norm_quarter he)⟩⟩
  by_cases h2 : ∀ u : P, ‖u‖ = 1 → u ∈ B
  · exact ⟨_, he, Or.inr ⟨h2 _ he, h2 _ (norm_quarter he),
      h2 _ (by rw [norm_neg]; exact norm_quarter he)⟩⟩
  push Not at h1 h2
  obtain ⟨u, hu, huA⟩ := h1
  obtain ⟨v, hv, hvB⟩ := h2
  have hconn : IsPreconnected (Metric.sphere (0 : P) 1) :=
    isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1
  obtain ⟨x, hx, hxA, hxB⟩ := isPreconnected_closed_iff.1 hconn A B hA hB
    (fun w hw => h w (by simpa using hw))
    ⟨v, by simpa using hv, (h v hv).resolve_right hvB⟩
    ⟨u, by simpa using hu, (h u hu).resolve_left huA⟩
  have hx1 : ‖x‖ = 1 := by simpa using hx
  have hq := norm_quarter hx1
  have hq' : ‖-quarter x‖ = 1 := by rw [norm_neg]; exact hq
  have e1 : quarter (quarter x) = -x := quarter_quarter x
  have e2 : quarter (-quarter x) = x := by rw [quarter_neg, e1, neg_neg]
  rcases h _ hq with a1 | a1 <;> rcases h _ hq' with a3 | a3
  · exact ⟨x, hx1, Or.inl ⟨hxA, a1, a3⟩⟩
  · rcases h (-x) (by rw [norm_neg]; exact hx1) with a2 | a2
    · exact ⟨_, hq, Or.inl ⟨a1, by rwa [e1], by rwa [e1, neg_neg]⟩⟩
    · exact ⟨_, hq', Or.inr ⟨a3, by rwa [e2], by rwa [e2]⟩⟩
  · rcases h (-x) (by rw [norm_neg]; exact hx1) with a2 | a2
    · exact ⟨_, hq', Or.inl ⟨a3, by rwa [e2], by rwa [e2]⟩⟩
    · exact ⟨_, hq, Or.inr ⟨a1, by rwa [e1], by rwa [e1, neg_neg]⟩⟩
  · exact ⟨x, hx1, Or.inr ⟨hxB, a1, a3⟩⟩

/-- The normals of the tangents of the unit circle that the path `p` touches during `[0, T]`. -/
def tangents (p : ℝ → P) (T : ℝ) : Set P := {u | ∃ s ∈ Icc (0 : ℝ) T, ⟪u, p s⟫ = 1}

/-- The set of touched tangents is closed. -/
theorem isClosed_tangents {p : ℝ → P} (hp : Continuous p) (T : ℝ) : IsClosed (tangents p T) := by
  let : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hf : Continuous fun z : P × Icc (0 : ℝ) T => ⟪z.1, p z.2⟫ :=
    continuous_fst.inner (hp.comp (continuous_subtype_val.comp continuous_snd))
  have hproj := isClosedMap_fst_of_compactSpace _ (isClosed_eq hf (continuous_const (y := 1)))
  convert hproj using 1
  ext u
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨(u, ⟨s, hs⟩), h, rfl⟩
  · rintro ⟨⟨v, s⟩, h, rfl⟩
    exact ⟨s, s.property, h⟩

/-- The coordinates of a path in the frame `(quarter y, y)`. -/
theorem planePath_of_frame {p : ℝ → P} (h0 : p 0 = 0) (hp : LipschitzWith 1 p) {y : P}
    (hy : ‖y‖ = 1) : PlanePath (fun t => ⟪quarter y, p t⟫) (fun t => ⟪y, p t⟫) := by
  refine ⟨by simp [h0], by simp [h0], fun s t => ?_⟩
  have h1 : ‖p t - p s‖ ^ 2 ≤ (t - s) ^ 2 := by
    have := hp.dist_le_mul t s
    rw [dist_eq_norm, Real.dist_eq, NNReal.coe_one, one_mul] at this
    rw [← sq_abs (t - s)]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  refine le_trans (le_of_eq ?_) h1
  rw [norm_sq_coords]
  simp only [inner_coords, quarter, PiLp.sub_apply]
  simp
  linear_combination ((p t 0 - p s 0) ^ 2 + (p t 1 - p s 1) ^ 2) * coords_of_unit hy

/-- Touched tangents in the frame `(quarter y, y)`. -/
theorem mem_tangents_iff {p : ℝ → P} {T : ℝ} {y : P} (a b : ℝ) :
    a • quarter y + b • y ∈ tangents p T ↔
      Hits (fun t => ⟪quarter y, p t⟫) (fun t => ⟪y, p t⟫) T a b := by
  simp only [tangents, Hits, mem_ofPred_eq, inner_add_left, real_inner_smul_left]

/-- Unit vectors in the frame `(quarter y, y)`. -/
theorem norm_frame {y : P} (hy : ‖y‖ = 1) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • quarter y + b • y‖ = 1 := by
  refine unit_of_coords ?_
  simp [quarter]
  linear_combination (a ^ 2 + b ^ 2) * coords_of_unit hy + hab

/-- Theorem 3 at distance one, once one path has the three points of Lemma 3. -/
theorem bound_of_center {p q : ℝ → P} (p0 : p 0 = 0) (q0 : q 0 = 0) (hp : LipschitzWith 1 p)
    (hq : LipschitzWith 1 q) {T : ℝ} (h : ∀ u : P, ‖u‖ = 1 → u ∈ tangents p T ∨ u ∈ tangents q T)
    {y : P} (hy : ‖y‖ = 1) (h0 : y ∈ tangents p T) (h1 : quarter y ∈ tangents p T)
    (hm : -quarter y ∈ tangents p T) : 1 + √3 + Real.pi / 6 ≤ T := by
  refine (planePath_of_frame p0 hp hy).mono (planePath_of_frame q0 hq hy)
    ((mem_tangents_iff 1 0).1 (by simpa using h1)) ((mem_tangents_iff 0 1).1 (by simpa using h0))
    ((mem_tangents_iff (-1) 0).1 (by simpa using hm)) fun a b hab => ?_
  rw [← mem_tangents_iff, ← mem_tangents_iff]
  exact h _ (norm_frame hy hab)

/-- [Dobrev2020Shoreline] Theorem 3 (p. 89) at distance one. -/
theorem shoreline_two {p q : ℝ → P} (p0 : p 0 = 0) (q0 : q 0 = 0) (hp : LipschitzWith 1 p)
    (hq : LipschitzWith 1 q) {T : ℝ}
    (h : ∀ u : P, ‖u‖ = 1 → u ∈ tangents p T ∨ u ∈ tangents q T) :
    1 + √3 + Real.pi / 6 ≤ T := by
  obtain ⟨y, hy, ⟨h0, h1, hm⟩ | ⟨h0, h1, hm⟩⟩ := three_quarters
    (isClosed_tangents hp.continuous T) (isClosed_tangents hq.continuous T) h
  · exact bound_of_center p0 q0 hp hq h hy h0 h1 hm
  · exact bound_of_center q0 p0 hq hp (fun u hu => (h u hu).symm) hy h0 h1 hm

/-- Scaling space and time by `d` keeps the speed bound. -/
theorem lipschitz_rescale {d : ℝ} (hd : 0 < d) (a : Traj) :
    LipschitzWith 1 fun t => d⁻¹ • a.pos (d * t) :=
  LipschitzWith.of_dist_le_mul fun s t => by
    have := a.lip.dist_le_mul (d * s) (d * t)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hd] at this
    rw [dist_smul₀, norm_inv, Real.norm_eq_abs, abs_of_pos hd, NNReal.coe_one, one_mul,
      Real.dist_eq, inv_mul_le_iff₀ hd]
    exact this

end ShorelineTwo

open ShorelineTwo in
/-- [Dobrev2020Shoreline] Theorem 3 (p. 89), as quoted in [Kranakis2026Segment] Theorem 2.4. -/
theorem shorelineTwoLower : ShorelineTwoLower := by
  intro d hd a b ε hε
  by_contra hcon
  push Not at hcon
  have key := shoreline_two (T := 1 + √3 + Real.pi / 6 - ε) (p := fun t => d⁻¹ • a.pos (d * t))
    (q := fun t => d⁻¹ • b.pos (d * t)) (by simp [a.start]) (by simp [b.start])
    (lipschitz_rescale hd a) (lipschitz_rescale hd b) fun u hu => by
      obtain ⟨t, ht, hab, hlt⟩ := hcon u hu
      have hmem : t / d ∈ Icc (0 : ℝ) (1 + √3 + Real.pi / 6 - ε) := ⟨by positivity, hlt.le⟩
      have e : d * (t / d) = t := by field_simp
      rcases hab with hh | hh
      · refine Or.inl ⟨_, hmem, ?_⟩
        beta_reduce
        rw [e, real_inner_smul_right, hh, inv_mul_cancel₀ hd.ne']
      · refine Or.inr ⟨_, hmem, ?_⟩
        beta_reduce
        rw [e, real_inner_smul_right, hh, inv_mul_cancel₀ hd.ne']
  linarith

end MobilityMatters.Assemble.SegmentSearch
