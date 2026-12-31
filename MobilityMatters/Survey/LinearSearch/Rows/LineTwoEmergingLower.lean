module

public import MobilityMatters.Formalization.Bound.LinearSearch.LineTwoEmerging
public import MobilityMatters.Techniques.LinePlan.Motions

@[expose] public section

/-!
# Rows of the variant `line-two-emerging`: two wireless robots, lower bound `219/50`

[Georgiou2026Emerging] (arXiv v1), Theorem 5 (Section 4.3, pp. 15-20), for two wireless robots and the
fully-informed ratio (time over `max{|x|, τ}`).  The model is `EmergingModels.model_line_two_emerging`
(audit: hub task #871).

| Source | Lean name | Status |
|---|---|---|
| Theorem 5, fully-informed ratio at least `219/50 = 4.38` | `obligation_lb_Georgiou2026Emerging_line_two_emerging_0_at_model` | PROVED (by another argument, see below) |
| inequality (1): a detection at the time `t` costs `t + p₁(t) - p₀(t)` | `visits_of_meets` | PROVED |
| Definition 7, Lemma 7, Theorem 6 (the linear programs and their Farkas certificates) | none | NOT STATED (not used) |
| Theorem 5, emergence-aware ratio at least `87/20` | none | NOT STATED here (the row is booked on the fully-informed ratio) |

**The source uses a numerical search.** It fixes nine distances (its display (19)), enumerates 2448
orders of the first visits with their visitation histories, and refutes each linear program by a rational
Farkas certificate of an external package.  Nothing of that computation is used or checked here.  The
proof below replaces it by six targets whose places depend on the run, with a hand-checkable argument.
The targets were found by a small search with linear programs; the proof does not depend on that search.

**The argument.** Let `a ≤ b` be the places of the left and of the right robot before the detection.
1. The target `(1, 1000)` is visited at some time `D ≥ 1000`.  Divide places and times by `D`: at the
   time `1` one robot is at `±1/D`, almost at the origin, and by reflection it is the right robot `b`.
   Every target at a distance from `1/1000` to `1` is still allowed.
2. With `C = 4.38`, the first visits to `0.51` (time `q₁`, by `b`) and `-0.78` (time `q₂`, by `a`) give
   `q₁ + 0.51 - a(q₁) ≤ 0.51 C` and `q₂ + b(q₂) + 0.78 ≤ 0.78 C`.  Since `b(1) ≈ 0`, `q₁ ≥ 1.509`.
3. If `q₂ ≥ 1`, then `q₁ ≤ q₂`, and the first visits to `0.96` and `-1` contradict each other
   (`no_paths_late`).
4. If `q₂ < 1`, then `q₂ ≤ 0.9438`, and `b` visits `0.33` first at a time `q ≤ 0.671`.  The target at
   `0.001` that emerges at the time `max(q - 0.32, 0.17)` is reached too late (`no_paths_early`).

**Deviations.** Those of the model: `|x| ≥ 1`, deterministic strategies, and the evacuation goal asks
every robot to be at the target at some time between `τ` and the deadline, not all at one time.  The
lower bound is therefore over a class of strategies at least as large as the paper's.
-/

namespace MobilityMatters.Survey.LinearSearch.Rows.LineTwoEmergingLower

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Emergence
open MobilityMatters.Survey.LinearSearch.EmergingModels

/-! ## Two ordered paths on the line -/

/-- The path `f` has at most unit speed. -/
def UnitSpeed (f : ℝ → ℝ) : Prop := ∀ s t, 0 ≤ s → s ≤ t → |f s - f t| ≤ t - s

/-- The left path `a` and the right path `b` **meet the ratio `219/50`** on the input `(x, τ)`: at the
first visit `d ≥ τ` to `x` the other robot can still walk to `x` by the deadline. -/
def Visits (a b : ℝ → ℝ) (x τ : ℝ) : Prop :=
  ∃ d, τ ≤ d ∧ (a d = x ∨ b d = x) ∧ d + b d - a d ≤ 219 / 50 * max |x| τ ∧
    ∀ s, τ ≤ s → s < d → a s ≠ x ∧ b s ≠ x

/-- Two ordered paths of unit speed from the origin that meet the ratio on all targets with
`l ≤ |x| ≤ u` and `0 ≤ τ ≤ u`. -/
structure Good (l u : ℝ) (a b : ℝ → ℝ) : Prop where
  a0 : a 0 = 0
  b0 : b 0 = 0
  la : UnitSpeed a
  lb : UnitSpeed b
  le : ∀ t, a t ≤ b t
  visits : ∀ x τ, l ≤ |x| → |x| ≤ u → 0 ≤ τ → τ ≤ u → Visits a b x τ

/-- A path of unit speed takes every intermediate value. -/
theorem UnitSpeed.cross {f : ℝ → ℝ} (hf : UnitSpeed f) {s t y : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h1 : f s ≤ y) (h2 : y ≤ f t) : ∃ v, s ≤ v ∧ v ≤ t ∧ f v = y := by
  have hc : ContinuousOn f (Set.Icc s t) := by
    refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul ?_)
    intro x hx y hy
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]
      exact hf x y (hs.trans hx.1) h
    · rw [abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
      exact hf y x (hs.trans hy.1) h
  obtain ⟨v, hv, hvy⟩ := intermediate_value_Icc hst hc ⟨h1, h2⟩
  exact ⟨v, hv.1, hv.2, hvy⟩

theorem UnitSpeed.neg {f : ℝ → ℝ} (hf : UnitSpeed f) : UnitSpeed fun t => -f t := by
  intro s t hs hst
  rw [show -f s - -f t = -(f s - f t) by ring, abs_neg]
  exact hf s t hs hst

/-- Reflection of the line. -/
theorem Good.neg {l u : ℝ} {a b : ℝ → ℝ} (h : Good l u a b) :
    Good l u (fun t => -b t) (fun t => -a t) := by
  refine ⟨by simp [h.b0], by simp [h.a0], h.lb.neg, h.la.neg, fun t => neg_le_neg (h.le t), ?_⟩
  intro x τ h1 h2 h3 h4
  obtain ⟨d, hd, hv, hc, hf⟩ := h.visits (-x) τ (by rwa [abs_neg]) (by rwa [abs_neg]) h3 h4
  rw [abs_neg] at hc
  refine ⟨d, hd, ?_, by linarith, fun s hs hsd => ?_⟩
  · rcases hv with hv | hv
    · exact Or.inr (by simp only [hv, neg_neg])
    · exact Or.inl (by simp only [hv, neg_neg])
  · obtain ⟨f1, f2⟩ := hf s hs hsd
    exact ⟨fun e => f2 (by rw [← e, neg_neg]), fun e => f1 (by rw [← e, neg_neg])⟩

/-- **The first visit to a point on the right** is made by the right robot. -/
theorem Good.first_pos {l u : ℝ} {a b : ℝ → ℝ} (h : Good l u a b) {x : ℝ} (hx : 0 < x) (hl : l ≤ x)
    (hu : x ≤ u) : ∃ d, 0 ≤ d ∧ b d = x ∧ (∀ s, 0 ≤ s → s ≤ d → b s ≤ x) ∧
      d + x - a d ≤ 219 / 50 * x := by
  have hax : |x| = x := abs_of_pos hx
  obtain ⟨d, hd, hv, hc, hf⟩ := h.visits x 0 (by rwa [hax]) (by rwa [hax]) le_rfl (by linarith)
  rw [hax, max_eq_left hx.le] at hc
  have hle : ∀ s, 0 ≤ s → s ≤ d → b s ≤ x := by
    intro s hs hsd
    by_contra hlt
    have hlt := not_le.1 hlt
    obtain ⟨v, hv0, hvs, hvx⟩ := h.lb.cross le_rfl hs (by rw [h.b0]; exact hx.le) hlt.le
    rcases hvs.lt_or_eq with hvs | rfl
    · exact (hf v hv0 (hvs.trans_le hsd)).2 hvx
    · exact hlt.ne' hvx
  have hb : b d = x := by
    rcases hv with hv | hv
    · exact le_antisymm (hle d hd le_rfl) (hv ▸ h.le d)
    · exact hv
  exact ⟨d, hd, hb, hle, by rwa [hb] at hc⟩

/-- **The first visit to a point on the left** is made by the left robot. -/
theorem Good.first_neg {l u : ℝ} {a b : ℝ → ℝ} (h : Good l u a b) {x : ℝ} (hx : 0 < x) (hl : l ≤ x)
    (hu : x ≤ u) : ∃ d, 0 ≤ d ∧ a d = -x ∧ (∀ s, 0 ≤ s → s ≤ d → -x ≤ a s) ∧
      d + b d + x ≤ 219 / 50 * x := by
  obtain ⟨d, hd, hv, hf, hc⟩ := h.neg.first_pos hx hl hu
  exact ⟨d, hd, by linarith, fun s hs hsd => by linarith [hf s hs hsd], by linarith⟩

/-! ## The contradiction -/

/-- **Step 3**: the left robot visits `-0.78` first at a time `q₂ ≥ 1`. -/
theorem no_paths_late {a b : ℝ → ℝ} (h : Good (1 / 1000) 1 a b) {q₁ q₂ : ℝ} (h1 : 1509 / 1000 ≤ q₁)
    (hb1 : b q₁ = 51 / 100) (hf1 : ∀ s, 0 ≤ s → s ≤ q₁ → b s ≤ 51 / 100)
    (hc1 : q₁ + 51 / 100 - a q₁ ≤ 219 / 50 * (51 / 100)) (h2 : 1 ≤ q₂)
    (ha2 : a q₂ = -(78 / 100)) (hf2 : ∀ s, 0 ≤ s → s ≤ q₂ → -(78 / 100) ≤ a s)
    (hc2 : q₂ + b q₂ + 78 / 100 ≤ 219 / 50 * (78 / 100)) : False := by
  have h12 : q₁ ≤ q₂ := by
    by_contra hlt
    have e := abs_le.1 (h.la q₂ q₁ (by linarith) (not_le.1 hlt).le)
    linarith
  have e12 := abs_le.1 (h.la q₁ q₂ (by linarith) h12)
  have h2' : 20742 / 10000 ≤ q₂ := by linarith
  obtain ⟨q₃, h3, hb3, hf3, hc3⟩ := h.first_pos (x := 96 / 100) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨q₄, h4, ha4, hf4, hc4⟩ := h.first_neg (x := 1) (by norm_num) (by norm_num) (by norm_num)
  have h13 : q₁ ≤ q₃ := by
    by_contra hlt
    have := hf1 q₃ h3 (not_le.1 hlt).le
    linarith
  have h24 : q₂ ≤ q₄ := by
    by_contra hlt
    have := hf2 q₄ h4 (not_le.1 hlt).le
    linarith
  have e13 := abs_le.1 (h.lb q₁ q₃ (by linarith) h13)
  have e24 := abs_le.1 (h.la q₂ q₄ (by linarith) h24)
  have h23 : q₂ ≤ q₃ := by
    by_contra hlt
    have e := abs_le.1 (h.lb q₃ q₂ h3 (not_le.1 hlt).le)
    linarith
  have e23 := abs_le.1 (h.lb q₂ q₃ (by linarith) h23)
  rcases le_total q₃ q₄ with h34 | h34
  · have e := abs_le.1 (h.lb q₃ q₄ h3 h34)
    linarith
  · have e := abs_le.1 (h.la q₄ q₃ h4 h34)
    linarith

/-- **Step 4**: the left robot visits `-0.78` at a time `q₂ < 1`. -/
theorem no_paths_early {a b : ℝ → ℝ} (h : Good (1 / 1000) 1 a b) (hz : |b 1| ≤ 1 / 1000) {q₁ q₂ : ℝ}
    (h1 : 1509 / 1000 ≤ q₁) (hc1 : q₁ + 51 / 100 - a q₁ ≤ 219 / 50 * (51 / 100)) (h20 : 0 ≤ q₂)
    (h2 : q₂ < 1) (ha2 : a q₂ = -(78 / 100)) : False := by
  have hz := abs_le.1 hz
  have e02 := abs_le.1 (h.la 0 q₂ le_rfl h20)
  have e12 := abs_le.1 (h.la q₂ q₁ h20 (by linarith))
  rw [h.a0] at e02
  obtain ⟨q, hq, hb, -, hc⟩ := h.first_pos (x := 33 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hq1 : q < 1 := by
    by_contra hlt
    have e := abs_le.1 (h.la q₂ q h20 (by linarith))
    linarith
  have eq1 := abs_le.1 (h.lb q 1 hq hq1.le)
  have e0q := abs_le.1 (h.lb 0 q le_rfl hq)
  rw [h.b0, hb] at e0q
  -- the emergence time of the target near the origin
  obtain ⟨τ, hτ1, hτ2, hτ⟩ : ∃ τ : ℝ, q - 32 / 100 ≤ τ ∧ 17 / 100 ≤ τ ∧
      (τ = q - 32 / 100 ∨ τ = 17 / 100) :=
    ⟨max (q - 32 / 100) (17 / 100), le_max_left _ _, le_max_right _ _, max_choice _ _⟩
  have hτ3 : τ ≤ 351 / 1000 := by rcases hτ with hτ | hτ <;> linarith
  have hx : |(1 / 1000 : ℝ)| = 1 / 1000 := abs_of_pos (by norm_num)
  obtain ⟨d, hd, hv, hcd, -⟩ := h.visits (1 / 1000) τ hx.ge (by rw [hx]; norm_num) (by linarith)
    (by linarith)
  rw [hx, max_eq_right (by linarith)] at hcd
  have hab := h.le d
  have hd0 : 0 ≤ d := by linarith
  rcases hv with hv | hv
  · -- the left robot is at `-0.78` at the time `q₂`, too far away
    rcases le_total d q₂ with hdq | hdq
    · have e := abs_le.1 (h.la d q₂ hd0 hdq)
      linarith
    · have e := abs_le.1 (h.la q₂ d h20 hdq)
      linarith
  · -- the right robot has to come back from `0.33`
    have hqd : q ≤ d := by
      by_contra hlt
      have e := abs_le.1 (h.lb d q hd0 (not_le.1 hlt).le)
      linarith
    have e := abs_le.1 (h.lb q d hq hqd)
    rcases le_total d q₂ with hdq | hdq
    · have e' := abs_le.1 (h.la d q₂ hd0 hdq)
      rcases hτ with hτ | hτ <;> linarith
    · have e' := abs_le.1 (h.la q₂ d h20 hdq)
      linarith

/-- **No two paths with the right robot near the origin at the time `1`** meet the ratio `219/50`. -/
theorem no_paths_unit {a b : ℝ → ℝ} (h : Good (1 / 1000) 1 a b) (hz : |b 1| ≤ 1 / 1000) : False := by
  obtain ⟨q₁, h1, hb1, hf1, hc1⟩ :=
    h.first_pos (x := 51 / 100) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨q₂, h2, ha2, hf2, hc2⟩ :=
    h.first_neg (x := 78 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hz' := abs_le.1 hz
  have e01 := abs_le.1 (h.lb 0 q₁ le_rfl h1)
  rw [h.b0, hb1] at e01
  have h11 : 1 ≤ q₁ := by
    by_contra hlt
    have e := abs_le.1 (h.lb q₁ 1 h1 (not_le.1 hlt).le)
    linarith
  have e11 := abs_le.1 (h.lb 1 q₁ zero_le_one h11)
  have h1' : 1509 / 1000 ≤ q₁ := by linarith
  rcases le_or_gt 1 q₂ with h12 | h12
  · exact no_paths_late h h1' hb1 hf1 hc1 h12 ha2 hf2 hc2
  · exact no_paths_early h hz h1' hc1 h2 h12 ha2

/-- **Change of the unit of length and time** by the factor `D ≥ 1000`. -/
theorem Good.scale {a b : ℝ → ℝ} (h : Good 1 4380 a b) {D : ℝ} (h1 : 1000 ≤ D) (h2 : D ≤ 4380) :
    Good (1 / 1000) 1 (fun t => a (D * t) / D) (fun t => b (D * t) / D) := by
  have hD : 0 < D := by linarith
  have hsp : ∀ f, UnitSpeed f → UnitSpeed fun t => f (D * t) / D := by
    intro f hf s t hs hst
    have e := hf (D * s) (D * t) (mul_nonneg hD.le hs) (mul_le_mul_of_nonneg_left hst hD.le)
    rw [← sub_div, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    linarith
  refine ⟨by simp [h.a0], by simp [h.b0], hsp a h.la, hsp b h.lb,
    fun t => div_le_div_of_nonneg_right (h.le _) hD.le, ?_⟩
  intro x τ hx1 hx2 hτ1 hτ2
  have hax : |D * x| = D * |x| := by rw [abs_mul, abs_of_pos hD]
  obtain ⟨d, hd, hv, hc, hf⟩ := h.visits (D * x) (D * τ) (by rw [hax]; nlinarith)
    (by rw [hax]; nlinarith) (mul_nonneg hD.le hτ1) (by nlinarith)
  rw [hax, ← mul_max_of_nonneg _ _ hD.le] at hc
  have hDd : D * (d / D) = d := mul_div_cancel₀ d hD.ne'
  refine ⟨d / D, by rw [le_div_iff₀ hD]; linarith, ?_, ?_, fun s hs hsd => ?_⟩
  · simp only [hDd]
    rcases hv with hv | hv
    · exact Or.inl (by rw [hv, mul_div_cancel_left₀ x hD.ne'])
    · exact Or.inr (by rw [hv, mul_div_cancel_left₀ x hD.ne'])
  · simp only [hDd]
    rw [← add_div, ← sub_div, div_le_iff₀ hD]
    linarith
  · obtain ⟨f1, f2⟩ := hf (D * s) (mul_le_mul_of_nonneg_left hs hD.le)
      (by rw [lt_div_iff₀ hD] at hsd; linarith)
    exact ⟨fun e => f1 (by rw [← e, mul_div_cancel₀ _ hD.ne']),
      fun e => f2 (by rw [← e, mul_div_cancel₀ _ hD.ne'])⟩

/-- **No two ordered paths meet the ratio `219/50`** on all targets at distances from `1` to `4380` and
all emergence times up to `4380`. -/
theorem no_good {a b : ℝ → ℝ} (h : Good 1 4380 a b) : False := by
  obtain ⟨D, hD, hv, hc, -⟩ := h.visits 1 1000 (by simp) (by simp) (by norm_num) (by norm_num)
  rw [abs_one, max_eq_right (by norm_num)] at hc
  have hab := h.le D
  have hD0 : 0 < D := by linarith
  have hs := h.scale hD (by linarith)
  have hz : |1 / D| ≤ 1 / 1000 := by
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) hD
  rcases hv with hv | hv
  · refine no_paths_unit hs.neg ?_
    simp only [mul_one, hv, abs_neg]
    exact hz
  · refine no_paths_unit hs ?_
    simp only [mul_one, hv]
    exact hz

/-! ## Two robots -/

/-- The paths `p` **meet the ratio `219/50`** on the input `(x, τ)`: at the first time `d ≥ τ` at which
one of them is at `x`, every robot can walk from its place to `x` by the deadline. -/
def Meets (p : Fin 2 → ℝ → ℝ) (x τ : ℝ) : Prop :=
  ∃ (d : ℝ) (j : Fin 2), τ ≤ d ∧ p j d = x ∧ (∀ i, d + |p i d - x| ≤ 219 / 50 * max |x| τ) ∧
    ∀ s, τ ≤ s → s < d → ∀ i, p i s ≠ x

/-- **[Georgiou2026Emerging], inequality (1), p. 15**: with the left robot `min` and the right robot
`max`, a detection at the time `d` costs at least `d` plus the distance of the robots. -/
theorem visits_of_meets {p : Fin 2 → ℝ → ℝ} {x τ : ℝ} (h : Meets p x τ) :
    Visits (fun t => min (p 0 t) (p 1 t)) (fun t => max (p 0 t) (p 1 t)) x τ := by
  obtain ⟨d, j, hd, hj, hi, hf⟩ := h
  have h0 := hi 0
  have h1 := hi 1
  refine ⟨d, hd, ?_, ?_, fun s hs hsd => ?_⟩
  · rcases le_total (p 0 d) (p 1 d) with hle | hle <;> fin_cases j <;> simp_all
  · have a0 := le_abs_self (p 0 d - x)
    have a1 := le_abs_self (p 1 d - x)
    have a2 := neg_abs_le (p 0 d - x)
    have a3 := neg_abs_le (p 1 d - x)
    have hj' : p 0 d = x ∨ p 1 d = x := by fin_cases j <;> simp_all
    show d + max (p 0 d) (p 1 d) - min (p 0 d) (p 1 d) ≤ _
    rcases le_total (p 0 d) (p 1 d) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]
      rcases hj' with hj' | hj' <;> linarith
    · rw [max_eq_left hle, min_eq_right hle]
      rcases hj' with hj' | hj' <;> linarith
  · have f0 := hf s hs hsd 0
    have f1 := hf s hs hsd 1
    constructor
    · show min (p 0 s) (p 1 s) ≠ x
      rcases min_choice (p 0 s) (p 1 s) with e | e <;> rw [e] <;> assumption
    · show max (p 0 s) (p 1 s) ≠ x
      rcases max_choice (p 0 s) (p 1 s) with e | e <;> rw [e] <;> assumption

/-- **No two paths of unit speed meet the ratio `219/50`** on all targets at distances from `1` to `4380`
and all emergence times up to `4380`. -/
theorem no_paths {p : Fin 2 → ℝ → ℝ} (h0 : ∀ i, p i 0 = 0) (hp : ∀ i, UnitSpeed (p i))
    (h : ∀ x τ, 1 ≤ |x| → |x| ≤ 4380 → 0 ≤ τ → τ ≤ 4380 → Meets p x τ) : False := by
  refine no_good (a := fun t => min (p 0 t) (p 1 t)) (b := fun t => max (p 0 t) (p 1 t))
    ⟨by simp [h0], by simp [h0], ?_, ?_, fun t => min_le_max,
      fun x τ h1 h2 h3 h4 => visits_of_meets (h x τ h1 h2 h3 h4)⟩
  · intro s t hs hst
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hp 0 s t hs hst) (hp 1 s t hs hst))
  · intro s t hs hst
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hp 0 s t hs hst) (hp 1 s t hs hst))

/-! ## The paths of a strategy -/

/-- Two robots at the origin of the line, no faulty robot, and the target at `x`. -/
noncomputable def inst (x : ℝ) : SearchInstance where
  k := 2
  carrySpeed := 0
  hidden := linePoint x
  exits := {linePoint x}
  domain := lineAxis
  start := 0
  fence := lineAxis
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 0
  len := 0
  faulty := ∅
  crashed := 0

/-- The instance is well formed when `|x| ≥ 1`. -/
theorem inst_wellFormed {x : ℝ} (hx : 1 ≤ |x|) :
    Compose.WellFormed parts_line_two_emerging (inst x) := by
  refine ⟨rfl, ?_, ⟨rfl, hx, rfl, rfl, Finset.mem_singleton_self _⟩, Nat.succ_pos _,
    Nat.succ_pos _, Nat.zero_le _, trivial, fun h => nomatch h⟩
  show ({linePoint x} : Finset _).card = 1
  exact Finset.card_singleton _

/-- The target of `inst x` is at the distance `|x|`. -/
theorem inst_dist {x : ℝ} (hx : 1 ≤ |x|) : dist (inst x).start (inst x).hidden = |x| :=
  (EvacuationRows.LinePlan.line_facts rfl (inst_wellFormed hx)).2.1

/-- The target at `x` that emerges at the time `τ`. -/
noncomputable def einst (x τ : ℝ) (hx : 1 ≤ |x|) (hτ : 0 ≤ τ) : EmergingInstance :=
  ⟨inst x, τ, hτ, by rw [inst_dist hx]; exact hx⟩

/-- **From a strategy of ratio at most `219/50` to two paths**: the paths of the run whose target
emerges at the time `100000` meet the ratio on every
input with `|x| ≤ 4380` and `τ ≤ 4380`. -/
theorem exists_paths (a : EStrategy) (ha : AdmissibleE parts_line_two_emerging a)
    (hT : a.base.T ≤ 219 / 50)
    (hsol : ∀ x τ (hx : 1 ≤ |x|) (hτ : 0 ≤ τ),
      withinInformed .evacuation a (einst x τ hx hτ)) :
    ∃ p : Fin 2 → ℝ → ℝ, (∀ i, p i 0 = 0) ∧
      (∀ i, UnitSpeed (p i)) ∧
      ∀ x τ, 1 ≤ |x| → |x| ≤ 4380 → 0 ≤ τ → τ ≤ 4380 → Meets p x τ := by
  obtain ⟨hadm, hcausal⟩ := ha
  obtain ⟨⟨k, speed, senders, coins, γ, T, fenceB, raysB, speedB, startB, shapeB, reports, dd⟩, γE⟩ := a
  have hk : k = 2 := (hadm 0 le_rfl).1
  subst hk
  set a : EStrategy := ⟨⟨2, speed, senders, coins, γ, T, fenceB, raysB, speedB, startB, shapeB, reports, dd⟩, γE⟩ with ha
  have h1 : (1 : ℝ) ≤ |1| := by simp
  -- the runs start at the origin and have unit speed
  have hstart : ∀ x τ (hx : 1 ≤ |x|) (hτ : 0 ≤ τ) (i : Fin 2),
      a.traj (einst x τ hx hτ) i 0 = 0 := fun x τ hx hτ i =>
    (hadm τ hτ).2.1 _ (inst_wellFormed hx) coins i
  have hspeed : ∀ x τ (hx : 1 ≤ |x|) (hτ : 0 ≤ τ) (i : Fin 2) (s t : ℝ), 0 ≤ s → s ≤ t →
      dist (a.traj (einst x τ hx hτ) i s) (a.traj (einst x τ hx hτ) i t) ≤ t - s := by
    intro x τ hx hτ i s t hs hst
    have h := (hadm τ hτ).2.2.1 _ (inst_wellFormed hx) i s t hs hst
    rwa [one_mul] at h
  have hcoord : ∀ P Q : EuclideanSpace ℝ (Fin 2), |P 0 - Q 0| ≤ dist P Q := fun P Q => by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le P Q 0
  let e₀ : EmergingInstance := einst 1 100000 h1 (by norm_num)
  refine ⟨fun i t => a.traj e₀ i t 0, ?_, ?_, ?_⟩
  · intro i
    show a.traj e₀ i 0 0 = 0
    rw [hstart]
    rfl
  · intro i s t hs hst
    exact (hcoord _ _).trans (hspeed _ _ _ _ i s t hs hst)
  intro x τ hx hx8 hτ hτ3
  let e : EmergingInstance := einst x τ hx hτ
  have hm8 : max |x| τ ≤ 4380 := max_le hx8 hτ3
  have hm0 : 0 ≤ max |x| τ := hτ.trans (le_max_right _ _)
  have hdead : T * max |x| τ ≤ 219 / 50 * max |x| τ := mul_le_mul_of_nonneg_right hT hm0
  -- every robot is at the target by the deadline
  have hev : ∀ i : Fin 2, ∃ t, τ ≤ t ∧ t ≤ 219 / 50 * max |x| τ ∧
      a.traj e i t = linePoint x := by
    intro i
    obtain ⟨t, h1, h2, h3⟩ := hsol x τ hx hτ i (Finset.notMem_empty _)
    refine ⟨t, h1, ?_, h3⟩
    have h2' : t ≤ T * max (dist (inst x).start (inst x).hidden) τ := h2
    rw [inst_dist hx] at h2'
    exact h2'.trans hdead
  -- the first detection
  let D : Set ℝ := ⋃ i : Fin 2, Set.Ici τ ∩ a.traj e i ⁻¹' {linePoint x}
  have hcont : ∀ i : Fin 2, ContinuousOn (a.traj e i) (Set.Ici τ) := by
    intro i
    refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul ?_)
    intro s hs t ht
    have hs0 : 0 ≤ s := hτ.trans hs
    have ht0 : 0 ≤ t := hτ.trans ht
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total s t with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact hspeed x τ hx hτ i s t hs0 h
    · rw [abs_of_nonneg (sub_nonneg.2 h), dist_comm]
      exact hspeed x τ hx hτ i t s ht0 h
  have hclosed : IsClosed D := isClosed_iUnion_of_finite fun i =>
    (hcont i).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hbdd : BddBelow D := ⟨τ, fun t ht => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    exact hi.1⟩
  have hvisit : ∀ (i : Fin 2) (t : ℝ), τ ≤ t → a.traj e i t = linePoint x → sInf D ≤ t :=
    fun i t h1 h2 => csInf_le hbdd (Set.mem_iUnion.2 ⟨i, h1, h2⟩)
  have hne : D.Nonempty := by
    obtain ⟨t, h1, -, h3⟩ := hev 0
    exact ⟨t, Set.mem_iUnion.2 ⟨0, h1, h3⟩⟩
  obtain ⟨j, hjτ, hj⟩ := Set.mem_iUnion.1 (hclosed.csInf_mem hne hbdd)
  have hjτ : τ ≤ sInf D := hjτ
  have hj : a.traj e j (sInf D) = linePoint x := hj
  have hd100 : sInf D < 100000 := by
    obtain ⟨t, h1, h2, h3⟩ := hev 0
    have := hvisit 0 t h1 h3
    linarith
  -- up to the first detection the run is the reference run
  have hshape : SameShape e.w e₀.w := by simp [SameShape, e, e₀, einst, inst]
  have hagree : ∀ (i : Fin 2) (u : ℝ), u ≤ sInf D → a.traj e₀ i u = a.traj e i u := by
    intro i u hu
    by_contra hne
    obtain ⟨s, hs, hdet | hdet⟩ := hcausal e e₀ hshape i u fun h => hne h.symm
    · obtain ⟨l, v, -, hvs, hτv, hv⟩ := hdet
      exact absurd (hvisit l v hτv hv) (not_le.2 ((hvs.trans_lt hs).trans_le hu))
    · exact not_detected_of_lt (show s < 100000 from (hs.trans_le hu).trans hd100) hdet
  refine ⟨sInf D, j, hjτ, ?_, fun i => ?_, fun s hs hsd i hi => ?_⟩
  · show a.traj e₀ j (sInf D) 0 = x
    rw [hagree j _ le_rfl, hj]
    rfl
  · obtain ⟨t, h1, h2, h3⟩ := hev i
    have hdt := hvisit i t h1 h3
    have hs := (hcoord _ _).trans (hspeed x τ hx hτ i _ t (hτ.trans hjτ) hdt)
    have h3' : a.traj (einst x τ hx hτ) i t 0 = x := by
      rw [show a.traj (einst x τ hx hτ) i t = linePoint x from h3]
      rfl
    rw [h3'] at hs
    show sInf D + |a.traj e₀ i (sInf D) 0 - x| ≤ _
    rw [hagree i _ le_rfl]
    have hs' : |a.traj e i (sInf D) 0 - x| ≤ t - sInf D := hs
    linarith
  · -- there is no earlier visit after the time `τ`
    have hi : a.traj e₀ i s 0 = x := hi
    rw [hagree i s hsd.le] at hi
    have hline : a.traj e i s 1 = 0 :=
      (hadm τ hτ).2.2.2.1 _ (inst_wellFormed hx) coins i s (hτ.trans hs)
    have hpt : a.traj e i s = linePoint x := by
      ext m
      fin_cases m
      · exact hi
      · exact hline
    exact absurd (hvisit i s hs hpt) (not_le.2 hsd)

/-! ## The row -/

/-- **[Georgiou2026Emerging], Theorem 5, fully-informed ratio**: no strategy of two wireless robots
brings all of them to every emerging target within a ratio below `219/50`. -/
theorem obligation_lb_Georgiou2026Emerging_line_two_emerging_0_at_model :
    Claims.linear_search.obligation_lb_Georgiou2026Emerging_line_two_emerging_0_at_model := by
  refine RNeeds.of_attained (M := model_line_two_emerging) ?_
  intro a hsol
  have hx : (1 : ℝ) ≤ |1| := by simp
  refine ⟨⟨einst 1 0 hx le_rfl, inst_wellFormed hx⟩, ?_⟩
  show (219 : ℝ) / 50 ≤ a.1.base.T
  by_contra hc
  have hk : a.1.base.k = 2 := (a.2.1 0 le_rfl).1
  obtain ⟨p, h0, hp, hm⟩ := exists_paths a.1 a.2 (not_le.1 hc).le
    fun x τ hx hτ => hsol ⟨einst x τ hx hτ, inst_wellFormed hx⟩ hk.symm
  exact no_paths h0 hp hm

end MobilityMatters.Survey.LinearSearch.Rows.LineTwoEmergingLower
