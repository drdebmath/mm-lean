module

public import MobilityMatters.Formalization.Bound.Patrolling.Segment
public import MobilityMatters.Survey.Patrolling.HaeuplerLower

@[expose] public section

/-!
# Patrolling the segment with two or three robots: the partition is optimal ([Kawamura2015Fence])

The row `obligation_Kawamura2015Fence_segment_1` of the variant `segment` (open fence, distinct
speeds, two-way movement): on every instance with two or three robots, every strategy that patrols
every segment it admits declares an idle time of at least `2L / Σᵢ vᵢ`, the idle time of the
partition strategy (`SegmentPartition.part_solves`, which makes the bound tight).

| Source | Lean | Status |
|---|---|---|
| [Kawamura2015Fence] Thm 3 (Sect. 3.2, p. 5), two robots | `two_agents` (any `[a, b]`, any start time) | PROVED |
| [Kawamura2015Fence] Lemma 5 (p. 6) | `P3.lem5` | PROVED |
| [Kawamura2015Fence] Lemma 6 (p. 6) | `P3.lem6` | PROVED |
| [Kawamura2015Fence] Lemma 7 (p. 6) | `P3.lem7core`, `P3.lem7` | PROVED |
| [Kawamura2015Fence] Thm 4 Case I (p. 7) | `P3.caseI` | PROVED |
| [Kawamura2015Fence] Lemmas 8-11 and Case II (pp. 8-9) | `P3.caseII_L8`, `P3.caseII_t3`, `P3.caseII` | PROVED |
| [Kawamura2015Fence] Thm 4 (Sect. 3.3), three robots | `three_agents` | PROVED |
| the generated row at `model_segment` | `obligation_Kawamura2015Fence_segment_1` (statement `Claims.patrolling.obligation_Kawamura2015Fence_segment_1_at_model`) | PROVED |

**Model reading.**  The generated model's idle condition uses closed windows `[s, s + I]` from time
`0` on; the source uses half-open windows `[t - 1, t)`.  The three-robot argument is carried out
with half-open windows (`P3`, as in the source) and transferred to closed ones by a time rescaling by
a factor `λ > 1` close to 1 (`three_agents`); the two-robot argument works with closed windows
directly.  Positions are read on the first coordinate (as `HaeuplerLower.idle_ge`); robots are not
required to stay inside the segment.  The source's case analysis is followed step by step; in Lemma 6
the window of the source is replaced by the earlier of the two robots' deadlines (`pair_nc`), and in the
final step of Case II the robot 3 is placed with its visit of `l` from Lemma 11, which the source's
figure uses implicitly.  The speeds are sorted (`three_any`), and the idle time is rescaled to 1
(`pure_two_three`; the case `I = 0` by monotonicity).
-/

namespace MobilityMatters.Survey.Patrolling.KawamuraFence

/-! ## 1. Two robots: [Kawamura2015Fence] Theorem 3 -/

/-- `p` moves at speed at most `v` from time `t₀` on. -/
def Lip (p : ℝ → ℝ) (v t₀ : ℝ) : Prop := ∀ s t, t₀ ≤ s → t₀ ≤ t → |p t - p s| ≤ v * |t - s|

/-- If `h : Lip p v t₀`, `hv : 0 ≤ v`, `hs : t₀ ≤ s`, `ht : t₀ ≤ t` and `hD : |t - s| ≤ D`, then `|p t - p s| ≤ v * D`: the speed bound from `h` is weakened from `|t - s|` to the assumed bound `D`. -/
lemma lip_le {p : ℝ → ℝ} {v t₀ : ℝ} (h : Lip p v t₀) (hv : 0 ≤ v) {s t D : ℝ} (hs : t₀ ≤ s)
    (ht : t₀ ≤ t) (hD : |t - s| ≤ D) : |p t - p s| ≤ v * D :=
  le_trans (h s t hs ht) (mul_le_mul_of_nonneg_left hD hv)

/-- Reflection about `m` preserves the speed bound: if `h : Lip p v t₀`, then the reflected trajectory `fun t => m - p t` also satisfies `Lip (fun t => m - p t) v t₀`, with the same `v` and `t₀`. -/
lemma lip_reflect {p : ℝ → ℝ} {v t₀ : ℝ} (m : ℝ) (h : Lip p v t₀) :
    Lip (fun t => m - p t) v t₀ := by
  intro s t hs ht
  have := h s t hs ht
  rw [show m - p t - (m - p s) = -(p t - p s) by ring, abs_neg]
  exact this

/-- The slower robot cannot visit an end of a too long segment from time `t₀ + 1` on. -/
lemma two_core {p₁ p₂ : ℝ → ℝ} {v₁ v₂ a b t₀ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (h21 : v₂ ≤ v₁)
    (h₁ : Lip p₁ v₁ t₀) (h₂ : Lip p₂ v₂ t₀)
    (hcov : ∀ y, a ≤ y → y ≤ b → ∀ s, t₀ ≤ s →
      ∃ τ, s ≤ τ ∧ τ ≤ s + 1 ∧ (p₁ τ = y ∨ p₂ τ = y))
    (hlong : (v₁ + v₂) / 2 < b - a) {t₂ : ℝ} (ht₂ : t₀ + 1 ≤ t₂) (hp : p₂ t₂ = a) : False := by
  set c := (b - a) / (v₁ + v₂) with hc
  have hS : 0 < v₁ + v₂ := by linarith
  have hcS : c * (v₁ + v₂) = b - a := by rw [hc]; field_simp
  have hc2 : 1 / 2 < c := by
    rw [hc, lt_div_iff₀ hS]; linarith
  have hy0 : a ≤ a + v₂ * c := by nlinarith
  have hy1 : a + v₂ * c ≤ b := by nlinarith
  obtain ⟨t₁, h1a, h1b, h1⟩ := hcov (a + v₂ * c) hy0 hy1 (t₂ - 1 / 2) (by linarith)
  rcases h1 with h1 | h1
  · obtain ⟨τ, h2a, h2b, h2⟩ := hcov b (by linarith) le_rfl (t₁ - 1 / 2) (by linarith)
    rcases h2 with h2 | h2
    · have := lip_le h₁ hv₁.le (by linarith) (by linarith : t₀ ≤ τ)
        (abs_le.2 ⟨by linarith, by linarith⟩ : |τ - t₁| ≤ 1 / 2)
      rw [h1, h2, show b - (a + v₂ * c) = v₁ * c by linarith,
        abs_of_pos (by positivity)] at this
      nlinarith
    · have := lip_le h₂ hv₂.le (by linarith) (by linarith : t₀ ≤ τ)
        (abs_le.2 ⟨by linarith, by linarith⟩ : |τ - t₂| ≤ 1)
      rw [hp, h2, abs_of_pos (by linarith)] at this
      linarith
  · have := lip_le h₂ hv₂.le (by linarith) (by linarith : t₀ ≤ t₁)
      (abs_le.2 ⟨by linarith, by linarith⟩ : |t₁ - t₂| ≤ 1 / 2)
    rw [hp, h1, show a + v₂ * c - a = v₂ * c by ring, abs_of_pos (by positivity)] at this
    nlinarith

/-- From time `t₀ + 1` on, the robot `p₂` visits an end of a too long segment. -/
lemma two_visit {p₁ p₂ : ℝ → ℝ} {v₁ v₂ a b t₀ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (h₁ : Lip p₁ v₁ t₀)
    (hcov : ∀ y, a ≤ y → y ≤ b → ∀ s, t₀ ≤ s →
      ∃ τ, s ≤ τ ∧ τ ≤ s + 1 ∧ (p₁ τ = y ∨ p₂ τ = y))
    (hlong : (v₁ + v₂) / 2 < b - a) : ∃ t, t₀ + 1 ≤ t ∧ (p₂ t = a ∨ p₂ t = b) := by
  obtain ⟨τ, h1a, h1b, h1⟩ := hcov a le_rfl (by linarith) (t₀ + 3 / 2) (by linarith)
  rcases h1 with h1 | h1
  · obtain ⟨τ', h2a, h2b, h2⟩ := hcov b (by linarith) le_rfl (τ - 1 / 2) (by linarith)
    rcases h2 with h2 | h2
    · have := lip_le h₁ hv₁.le (by linarith) (by linarith : t₀ ≤ τ')
        (abs_le.2 ⟨by linarith, by linarith⟩ : |τ' - τ| ≤ 1 / 2)
      rw [h1, h2, abs_of_pos (by linarith)] at this
      linarith
    · exact ⟨τ', by linarith, Or.inr h2⟩
  · exact ⟨τ, by linarith, Or.inl h1⟩

/-- **[Kawamura2015Fence] Theorem 3** (Sect. 3.2, p. 5), on any segment `[a, b]` from any time
`t₀` on, idle time 1, closed windows: two robots of maximum speeds `v₁, v₂` patrol a length of at
most `(v₁ + v₂)/2`. -/
theorem two_agents {p₁ p₂ : ℝ → ℝ} {v₁ v₂ a b t₀ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (h₁ : ∀ s t, t₀ ≤ s → t₀ ≤ t → |p₁ t - p₁ s| ≤ v₁ * |t - s|)
    (h₂ : ∀ s t, t₀ ≤ s → t₀ ≤ t → |p₂ t - p₂ s| ≤ v₂ * |t - s|)
    (hcov : ∀ y, a ≤ y → y ≤ b → ∀ s, t₀ ≤ s →
      ∃ τ, s ≤ τ ∧ τ ≤ s + 1 ∧ (p₁ τ = y ∨ p₂ τ = y)) :
    b - a ≤ (v₁ + v₂) / 2 := by
  by_contra hlt
  rw [not_le] at hlt
  -- the robots of a too long segment, the slower one second
  have main : ∀ (q₁ q₂ : ℝ → ℝ) (u₁ u₂ : ℝ), 0 < u₁ → 0 < u₂ → u₂ ≤ u₁ →
      Lip q₁ u₁ t₀ → Lip q₂ u₂ t₀ →
      (∀ y, a ≤ y → y ≤ b → ∀ s, t₀ ≤ s →
        ∃ τ, s ≤ τ ∧ τ ≤ s + 1 ∧ (q₁ τ = y ∨ q₂ τ = y)) →
      (u₁ + u₂) / 2 < b - a → False := by
    intro q₁ q₂ u₁ u₂ hu₁ hu₂ h21 hq₁ hq₂ hc hl
    obtain ⟨t, ht, hta | htb⟩ := two_visit hu₁ hu₂ hq₁ hc hl
    · exact two_core hu₁ hu₂ h21 hq₁ hq₂ hc hl ht hta
    · -- reflect the segment
      refine two_core (p₁ := fun t => a + b - q₁ t) (p₂ := fun t => a + b - q₂ t) (a := a) (b := b)
        hu₁ hu₂ h21 (lip_reflect _ hq₁) (lip_reflect _ hq₂) ?_ hl ht (by simp [htb])
      intro y hy0 hy1 s hs
      obtain ⟨τ, h1, h2, h3⟩ := hc (a + b - y) (by linarith) (by linarith) s hs
      refine ⟨τ, h1, h2, ?_⟩
      rcases h3 with h3 | h3
      · left; simp only [h3]; ring
      · right; simp only [h3]; ring
  rcases le_total v₂ v₁ with h | h
  · exact main p₁ p₂ v₁ v₂ hv₁ hv₂ h h₁ h₂ hcov hlt
  · refine main p₂ p₁ v₂ v₁ hv₂ hv₁ h h₂ h₁ ?_ (by linarith)
    intro y hy0 hy1 s hs
    obtain ⟨τ, h1, h2, h3⟩ := hcov y hy0 hy1 s hs
    exact ⟨τ, h1, h2, h3.symm⟩

/-! ## 2. Three robots: tools -/

/-- A speed bound from time `0` restricts to any later start time: if `h : Lip p v 0` and `h0 : 0 ≤ t₀`, then `Lip p v t₀`, with the same `p` and `v`. -/
lemma lip_mono {p : ℝ → ℝ} {v t₀ : ℝ} (h : Lip p v 0) (h0 : 0 ≤ t₀) : Lip p v t₀ :=
  fun s t hs ht => h s t (h0.trans hs) (h0.trans ht)

/-- A trajectory with a speed bound from time `0` is continuous on `[0, ∞)`: if `h : Lip p v 0` and `hv : 0 ≤ v`, then `ContinuousOn p (Set.Ici 0)`. -/
lemma lip_contOn {p : ℝ → ℝ} {v : ℝ} (h : Lip p v 0) (hv : 0 ≤ v) :
    ContinuousOn p (Set.Ici 0) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / (v + 1), by positivity, fun {y} hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  have h1 := h x y hx hy
  have h2 : v * |y - x| ≤ v * (ε / (v + 1)) := mul_le_mul_of_nonneg_left hxy.le hv
  have h3 : v * (ε / (v + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- The latest visit of `z` in `[a, b]`: if `h : Lip p v 0`, `hv : 0 ≤ v`, `ha : 0 ≤ a`, `ht₀ : t₀ ∈ Set.Icc a b` and `hz : p t₀ = z`, then there is `t ∈ Set.Icc a b` with `p t = z` and every `s ∈ Set.Icc a b` with `p s = z` satisfies `s ≤ t`. -/
lemma visit_max {p : ℝ → ℝ} {v : ℝ} (h : Lip p v 0) (hv : 0 ≤ v) {a b z t₀ : ℝ} (ha : 0 ≤ a)
    (ht₀ : t₀ ∈ Set.Icc a b) (hz : p t₀ = z) :
    ∃ t ∈ Set.Icc a b, p t = z ∧ ∀ s ∈ Set.Icc a b, p s = z → s ≤ t := by
  have hcl : IsClosed (Set.Icc a b ∩ p ⁻¹' {z}) :=
    ((lip_contOn h hv).mono (fun x hx => le_trans ha hx.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hK : IsCompact (Set.Icc a b ∩ p ⁻¹' {z}) :=
    isCompact_Icc.of_isClosed_subset hcl Set.inter_subset_left
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := hK.exists_isGreatest ⟨t₀, ht₀, hz⟩
  exact ⟨t, ht1, ht2, fun s hs hps => ht3 ⟨hs, hps⟩⟩

/-- The earliest visit of `z` in `[a, b]`: if `h : Lip p v 0`, `hv : 0 ≤ v`, `ha : 0 ≤ a`, `ht₀ : t₀ ∈ Set.Icc a b` and `hz : p t₀ = z`, then there is `t ∈ Set.Icc a b` with `p t = z` and every `s ∈ Set.Icc a b` with `p s = z` satisfies `t ≤ s`. -/
lemma visit_min {p : ℝ → ℝ} {v : ℝ} (h : Lip p v 0) (hv : 0 ≤ v) {a b z t₀ : ℝ} (ha : 0 ≤ a)
    (ht₀ : t₀ ∈ Set.Icc a b) (hz : p t₀ = z) :
    ∃ t ∈ Set.Icc a b, p t = z ∧ ∀ s ∈ Set.Icc a b, p s = z → t ≤ s := by
  have hcl : IsClosed (Set.Icc a b ∩ p ⁻¹' {z}) :=
    ((lip_contOn h hv).mono (fun x hx => le_trans ha hx.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hK : IsCompact (Set.Icc a b ∩ p ⁻¹' {z}) :=
    isCompact_Icc.of_isClosed_subset hcl Set.inter_subset_left
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := hK.exists_isLeast ⟨t₀, ht₀, hz⟩
  exact ⟨t, ht1, ht2, fun s hs hps => ht3 ⟨hs, hps⟩⟩

/-- A robot at `z` at time `u` is not at `x` during `[T - 1, T)` when the window lies within
`D` of `u` and `v D ≤ |x - z|`. -/
lemma nc {p : ℝ → ℝ} {v u z x T D : ℝ} (h : Lip p v 0) (hv : 0 < v) (hu : 0 ≤ u) (hT : 1 ≤ T)
    (hpu : p u = z) (hlo : u - D < T - 1) (hhi : T ≤ u + D) (hd : v * D ≤ |x - z|) :
    ∀ τ, T - 1 ≤ τ → τ < T → p τ ≠ x := by
  intro τ h1 h2 hx
  have h3 := h u τ hu (by linarith)
  rw [hx, hpu] at h3
  have h4 : |τ - u| < D := abs_lt.2 ⟨by linarith, by linarith⟩
  have h5 : v * |τ - u| < v * D := mul_lt_mul_of_pos_left h4 hv
  linarith

/-- The extreme visits between two visits. -/
lemma retake {p q r : ℝ → ℝ} {a b : ℝ} (hp : Lip p a 0) (hq : Lip q b 0) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {z u u' : ℝ} (hu : 0 ≤ u) (huu : u ≤ u') (hpu : p u = z) (hqu : q u' = z)
    (hr : ∀ t, u < t → t < u' → r t ≠ z) :
    ∃ w w', u ≤ w ∧ w ≤ w' ∧ w' ≤ u' ∧ p w = z ∧ q w' = z ∧
      ∀ t, w < t → t < w' → p t ≠ z ∧ q t ≠ z ∧ r t ≠ z := by
  obtain ⟨w, hw, hpw, hwmax⟩ := visit_max hp ha hu ⟨le_rfl, huu⟩ hpu
  obtain ⟨w', hw', hqw', hwmin⟩ := visit_min hq hb (hu.trans hw.1) ⟨hw.2, le_rfl⟩ hqu
  refine ⟨w, w', hw.1, hw'.1, hw'.2, hpw, hqw', fun t ht1 ht2 =>
    ⟨fun h => ?_, fun h => ?_, hr t (by linarith [hw.1]) (by linarith [hw'.2])⟩⟩
  · have := hwmax t ⟨by linarith [hw.1], by linarith [hw'.2]⟩ h; linarith
  · have := hwmin t ⟨ht1.le, by linarith [hw'.2]⟩ h; linarith

/-- Two robots at the same point `z` within time 1: a point at distance `d` from `z` is visited
by neither during a window `[T - 1, T)`. -/
lemma pair_nc {p q : ℝ → ℝ} {a b u u' z x d : ℝ} (hp : Lip p a 0) (hq : Lip q b 0) (ha : 0 < a)
    (hb : 0 < b) (hu : 1 ≤ u) (huu : u ≤ u') (hu1 : u' ≤ u + 1) (hpu : p u = z) (hqu : q u' = z)
    (hd : d ≤ |x - z|) (h2a : a < 2 * d) (h2b : b < 2 * d) (hsum : 2 * (a * b) < d * (a + b)) :
    ∃ T, u + 1 / 2 < T ∧ T ≤ u + d / a ∧ T ≤ u' + d / b ∧ u - d / a < T - 1 ∧
      u' - d / b < T - 1 ∧ (∀ τ, T - 1 ≤ τ → τ < T → p τ ≠ x ∧ q τ ≠ x) ∧
      T = min (u + d / a) (u' + d / b) := by
  have hA : 1 / 2 < d / a := by rw [lt_div_iff₀ ha]; linarith
  have hB : 1 / 2 < d / b := by rw [lt_div_iff₀ hb]; linarith
  have hAB : 2 < d / a + d / b := by
    rw [div_add_div _ _ ha.ne' hb.ne', lt_div_iff₀ (by positivity)]; linarith
  set T := min (u + d / a) (u' + d / b) with hT
  have h1 : u + 1 / 2 < T := lt_min (by linarith) (by linarith)
  have h2 : u - d / a + 1 < T := lt_min (by linarith) (by linarith)
  have h3 : u' - d / b + 1 < T := lt_min (by linarith) (by linarith)
  refine ⟨T, h1, min_le_left _ _, min_le_right _ _, by linarith, by linarith, fun τ hτ1 hτ2 =>
    ⟨nc hp ha (by linarith) (by linarith) hpu (by linarith) (min_le_left _ _)
      (by rw [mul_div_cancel₀ _ ha.ne']; exact hd) τ hτ1 hτ2,
     nc hq hb (by linarith) (by linarith) hqu (by linarith) (min_le_right _ _)
      (by rw [mul_div_cancel₀ _ hb.ne']; exact hd) τ hτ1 hτ2⟩, rfl⟩

/-! ## 3. Three robots with half-open windows -/

/-- Three robots of maximum speeds `v₁, v₂, v₃` patrol `[0, l]` with idle time 1 (half-open
windows `[T - 1, T)`, as in the source) and `l` is longer than the partition's `Σ vᵢ / 2`. -/
structure P3 (p₁ p₂ p₃ : ℝ → ℝ) (v₁ v₂ v₃ l : ℝ) : Prop where
  hv₁ : 0 < v₁
  hv₂ : 0 < v₂
  hv₃ : 0 < v₃
  h₁ : Lip p₁ v₁ 0
  h₂ : Lip p₂ v₂ 0
  h₃ : Lip p₃ v₃ 0
  long : (v₁ + v₂ + v₃) / 2 < l
  cov : ∀ y, 0 ≤ y → y ≤ l → ∀ T, 1 ≤ T →
    ∃ τ, T - 1 ≤ τ ∧ τ < T ∧ (p₁ τ = y ∨ p₂ τ = y ∨ p₃ τ = y)

namespace P3

variable {p₁ p₂ p₃ : ℝ → ℝ} {v₁ v₂ v₃ l : ℝ}

/-- Swapping the first two robots preserves `P3`: from `P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l` one gets `P3 p₂ p₁ p₃ v₂ v₁ v₃ l`, with the speed and Lipschitz data of `p₁` and `p₂` interchanged and `p₃`, `v₃` and `l` unchanged. -/
theorem swap12 (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) : P3 p₂ p₁ p₃ v₂ v₁ v₃ l where
  hv₁ := P.hv₂
  hv₂ := P.hv₁
  hv₃ := P.hv₃
  h₁ := P.h₂
  h₂ := P.h₁
  h₃ := P.h₃
  long := by linarith [P.long]
  cov := fun y h0 h1 T hT => (P.cov y h0 h1 T hT).imp fun _ h => ⟨h.1, h.2.1, by tauto⟩

/-- Swapping the second and third robots preserves `P3`: from `P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l` one gets `P3 p₁ p₃ p₂ v₁ v₃ v₂ l`, with the speed and Lipschitz data of `p₂` and `p₃` interchanged and `p₁`, `v₁` and `l` unchanged. -/
theorem swap23 (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) : P3 p₁ p₃ p₂ v₁ v₃ v₂ l where
  hv₁ := P.hv₁
  hv₂ := P.hv₃
  hv₃ := P.hv₂
  h₁ := P.h₁
  h₂ := P.h₃
  h₃ := P.h₂
  long := by linarith [P.long]
  cov := fun y h0 h1 T hT => (P.cov y h0 h1 T hT).imp fun _ h => ⟨h.1, h.2.1, by tauto⟩

/-- Reflecting every robot about the end `l` preserves `P3`: from `P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l` one gets `P3 (fun t => l - p₁ t) (fun t => l - p₂ t) (fun t => l - p₃ t) v₁ v₂ v₃ l`, with the same speeds and `l` and the segment read from the opposite end. -/
theorem reflect (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) :
    P3 (fun t => l - p₁ t) (fun t => l - p₂ t) (fun t => l - p₃ t) v₁ v₂ v₃ l where
  hv₁ := P.hv₁
  hv₂ := P.hv₂
  hv₃ := P.hv₃
  h₁ := lip_reflect l P.h₁
  h₂ := lip_reflect l P.h₂
  h₃ := lip_reflect l P.h₃
  long := P.long
  cov := fun y h0 h1 T hT => by
    obtain ⟨τ, h2, h3, h4⟩ := P.cov (l - y) (by linarith) (by linarith) T hT
    refine ⟨τ, h2, h3, ?_⟩
    rcases h4 with h | h | h
    · left; simp only [h]; ring
    · right; left; simp only [h]; ring
    · right; right; simp only [h]; ring

/-- The partition constant for `P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l`: there is `c` with `c * (v₁ + v₂ + v₃) = l` and `1 / 2 < c`, the latter being the rescaling of `P.long`. -/
theorem cdef (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) : ∃ c, c * (v₁ + v₂ + v₃) = l ∧ 1 / 2 < c := by
  have hS : 0 < v₁ + v₂ + v₃ := by linarith [P.hv₁, P.hv₂, P.hv₃]
  refine ⟨l / (v₁ + v₂ + v₃), by field_simp, ?_⟩
  rw [lt_div_iff₀ hS]; linarith [P.long]

/-- The segment length is positive: from `P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l`, the strict inequality `P.long` together with `P.hv₁`, `P.hv₂` and `P.hv₃` gives `0 < l`. -/
theorem lpos (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) : 0 < l := by
  linarith [P.long, P.hv₁, P.hv₂, P.hv₃]

/-- No visit of `z` during a time longer than 1. -/
theorem gap (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) {z : ℝ} (hz0 : 0 ≤ z) (hzl : z ≤ l) {u u' : ℝ}
    (hu : 0 ≤ u) (hnone : ∀ t, u < t → t < u' → p₁ t ≠ z ∧ p₂ t ≠ z ∧ p₃ t ≠ z) :
    u' ≤ u + 1 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨τ, h1, h2, h3⟩ := P.cov z hz0 hzl ((u + u' + 1) / 2) (by linarith)
  have := hnone τ (by linarith) (by linarith)
  rcases h3 with h | h | h
  exacts [this.1 h, this.2.1 h, this.2.2 h]

/-- **[Kawamura2015Fence] Lemma 5** (p. 6): after any time, a robot other than the first visits
the end 0. -/
theorem lem5 (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) {T : ℝ} (hT : 0 ≤ T) :
    ∃ t, T < t ∧ (p₂ t = 0 ∨ p₃ t = 0) := by
  by_contra hno
  push Not at hno
  obtain ⟨c, hcS, hc⟩ := P.cdef
  have hl := P.lpos
  have hv₁ := P.hv₁
  have hA : ∀ t, T + 1 ≤ t → ∀ y, v₁ * c ≤ y → p₁ t ≠ y := by
    intro t ht y hy hpy
    obtain ⟨τ, h1, h2, h3⟩ := P.cov 0 le_rfl hl.le (t + 1 / 2) (by linarith)
    have h0 : p₁ τ = 0 := by
      rcases h3 with h | h | h
      · exact h
      · exact absurd h (hno τ (by linarith)).1
      · exact absurd h (hno τ (by linarith)).2
    have := lip_le P.h₁ hv₁.le (by linarith : (0:ℝ) ≤ τ) (by linarith : (0:ℝ) ≤ t)
      (abs_le.2 ⟨by linarith, by linarith⟩ : |t - τ| ≤ 1 / 2)
    rw [hpy, h0, sub_zero, abs_of_pos (by nlinarith)] at this
    nlinarith
  have := two_agents (p₁ := p₂) (p₂ := p₃) (a := v₁ * c) (b := l) (t₀ := T + 1) P.hv₂ P.hv₃
    (lip_mono P.h₂ (by linarith)) (lip_mono P.h₃ (by linarith)) (fun y hy0 hy1 s hs => by
      obtain ⟨τ, h1, h2, h3⟩ := P.cov y (by nlinarith) hy1 (s + 1) (by linarith)
      refine ⟨τ, by linarith, by linarith, ?_⟩
      rcases h3 with h | h | h
      · exact absurd h (hA τ (by linarith) y hy0)
      · exact Or.inl h
      · exact Or.inr h)
  have h23 : (v₂ + v₃) / 2 < c * (v₂ + v₃) := by nlinarith [P.hv₂, P.hv₃]
  nlinarith

/-- **[Kawamura2015Fence] Lemma 6** (p. 6): after any time, the first robot visits an end. -/
theorem lem6 (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) {T : ℝ} (hT : 0 ≤ T) :
    ∃ t, T < t ∧ (p₁ t = 0 ∨ p₁ t = l) := by
  by_contra hno
  push Not at hno
  have hl := P.lpos
  have e3 : ∀ T', T ≤ T' → ∃ t, T' < t ∧ p₃ t = 0 := by
    intro T' hT'
    obtain ⟨t, ht, h | h⟩ := P.swap12.lem5 (T := T') (by linarith)
    · exact absurd h (hno t (by linarith)).1
    · exact ⟨t, ht, h⟩
  have e2 : ∀ T', T ≤ T' → ∃ t, T' < t ∧ p₂ t = 0 := by
    intro T' hT'
    obtain ⟨t, ht, h | h⟩ := P.swap23.swap12.lem5 (T := T') (by linarith)
    · exact absurd h (hno t (by linarith)).1
    · exact ⟨t, ht, h⟩
  obtain ⟨u, hu, hpu⟩ := e2 (T + 1) (by linarith)
  obtain ⟨u', hu', hqu⟩ := e3 u (by linarith)
  obtain ⟨w, w', hw, hww', -, hpw, hqw', hnone⟩ := retake P.h₂ P.h₃ P.hv₂.le P.hv₃.le
    (by linarith) hu'.le hpu hqu (r := p₁) (fun t h1 _ => (hno t (by linarith)).1)
  have hgap := P.gap le_rfl hl.le (u := w) (u' := w') (by linarith) (fun t h1 h2 => by
    have := hnone t h1 h2; exact ⟨this.2.2, this.1, this.2.1⟩)
  have hv₁ := P.hv₁
  have hv₂ := P.hv₂
  have hv₃ := P.hv₃
  have hlong := P.long
  obtain ⟨T', hT1, -, -, -, -, hT', -⟩ := pair_nc P.h₂ P.h₃ hv₂ hv₃ (by linarith : 1 ≤ w) hww' hgap
    hpw hqw' (x := l) (d := l) (by rw [sub_zero, abs_of_pos hl]) (by linarith) (by linarith)
    (by nlinarith [sq_nonneg (v₂ - v₃)])
  obtain ⟨τ, h1, h2, h3⟩ := P.cov l hl.le le_rfl T' (by linarith)
  rcases h3 with h | h | h
  · exact (hno τ (by linarith)).2 h
  · exact (hT' τ h1 h2).1 h
  · exact (hT' τ h1 h2).2 h

/-- The core of **[Kawamura2015Fence] Lemma 7**: the robots 2 and 3 never visit the end 0 within
time 1 of each other (robot 1 is the fastest). -/
theorem lem7core (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) (h21 : v₂ ≤ v₁) (h31 : v₃ ≤ v₁) {u₂ u₃ : ℝ}
    (hu₂ : 1 ≤ u₂) (hu₃ : 1 ≤ u₃) (h2 : p₂ u₂ = 0) (h3 : p₃ u₃ = 0) (hd : |u₂ - u₃| ≤ 1) :
    False := by
  obtain ⟨c, hcS, hc⟩ := P.cdef
  have hv₁ := P.hv₁
  have hv₂ := P.hv₂
  have hv₃ := P.hv₃
  have hl := P.lpos
  set d := c * (v₂ + v₃) with hddef
  have hld : l - d = v₁ * c := by rw [← hcS, hddef]; ring
  have F2 : c ≤ l / v₂ - d / v₂ := by
    rw [← sub_div, le_div_iff₀ hv₂, hld]; nlinarith
  have F3 : c ≤ l / v₃ - d / v₃ := by
    rw [← sub_div, le_div_iff₀ hv₃, hld]; nlinarith
  have fin : ∀ T, 3 / 2 < T → T ≤ u₂ + d / v₂ → T ≤ u₃ + d / v₃ → u₂ - d / v₂ < T - 1 →
      u₃ - d / v₃ < T - 1 → (∀ τ, T - 1 ≤ τ → τ < T → p₂ τ ≠ d ∧ p₃ τ ≠ d) → False := by
    intro T hT1 hT2 hT3 hT4 hT5 hT
    have hd0 : 0 ≤ d := by positivity
    have hdl : d ≤ l := by linarith [mul_pos hv₁ (by linarith : (0:ℝ) < c)]
    obtain ⟨t₁, h1, h2', h3'⟩ := P.cov d hd0 hdl T (by linarith)
    have hp1 : p₁ t₁ = d := by
      rcases h3' with h | h | h
      · exact h
      · exact absurd h (hT t₁ h1 h2').1
      · exact absurd h (hT t₁ h1 h2').2
    obtain ⟨τ, k1, k2, k3⟩ := P.cov l hl.le le_rfl (t₁ + c) (by linarith)
    rcases k3 with h | h | h
    · exact nc P.h₁ hv₁ (by linarith) (by linarith) hp1 (D := c) (by linarith) le_rfl
        (by rw [hld, abs_of_pos (by positivity)]) τ k1 k2 h
    · exact nc P.h₂ hv₂ (by linarith) (by linarith) h2 (D := l / v₂) (by linarith)
        (by linarith) (by rw [mul_div_cancel₀ _ hv₂.ne', sub_zero, abs_of_pos hl]) τ k1 k2 h
    · exact nc P.h₃ hv₃ (by linarith) (by linarith) h3 (D := l / v₃) (by linarith)
        (by linarith) (by rw [mul_div_cancel₀ _ hv₃.ne', sub_zero, abs_of_pos hl]) τ k1 k2 h
  have hdd : d ≤ |d - 0| := by rw [sub_zero]; exact le_abs_self d
  have h2a : v₂ < 2 * d := by nlinarith
  have h2b : v₃ < 2 * d := by nlinarith
  have hsq : (v₂ + v₃) ^ 2 / 2 < c * (v₂ + v₃) ^ 2 := by
    have : 0 < (v₂ + v₃) ^ 2 := by positivity
    nlinarith
  have hsum : 2 * (v₂ * v₃) < d * (v₂ + v₃) := by nlinarith [sq_nonneg (v₂ - v₃)]
  have hsum' : 2 * (v₃ * v₂) < d * (v₃ + v₂) := by linarith
  rcases le_total u₂ u₃ with h | h
  · obtain ⟨T, k1, k2, k3, k4, k5, k6, -⟩ := pair_nc P.h₂ P.h₃ hv₂ hv₃ hu₂ h
      (by linarith [(abs_le.1 hd).1]) h2 h3 hdd h2a h2b hsum
    exact fin T (by linarith) k2 k3 k4 k5 k6
  · obtain ⟨T, k1, k2, k3, k4, k5, k6, -⟩ := pair_nc P.h₃ P.h₂ hv₃ hv₂ hu₃ h
      (by linarith [(abs_le.1 hd).2]) h3 h2 hdd h2b h2a hsum'
    exact fin T (by linarith) k3 k2 k5 k4 (fun τ a b => (k6 τ a b).symm)

/-- **[Kawamura2015Fence] Lemma 7** (p. 6): between visits of the end 0 by the robots 2 and 3, the
robot 1 visits it. -/
theorem lem7 (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) (h21 : v₂ ≤ v₁) (h31 : v₃ ≤ v₁) {t₂ t₃ : ℝ}
    (ht₂ : 1 ≤ t₂) (ht₃ : 1 ≤ t₃) (h2 : p₂ t₂ = 0) (h3 : p₃ t₃ = 0) :
    (t₂ ≤ t₃ → ∃ t, t₂ < t ∧ t < t₃ ∧ p₁ t = 0) ∧
      (t₃ ≤ t₂ → ∃ t, t₃ < t ∧ t < t₂ ∧ p₁ t = 0) := by
  have hl := P.lpos
  constructor
  · intro h
    by_contra hno
    push Not at hno
    obtain ⟨w, w', hw, hww', hw', hpw, hqw', hnone⟩ := retake P.h₂ P.h₃ P.hv₂.le P.hv₃.le
      (by linarith) h h2 h3 (r := p₁) (fun t h1 h2 => hno t h1 h2)
    have hgap := P.gap le_rfl hl.le (u := w) (u' := w') (by linarith) (fun t h1 h2 => by
      have := hnone t h1 h2; exact ⟨this.2.2, this.1, this.2.1⟩)
    exact P.lem7core h21 h31 (by linarith) (by linarith) hpw hqw'
      (abs_le.2 ⟨by linarith, by linarith⟩)
  · intro h
    by_contra hno
    push Not at hno
    obtain ⟨w, w', hw, hww', hw', hpw, hqw', hnone⟩ := retake P.h₃ P.h₂ P.hv₃.le P.hv₂.le
      (by linarith) h h3 h2 (r := p₁) (fun t h1 h2 => hno t h1 h2)
    have hgap := P.gap le_rfl hl.le (u := w) (u' := w') (by linarith) (fun t h1 h2 => by
      have := hnone t h1 h2; exact ⟨this.2.2, this.2.1, this.1⟩)
    exact P.lem7core h21 h31 (by linarith) (by linarith) hqw' hpw
      (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **[Kawamura2015Fence] Theorem 4, Case I** (`v₁ ≥ 2v₂ + v₃`, p. 7). -/
theorem caseI (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) (h12 : v₂ ≤ v₁) (h23 : v₃ ≤ v₂)
    (hI : 2 * v₂ + v₃ ≤ v₁) {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (h12t : t₁ ≤ t₂) (h21t : t₂ ≤ t₁ + 1)
    (hp1 : p₁ t₁ = 0) (hp2 : p₂ t₂ = 0) : False := by
  obtain ⟨c, hcS, hc⟩ := P.cdef
  have hv₁ := P.hv₁
  have hv₂ := P.hv₂
  have hv₃ := P.hv₃
  have hl := P.lpos
  have hc0 : 0 < c := by linarith
  set x := c * (v₁ + v₂ - v₃) with hx
  have hx0 : 0 < x := by rw [hx]; nlinarith
  have hxl : l - x = v₃ * (2 * c) := by rw [← hcS, hx]; ring
  have fx1 : c ≤ x / v₁ := by rw [le_div_iff₀ hv₁, hx]; nlinarith
  have hxl' : x ≤ l := by have := mul_pos hv₃ hc0; linarith
  have fxl : x / v₁ ≤ l / v₁ := div_le_div_of_nonneg_right hxl' hv₁.le
  have fx12 : x / v₁ ≤ x / v₂ := div_le_div_of_nonneg_left hx0.le hv₂ h12
  have f12 : l / v₁ ≤ l / v₂ := div_le_div_of_nonneg_left hl.le hv₂ h12
  have fl2 : 3 * c ≤ l / v₂ := by rw [le_div_iff₀ hv₂, ← hcS]; nlinarith
  have fl1 : 1 / 2 < l / v₁ := by rw [lt_div_iff₀ hv₁]; linarith [P.long]
  have key : 4 * (v₁ * v₂) ≤ (v₁ + v₂ - v₃) * (v₁ + v₂) := by nlinarith
  have hpos : 0 < (v₁ + v₂ - v₃) * (v₁ + v₂) := by nlinarith
  have hsum : 2 * (v₁ * v₂) < x * (v₁ + v₂) := by
    rw [hx]; nlinarith [mul_lt_mul_of_pos_right hc hpos]
  obtain ⟨T, k1, k2, k3, k4, k5, k6, k7⟩ := pair_nc P.h₁ P.h₂ hv₁ hv₂ ht₁ h12t h21t hp1 hp2
    (x := x) (d := x) (by rw [sub_zero]; exact le_abs_self x) (by nlinarith) (by nlinarith) hsum
  have hTe : T = t₁ + x / v₁ := by rw [k7]; exact min_eq_left (by linarith)
  obtain ⟨t₃, j1, j2, j3⟩ := P.cov x hx0.le hxl' T (by linarith)
  have hp3 : p₃ t₃ = x := by
    rcases j3 with h | h | h
    · exact absurd h (k6 t₃ j1 j2).1
    · exact absurd h (k6 t₃ j1 j2).2
    · exact h
  have hd3 : v₃ * (2 * c) ≤ |l - x| := by rw [hxl]; exact le_abs_self _
  have hd0 : ∀ v, 0 < v → v * (l / v) ≤ |l - 0| := fun v hv => by
    rw [mul_div_cancel₀ _ hv.ne', sub_zero, abs_of_pos hl]
  by_cases hcase : t₃ + 2 * c ≤ t₁ + l / v₁
  · obtain ⟨τ, i1, i2, i3⟩ := P.cov l hl.le le_rfl (t₃ + 2 * c) (by linarith)
    rcases i3 with h | h | h
    · exact nc P.h₁ hv₁ (by linarith) (by linarith) hp1 (x := l) (T := t₃ + 2 * c)
        (D := l / v₁) (by linarith) hcase (hd0 v₁ hv₁) τ i1 i2 h
    · exact nc P.h₂ hv₂ (by linarith) (by linarith) hp2 (x := l) (T := t₃ + 2 * c)
        (D := l / v₂) (by linarith) (by linarith) (hd0 v₂ hv₂) τ i1 i2 h
    · exact nc P.h₃ hv₃ (by linarith) (by linarith) hp3 (x := l) (T := t₃ + 2 * c)
        (D := 2 * c) (by linarith) le_rfl hd3 τ i1 i2 h
  · push Not at hcase
    obtain ⟨τ, i1, i2, i3⟩ := P.cov l hl.le le_rfl (t₁ + l / v₁) (by linarith)
    rcases i3 with h | h | h
    · exact nc P.h₁ hv₁ (by linarith) (by linarith) hp1 (x := l) (T := t₁ + l / v₁)
        (D := l / v₁) (by linarith) le_rfl (hd0 v₁ hv₁) τ i1 i2 h
    · exact nc P.h₂ hv₂ (by linarith) (by linarith) hp2 (x := l) (T := t₁ + l / v₁)
        (D := l / v₂) (by linarith) (by linarith) (hd0 v₂ hv₂) τ i1 i2 h
    · exact nc P.h₃ hv₃ (by linarith) (by linarith) hp3 (x := l) (T := t₁ + l / v₁)
        (D := 2 * c) (by linarith) hcase.le hd3 τ i1 i2 h

/-- **[Kawamura2015Fence] Lemma 8** (p. 8): the robot 2 is not at the end `l` within `l/v₁` of
`t₁`. -/
theorem caseII_L8 (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) (h12 : v₂ ≤ v₁) (h23 : v₃ ≤ v₂) {t₁ t₂ : ℝ}
    (ht₁ : 1 + l / v₁ ≤ t₁) (h12t : t₁ ≤ t₂) (h21t : t₂ ≤ t₁ + 1) (hp1 : p₁ t₁ = 0)
    (hp2 : p₂ t₂ = 0) : ∀ t, t₁ - l / v₁ ≤ t → t ≤ t₁ + l / v₁ → p₂ t ≠ l := by
  have hv₁ := P.hv₁
  have hv₂ := P.hv₂
  have hl := P.lpos
  have hlong := P.long
  have hv₃ := P.hv₃
  have qA : v₁ * (l / v₁) = l := mul_div_cancel₀ _ hv₁.ne'
  have hA0 : 0 ≤ l / v₁ := by positivity
  have hl12 : (v₁ + v₂) / 2 < l := by linarith
  obtain ⟨T, k1, k2, k3, k4, k5, k6, -⟩ := pair_nc P.h₁ P.h₂ hv₁ hv₂ (by linarith) h12t h21t
    hp1 hp2 (x := l) (d := l) (by rw [sub_zero, abs_of_pos hl]) (by linarith) (by linarith)
    (by nlinarith [sq_nonneg (v₁ - v₂), mul_pos (sub_pos.2 hl12) (add_pos hv₁ hv₂)])
  obtain ⟨t₀, j1, j2, j3⟩ := P.cov l hl.le le_rfl T (by linarith)
  have ht₀ : p₃ t₀ = l := by
    rcases j3 with h | h | h
    · exact absurd h (k6 t₀ j1 j2).1
    · exact absurd h (k6 t₀ j1 j2).2
    · exact h
  intro t h1 h2 hpt
  have R := P.reflect.lem7 h12 (h23.trans h12) (t₂ := t) (t₃ := t₀) (by linarith)
    (by linarith) (by simp [hpt]) (by simp [ht₀])
  have key : ∀ s, t₁ - l / v₁ < s → s < t₁ + l / v₁ → l - p₁ s = 0 → False := by
    intro s hs1 hs2 hs
    have := P.h₁ t₁ s (by linarith) (by linarith)
    rw [show p₁ s = l by linarith, hp1, sub_zero, abs_of_pos hl] at this
    have h4 : |s - t₁| < l / v₁ := abs_lt.2 ⟨by linarith, by linarith⟩
    have := mul_lt_mul_of_pos_left h4 hv₁
    linarith
  rcases le_total t t₀ with h | h
  · obtain ⟨s, hs1, hs2, hs⟩ := R.1 h
    exact key s (by linarith) (by linarith) hs
  · obtain ⟨s, hs1, hs2, hs⟩ := R.2 h
    exact key s (by linarith) (by linarith) hs


/-- The arithmetic of Case II. -/
theorem caseII_facts (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) (h12 : v₂ ≤ v₁) (h23 : v₃ ≤ v₂)
    (hII : v₁ ≤ 2 * v₂ + v₃) {c : ℝ} (hcS : c * (v₁ + v₂ + v₃) = l) (hc : 1 / 2 < c) :
    1 / 2 < l / v₁ ∧ l / v₁ - c * (v₂ + v₃) / v₁ = c ∧ 0 ≤ c * (v₂ + v₃) / v₁ ∧
    c * (v₁ + v₂) / v₁ ≤ l / v₁ ∧ 1 < c * (v₂ + v₃) / v₁ + c * (v₁ + v₂) / v₁ ∧
    c * (v₁ + v₂) / v₁ ≤ c * (v₁ + v₂) / v₂ ∧ 2 * c ≤ c * (v₁ + v₂) / v₂ ∧ 3 * c ≤ l / v₃ ∧
    1 - l / v₁ + c * (v₁ + v₂) / v₁ + 2 * c ≤ l / v₃ ∧ 0 ≤ c * (v₁ + v₂) ∧
    c * (v₁ + v₂) ≤ l ∧ l - c * (v₁ + v₂) = v₃ * c ∧ c * v₁ ≤ l ∧
    v₁ < 2 * (c * (v₁ + v₂)) ∧ v₂ < 2 * (c * (v₁ + v₂)) ∧
    2 * (v₁ * v₂) < c * (v₁ + v₂) * (v₁ + v₂) := by
  have hv₁ := P.hv₁
  have hv₂ := P.hv₂
  have hv₃ := P.hv₃
  have hl := P.lpos
  have hlong := P.long
  have hc0 : 0 < c := by linarith
  have fA : 1 / 2 < l / v₁ := by rw [lt_div_iff₀ hv₁]; linarith
  have fAB : l / v₁ - c * (v₂ + v₃) / v₁ = c := by
    rw [← sub_div, div_eq_iff hv₁.ne', ← hcS]; ring
  have fB0 : 0 ≤ c * (v₂ + v₃) / v₁ := by positivity
  have fEA : c * (v₁ + v₂) / v₁ ≤ l / v₁ :=
    div_le_div_of_nonneg_right (by rw [← hcS]; nlinarith) hv₁.le
  have fBE : 1 < c * (v₂ + v₃) / v₁ + c * (v₁ + v₂) / v₁ := by
    rw [← add_div, lt_div_iff₀ hv₁]; nlinarith
  have fEG : c * (v₁ + v₂) / v₁ ≤ c * (v₁ + v₂) / v₂ :=
    div_le_div_of_nonneg_left (by positivity) hv₂ h12
  have fG : 2 * c ≤ c * (v₁ + v₂) / v₂ := by rw [le_div_iff₀ hv₂]; nlinarith
  have fH3 : 3 * c ≤ l / v₃ := by rw [le_div_iff₀ hv₃, ← hcS]; nlinarith
  have fH : 1 - l / v₁ + c * (v₁ + v₂) / v₁ + 2 * c ≤ l / v₃ := by
    have k1 : 2 * c ≤ c * v₃ / v₁ + c * v₁ / v₃ := by
      rw [div_add_div _ _ hv₁.ne' hv₃.ne', le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hc0.le (sq_nonneg (v₁ - v₃))]
    have k2 : c * v₁ / v₃ + c ≤ c * (v₁ + v₂) / v₃ := by
      rw [div_add' _ _ _ hv₃.ne']
      exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left h23 hc0.le]) hv₃.le
    have k3 : l / v₃ = c * (v₁ + v₂) / v₃ + c := by
      rw [div_add' _ _ _ hv₃.ne', ← hcS]; congr 1; ring
    have k4 : l / v₁ - c * (v₁ + v₂) / v₁ = c * v₃ / v₁ := by
      rw [← sub_div, ← hcS]; congr 1; ring
    linarith
  have hy0 : 0 ≤ c * (v₁ + v₂) := by positivity
  have hyl : c * (v₁ + v₂) ≤ l := by rw [← hcS]; nlinarith
  have hly : l - c * (v₁ + v₂) = v₃ * c := by rw [← hcS]; ring
  have hl1 : c * v₁ ≤ l := by rw [← hcS]; nlinarith
  have hy1 : v₁ < 2 * (c * (v₁ + v₂)) := by nlinarith
  have hy2 : v₂ < 2 * (c * (v₁ + v₂)) := by nlinarith
  have hy3 : 2 * (v₁ * v₂) < c * (v₁ + v₂) * (v₁ + v₂) := by
    have h0 : 0 < (v₁ + v₂) * (v₁ + v₂) := by positivity
    have := mul_lt_mul_of_pos_right hc h0
    nlinarith [sq_nonneg (v₁ - v₂)]
  exact ⟨fA, fAB, fB0, fEA, fBE, fEG, fG, fH3, fH, hy0, hyl, hly, hl1, hy1, hy2, hy3⟩

/-- **[Kawamura2015Fence] Lemmas 9 and 10** (p. 8): the first visit `t₃` of `l₁ + l₂` by the
robot 3 after `t₁ + (l₂ + l₃)/v₁`. -/
theorem caseII_t3 (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) (h12 : v₂ ≤ v₁) (h23 : v₃ ≤ v₂)
    (hII : v₁ ≤ 2 * v₂ + v₃) {t₁ t₂ : ℝ} (ht₁ : 1 + l / v₁ ≤ t₁) (h12t : t₁ ≤ t₂)
    (h21t : t₂ ≤ t₁ + 1) (hp1 : p₁ t₁ = 0) (hp2 : p₂ t₂ = 0) {c : ℝ}
    (hcS : c * (v₁ + v₂ + v₃) = l) (hc : 1 / 2 < c) :
    ∃ t₃, t₁ + c * (v₂ + v₃) / v₁ < t₃ ∧ t₃ < t₁ + c * (v₁ + v₂) / v₁ ∧
      p₃ t₃ = c * (v₁ + v₂) ∧
      ∀ s, t₁ - c * (v₂ + v₃) / v₁ ≤ s → s < t₃ → p₃ s ≠ c * (v₁ + v₂) := by
  have hv₁ := P.hv₁
  have hv₂ := P.hv₂
  have hv₃ := P.hv₃
  have hl := P.lpos
  have hlong := P.long
  have hc0 : 0 < c := by linarith
  have qA : v₁ * (l / v₁) = l := mul_div_cancel₀ _ hv₁.ne'
  obtain ⟨fA, fAB, fB0, fEA, fBE, fEG, fG, fH3, fH, hy0, hyl, hly, hl1, hy1, hy2, hy3⟩ :=
    P.caseII_facts h12 h23 hII hcS hc
  have hd0 : ∀ v, 0 < v → v * (l / v) ≤ |l - 0| := fun v hv => by
    rw [mul_div_cancel₀ _ hv.ne', sub_zero, abs_of_pos hl]
  have L8 := P.caseII_L8 h12 h23 ht₁ h12t h21t hp1 hp2
  -- Lemma 9
  have L9 : ∀ t, t₁ - c * (v₂ + v₃) / v₁ ≤ t → t ≤ t₁ + c * (v₂ + v₃) / v₁ →
      p₃ t ≠ c * (v₁ + v₂) := by
    intro t h1 h2 hpt
    obtain ⟨τ, j1, j2, j3⟩ := P.cov l hl.le le_rfl (t + 1 / 2) (by linarith)
    rcases j3 with h | h | h
    · exact nc P.h₁ hv₁ (by linarith) (by linarith) hp1 (x := l) (T := t + 1 / 2)
        (D := l / v₁) (by linarith) (by linarith) (hd0 v₁ hv₁) τ j1 j2 h
    · exact L8 τ (by linarith) (by linarith) h
    · exact nc P.h₃ hv₃ (by linarith) (by linarith) hpt (x := l) (T := t + 1 / 2)
        (D := c) (by linarith) (by linarith) (by rw [hly]; exact le_abs_self _) τ j1 j2 h
  -- Lemma 10
  obtain ⟨T, k1, k2, k3, k4, k5, k6, k7⟩ := pair_nc P.h₁ P.h₂ hv₁ hv₂ (by linarith) h12t h21t
    hp1 hp2 (x := c * (v₁ + v₂)) (d := c * (v₁ + v₂)) (by rw [sub_zero]; exact le_abs_self _)
    hy1 hy2 hy3
  obtain ⟨tw, j1, j2, j3⟩ := P.cov (c * (v₁ + v₂)) hy0 hyl T (by linarith)
  have hw : p₃ tw = c * (v₁ + v₂) := by
    rcases j3 with h | h | h
    · exact absurd h (k6 tw j1 j2).1
    · exact absurd h (k6 tw j1 j2).2
    · exact h
  have hTlo : t₁ - c * (v₂ + v₃) / v₁ < T - 1 := by
    have : t₁ - c * (v₂ + v₃) / v₁ + 1 <
        min (t₁ + c * (v₁ + v₂) / v₁) (t₂ + c * (v₁ + v₂) / v₂) :=
      lt_min (by linarith) (by linarith)
    rw [← k7] at this
    linarith
  have hw1 : t₁ + c * (v₂ + v₃) / v₁ < tw := by
    by_contra h
    push Not at h
    exact L9 tw (by linarith) h hw
  have hw2 : tw < t₁ + c * (v₁ + v₂) / v₁ := by linarith
  obtain ⟨t₃, ⟨h3a, h3b⟩, hp3, hmin⟩ := visit_min P.h₃ hv₃.le
    (a := t₁ + c * (v₂ + v₃) / v₁) (b := t₁ + c * (v₁ + v₂) / v₁) (by linarith)
    ⟨hw1.le, hw2.le⟩ hw
  have h3a' : t₁ + c * (v₂ + v₃) / v₁ < t₃ := by
    by_contra h
    push Not at h
    exact L9 t₃ (by linarith) h hp3
  have h3b' : t₃ < t₁ + c * (v₁ + v₂) / v₁ :=
    lt_of_le_of_lt (hmin tw ⟨hw1.le, hw2.le⟩ hw) hw2
  have NV : ∀ s, t₁ - c * (v₂ + v₃) / v₁ ≤ s → s < t₃ → p₃ s ≠ c * (v₁ + v₂) := by
    intro s hs1 hs2 hps
    by_cases hs : s ≤ t₁ + c * (v₂ + v₃) / v₁
    · exact L9 s hs1 hs hps
    · push Not at hs
      have := hmin s ⟨hs.le, by linarith⟩ hps
      linarith
  exact ⟨t₃, h3a', h3b', hp3, NV⟩

/-- **[Kawamura2015Fence] Theorem 4, Case II** (`v₁ ≤ 2v₂ + v₃`, Lemma 11 and the final
step, p. 9). -/
theorem caseII (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) (h12 : v₂ ≤ v₁) (h23 : v₃ ≤ v₂)
    (hII : v₁ ≤ 2 * v₂ + v₃) {t₁ t₂ : ℝ} (ht₁ : 1 + l / v₁ ≤ t₁) (h12t : t₁ ≤ t₂)
    (h21t : t₂ ≤ t₁ + 1) (hp1 : p₁ t₁ = 0) (hp2 : p₂ t₂ = 0) : False := by
  obtain ⟨c, hcS, hc⟩ := P.cdef
  have hv₁ := P.hv₁
  have hv₂ := P.hv₂
  have hv₃ := P.hv₃
  have hl := P.lpos
  have hlong := P.long
  have hc0 : 0 < c := by linarith
  have qA : v₁ * (l / v₁) = l := mul_div_cancel₀ _ hv₁.ne'
  obtain ⟨fA, fAB, fB0, fEA, fBE, fEG, fG, fH3, fH, hy0, hyl, hly, hl1, hy1, hy2, hy3⟩ :=
    P.caseII_facts h12 h23 hII hcS hc
  have hd0 : ∀ v, 0 < v → v * (l / v) ≤ |l - 0| := fun v hv => by
    rw [mul_div_cancel₀ _ hv.ne', sub_zero, abs_of_pos hl]
  have L8 := P.caseII_L8 h12 h23 ht₁ h12t h21t hp1 hp2
  obtain ⟨t₃, h3a', h3b', hp3, NV⟩ := P.caseII_t3 h12 h23 hII ht₁ h12t h21t hp1 hp2 hcS hc
  -- Lemma 11
  obtain ⟨t', j1, j2, j3⟩ := P.cov l hl.le le_rfl (t₁ + l / v₁) (by linarith)
  have hp' : p₃ t' = l := by
    rcases j3 with h | h | h
    · exact absurd h (nc P.h₁ hv₁ (by linarith) (by linarith) hp1 (x := l)
        (T := t₁ + l / v₁) (D := l / v₁) (by linarith) le_rfl (hd0 v₁ hv₁) t' j1 j2)
    · exact absurd h (L8 t' (by linarith) (by linarith))
    · exact h
  have ht'3 : t' ≤ t₃ - c := by
    by_contra h
    push Not at h
    have := P.h₃ t₃ t' (by linarith) (by linarith)
    rw [hp', hp3, hly, abs_of_pos (by positivity)] at this
    have h4 : |t' - t₃| < c := abs_lt.2 ⟨by linarith, by linarith⟩
    have := mul_lt_mul_of_pos_left h4 hv₃
    linarith
  -- the robot 2 at `l₁ + l₂` shortly before `t₃`
  obtain ⟨t₂', j1, j2, j3⟩ := P.cov (c * (v₁ + v₂)) hy0 hyl t₃ (by linarith)
  have hp2' : p₂ t₂' = c * (v₁ + v₂) := by
    rcases j3 with h | h | h
    · exact absurd h (nc P.h₁ hv₁ (by linarith) (by linarith) hp1 (x := c * (v₁ + v₂))
        (T := t₃) (D := c * (v₁ + v₂) / v₁) (by linarith) (by linarith)
        (by rw [mul_div_cancel₀ _ hv₁.ne', sub_zero]; exact le_abs_self _) t₂' j1 j2)
    · exact h
    · exfalso
      by_cases hs : t₁ - c * (v₂ + v₃) / v₁ ≤ t₂'
      · exact NV t₂' hs j2 h
      · push Not at hs
        have := P.h₃ t' t₂' (by linarith) (by linarith)
        rw [h, hp', show c * (v₁ + v₂) - l = -(v₃ * c) by linarith, abs_neg,
          abs_of_pos (by positivity)] at this
        have h4 : |t₂' - t'| < c := abs_lt.2 ⟨by linarith, by linarith⟩
        have := mul_lt_mul_of_pos_left h4 hv₃
        linarith
  -- the robot 1 at `l₁`
  have ht2'1 : 1 ≤ t₂' := by linarith
  obtain ⟨t₁', j1, j2, j3⟩ := P.cov (c * v₁) (by positivity) hl1 (t₂' + c) (by linarith)
  have hp1' : p₁ t₁' = c * v₁ := by
    rcases j3 with h | h | h
    · exact h
    · exact absurd h (nc P.h₂ hv₂ (by linarith) (by linarith) hp2' (x := c * v₁)
        (T := t₂' + c) (D := c) (by linarith) le_rfl
        (by rw [show c * v₁ - c * (v₁ + v₂) = -(v₂ * c) by ring, abs_neg,
          abs_of_pos (by positivity)]) t₁' j1 j2)
    · exfalso
      rcases le_or_gt t₃ t₁' with hA | hA
      · have := P.h₃ t₃ t₁' (by linarith) (by linarith)
        rw [h, hp3, show c * v₁ - c * (v₁ + v₂) = -(v₂ * c) by ring, abs_neg,
          abs_of_pos (by positivity), abs_of_nonneg (by linarith)] at this
        have h5 : t₁' - t₃ < c := by linarith
        linarith [mul_lt_mul_of_pos_left h5 hv₃, mul_le_mul_of_nonneg_right h23 hc0.le]
      · rcases le_or_gt t₁' t' with hB | hB
        · have := P.h₃ t₁' t' (by linarith) (by linarith)
          rw [h, hp', show l - c * v₁ = c * (v₂ + v₃) by rw [← hcS]; ring,
            abs_of_pos (by positivity), abs_of_nonneg (by linarith)] at this
          have h5 : t' - t₁' ≤ 2 - 2 * c := by linarith
          have e1 : v₃ * (2 - 2 * c) = 2 * v₃ - 2 * (c * v₃) := by ring
          have e2 : c * (v₂ + v₃) = c * v₂ + c * v₃ := by ring
          have e3 : (2 * c - 1) * v₃ = 2 * (c * v₃) - v₃ := by ring
          linarith [mul_le_mul_of_nonneg_left h5 hv₃.le, mul_le_mul_of_nonneg_left h23 hc0.le,
            mul_pos (by linarith : (0:ℝ) < 2 * c - 1) hv₃]
        · obtain ⟨s, hs, hps⟩ : ∃ s ∈ Set.Icc t' t₁', p₃ s = c * (v₁ + v₂) := by
            have hcont : ContinuousOn p₃ (Set.Icc t' t₁') :=
              (lip_contOn P.h₃ hv₃.le).mono (fun y hy => le_trans (by linarith) hy.1)
            exact intermediate_value_Icc' hB.le hcont
              ⟨by rw [h, mul_add]; linarith [mul_pos hc0 hv₂], by rw [hp']; exact hyl⟩
          exact NV s (by linarith [hs.1]) (by linarith [hs.2]) hps
  -- the end 0 is not visited
  obtain ⟨τ, i1, i2, i3⟩ := P.cov 0 le_rfl hl.le (t₁' + c) (by linarith)
  rcases i3 with h | h | h
  · exact nc P.h₁ hv₁ (by linarith) (by linarith) hp1' (x := 0) (T := t₁' + c) (D := c)
      (by linarith) le_rfl (by rw [zero_sub, abs_neg, abs_of_pos (by positivity), mul_comm])
      τ i1 i2 h
  · exact nc P.h₂ hv₂ (by linarith) (by linarith) hp2' (x := 0) (T := t₁' + c)
      (D := c * (v₁ + v₂) / v₂) (by linarith) (by linarith)
      (by rw [mul_div_cancel₀ _ hv₂.ne', zero_sub, abs_neg]; exact le_abs_self _) τ i1 i2 h
  · exact nc P.h₃ hv₃ (by linarith) (by linarith) hp' (x := 0) (T := t₁' + c)
      (D := l / v₃) (by linarith) (by linarith)
      (by rw [mul_div_cancel₀ _ hv₃.ne', zero_sub, abs_neg]; exact le_abs_self _) τ i1 i2 h

/-- **[Kawamura2015Fence] Theorem 4**, the robot 2 visiting the end 0 at unbounded times. -/
theorem main (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) (h12 : v₂ ≤ v₁) (h23 : v₃ ≤ v₂)
    (hinf : ∀ T, ∃ t, T < t ∧ p₂ t = 0) : False := by
  have hv₁ := P.hv₁
  have hl := P.lpos
  have h13 := h23.trans h12
  -- the robot 1 visits 0 at unbounded times
  have hinf1 : ∀ T, ∃ t, T < t ∧ p₁ t = 0 := by
    by_contra h
    push Not at h
    obtain ⟨T₁, hT₁⟩ := h
    obtain ⟨u, hu, hpu⟩ := hinf (max T₁ 1)
    have hu1 : 1 ≤ u := by linarith [le_max_right T₁ 1]
    have huT : T₁ < u := by linarith [le_max_left T₁ 1]
    obtain ⟨t, ht, h | h⟩ := P.swap12.lem5 (T := u) (by linarith)
    · exact hT₁ t (by linarith) h
    · obtain ⟨s, hs1, hs2, hs⟩ := (P.lem7 h12 h13 hu1 (by linarith) hpu h).1 ht.le
      exact hT₁ s (by linarith) hs
  have hA0 : 0 < l / v₁ := by positivity
  obtain ⟨t₁', h1', hp1'⟩ := hinf1 (1 + l / v₁)
  obtain ⟨u, hu, hpu⟩ := hinf t₁'
  obtain ⟨t₁, ⟨ht1a, ht1b⟩, hp1, hmax⟩ := visit_max P.h₁ hv₁.le (a := t₁') (b := u)
    (by linarith) ⟨le_rfl, hu.le⟩ hp1'
  obtain ⟨t₂, ⟨ht2a, ht2b⟩, hp2, hmin⟩ := visit_min P.h₂ P.hv₂.le (a := t₁) (b := u)
    (by linarith) ⟨ht1b, le_rfl⟩ hpu
  have hgap : t₂ ≤ t₁ + 1 := P.gap le_rfl hl.le (by linarith) (fun t h1 h2 => by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hmax t ⟨by linarith, by linarith⟩ h; linarith
    · have := hmin t ⟨by linarith, by linarith⟩ h; linarith
    · obtain ⟨s, hs1, hs2, hs⟩ := (P.lem7 h12 h13 (by linarith) (by linarith) hp2 h).2 h2.le
      have := hmax s ⟨by linarith, by linarith⟩ hs
      linarith)
  rcases le_total (2 * v₂ + v₃) v₁ with h | h
  · exact P.caseI h12 h23 h (by linarith) ht2a hgap hp1 hp2
  · exact P.caseII h12 h23 h (by linarith) ht2a hgap hp1 hp2

/-- **[Kawamura2015Fence] Theorem 4** with half-open windows: three robots cannot patrol a segment
longer than the partition's. -/
theorem false_of (P : P3 p₁ p₂ p₃ v₁ v₂ v₃ l) (h12 : v₂ ≤ v₁) (h23 : v₃ ≤ v₂) : False := by
  by_cases h0 : ∀ T, ∃ t, T < t ∧ p₂ t = 0
  · exact P.main h12 h23 h0
  · push Not at h0
    obtain ⟨T₀, hT₀⟩ := h0
    refine P.reflect.main h12 h23 (fun T => ?_)
    obtain ⟨t, ht, h | h⟩ := P.swap12.lem6 (T := max (max T T₀) 0) (le_max_right _ _)
    · exact absurd h (hT₀ t (by linarith [le_max_left (max T T₀) 0, le_max_right T T₀]))
    · exact ⟨t, by linarith [le_max_left (max T T₀) 0, le_max_left T T₀], by simp [h]⟩

end P3

/-- Rescaling time: from idle time 1 to idle time `I > 0`. -/
lemma rescale {p : ℝ → ℝ} {v I : ℝ} (hI : 0 < I)
    (hp : ∀ s t, 0 ≤ s → 0 ≤ t → |p t - p s| ≤ v * |t - s|) :
    ∀ s t, 0 ≤ s → 0 ≤ t → |p (I * t) - p (I * s)| ≤ (v * I) * |t - s| := by
  intro s t hs ht
  have h := hp (I * s) (I * t) (by positivity) (by positivity)
  rw [show I * t - I * s = I * (t - s) by ring, abs_mul, abs_of_pos hI] at h
  linarith

/-- **[Kawamura2015Fence] Theorem 4** (Sect. 3.3, pp. 5-9), idle time 1, closed windows: three
robots of maximum speeds `v₁ ≥ v₂ ≥ v₃ > 0` patrol a segment `[0, l]` only if
`l ≤ (v₁ + v₂ + v₃)/2`. -/
theorem three_agents {p₁ p₂ p₃ : ℝ → ℝ} {v₁ v₂ v₃ l : ℝ} (hv₃ : 0 < v₃) (h₂₃ : v₃ ≤ v₂)
    (h₁₂ : v₂ ≤ v₁)
    (h₁ : ∀ s t, 0 ≤ s → 0 ≤ t → |p₁ t - p₁ s| ≤ v₁ * |t - s|)
    (h₂ : ∀ s t, 0 ≤ s → 0 ≤ t → |p₂ t - p₂ s| ≤ v₂ * |t - s|)
    (h₃ : ∀ s t, 0 ≤ s → 0 ≤ t → |p₃ t - p₃ s| ≤ v₃ * |t - s|)
    (hcov : ∀ y, 0 ≤ y → y ≤ l → ∀ s, 0 ≤ s →
      ∃ τ, s ≤ τ ∧ τ ≤ s + 1 ∧ (p₁ τ = y ∨ p₂ τ = y ∨ p₃ τ = y)) :
    l ≤ (v₁ + v₂ + v₃) / 2 := by
  by_contra hlt
  rw [not_le] at hlt
  set S := v₁ + v₂ + v₃ with hS
  have hS0 : 0 < S := by linarith
  set lam := (S + 2 * l) / (2 * S) with hlam
  have hlam1 : 1 < lam := by rw [hlam, lt_div_iff₀ (by linarith)]; linarith
  have hlamS : lam * S = (S + 2 * l) / 2 := by rw [hlam]; field_simp
  have hlam0 : 0 < lam := by linarith
  refine P3.false_of (p₁ := fun t => p₁ (lam * t)) (p₂ := fun t => p₂ (lam * t))
    (p₃ := fun t => p₃ (lam * t)) (v₁ := v₁ * lam) (v₂ := v₂ * lam) (v₃ := v₃ * lam) (l := l)
    { hv₁ := by nlinarith
      hv₂ := by nlinarith
      hv₃ := by positivity
      h₁ := rescale hlam0 h₁
      h₂ := rescale hlam0 h₂
      h₃ := rescale hlam0 h₃
      long := by
        have : v₁ * lam + v₂ * lam + v₃ * lam = lam * S := by rw [hS]; ring
        rw [this, hlamS]; linarith
      cov := fun y hy0 hyl T hT => by
        obtain ⟨τ, h1, h2, h3⟩ := hcov y hy0 hyl (lam * (T - 1)) (by nlinarith)
        refine ⟨τ / lam, ?_, ?_, ?_⟩
        · rw [le_div_iff₀ hlam0]; linarith
        · rw [div_lt_iff₀ hlam0]; nlinarith
        · simp only [mul_div_cancel₀ τ hlam0.ne']; exact h3 }
    (by nlinarith) (by nlinarith)

open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Survey.Patrolling.SegmentSweep

/-! ## 4. Two or three robots, any idle time -/

/-- The three-robot bound with the speeds in any order. -/
lemma three_any {p₁ p₂ p₃ : ℝ → ℝ} {v₁ v₂ v₃ l : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hv₃ : 0 < v₃)
    (h₁ : ∀ s t, 0 ≤ s → 0 ≤ t → |p₁ t - p₁ s| ≤ v₁ * |t - s|)
    (h₂ : ∀ s t, 0 ≤ s → 0 ≤ t → |p₂ t - p₂ s| ≤ v₂ * |t - s|)
    (h₃ : ∀ s t, 0 ≤ s → 0 ≤ t → |p₃ t - p₃ s| ≤ v₃ * |t - s|)
    (hcov : ∀ y, 0 ≤ y → y ≤ l → ∀ s, 0 ≤ s →
      ∃ τ, s ≤ τ ∧ τ ≤ s + 1 ∧ (p₁ τ = y ∨ p₂ τ = y ∨ p₃ τ = y)) :
    l ≤ (v₁ + v₂ + v₃) / 2 := by
  have reord : ∀ (q₁ q₂ q₃ : ℝ → ℝ),
      (∀ τ y, (p₁ τ = y ∨ p₂ τ = y ∨ p₃ τ = y) → (q₁ τ = y ∨ q₂ τ = y ∨ q₃ τ = y)) →
      ∀ y, 0 ≤ y → y ≤ l → ∀ s, 0 ≤ s →
        ∃ τ, s ≤ τ ∧ τ ≤ s + 1 ∧ (q₁ τ = y ∨ q₂ τ = y ∨ q₃ τ = y) := by
    intro q₁ q₂ q₃ hq y hy0 hyl s hs
    obtain ⟨τ, h1, h2, h3⟩ := hcov y hy0 hyl s hs
    exact ⟨τ, h1, h2, hq τ y h3⟩
  rcases le_total v₂ v₁ with h12 | h12 <;> rcases le_total v₃ v₂ with h23 | h23 <;>
    rcases le_total v₃ v₁ with h13 | h13
  · exact three_agents hv₃ h23 h12 h₁ h₂ h₃ (reord _ _ _ (fun _ _ h => h))
  · exact three_agents hv₃ h23 h12 h₁ h₂ h₃ (reord _ _ _ (fun _ _ h => h))
  · have := three_agents hv₂ h23 h13 h₁ h₃ h₂ (reord _ _ _ (fun _ _ h => by tauto)); linarith
  · have := three_agents hv₂ h12 h13 h₃ h₁ h₂ (reord _ _ _ (fun _ _ h => by tauto)); linarith
  · have := three_agents hv₃ h13 h12 h₂ h₁ h₃ (reord _ _ _ (fun _ _ h => by tauto)); linarith
  · have := three_agents hv₁ h13 h23 h₂ h₃ h₁ (reord _ _ _ (fun _ _ h => by tauto)); linarith
  · have := three_agents hv₁ h12 h23 h₃ h₂ h₁
      (reord _ _ _ (fun _ _ h => by tauto)); linarith
  · have := three_agents hv₁ h12 h23 h₃ h₂ h₁ (reord _ _ _ (fun _ _ h => by tauto)); linarith

/-- **Two or three robots patrol at most `I · Σ vᵢ / 2`** with idle time `I` (closed windows). -/
theorem pure_two_three {k : ℕ} (hk : k = 2 ∨ k = 3) {p : Fin k → ℝ → ℝ} {v : Fin k → ℝ}
    {I L : ℝ} (hv : ∀ i, 0 < v i) (hI : 0 ≤ I)
    (hlip : ∀ i s t, 0 ≤ s → 0 ≤ t → |p i t - p i s| ≤ v i * |t - s|)
    (hcov : ∀ y, 0 ≤ y → y ≤ L → ∀ s, 0 ≤ s → ∃ i τ, s ≤ τ ∧ τ ≤ s + I ∧ p i τ = y) :
    L ≤ I * (∑ i, v i) / 2 := by
  -- the bound for every window length `J ≥ I`, `J > 0`
  have key : ∀ J, 0 < J → I ≤ J → L ≤ J * (∑ i, v i) / 2 := by
    intro J hJ hIJ
    have hc : ∀ y, 0 ≤ y → y ≤ L → ∀ s, 0 ≤ s →
        ∃ i τ, s ≤ τ ∧ τ ≤ s + 1 ∧ p i (J * τ) = y := by
      intro y hy0 hyL s hs
      obtain ⟨i, τ, h1, h2, h3⟩ := hcov y hy0 hyL (J * s) (by positivity)
      refine ⟨i, τ / J, ?_, ?_, ?_⟩
      · rw [le_div_iff₀ hJ]; linarith
      · rw [div_le_iff₀ hJ]; nlinarith
      · rw [mul_div_cancel₀ τ hJ.ne']; exact h3
    rcases hk with rfl | rfl
    · have := KawamuraFence.two_agents (p₁ := fun t => p 0 (J * t)) (p₂ := fun t => p 1 (J * t))
        (a := 0) (b := L) (t₀ := 0) (mul_pos (hv 0) hJ) (mul_pos (hv 1) hJ)
        (rescale hJ (hlip 0)) (rescale hJ (hlip 1))
        (fun y hy0 hyL s hs => by
          obtain ⟨i, τ, h1, h2, h3⟩ := hc y hy0 hyL s hs
          refine ⟨τ, h1, h2, ?_⟩
          fin_cases i
          · exact Or.inl h3
          · exact Or.inr h3)
      rw [Fin.sum_univ_two]; linarith
    · have := three_any (p₁ := fun t => p 0 (J * t)) (p₂ := fun t => p 1 (J * t))
        (p₃ := fun t => p 2 (J * t)) (l := L)
        (mul_pos (hv 0) hJ) (mul_pos (hv 1) hJ) (mul_pos (hv 2) hJ)
        (rescale hJ (hlip 0)) (rescale hJ (hlip 1)) (rescale hJ (hlip 2))
        (fun y hy0 hyL s hs => by
          obtain ⟨i, τ, h1, h2, h3⟩ := hc y hy0 hyL s hs
          refine ⟨τ, h1, h2, ?_⟩
          fin_cases i
          · exact Or.inl h3
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h3))
      rw [Fin.sum_univ_three]; linarith
  have hS : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => (hv i).le
  rcases hI.lt_or_eq with hI0 | hI0
  · exact key I hI0 le_rfl
  · -- `I = 0`: every `J > 0` works
    subst hI0
    rw [zero_mul, zero_div]
    by_contra hL
    rw [not_le] at hL
    have hS' : 0 < ∑ i, v i := by
      rcases hk with rfl | rfl
      · rw [Fin.sum_univ_two]; linarith [hv 0, hv 1]
      · rw [Fin.sum_univ_three]; linarith [hv 0, hv 1, hv 2]
    have := key (L / (∑ i, v i)) (div_pos hL hS') (div_pos hL hS').le
    rw [div_mul_cancel₀ L hS'.ne'] at this
    linarith

/-! ## 5. The generated model -/

/-- **The idle time of a patrolling strategy of `model_segment` with two or three robots is at
least `2L / Σᵢ vᵢ`** on every instance it solves. -/
theorem idle_ge_two_three (A : Models.model_segment.Algo) (w : Models.model_segment.World)
    (hadm : Models.model_segment.admits A w) (hsol : Models.model_segment.Solves A w)
    (hk : w.1.k = 2 ∨ w.1.k = 3) :
    (2 * w.1.len) / (∑ i ∈ Finset.range w.1.k, w.1.speeds i) ≤
        A.1.fenceBound w.1.len w.1.k w.1.speeds := by
  have hwk : w.1.k = A.1.k := hadm
  have hS : (∀ (r : Fin A.1.k → ℝ) (i : Fin A.1.k),
        TwoWayMovement w.1.domain (A.1.γ w.1 r i)) ∧
      Idle (A.1.γ w.1 A.1.coins) w.1.fence (A.1.fenceBound w.1.len w.1.k w.1.speeds) := hsol
  have hIdle := hS.2
  have hdom := segment_domain w.2
  have hpos := segment_speeds_pos w.2
  have hL0 : 0 ≤ w.1.len := le_trans hdom.2.2.2.1 hdom.2.2.2.2
  have hfence : w.1.fence = segmentPlane w.1.len := by rw [hdom.2.1, hdom.1]
  rw [hfence] at hIdle
  set I := A.1.fenceBound w.1.len w.1.k w.1.speeds with hIdef
  let p : Fin w.1.k → ℝ → ℝ := fun i τ => (A.1.γ w.1 A.1.coins (Fin.cast hwk i) τ) 0
  let v : Fin w.1.k → ℝ := fun i => w.1.speeds i
  have hspeed : ∀ j : Fin A.1.k, SpeedBounded (w.1.speeds j.val) (A.1.γ w.1 A.1.coins j) :=
    (A.2.2.2.1 w.1 w.2).2
  have hlip : ∀ i s t, 0 ≤ s → 0 ≤ t → |p i t - p i s| ≤ v i * |t - s| := by
    intro i s t hs ht
    have hsb := hspeed (Fin.cast hwk i)
    have hv : w.1.speeds (Fin.cast hwk i).val = v i := rfl
    rw [hv] at hsb
    rcases le_total s t with hst | hst
    · have h1 := hsb s t hs hst
      have h2 := HaeuplerLower.coord_le_dist (A.1.γ w.1 A.1.coins (Fin.cast hwk i) t)
        (A.1.γ w.1 A.1.coins (Fin.cast hwk i) s)
      rw [dist_comm] at h2
      rw [abs_of_nonneg (by linarith : 0 ≤ t - s)]
      linarith
    · have h1 := hsb t s ht hst
      have h2 := HaeuplerLower.coord_le_dist (A.1.γ w.1 A.1.coins (Fin.cast hwk i) t)
        (A.1.γ w.1 A.1.coins (Fin.cast hwk i) s)
      rw [abs_of_nonpos (by linarith : t - s ≤ 0)]
      linarith
  have hcov : ∀ y, 0 ≤ y → y ≤ w.1.len → ∀ s, 0 ≤ s →
      ∃ i τ, s ≤ τ ∧ τ ≤ s + I ∧ p i τ = y := by
    intro y hy0 hyL s hs
    have hmem : (!₂[y, 0] : EuclideanSpace ℝ (Fin 2)) ∈ segmentPlane w.1.len := by
      simp [segmentPlane, hy0, hyL]
    obtain ⟨j, τ, ⟨h1, h2⟩, hτ⟩ := hIdle _ hmem s hs
    refine ⟨Fin.cast hwk.symm j, τ, h1, h2, ?_⟩
    show (A.1.γ w.1 A.1.coins (Fin.cast hwk (Fin.cast hwk.symm j)) τ) 0 = y
    rw [show Fin.cast hwk (Fin.cast hwk.symm j) = j from Fin.ext rfl, hτ]
    simp
  have hI : 0 ≤ I := by
    obtain ⟨i, τ, h1, h2, -⟩ := hcov 0 le_rfl hL0 0 le_rfl
    linarith
  have hv : ∀ i, 0 < v i := fun i => hpos i
  have hmain := pure_two_three hk hv hI hlip hcov
  have hsum : ∑ i ∈ Finset.range w.1.k, w.1.speeds i = ∑ i : Fin w.1.k, v i := by
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hsum]
  have hk0 : 0 < w.1.k := by omega
  have hSpos : 0 < ∑ i : Fin w.1.k, v i :=
    Finset.sum_pos (fun i _ => hv i) ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
  rw [div_le_iff₀ hSpos]
  linarith

/-- **[Kawamura2015Fence] Theorems 3 and 4, the generated row** — PROVED: every strategy that
patrols every segment it admits declares, on each instance with two or three robots, an idle time
of at least `2L / Σᵢ vᵢ` (attained at the instance itself); the partition strategy reaches it. -/
theorem obligation_Kawamura2015Fence_segment_1 :
    Claims.patrolling.obligation_Kawamura2015Fence_segment_1_at_model := by
  intro A hsol w0 hadm hD ε hε
  refine ⟨w0, hadm, rfl, ?_⟩
  have hcost : Models.model_segment.cost A w0 = A.1.fenceBound w0.1.len w0.1.k w0.1.speeds :=
    SearchDistribution.expect_const _ _
  rw [hcost]
  have := idle_ge_two_three A w0 hadm (hsol w0 hadm) hD
  change (2 * w0.1.len) / (∑ i ∈ Finset.range w0.1.k, w0.1.speeds i) - ε ≤ _
  linarith

end MobilityMatters.Survey.Patrolling.KawamuraFence

#print axioms MobilityMatters.Survey.Patrolling.KawamuraFence.obligation_Kawamura2015Fence_segment_1
