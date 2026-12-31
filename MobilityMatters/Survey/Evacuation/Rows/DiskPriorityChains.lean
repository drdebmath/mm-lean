module

public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityCount

@[expose] public section

/-!
# Priority evacuation of the disk: chains of servants for [Czyzowicz2018Priority] Thm 1

Hub task 527 (subtask). The whole remaining mathematics of the covering certificate
`DiskPriorityCertificate.priority_certificate` (which is proved from `priority_chains` by pure
bookkeeping). Angles `ψ` are measured from the point `(-1, 0)` (the queen's target), so the point
at the angle `ψ` is at the squared distance `1 + s² - 2 s cos ψ` from the queen at `(-s, 0)`.
With `n` servants, the deadline is `B = 2 + 4(√2 - 1)π/n` and the queen, started at the time
`t₀`, is at `(-max 0 (min 1 (t - t₀)), 0)` at the time `t`.

A chain on one side: servant `k` is at the angle `x k` at the time `1` and walks along the circle
towards `(-1, 0)`, covering `[x (k+1), x k]`; it reaches `ψ` at the time `1 + (x k - ψ)`.

Source: [Czyzowicz2018Priority] Thm 1 (p. 6), Algorithm 2 and its analysis (pp. 5-13); the paper
proves the bound only asymptotically, for even `n`; here every `n ≥ 4` is required.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- The servant that is at the point at the angle `x` from `(-1, 0)` at the time `1` and walks
along the circle towards `(-1, 0)` reaches the point at the angle `ψ ≤ x` from `(-1, 0)` at the
time `1 + (x - ψ)`; this says that the queen, at `(-s, 0)` with
`s = max 0 (min 1 (1 + (x - ψ) - t₀))`, is then within the remaining time
`2 + 4(√2 - 1)π/n - (1 + (x - ψ))` of that point (at the squared distance `1 + s² - 2 s cos ψ`). -/
def ChainArcOK (n : ℕ) (t₀ x ψ : ℝ) : Prop :=
  1 + (x - ψ) +
      Real.sqrt (1 + max 0 (min 1 (1 + (x - ψ) - t₀)) ^ 2 -
        2 * max 0 (min 1 (1 + (x - ψ) - t₀)) * Real.cos ψ) ≤
    (2 : ℝ) + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ)

/-- `m` servants cover the angles `[0, L]` from `(-1, 0)` on one side: servant `k < m` starts at
the angle `x k` and covers `[x (k+1), x k]` within the deadline; `x 0 ≥ L` and `x m ≤ 0`. -/
def HalfCover (n : ℕ) (t₀ : ℝ) (m : ℕ) (L : ℝ) : Prop :=
  ∃ x : ℕ → ℝ, L ≤ x 0 ∧ x m ≤ 0 ∧
    ∀ k < m, ∀ ψ : ℝ, 0 ≤ ψ → x (k + 1) ≤ ψ → ψ ≤ x k → ChainArcOK n t₀ (x k) ψ

/-- The geometry of one arc: the allowance `chainAllow` suffices for `ChainArcOK`. -/
theorem chainArcOK_of_allow {n : ℕ} {h x ψ : ℝ} (h0 : 0 ≤ h)
    (hh : h ≤ (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ))
    (hψx : ψ ≤ x) (hx : x - ψ ≤ chainAllow n h ψ) : ChainArcOK n (1 + h) x ψ := by
  unfold ChainArcOK
  unfold chainAllow at hx
  set c : ℝ := (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) with hc
  set d : ℝ := x - ψ with hd
  have hR : chainR n h = 1 + c - h := rfl
  have hK : chainK n h = (chainR n h ^ 2 - 1) / 2 := rfl
  set R := chainR n h with hRdef
  set K := chainK n h with hKdef
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hu : 1 + d - (1 + h) = d - h := by ring
  rw [hu]
  have hcos := Real.cos_le_one ψ
  by_cases hdh : d ≤ h
  · have hs : max 0 (min 1 (d - h)) = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (by linarith))
    rw [hs]
    have : Real.sqrt (1 + (0:ℝ) ^ 2 - 2 * 0 * Real.cos ψ) = 1 := by simp
    rw [this]; linarith
  push Not at hdh
  set u := d - h with hudef
  have hu0 : 0 < u := by linarith
  -- the case where the queen is still walking at the time `1 + d`
  have walking : u ≤ 1 → u * (R - Real.cos ψ) ≤ K →
      1 + d + Real.sqrt (1 + max 0 (min 1 u) ^ 2 - 2 * max 0 (min 1 u) * Real.cos ψ) ≤ 2 + c := by
    intro hu1 huK
    have hs : max 0 (min 1 u) = u := by
      rw [min_eq_right hu1, max_eq_right hu0.le]
    rw [hs]
    have hsq : Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos ψ) ≤ R - u := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      rw [hK] at huK
      nlinarith
    have : 1 + d = 1 + h + u := by rw [hudef]; ring
    rw [this]; rw [hR] at hsq; linarith
  split_ifs at hx with hKD
  · -- `K ≤ R - cos ψ`
    have hK0 : 0 ≤ K := by
      rw [hK]; nlinarith
    have hD0 : 0 < R - Real.cos ψ := by
      rcases (le_trans hK0 hKD).lt_or_eq with h' | h'
      · exact h'
      · exfalso; rw [← h'] at hx; simp at hx; linarith
    have huK : u ≤ K / (R - Real.cos ψ) := by rw [hudef]; linarith
    have hKD1 : K / (R - Real.cos ψ) ≤ 1 := by rw [div_le_one hD0]; exact hKD
    apply walking (le_trans huK hKD1)
    rwa [le_div_iff₀ hD0] at huK
  · push Not at hKD
    have hD0 : 0 ≤ R - Real.cos ψ := by linarith
    by_cases hu1 : u ≤ 1
    · apply walking hu1
      nlinarith
    · push Not at hu1
      have hs : max 0 (min 1 u) = 1 := by
        rw [min_eq_left hu1.le, max_eq_right zero_le_one]
      rw [hs]
      have : (1 : ℝ) + 1 ^ 2 - 2 * 1 * Real.cos ψ = 2 - 2 * Real.cos ψ := by ring
      rw [this]
      have : 1 + d = 1 + h + u := by rw [hudef]; ring
      rw [this]
      have : u ≤ R - Real.sqrt (2 - 2 * Real.cos ψ) := by rw [hudef]; linarith
      rw [hR] at this; linarith

theorem halfCover_of_allowCover {n : ℕ} {h : ℝ} {m : ℕ} {L : ℝ} (h0 : 0 ≤ h)
    (hh : h ≤ (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ)) (hc : AllowCover n h m L) :
    HalfCover n (1 + h) m L := by
  obtain ⟨x, hL, hm, hk⟩ := hc
  exact ⟨x, hL, hm, fun k hk' ψ hψ h1 h2 =>
    chainArcOK_of_allow h0 hh h2 (hk k hk' ψ hψ h1 h2)⟩

/-- **Chain covering for [Czyzowicz2018Priority] Theorem 1**: for every `n ≥ 4` there are a queen
start time `t₀ ≥ 0` and two chains of `m₁ + m₂ ≤ n` servants covering the angles `[0, L₁]` on one
side and `[0, L₂]` on the other side of `(-1, 0)`, with `L₁ + L₂ ≥ 2π`. -/
theorem priority_chains (n : ℕ) (hn : 4 ≤ n) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∃ m₁ m₂ : ℕ, 0 < m₁ ∧ 0 < m₂ ∧ m₁ + m₂ ≤ n ∧
      ∃ L₁ L₂ : ℝ, 2 * Real.pi ≤ L₁ + L₂ ∧ HalfCover n t₀ m₁ L₁ ∧ HalfCover n t₀ m₂ L₂ := by
  obtain ⟨h, h0, hh, m₁, m₂, hm₁, hm₂, hm, L₁, L₂, hL, c₁, c₂⟩ := allow_chains n hn
  exact ⟨1 + h, by linarith, m₁, m₂, hm₁, hm₂, hm, L₁, L₂, hL,
    halfCover_of_allowCover h0 hh c₁, halfCover_of_allowCover h0 hh c₂⟩

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
