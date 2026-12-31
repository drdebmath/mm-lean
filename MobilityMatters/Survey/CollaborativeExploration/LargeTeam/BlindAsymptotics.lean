module

public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.WindowAsymptotics

@[expose] public section

/-! Hard trees: asymptotics of the blind-run count. [Dereniowski2015Fast] Thm 4.1 (ii), pp. 47–48. -/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeTeamWindow

open Filter

theorem blind_asymptotics (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (hlog : Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) atTop (nhds 0))
    (c : ℝ) (hc : 1 ≤ c) (b : ℕ) (hb : 1 ≤ b)
    (hbc : (b : ℝ) ≤ c) (hcb : c < (b : ℝ) + 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ n, N0 ≤ n →
      let D := depthOf f n
      let Δ := (n - 1) / D
      let k := ⌈(D : ℝ) * (n : ℝ) ^ c⌉₊
      2 ≤ Δ ∧ D * k * (3 * D + 1) ^ (b + 1) < Δ ^ (b + 1) ∧
        ∀ t : ℕ, (3 * D < t ∨ (D ≤ t ∧ 2 * (D - 1) ≤ b * (t - D + 2))) →
          (1 + 2 / c - ε) * (D : ℝ) ≤ (t : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  let B : ℝ := (b : ℝ) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hgap : 0 < B - c := by dsimp [B]; linarith
  let δ : ℝ := min (1 / 2) ((B - c) / (2 * (3 + 4 * B)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδgap : δ * (3 + 4 * B) ≤ (B - c) / 2 := by
    have hδ' : δ ≤ (B - c) / (2 * (3 + 4 * B)) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : 0 < 2 * (3 + 4 * B))).1 hδ'
    linarith
  have E1 := hf.eventually_ge_atTop (max 1 (4 / ε))
  have E2 := hlog.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
  have E3 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * Real.log 4 / δ)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((E1.and E2).and E3)
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN0 n hn
  simp only [Function.comp] at h2 h3
  have hf1 : 1 ≤ f n := le_trans (le_max_left _ _) h1
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hℓ : 0 < Real.log n := lt_of_lt_of_le (by positivity) h3
  have hl4 : Real.log 4 ≤ δ * Real.log n / 2 := by
    rw [div_le_iff₀ hδ] at h3
    linarith
  have hn1 : (1 : ℝ) < n := by
    by_contra h
    push Not at h
    exact (not_le_of_gt hℓ) (Real.log_nonpos (Nat.cast_nonneg n) h)
  have hlf : Real.log (f n) ≤ δ / 2 * Real.log n := (div_lt_iff₀ hℓ).1 h2 |>.le
  let D := depthOf f n
  let Δ := (n - 1) / D
  let k := ⌈(D : ℝ) * (n : ℝ) ^ c⌉₊
  change 2 ≤ Δ ∧ D * k * (3 * D + 1) ^ (b + 1) < Δ ^ (b + 1) ∧
    ∀ t : ℕ, (3 * D < t ∨ (D ≤ t ∧ 2 * (D - 1) ≤ b * (t - D + 2))) →
      (1 + 2 / c - ε) * (D : ℝ) ≤ (t : ℝ)
  have hd1 : (1 : ℝ) ≤ D := wa_one_le f n
  have hd0 : (0 : ℝ) < D := by linarith
  have hD1 : 1 ≤ D := by exact_mod_cast hd1
  have hDpos : 0 < D := by omega
  have hd2 : (D : ℝ) ≤ 2 * f n := wa_depthOf_le f n hf1
  have hDlarge : 4 / ε ≤ (D : ℝ) :=
    le_trans (le_trans (le_max_right _ _) h1) (wa_le_depthOf f n)
  have hlogd : Real.log (D : ℝ) ≤ δ * Real.log n := by
    have h := Real.log_le_log hd0 hd2
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    have hlog24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have h4d : 4 * (D : ℝ) ≤ n := by
    rw [← Real.log_le_log_iff (by positivity) (by linarith),
      Real.log_mul (by norm_num) hd0.ne']
    have := mul_le_mul_of_nonneg_right hδhalf hℓ.le
    linarith
  have h4D : 4 * D ≤ n := by exact_mod_cast h4d
  have hΔ2 : 2 ≤ Δ := (Nat.le_div_iff_mul_le hDpos).2 (by omega)
  have hlow : n ≤ 2 * (Δ * D) := by
    have h := Nat.lt_div_mul_add (a := n - 1) hDpos
    change n - 1 < Δ * D + D at h
    have hm := Nat.mul_le_mul_right D hΔ2
    omega
  have hΔ2R : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ2
  have hΔpos : (0 : ℝ) < Δ := by linarith
  have hwidth : (1 - 2 * δ) * Real.log n ≤ Real.log (Δ : ℝ) := by
    have hr : (n : ℝ) ≤ 2 * ((Δ : ℝ) * D) := by exact_mod_cast hlow
    have h := Real.log_le_log (by linarith : (0 : ℝ) < n) hr
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hΔpos.ne' hd0.ne'] at h
    have hlog24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have hs := mul_nonneg hδ.le hℓ.le
    linarith
  have hscale1 : 1 ≤ (D : ℝ) * (n : ℝ) ^ c :=
    one_le_mul_of_one_le_of_one_le hd1 (Real.one_le_rpow hn1.le hc0.le)
  have hk1 : 1 ≤ (k : ℝ) := le_trans hscale1 (Nat.le_ceil _)
  have hk0 : (0 : ℝ) < k := by linarith
  have hk2 : (k : ℝ) ≤ 2 * ((D : ℝ) * (n : ℝ) ^ c) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (D : ℝ) * (n : ℝ) ^ c by positivity)
    change (k : ℝ) < (D : ℝ) * (n : ℝ) ^ c + 1 at h
    linarith
  have hteam : Real.log (k : ℝ) ≤ (c + 2 * δ) * Real.log n := by
    have h := Real.log_le_log hk0 hk2
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_mul hd0.ne' (by positivity), Real.log_rpow (by linarith) c] at h
    have hlog24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have hs := mul_nonneg hδ.le hℓ.le
    linarith
  have hrounds : Real.log (3 * (D : ℝ) + 1) ≤ 2 * δ * Real.log n := by
    have h := Real.log_le_log (by positivity : 0 < 3 * (D : ℝ) + 1)
      (show 3 * (D : ℝ) + 1 ≤ 4 * (D : ℝ) by linarith)
    rw [Real.log_mul (by norm_num) hd0.ne'] at h
    have hs := mul_nonneg hδ.le hℓ.le
    linarith
  refine ⟨hΔ2, ?_, ?_⟩
  · have key :
        Real.log (D : ℝ) + Real.log (k : ℝ) + B * Real.log (3 * (D : ℝ) + 1) <
          B * Real.log (Δ : ℝ) := by
      have hA := mul_le_mul_of_nonneg_left hrounds hB.le
      have hW := mul_le_mul_of_nonneg_left hwidth hB.le
      have hG : 0 < (B - c - δ * (3 + 4 * B)) * Real.log n :=
        mul_pos (by linarith) hℓ
      linear_combination hA + hW + hlogd + hteam + hG
    have hreal : (D : ℝ) * (k : ℝ) * (3 * (D : ℝ) + 1) ^ (b + 1) <
        (Δ : ℝ) ^ (b + 1) := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul hd0.ne' hk0.ne', Real.log_pow, Real.log_pow]
      simpa [B, Nat.cast_add] using key
    exact_mod_cast hreal
  · intro t ht
    rcases ht with ht | ⟨hDt, htime⟩
    · have hratio : 2 / c ≤ 2 := (div_le_iff₀ hc0).2 (by linarith)
      have hcoef : 1 + 2 / c - ε ≤ 3 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef hd0.le
      have htR : 3 * (D : ℝ) < t := by exact_mod_cast ht
      linarith
    · have hb0 : (0 : ℝ) < b := by linarith
      have hratio : (2 / c) * (b : ℝ) ≤ 2 := by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hc0).2 (by linarith)
      have hloss : 4 ≤ ε * (D : ℝ) := by
        have := (div_le_iff₀ hε).1 hDlarge
        linarith
      have hsave := mul_le_mul_of_nonneg_right hloss hb0.le
      have hcost := mul_le_mul_of_nonneg_right hratio hd0.le
      have htimeR : 2 * ((D : ℝ) - 1) ≤ (b : ℝ) * ((t : ℝ) - D + 2) := by
        have hcast := (Nat.cast_le (α := ℝ)).2 htime
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hD1, Nat.cast_sub hDt,
          Nat.cast_ofNat, Nat.cast_one] using hcast
      apply le_of_mul_le_mul_right _ hb0
      nlinarith only [htimeR, hsave, hcost, hbR]

end MobilityMatters.Survey.CollaborativeExploration.LargeTeamWindow
