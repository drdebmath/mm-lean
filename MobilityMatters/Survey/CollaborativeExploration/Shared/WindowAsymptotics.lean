module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Collaborative exploration, large teams: the asymptotics of the window bound (shared copy)

Shared lower-layer proof (hub task 5061), used by `LargeTeam/WindowAsymptotics.lean` and `LargeGlobal/TreeLowerGlobalRun.lean`, which keep their names as thin aliases/applications.
Statuses: `depthOf_theta`, `window_asymptotics` PROVED.

Pure analysis (subtask of hub task 464).  [Dereniowski2015Fast] Thm 4.1, proof p.47-48: the
depth `D = Θ(f)` with `log D = o(log n)`, the width `Δ = ⌊(n - 1)/D⌋`, the team
`k = ⌈D n^c⌉`.  The adversary of `LargeTeam/HardTreeAdversary.lean` gives
`(Δ/2)^(2(D-1)) ≤ k² (Δ k/2)^(T - D)` for every round `T` at which the last level is reached;
with `log(Δ/2) ~ log n` and `log k ~ c log n` this forces `T ≥ D (1 + 2/(c+1) - o(1))`, and
`2/(c+1) ≥ 1/c` for `c ≥ 1`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.SharedWindow

open Filter

/-- The depth for the size `n`: `⌈f n⌉`, at least `1`. -/
noncomputable def depthOf (f : ℕ → ℝ) (n : ℕ) : ℕ := max 1 ⌈f n⌉₊

/-! ### Helpers (hub task 484)

Status of this file ([Dereniowski2015Fast] Thm 4.1, p.48 eq. (3)): `depthOf_theta` and
`window_asymptotics` are PROVED (standard axioms only).  Route of `window_asymptotics`: with
`ε' = min ε (1/(2c))`, `δ = min (1/2) (ε'(1+c)/12)`, for large `n` one has `log D ≤ δ log n`,
`4 D ≤ n`, `(1 - 2δ) log n ≤ log(Δ/2) ≤ log n`, `c log n ≤ log k ≤ (c + 2δ) log n` and
`D ≥ (4+4c)/(ε'(1+c))`; then `wa_key` gives `(1/c - ε') D (L + M) ≤ 2(D-1)L - 2M`, which with the
logarithm of the window inequality forces `T ≥ D + (1/c - ε') D` (and excludes `T < D`). -/

/-- The depth `depthOf f n` is at least `f n`, with no hypothesis on `f`: `⌈f n⌉₊ ≥ f n` and `depthOf` is the maximum of `1` and that ceiling. -/
theorem wa_le_depthOf (f : ℕ → ℝ) (n : ℕ) : f n ≤ (depthOf f n : ℝ) := by
  unfold depthOf
  rw [Nat.cast_max]
  exact le_trans (Nat.le_ceil _) (le_max_right _ _)

/-- If `1 ≤ f n`, then `depthOf f n ≤ 2 * f n`: the ceiling is positive, so `depthOf` equals `⌈f n⌉₊`, which is below `f n + 1 ≤ 2 * f n`. -/
theorem wa_depthOf_le (f : ℕ → ℝ) (n : ℕ) (h : 1 ≤ f n) : (depthOf f n : ℝ) ≤ 2 * f n := by
  unfold depthOf
  have h1 : (1 : ℕ) ≤ ⌈f n⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
  rw [max_eq_right h1]
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ f n)
  linarith

/-- The depth `depthOf f n` is at least `1` (as a real number), for every `f` and `n`, since `depthOf` is a maximum with `1`. -/
theorem wa_one_le (f : ℕ → ℝ) (n : ℕ) : (1 : ℝ) ≤ depthOf f n := by
  unfold depthOf; exact_mod_cast le_max_left _ _

/-- `depthOf f = Θ(f)`, eventually, with constant `2`. -/
theorem depthOf_theta (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ N1 : ℕ, ∀ n, N1 ≤ n → f n ≤ 2 * (depthOf f n : ℝ) ∧ (depthOf f n : ℝ) ≤ 2 * f n := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hf.eventually_ge_atTop 1)
  refine ⟨N1, fun n hn => ⟨?_, wa_depthOf_le f n (hN1 n hn)⟩⟩
  have := wa_le_depthOf f n
  have := wa_one_le f n
  linarith

/-- The real inequality behind the asymptotics. -/
theorem wa_key {c ε' δ d L M ℓ : ℝ} (hc : 1 ≤ c) (hε' : 0 < ε') (hε'c : ε' ≤ 1 / (2 * c))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε' * (1 + c) / 12) (hd1 : 1 ≤ d)
    (hd : (4 + 4 * c) / (ε' * (1 + c)) ≤ d) (hℓ : 0 < ℓ)
    (hL1 : (1 - 2 * δ) * ℓ ≤ L) (hL2 : L ≤ ℓ) (hM2 : M ≤ (c + 2 * δ) * ℓ) :
    (1 / c - ε') * d * (L + M) ≤ 2 * (d - 1) * L - 2 * M := by
  set β := 1 / c - ε' with hβ
  set γ := ε' * (1 + c) with hγ
  have hc0 : 0 < c := by linarith
  have hic : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc
  have hic2 : 1 / c * c = 1 := by field_simp
  have hβ0 : 0 ≤ β := by
    have : 1 / (2 * c) ≤ 1 / c := by
      apply one_div_le_one_div_of_le hc0; linarith
    linarith
  have hβ1 : β ≤ 1 := by linarith
  have hγ0 : 0 < γ := by positivity
  have s1 : β * (1 + c) ≤ 2 - γ := by
    have : β * (1 + c) = 1 / c + 1 / c * c - γ := by rw [hβ, hγ]; ring
    rw [this, hic2]; linarith
  have s2 : β * δ ≤ δ := by nlinarith
  have hA : γ / 2 ≤ 2 - 4 * δ - β * (1 + c) - 2 * (β * δ) := by linarith
  have hdγ : 4 + 4 * c ≤ d * γ := by
    have := (div_le_iff₀ hγ0).1 hd; linarith
  have s3 : 2 + 2 * c ≤ d * (2 - 4 * δ - β * (1 + c) - 2 * (β * δ)) := by
    have : d * (γ / 2) ≤ d * (2 - 4 * δ - β * (1 + c) - 2 * (β * δ)) :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    nlinarith
  have s4 : 0 ≤ ℓ * (d * (2 - 4 * δ - β * (1 + c) - 2 * (β * δ)) - 2 - 2 * c) :=
    mul_nonneg hℓ.le (by linarith)
  have s5 : 2 * (d - 1) * ((1 - 2 * δ) * ℓ) ≤ 2 * (d - 1) * L :=
    mul_le_mul_of_nonneg_left hL1 (by linarith)
  have s6 : β * d * (L + M) ≤ β * d * (ℓ + (c + 2 * δ) * ℓ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e : ℓ * (d * (2 - 4 * δ - β * (1 + c) - 2 * (β * δ)) - 2 - 2 * c) =
      2 * (d - 1) * ((1 - 2 * δ) * ℓ) - 2 * ((c + 2 * δ) * ℓ) -
        β * d * (ℓ + (c + 2 * δ) * ℓ) := by ring
  linarith

/-- **The asymptotics.**  For `c ≥ 1` and `ε > 0`, for all large `n`: the width is at least `2`,
and every `T` with `(Δ/2)^(2(D-1)) ≤ k² (Δ k/2)^(T - D)` is at least `(1 + 1/c - ε) D`, where
`D = depthOf f n`, `Δ = (n - 1)/D`, `k = ⌈D n^c⌉`. -/
theorem window_asymptotics (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (hlog : Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) atTop (nhds 0))
    (c : ℝ) (hc : 1 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ n, N0 ≤ n →
      2 ≤ (n - 1) / depthOf f n ∧
      ∀ T : ℕ,
        ((((n - 1) / depthOf f n : ℕ) : ℝ) / 2) ^ (2 * (depthOf f n - 1)) ≤
          ((⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ : ℕ) : ℝ) ^ 2 *
            ((((n - 1) / depthOf f n : ℕ) : ℝ) / 2 *
              ((⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ : ℕ) : ℝ)) ^ (T - depthOf f n) →
        (1 + 1 / c - ε) * (depthOf f n : ℝ) ≤ (T : ℝ) := by
  have hc0 : 0 < c := by linarith
  set ε' := min ε (1 / (2 * c)) with hε'def
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  have hε'1 : ε' ≤ ε := min_le_left _ _
  have hε'2 : ε' ≤ 1 / (2 * c) := min_le_right _ _
  set δ := min (1 / 2) (ε' * (1 + c) / 12) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε' * (1 + c) / 12 := min_le_right _ _
  set D0 := (4 + 4 * c) / (ε' * (1 + c)) with hD0
  have E1 := hf.eventually_ge_atTop (max 1 D0)
  have E2 := hlog.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
  have E3 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * Real.log 4 / δ)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((E1.and E2).and E3)
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN0 n hn
  simp only [Function.comp] at h2 h3
  have hf1 : 1 ≤ f n := le_trans (le_max_left _ _) h1
  have hfD0 : D0 ≤ f n := le_trans (le_max_right _ _) h1
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hℓ : 0 < Real.log n := lt_of_lt_of_le (by positivity) h3
  have hl4 : Real.log 4 ≤ δ * Real.log n / 2 := by
    rw [div_le_iff₀ hδ0] at h3; linarith
  have hn1 : (1 : ℝ) < n := by
    by_contra h
    push Not at h
    have := Real.log_nonpos (Nat.cast_nonneg n) h
    linarith
  have hlf : Real.log (f n) ≤ δ / 2 * Real.log n := by
    have := (div_lt_iff₀ hℓ).1 h2; linarith
  have hd1 := wa_one_le f n
  have hdf := wa_le_depthOf f n
  have hd2 := wa_depthOf_le f n hf1
  generalize depthOf f n = D at hd1 hdf hd2 ⊢
  have hlogd : Real.log (D : ℝ) ≤ δ * Real.log n := by
    have : Real.log (D : ℝ) ≤ Real.log (2 * f n) := Real.log_le_log (by linarith) hd2
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have h4d : 4 * (D : ℝ) ≤ n := by
    rw [← Real.log_le_log_iff (by linarith) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    nlinarith
  have hD1 : 1 ≤ D := by exact_mod_cast hd1
  have h4D : 4 * D ≤ n := by exact_mod_cast h4d
  have hDpos : 0 < D := by omega
  have hΔ2 : 2 ≤ (n - 1) / D := (Nat.le_div_iff_mul_le hDpos).2 (by omega)
  refine ⟨hΔ2, fun T hT => ?_⟩
  have hlow : n ≤ 2 * ((n - 1) / D * D) := by
    have := Nat.lt_div_mul_add (a := n - 1) hDpos
    omega
  have hΔn : (n - 1) / D ≤ n := le_trans (Nat.div_le_self _ _) (Nat.sub_le n 1)
  generalize (n - 1) / D = Δ at hΔ2 hlow hΔn hT
  have hlowR : (n : ℝ) ≤ 2 * ((Δ : ℝ) * D) := by exact_mod_cast hlow
  have hΔnR : (Δ : ℝ) ≤ n := by exact_mod_cast hΔn
  have hΔ2R : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ2
  have hdc0 : 1 ≤ (D : ℝ) * (n : ℝ) ^ c := by
    have hnc1 : 1 ≤ (n : ℝ) ^ c := Real.one_le_rpow hn1.le hc0.le
    nlinarith
  have hK1 : (n : ℝ) ^ c ≤ ((⌈(D : ℝ) * (n : ℝ) ^ c⌉₊ : ℕ) : ℝ) := by
    have h0 : (n : ℝ) ^ c ≤ (D : ℝ) * (n : ℝ) ^ c := by
      have : 0 ≤ (n : ℝ) ^ c := by positivity
      nlinarith
    exact le_trans h0 (Nat.le_ceil _)
  have hK2 : ((⌈(D : ℝ) * (n : ℝ) ^ c⌉₊ : ℕ) : ℝ) ≤ 2 * ((D : ℝ) * (n : ℝ) ^ c) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (D : ℝ) * (n : ℝ) ^ c)
    linarith
  generalize ((⌈(D : ℝ) * (n : ℝ) ^ c⌉₊ : ℕ) : ℝ) = K at hK1 hK2 hT
  have hK0 : 0 < K := by
    have : 0 < (n : ℝ) ^ c := by positivity
    linarith
  have hlognc : Real.log ((n : ℝ) ^ c) = c * Real.log n := Real.log_rpow (by linarith) c
  have hL1 : (1 - 2 * δ) * Real.log n ≤ Real.log ((Δ : ℝ) / 2) := by
    have : Real.log n ≤ Real.log ((Δ : ℝ) / 2 * (4 * D)) :=
      Real.log_le_log (by linarith) (by
        rw [show (Δ : ℝ) / 2 * (4 * D) = 2 * ((Δ : ℝ) * D) by ring]; exact hlowR)
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at this
    linarith
  have hL2 : Real.log ((Δ : ℝ) / 2) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by linarith)
  have hM1 : c * Real.log n ≤ Real.log K := by
    rw [← hlognc]; exact Real.log_le_log (by positivity) hK1
  have hM2 : Real.log K ≤ (c + 2 * δ) * Real.log n := by
    have : Real.log K ≤ Real.log (2 * ((D : ℝ) * (n : ℝ) ^ c)) := Real.log_le_log hK0 hK2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      hlognc] at this
    have : δ * Real.log n / 2 + δ * Real.log n ≤ 2 * δ * Real.log n := by linarith
    nlinarith
  have key := wa_key (d := (D : ℝ)) hc hε'0 hε'2 hδ0.le hδ2 hd1 (le_trans hfD0 hdf) hℓ hL1
    hL2 hM2
  have ha0 : 0 < (Δ : ℝ) / 2 := by positivity
  have hT' : Real.log (((Δ : ℝ) / 2) ^ (2 * (D - 1))) ≤
      Real.log (K ^ 2 * ((Δ : ℝ) / 2 * K) ^ (T - D)) :=
    Real.log_le_log (by positivity) hT
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul ha0.ne' hK0.ne'] at hT'
  have hcast : ((2 * (D - 1) : ℕ) : ℝ) = 2 * ((D : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hD1]; norm_num
  rw [hcast] at hT'
  push_cast at hT'
  generalize Real.log ((Δ : ℝ) / 2) = L' at hL1 hL2 key hT'
  generalize Real.log K = M at hM1 hM2 key hT'
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM1
  have hL0 : 0 ≤ L' := le_trans (mul_nonneg (by linarith) hℓ.le) hL1
  have hLM : 0 < L' + M := by linarith
  have hβ : 0 < 1 / c - ε' := by
    have : 1 / (2 * c) < 1 / c := one_div_lt_one_div_of_lt hc0 (by linarith)
    linarith
  rcases lt_or_ge T D with hTD | hTD
  · rw [Nat.sub_eq_zero_of_le hTD.le] at hT'
    have : 0 < (1 / c - ε') * (D : ℝ) * (L' + M) := by positivity
    norm_num at hT'
    linarith
  · rw [Nat.cast_sub hTD] at hT'
    have h5 : (1 / c - ε') * (D : ℝ) * (L' + M) ≤ ((T : ℝ) - D) * (L' + M) := by linarith
    have h6 := le_of_mul_le_mul_right h5 hLM
    have h7 : (ε' - ε) * (D : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have e : (1 + 1 / c - ε) * (D : ℝ) = (D : ℝ) + (1 / c - ε') * (D : ℝ) + (ε' - ε) * (D : ℝ) := by
      ring
    rw [e]
    linarith

end MobilityMatters.Survey.CollaborativeExploration.SharedWindow
