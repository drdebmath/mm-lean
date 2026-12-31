module

public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialIntegral
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Priority evacuation of the disk: first servant and servant count, 4 ≤ n ≤ 12

Hub task 532 (subtask 548). At `h = 2(2 - √2)π/n` the allowance of `DiskPriorityCount.lean` is
`h + (if K ≤ R - cos ψ then K/(R - cos ψ) else R - √(2 - 2 cos ψ))`. This file supplies the start
`y₁` of the greedy chain (the first servant covers `[0, y₁]`), the validity of the greedy steps
`y ↦ y + potA y` from `y₁` on, and the count: the potential `potPhi` (whose increments over a step
are at least `1`, `DiskPriorityPotential.lean`) stays below the level reached by `n/2` servants on
`[y₁, π)` (even `n`), resp. a point at the level of `(n - 1)/2` servants satisfies `2z + potA z ≥ 2π`
(odd `n`).

| Source | Lean | Status |
|---|---|---|
| [Czyzowicz2018Priority] Thm 1 (p. 4), analysis pp. 5-13: first servant, greedy steps and servant count, here for each `4 ≤ n ≤ 12` | `count_small` | PROVED (numeric certificate per `n`, `count_n4` … `count_n12`) |

Method (no use of the closed form `integral_inv_potA`). For each `n` the start is `y₁ = π - m/80` with
`m` = 84, 101, 113, 124, 131, 143, 149, 151, 154 for `n = 4, …, 12` (a little below the valley
`min (ψ + allowance)`). Bounds on `h`, `R`, `K` come from `π ∈ (3.141592, 3.141593)` and
`√2 ∈ (1.4142135, 1.4142136)`; cosines at grid points `m/80` from the half-angle chain
`cos x = 2 cos²(x/2) - 1` started at `x/2^k ≤ 0.1` with `1 - x²/2 ≤ cos x ≤ 1 - 2(x/2 - (x/2)³/6)²`
(`cs_base`, `cs_step`, table `cosT_m`). The first servant: in the `else` regime `√(2 - 2cos ψ) ≤ ψ`
and `y₁ ≤ h + R`; in the `if` regime cells `[a, b]` with `ψ + K/(R - cos ψ) ≥ a + K/(R - cos b)`,
and below a threshold `θ` the `if` regime is impossible (`c1_cell`, `c1_else`, `c1_thr`). Greedy
steps: `potA` is `1`-Lipschitz along the step once `cos ≤ c*` (`c2_all`). Count: `∫ 1/potA` over
`[y₁, z]` is bounded by right-endpoint Riemann sums (`1/potA` increases on `[0, π]`) and
`log` by `log x ≤ x - 1` (`phi_cell`); exact rational margins ≥ 0.05. For odd `n` every
`z ≥ π - potA(π)/2` already satisfies `2z + potA z ≥ 2π`.

Source: [Czyzowicz2018Priority] Thm 1 (p. 4), analysis pp. 5-13 (asymptotic only; here every n).
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- Cosine bounds at a small argument (base of the half-angle chain). -/
theorem cs_base (x lo hi : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ x / 2 - (x / 2) ^ 3 / 6)
    (hlo : lo ≤ 1 - x ^ 2 / 2) (hhi : 1 - 2 * (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ hi) :
    lo ≤ Real.cos x ∧ Real.cos x ≤ hi := by
  refine ⟨hlo.trans (Real.one_sub_sq_div_two_le_cos), ?_⟩
  have h2 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have h3 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith
  have hsin := Real.sin_ge_sub_cube (x := x / 2) (by linarith)
  have : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
    exact pow_le_pow_left₀ hs hsin 2
  linarith

/-- One doubling step of the cosine bounds. -/
theorem cs_step (x y lo hi lo' hi' : ℝ) (hxy : x = 2 * y) (h0 : 0 ≤ lo)
    (hl : lo ≤ Real.cos y) (hh : Real.cos y ≤ hi) (hlo' : lo' ≤ 2 * lo ^ 2 - 1)
    (hhi' : 2 * hi ^ 2 - 1 ≤ hi') : lo' ≤ Real.cos x ∧ Real.cos x ≤ hi' := by
  have hc : Real.cos x = 2 * Real.cos y ^ 2 - 1 := by rw [hxy, Real.cos_two_mul]
  have a1 : lo ^ 2 ≤ Real.cos y ^ 2 := pow_le_pow_left₀ h0 hl 2
  have a2 : Real.cos y ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ (h0.trans hl) hh 2
  constructor <;> linarith

/-- The allowance `potA h R K x = h + K / (R - cos x)` is positive for every `x`, provided `0 < h`, `0 < K` and `1 < R`. Since `cos x ≤ 1`, the denominator `R - cos x` is positive, so the fraction is positive and `h` is positive. -/
theorem potA_pos (h R K x : ℝ) (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) : 0 < potA h R K x := by
  unfold potA
  have : 0 < R - Real.cos x := by linarith [Real.cos_le_one x]
  positivity

/-- `potA h R K` is antitone on `[0, π]`: for `0 ≤ s ≤ t ≤ π`, `potA h R K t ≤ potA h R K s`. The hypotheses `0 < K` and `1 < R` keep the denominators positive; `cos` is increasing on `[0, π]`, so `R - cos s ≤ R - cos t` and the fraction `K / (R - cos ·)` decreases. -/
theorem potA_anti (h R K s t : ℝ) (hK : 0 < K) (hR : 1 < R) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ Real.pi) : potA h R K t ≤ potA h R K s := by
  unfold potA
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hs ht hst
  have h1 : 0 < R - Real.cos s := by linarith [Real.cos_le_one s]
  have h2 : R - Real.cos s ≤ R - Real.cos t := by linarith
  have := div_le_div_of_nonneg_left hK.le h1 h2
  linarith

/-- A lower bound for `potA h R K x` from lower bounds on `h` and `K` and an upper bound on `R`. From `hl ≤ h`, `Kl ≤ K`, `0 ≤ Kl`, `R ≤ Rh` and a lower bound `c ≤ cos x` (with `1 < R`), the estimate `hl + Kl / (Rh - c) ≤ potA h R K x` follows: the denominator `Rh - c` is at least `R - cos x`, and the numerator `Kl` is at most `K`. -/
theorem potA_ge (h R K x hl Rh Kl c : ℝ) (hhl : hl ≤ h) (hRh : R ≤ Rh) (hKl : Kl ≤ K)
    (hKl0 : 0 ≤ Kl) (hR : 1 < R) (hc : c ≤ Real.cos x) :
    hl + Kl / (Rh - c) ≤ potA h R K x := by
  unfold potA
  have h1 : 0 < R - Real.cos x := by linarith [Real.cos_le_one x]
  have h2 : R - Real.cos x ≤ Rh - c := by linarith
  have := div_le_div_of_nonneg_left hKl0 h1 h2
  have h3 : Kl / (R - Real.cos x) ≤ K / (R - Real.cos x) :=
    div_le_div_of_nonneg_right hKl h1.le
  linarith

/-- An upper bound for `potA h R K x` from upper bounds on `h` and `K` and a lower bound on `R`. From `h ≤ hu`, `Rl ≤ R`, `K ≤ Ku`, `0 < K`, an upper bound `cos x ≤ c` and `0 < Rl - c`, the estimate `potA h R K x ≤ hu + Ku / (Rl - c)` follows: `Rl - c ≤ R - cos x`, and `Ku` is at least `K`. -/
theorem potA_le (h R K x hu Rl Ku c : ℝ) (hhu : h ≤ hu) (hRl : Rl ≤ R) (hKu : K ≤ Ku)
    (hK : 0 < K) (hc : Real.cos x ≤ c) (hpos : 0 < Rl - c) :
    potA h R K x ≤ hu + Ku / (Rl - c) := by
  unfold potA
  have h2 : Rl - c ≤ R - Real.cos x := by linarith
  have := div_le_div_of_nonneg_left hK.le hpos h2
  have h3 : K / (Rl - c) ≤ Ku / (Rl - c) := div_le_div_of_nonneg_right hKu hpos.le
  linarith

/-- The reciprocal allowance `t ↦ 1 / potA h R K t` is continuous, provided `0 < h`, `0 < K` and `1 < R`. The allowance itself is continuous (a constant plus a quotient with denominator `R - cos t`, which never vanishes since `R > 1 ≥ cos t`) and is everywhere nonzero by `potA_pos`. -/
theorem invA_cont (h R K : ℝ) (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) :
    Continuous (fun t => 1 / potA h R K t) := by
  have hc : Continuous (fun t => potA h R K t) := by
    unfold potA
    exact continuous_const.add (continuous_const.div (continuous_const.sub Real.continuous_cos)
      (fun t => by linarith [Real.cos_le_one t]))
  exact continuous_const.div hc (fun t => (potA_pos h R K t hh hK hR).ne')

/-- The reciprocal allowance `t ↦ 1 / potA h R K t` is interval integrable with respect to Lebesgue volume on every interval `[a, b]`, provided `0 < h`, `0 < K` and `1 < R`. This is the interval-integrability form of the continuity statement `invA_cont`. -/
theorem invA_ii (h R K a b : ℝ) (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) :
    IntervalIntegrable (fun t => 1 / potA h R K t) MeasureTheory.volume a b :=
  (invA_cont h R K hh hK hR).intervalIntegrable a b

/-- The increment of the potential `potPhi h R K` from `y` to `z` decomposes as the integral of the reciprocal allowance over `y..z` plus half the difference of the logarithms of the allowances at the endpoints. This is the definition `potPhi ψ = ∫₀^ψ 1/potA + (log (potA ψ))/2`, with the integral from `0` split at `y` and `z`; the hypotheses `0 < h`, `0 < K` and `1 < R` give the integrability needed for the split. -/
theorem potPhi_sub (h R K y z : ℝ) (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) :
    potPhi h R K z - potPhi h R K y = (∫ t in y..z, 1 / potA h R K t) +
      (Real.log (potA h R K z) - Real.log (potA h R K y)) / 2 := by
  unfold potPhi
  have := intervalIntegral.integral_interval_sub_left (invA_ii h R K 0 z hh hK hR)
    (invA_ii h R K 0 y hh hK hR)
  linarith

/-- A cell `[π - ta, π - tb]` of the Riemann certificate for the potential. -/
theorem phi_cell (h R K hl hu Rl Rh Kl Ku t1 ta tb sa sb T cta ctb ct1 : ℝ)
    (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) (hhl : hl ≤ h) (hhu : h ≤ hu) (hRl : Rl ≤ R)
    (hRh : R ≤ Rh) (hKl : Kl ≤ K) (hKu : K ≤ Ku) (hKl0 : 0 ≤ Kl) (hl0 : 0 < hl)
    (htb : 0 ≤ tb) (htab : tb ≤ ta) (hta1 : ta ≤ t1) (ht1 : t1 ≤ Real.pi)
    (hcta : cta ≤ Real.cos ta) (hctb : Real.cos tb ≤ ctb) (hct1 : Real.cos t1 ≤ ct1)
    (hpos : 0 < Rl + cta)
    (hSa : (∫ t in (Real.pi - t1)..(Real.pi - ta), 1 / potA h R K t) ≤ sa)
    (hstep : sa + (ta - tb) / (hl + Kl / (Rh + ctb)) ≤ sb)
    (hT : sb + ((hu + Ku / (Rl + cta)) / (hl + Kl / (Rh + ct1)) - 1) / 2 < T) :
    (∫ t in (Real.pi - t1)..(Real.pi - tb), 1 / potA h R K t) ≤ sb ∧
      ∀ z, Real.pi - ta ≤ z → z ≤ Real.pi - tb →
        potPhi h R K z - potPhi h R K (Real.pi - t1) < T := by
  set f := fun t => 1 / potA h R K t with hf
  have ii : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => invA_ii h R K a b hh hK hR
  have ha0 : 0 ≤ Real.pi - ta := by linarith
  -- lower bound of potA at b
  have hpb : hl + Kl / (Rh + ctb) ≤ potA h R K (Real.pi - tb) := by
    have := potA_ge h R K (Real.pi - tb) hl Rh Kl (-ctb) hhl hRh hKl hKl0 hR
      (by rw [Real.cos_pi_sub]; linarith)
    simpa [sub_neg_eq_add] using this
  have hpb0 : 0 < hl + Kl / (Rh + ctb) := by
    have : 0 < Rh + ctb := by linarith [Real.neg_one_le_cos tb]
    positivity
  -- integral over the cell
  have hcell : (∫ t in (Real.pi - ta)..(Real.pi - tb), f t) ≤ (ta - tb) / (hl + Kl / (Rh + ctb)) := by
    have hmono : ∀ t ∈ Set.Icc (Real.pi - ta) (Real.pi - tb), f t ≤ 1 / (hl + Kl / (Rh + ctb)) := by
      intro t ht
      have h1 := potA_anti h R K t (Real.pi - tb) hK hR (by linarith [ht.1]) ht.2 (by linarith)
      have h2 := potA_pos h R K t hh hK hR
      simp only [hf]
      exact one_div_le_one_div_of_le hpb0 (hpb.trans h1)
    have := intervalIntegral.integral_mono_on (by linarith) (ii _ _) intervalIntegrable_const hmono
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have e : (Real.pi - tb - (Real.pi - ta)) * (1 / (hl + Kl / (Rh + ctb))) =
        (ta - tb) / (hl + Kl / (Rh + ctb)) := by ring
    linarith
  have hsum := intervalIntegral.integral_add_adjacent_intervals (ii (Real.pi - t1) (Real.pi - ta))
    (ii (Real.pi - ta) (Real.pi - tb))
  have hSb : (∫ t in (Real.pi - t1)..(Real.pi - tb), f t) ≤ sb := by
    rw [← hsum]; linarith
  refine ⟨hSb, ?_⟩
  intro z hz1 hz2
  rw [potPhi_sub h R K _ _ hh hK hR]
  -- integral up to z is at most up to b
  have hz : (∫ t in (Real.pi - t1)..z, f t) ≤ (∫ t in (Real.pi - t1)..(Real.pi - tb), f t) := by
    have hs2 := intervalIntegral.integral_add_adjacent_intervals (ii (Real.pi - t1) z)
      (ii z (Real.pi - tb))
    have : 0 ≤ ∫ t in z..(Real.pi - tb), f t := by
      apply intervalIntegral.integral_nonneg hz2
      intro t _
      simp only [hf]
      exact (one_div_pos.mpr (potA_pos h R K t hh hK hR)).le
    linarith
  -- log term
  have hPa : potA h R K (Real.pi - ta) ≤ hu + Ku / (Rl + cta) := by
    have := potA_le h R K (Real.pi - ta) hu Rl Ku (-cta) hhu hRl hKu hK
      (by rw [Real.cos_pi_sub]; linarith) (by linarith)
    simpa [sub_neg_eq_add] using this
  have hPy : hl + Kl / (Rh + ct1) ≤ potA h R K (Real.pi - t1) := by
    have := potA_ge h R K (Real.pi - t1) hl Rh Kl (-ct1) hhl hRh hKl hKl0 hR
      (by rw [Real.cos_pi_sub]; linarith)
    simpa [sub_neg_eq_add] using this
  have hpy0 : 0 < hl + Kl / (Rh + ct1) := by
    have : 0 < Rh + ct1 := by linarith [Real.neg_one_le_cos t1]
    positivity
  have hza : potA h R K z ≤ potA h R K (Real.pi - ta) :=
    potA_anti h R K _ z hK hR ha0 hz1 (by linarith)
  have hzpos := potA_pos h R K z hh hK hR
  have hypos := potA_pos h R K (Real.pi - t1) hh hK hR
  have hlog : Real.log (potA h R K z) - Real.log (potA h R K (Real.pi - t1)) ≤
      (hu + Ku / (Rl + cta)) / (hl + Kl / (Rh + ct1)) - 1 := by
    rw [← Real.log_div hzpos.ne' hypos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hzpos hypos)).trans ?_
    have : potA h R K z / potA h R K (Real.pi - t1) ≤
        (hu + Ku / (Rl + cta)) / (hl + Kl / (Rh + ct1)) :=
      div_le_div₀ (by linarith) (hza.trans hPa) hpy0 hPy
    linarith
  linarith


/-- First-servant estimate in the `if` regime on a cell `[a, b]`. If `0 ≤ a`, `b ≤ π`, `a ≤ ψ ≤ b`, `cb ≤ cos b` (so `cb ≤ cos ψ`, by monotonicity of `cos` on `[0, π]`), and the certified cell bound `3.141593 - t1 ≤ a + hl + Kl / (Rh - cb)` holds for lower bounds `hl ≤ h`, `Kl ≤ K`, `0 ≤ Kl` and an upper bound `R ≤ Rh` (with `1 < R`), then `π - t1 ≤ ψ + potA h R K ψ`, using `π < 3.141593` and `potA_ge`. -/
theorem c1_cell (h R K hl Rh Kl t1 a b cb ψ : ℝ) (hhl : hl ≤ h) (hRh : R ≤ Rh) (hKl : Kl ≤ K)
    (hKl0 : 0 ≤ Kl) (hR : 1 < R) (ha0 : 0 ≤ a) (hbπ : b ≤ Real.pi) (hcb : cb ≤ Real.cos b)
    (hψa : a ≤ ψ) (hψb : ψ ≤ b) (hval : 3.141593 - t1 ≤ a + hl + Kl / (Rh - cb)) :
    Real.pi - t1 ≤ ψ + (h + K / (R - Real.cos ψ)) := by
  have hc : cb ≤ Real.cos ψ :=
    hcb.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hbπ hψb)
  have := potA_ge h R K ψ hl Rh Kl cb hhl hRh hKl hKl0 hR hc
  unfold potA at this
  linarith [Real.pi_lt_d6]

/-- First-servant estimate in the `else` regime. For `0 ≤ ψ`, the chord-length term satisfies `√(2 - 2 cos ψ) ≤ ψ` (from `cos ψ ≥ 1 - ψ²/2`), so `ψ + (h + (R - √(2 - 2 cos ψ))) ≥ h + R`. Hence the certified bound `3.141593 - t1 ≤ h + R` implies `π - t1 ≤ ψ + (h + (R - √(2 - 2 cos ψ)))`, using `π < 3.141593`. -/
theorem c1_else (h R t1 ψ : ℝ) (hψ : 0 ≤ ψ) (hval : 3.141593 - t1 ≤ h + R) :
    Real.pi - t1 ≤ ψ + (h + (R - Real.sqrt (2 - 2 * Real.cos ψ))) := by
  have h1 : 2 - 2 * Real.cos ψ ≤ ψ ^ 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := ψ)]
  have h2 : Real.sqrt (2 - 2 * Real.cos ψ) ≤ ψ :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hψ)
  linarith [Real.pi_lt_d6]

/-- Below a threshold `θ`, the `if` regime `K ≤ R - cos ψ` is impossible. If `R ≤ Rh`, `Kl ≤ K`, `0 ≤ ψ ≤ θ ≤ π`, `cθ ≤ cos θ` (so `cθ ≤ cos ψ`, by monotonicity of `cos` on `[0, π]`), and `Rh - Kl < cθ`, then `K ≤ R - cos ψ` would force `Kl ≤ R - cos ψ ≤ Rh - cθ < Rh - Kl`, a contradiction. -/
theorem c1_thr (R K Rh Kl θ cθ ψ : ℝ) (hRh : R ≤ Rh) (hKl : Kl ≤ K) (hψ : 0 ≤ ψ) (hψθ : ψ ≤ θ)
    (hθ : θ ≤ Real.pi) (hcθ : cθ ≤ Real.cos θ) (hlt : Rh - Kl < cθ) : ¬ (K ≤ R - Real.cos ψ) := by
  have := Real.cos_le_cos_of_nonneg_of_le_pi hψ hθ hψθ
  intro hk; linarith

/-- Validity of one greedy step `y ↦ y + potA h R K y` once `cos` is below the threshold `cs`. Under the certified bounds on `h`, `R`, `K` (`h ≤ hu`, `Rl ≤ R`, `K ≤ Ku`, `0 < K`), `t1 ≤ π`, `-cs ≤ cos t1`, `0 < Rl - cs`, `hu + Ku / (Rl - cs) ≤ M`, `-1 + M²/2 ≤ cs`, `Ku ≤ Rl - cs` and `Ku ≤ (Rl - cs)²`: for every `y` with `π - t1 ≤ y < π` and every `ψ` with `y ≤ ψ ≤ y + potA h R K y`, the next start `ψ` still covers the end of the step, `y + potA h R K y ≤ ψ + (h + if K ≤ R - cos ψ then K / (R - cos ψ) else R - √(2 - 2 cos ψ))`. The bounds force `cos ψ ≤ cs`, hence the `if` branch, and the allowance difference is controlled by `|cos y - cos ψ| ≤ ψ - y` together with the `Ku` bounds. -/
theorem c2_all (h R K hu Rl Ku t1 cs M : ℝ) (hK : 0 < K)
    (hhu : h ≤ hu) (hRl : Rl ≤ R) (hKu : K ≤ Ku) (ht1π : t1 ≤ Real.pi)
    (hcs : -cs ≤ Real.cos t1) (hd : 0 < Rl - cs) (hM : hu + Ku / (Rl - cs) ≤ M)
    (hMc : -1 + M ^ 2 / 2 ≤ cs) (hK1 : Ku ≤ Rl - cs) (hK2 : Ku ≤ (Rl - cs) ^ 2) :
    ∀ y : ℝ, Real.pi - t1 ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
      y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
        else R - Real.sqrt (2 - 2 * Real.cos ψ)) := by
  intro y hy1 hyπ ψ hψy hψ2
  have hy0 : 0 ≤ Real.pi - t1 := by linarith
  have hcy1 : Real.cos (Real.pi - t1) ≤ cs := by rw [Real.cos_pi_sub]; linarith
  have hcy : Real.cos y ≤ cs :=
    (Real.cos_le_cos_of_nonneg_of_le_pi hy0 hyπ.le hy1).trans hcy1
  have hAy : potA h R K y ≤ M := (potA_le h R K y hu Rl Ku cs hhu hRl hKu hK hcy hd).trans hM
  have hcψ : Real.cos ψ ≤ cs := by
    rcases le_or_gt ψ Real.pi with hψπ | hψπ
    · exact (Real.cos_le_cos_of_nonneg_of_le_pi hy0 hψπ (hy1.trans hψy)).trans hcy1
    · have e : Real.cos ψ = - Real.cos (ψ - Real.pi) := by rw [Real.cos_sub_pi]; ring
      have hb := Real.one_sub_sq_div_two_le_cos (x := ψ - Real.pi)
      have h3 : (ψ - Real.pi) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hif : K ≤ R - Real.cos ψ := by linarith
  simp only [hif, ↓reduceIte]
  unfold potA
  have hA : Rl - cs ≤ R - Real.cos y := by linarith
  have hB : Rl - cs ≤ R - Real.cos ψ := by linarith
  have hA0 : 0 < R - Real.cos y := by linarith
  have hB0 : 0 < R - Real.cos ψ := by linarith
  have hcc : Real.cos y - Real.cos ψ ≤ ψ - y := by
    have := Real.abs_cos_sub_cos_le y ψ
    rw [abs_sub_comm y ψ, abs_of_nonneg (by linarith : (0:ℝ) ≤ ψ - y)] at this
    linarith [le_abs_self (Real.cos y - Real.cos ψ)]
  have hAB : Ku ≤ (R - Real.cos y) * (R - Real.cos ψ) := by
    have : (Rl - cs) ^ 2 ≤ (R - Real.cos y) * (R - Real.cos ψ) := by
      rw [sq]; exact mul_le_mul hA hB hd.le hA0.le
    linarith
  have key : K / (R - Real.cos y) - K / (R - Real.cos ψ) ≤ ψ - y := by
    rw [div_sub_div _ _ hA0.ne' hB0.ne', div_le_iff₀ (mul_pos hA0 hB0)]
    have e1 : K * (R - Real.cos ψ) - (R - Real.cos y) * K = K * (Real.cos y - Real.cos ψ) := by ring
    rw [e1]
    have hpsy : 0 ≤ ψ - y := by linarith
    calc K * (Real.cos y - Real.cos ψ) ≤ K * (ψ - y) := mul_le_mul_of_nonneg_left hcc hK.le
      _ ≤ ((R - Real.cos y) * (R - Real.cos ψ)) * (ψ - y) :=
          mul_le_mul_of_nonneg_right (by linarith) hpsy
      _ = (ψ - y) * ((R - Real.cos y) * (R - Real.cos ψ)) := by ring
  linarith

/-- Decimal bounds for the parameters `h` and `R` of a servant chain with `n` servants. Given `0 < n`, `h = 2(2 - √2)π/n` and `R = 1 + 4(√2 - 1)π/n - h` (equivalently `R = 1 + (6√2 - 8)π/n`), the bounds `√2 ∈ (1.4142135, 1.4142136)` and `π ∈ (3.141592, 3.141593)` give lower and upper bounds for `h` and for `R`, stated with those decimal constants and divided by `n`. -/
theorem hRK_bounds (n h R : ℝ) (hn : 0 < n) (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / n)
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / n - h) :
    2 * (2 - 1.4142136) * 3.141592 / n ≤ h ∧ h ≤ 2 * (2 - 1.4142135) * 3.141593 / n ∧
      1 + (6 * 1.4142135 - 8) * 3.141592 / n ≤ R ∧ R ≤ 1 + (6 * 1.4142136 - 8) * 3.141593 / n := by
  have s1 : (1.4142135 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < 1.4142136 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have eR : R = 1 + (6 * Real.sqrt 2 - 8) * Real.pi / n := by rw [hR, hh]; ring
  subst hh
  rw [eR]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ hn.le; nlinarith
  · apply div_le_div_of_nonneg_right _ hn.le; nlinarith
  · have : (6 * 1.4142135 - 8) * 3.141592 / n ≤ (6 * Real.sqrt 2 - 8) * Real.pi / n := by
      apply div_le_div_of_nonneg_right _ hn.le; nlinarith
    linarith
  · have : (6 * Real.sqrt 2 - 8) * Real.pi / n ≤ (6 * 1.4142136 - 8) * 3.141593 / n := by
      apply div_le_div_of_nonneg_right _ hn.le; nlinarith
    linarith

/-- 0.9921951293 ≤ Real.cos (10 / 80) ≤ 0.9921976677. This entry of the cosine table `cosT_m` at the grid point `10/80` is obtained by one half-angle step: `cs_base` bounds `cos (10/160)`, and `cs_step` doubles the argument to `10/80`. -/
theorem cosT_10 : (0.9921951293 : ℝ) ≤ Real.cos (10 / 80) ∧ Real.cos (10 / 80) ≤ (0.9921976677 : ℝ) := by
  have b0 := cs_base (10 / 160) (0.998046875 : ℝ) (0.9980475108 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (10 / 80) (10 / 160) (0.998046875 : ℝ) (0.9980475108 : ℝ) (0.9921951293 : ℝ) (0.9921976677 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  exact b1

/-- 0.9905580449 ≤ Real.cos (11 / 80) ≤ 0.9905617598. This entry of the cosine table `cosT_m` at the grid point `11/80` is obtained by one half-angle step: `cs_base` bounds `cos (11/160)`, and `cs_step` doubles the argument to `11/80`. -/
theorem cosT_11 : (0.9905580449 : ℝ) ≤ Real.cos (11 / 80) ∧ Real.cos (11 / 80) ≤ (0.9905617598 : ℝ) := by
  have b0 := cs_base (11 / 160) (0.9976367187 : ℝ) (0.9976376496 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (11 / 80) (11 / 160) (0.9976367187 : ℝ) (0.9976376496 : ℝ) (0.9905580449 : ℝ) (0.9905617598 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  exact b1

/-- 0.9887658203 ≤ Real.cos (12 / 80) ≤ 0.9887710787. This entry of the cosine table `cosT_m` at the grid point `12/80` is obtained by one half-angle step: `cs_base` bounds `cos (12/160)`, and `cs_step` doubles the argument to `12/80`. -/
theorem cosT_12 : (0.9887658203 : ℝ) ≤ Real.cos (12 / 80) ∧ Real.cos (12 / 80) ≤ (0.9887710787 : ℝ) := by
  have b0 := cs_base (12 / 160) (0.9971875 : ℝ) (0.9971888183 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (12 / 80) (12 / 160) (0.9971875 : ℝ) (0.9971888183 : ℝ) (0.9887658203 : ℝ) (0.9887710787 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  exact b1

/-- 0.9868186651 ≤ Real.cos (13 / 80) ≤ 0.986825904. This entry of the cosine table `cosT_m` at the grid point `13/80` is obtained by one half-angle step: `cs_base` bounds `cos (13/160)`, and `cs_step` doubles the argument to `13/80`. -/
theorem cosT_13 : (0.9868186651 : ℝ) ≤ Real.cos (13 / 80) ∧ Real.cos (13 / 80) ≤ (0.986825904 : ℝ) := by
  have b0 := cs_base (13 / 160) (0.9966992187 : ℝ) (0.9967010344 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (13 / 80) (13 / 160) (0.9966992187 : ℝ) (0.9967010344 : ℝ) (0.9868186651 : ℝ) (0.986825904 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  exact b1

/-- 0.9824604986 ≤ Real.cos (15 / 80) ≤ 0.9824733149. This entry of the cosine table `cosT_m` at the grid point `15/80` is obtained by one half-angle step: `cs_base` bounds `cos (15/160)`, and `cs_step` doubles the argument to `15/80`. -/
theorem cosT_15 : (0.9824604986 : ℝ) ≤ Real.cos (15 / 80) ∧ Real.cos (15 / 80) ≤ (0.9824733149 : ℝ) := by
  have b0 := cs_base (15 / 160) (0.9956054687 : ℝ) (0.9956086869 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (15 / 80) (15 / 160) (0.9956054687 : ℝ) (0.9956086869 : ℝ) (0.9824604986 : ℝ) (0.9824733149 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  exact b1

/-- 0.98005 ≤ Real.cos (16 / 80) ≤ 0.98006658. This entry of the cosine table `cosT_m` at the grid point `16/80` is obtained by one half-angle step: `cs_base` bounds `cos (16/160)`, and `cs_step` doubles the argument to `16/80`. -/
theorem cosT_16 : (0.98005 : ℝ) ≤ Real.cos (16 / 80) ∧ Real.cos (16 / 80) ≤ (0.98006658 : ℝ) := by
  have b0 := cs_base (16 / 160) (0.995 : ℝ) (0.9950041658 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (16 / 80) (16 / 160) (0.995 : ℝ) (0.9950041658 : ℝ) (0.98005 : ℝ) (0.98006658 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  exact b1

/-- 0.9775014351 ≤ Real.cos (17 / 80) ≤ 0.9775067105. This entry of the cosine table `cosT_m` at the grid point `17/80` is obtained by two half-angle steps: `cs_base` bounds `cos (17/320)`, and `cs_step` doubles the argument twice, via `17/160`, to `17/80`. -/
theorem cosT_17 : (0.9775014351 : ℝ) ≤ Real.cos (17 / 80) ∧ Real.cos (17 / 80) ≤ (0.9775067105 : ℝ) := by
  have b0 := cs_base (17 / 320) (0.9985888671 : ℝ) (0.9985891991 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (17 / 160) (17 / 320) (0.9985888671 : ℝ) (0.9985891991 : ℝ) (0.9943594509 : ℝ) (0.9943607772 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (17 / 80) (17 / 160) (0.9943594509 : ℝ) (0.9943607772 : ℝ) (0.9775014351 : ℝ) (0.9775067105 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  exact b2

/-- 0.9719209818 ≤ Real.cos (19 / 80) ≤ 0.971929196. This entry of the cosine table `cosT_m` at the grid point `19/80` is obtained by two half-angle steps: `cs_base` bounds `cos (19/320)`, and `cs_step` doubles the argument twice, via `19/160`, to `19/80`. -/
theorem cosT_19 : (0.9719209818 : ℝ) ≤ Real.cos (19 / 80) ∧ Real.cos (19 / 80) ≤ (0.971929196 : ℝ) := by
  have b0 := cs_base (19 / 320) (0.9982373046 : ℝ) (0.9982378225 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (19 / 160) (19 / 320) (0.9982373046 : ℝ) (0.9982378225 : ℝ) (0.9929554325 : ℝ) (0.9929575006 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (19 / 80) (19 / 160) (0.9929554325 : ℝ) (0.9929575006 : ℝ) (0.9719209818 : ℝ) (0.971929196 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  exact b2

/-- 0.9689023492 ≤ Real.cos (20 / 80) ≤ 0.9689124236. This entry of the cosine table `cosT_m` at the grid point `20/80` is obtained by two half-angle steps: `cs_base` bounds `cos (20/320)`, and `cs_step` doubles the argument twice, via `20/160`, to `20/80`. -/
theorem cosT_20 : (0.9689023492 : ℝ) ≤ Real.cos (20 / 80) ∧ Real.cos (20 / 80) ≤ (0.9689124236 : ℝ) := by
  have b0 := cs_base (20 / 320) (0.998046875 : ℝ) (0.9980475108 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (20 / 160) (20 / 320) (0.998046875 : ℝ) (0.9980475108 : ℝ) (0.9921951293 : ℝ) (0.9921976677 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (20 / 80) (20 / 160) (0.9921951293 : ℝ) (0.9921976677 : ℝ) (0.9689023492 : ℝ) (0.9689124236 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  exact b2

/-- 0.9589381994 ≤ Real.cos (23 / 80) ≤ 0.9589557628. This entry of the cosine table `cosT_m` at the grid point `23/80` is obtained by two half-angle steps: `cs_base` bounds `cos (23/320)`, and `cs_step` doubles the argument twice, via `23/160`, to `23/80`. -/
theorem cosT_23 : (0.9589381994 : ℝ) ≤ Real.cos (23 / 80) ∧ Real.cos (23 / 80) ≤ (0.9589557628 : ℝ) := by
  have b0 := cs_base (23 / 320) (0.9974169921 : ℝ) (0.9974181041 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (23 / 160) (23 / 320) (0.9974169921 : ℝ) (0.9974181041 : ℝ) (0.9896813122 : ℝ) (0.9896857488 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (23 / 80) (23 / 160) (0.9896813122 : ℝ) (0.9896857488 : ℝ) (0.9589381994 : ℝ) (0.9589557628 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  exact b2

/-- 0.9553156947 ≤ Real.cos (24 / 80) ≤ 0.9553364922. This entry of the cosine table `cosT_m` at the grid point `24/80` is obtained by two half-angle steps: `cs_base` bounds `cos (24/320)`, and `cs_step` doubles the argument twice, via `24/160`, to `24/80`. -/
theorem cosT_24 : (0.9553156947 : ℝ) ≤ Real.cos (24 / 80) ∧ Real.cos (24 / 80) ≤ (0.9553364922 : ℝ) := by
  have b0 := cs_base (24 / 320) (0.9971875 : ℝ) (0.9971888183 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (24 / 160) (24 / 320) (0.9971875 : ℝ) (0.9971888183 : ℝ) (0.9887658203 : ℝ) (0.9887710787 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (24 / 80) (24 / 160) (0.9887658203 : ℝ) (0.9887710787 : ℝ) (0.9553156947 : ℝ) (0.9553364922 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  exact b2

/-- 0.9515434936 ≤ Real.cos (25 / 80) ≤ 0.9515679504. This entry of the cosine table `cosT_m` at the grid point `25/80` is obtained by two half-angle steps: `cs_base` bounds `cos (25/320)`, and `cs_step` doubles the argument twice, via `25/160`, to `25/80`. -/
theorem cosT_25 : (0.9515434936 : ℝ) ≤ Real.cos (25 / 80) ∧ Real.cos (25 / 80) ≤ (0.9515679504 : ℝ) := by
  have b0 := cs_base (25 / 320) (0.9969482421 : ℝ) (0.9969497942 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (25 / 160) (25 / 320) (0.9969482421 : ℝ) (0.9969497942 : ℝ) (0.9878115948 : ℝ) (0.9878177844 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (25 / 80) (25 / 160) (0.9878115948 : ℝ) (0.9878177844 : ℝ) (0.9515434936 : ℝ) (0.9515679504 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  exact b2

/-- 0.9476221555 ≤ Real.cos (26 / 80) ≤ 0.9476507297. This entry of the cosine table `cosT_m` at the grid point `26/80` is obtained by two half-angle steps: `cs_base` bounds `cos (26/320)`, and `cs_step` doubles the argument twice, via `26/160`, to `26/80`. -/
theorem cosT_26 : (0.9476221555 : ℝ) ≤ Real.cos (26 / 80) ∧ Real.cos (26 / 80) ≤ (0.9476507297 : ℝ) := by
  have b0 := cs_base (26 / 320) (0.9966992187 : ℝ) (0.9967010344 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (26 / 160) (26 / 320) (0.9966992187 : ℝ) (0.9967010344 : ℝ) (0.9868186651 : ℝ) (0.986825904 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (26 / 80) (26 / 160) (0.9868186651 : ℝ) (0.986825904 : ℝ) (0.9476221555 : ℝ) (0.9476507297 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  exact b2

/-- 0.9393343878 ≤ Real.cos (28 / 80) ≤ 0.9393727176. This entry of the cosine table `cosT_m` at the grid point `28/80` is obtained by two half-angle steps: `cs_base` bounds `cos (28/320)`, and `cs_step` doubles the argument twice, via `28/160`, to `28/80`. -/
theorem cosT_28 : (0.9393343878 : ℝ) ≤ Real.cos (28 / 80) ∧ Real.cos (28 / 80) ≤ (0.9393727176 : ℝ) := by
  have b0 := cs_base (28 / 320) (0.996171875 : ℝ) (0.9961743171 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (28 / 160) (28 / 320) (0.996171875 : ℝ) (0.9961743171 : ℝ) (0.984716809 : ℝ) (0.9847265401 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (28 / 80) (28 / 160) (0.984716809 : ℝ) (0.9847265401 : ℝ) (0.9393343878 : ℝ) (0.9393727176 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  exact b2

/-- 0.9349691753 ≤ Real.cos (29 / 80) ≤ 0.9350132193. This entry of the cosine table `cosT_m` at the grid point `29/80` is obtained by two half-angle steps: `cs_base` bounds `cos (29/320)`, and `cs_step` doubles the argument twice, via `29/160`, to `29/80`. -/
theorem cosT_29 : (0.9349691753 : ℝ) ≤ Real.cos (29 / 80) ∧ Real.cos (29 / 80) ≤ (0.9350132193 : ℝ) := by
  have b0 := cs_base (29 / 320) (0.9958935546 : ℝ) (0.9958963647 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (29 / 160) (29 / 320) (0.9958935546 : ℝ) (0.9958963647 : ℝ) (0.9836079441 : ℝ) (0.9836191385 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (29 / 80) (29 / 160) (0.9836079441 : ℝ) (0.9836191385 : ℝ) (0.9349691753 : ℝ) (0.9350132193 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  exact b2

/-- 0.9304572626 ≤ Real.cos (30 / 80) ≤ 0.930507629. This entry of the cosine table `cosT_m` at the grid point `30/80` is obtained by two half-angle steps: `cs_base` bounds `cos (30/320)`, and `cs_step` doubles the argument twice, via `30/160`, to `30/80`. -/
theorem cosT_30 : (0.9304572626 : ℝ) ≤ Real.cos (30 / 80) ∧ Real.cos (30 / 80) ≤ (0.930507629 : ℝ) := by
  have b0 := cs_base (30 / 320) (0.9956054687 : ℝ) (0.9956086869 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (30 / 160) (30 / 320) (0.9956054687 : ℝ) (0.9956086869 : ℝ) (0.9824604986 : ℝ) (0.9824733149 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (30 / 80) (30 / 160) (0.9824604986 : ℝ) (0.9824733149 : ℝ) (0.9304572626 : ℝ) (0.930507629 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  exact b2

/-- 0.9257993095 ≤ Real.cos (31 / 80) ≤ 0.9258566478. This entry of the cosine table `cosT_m` at the grid point `31/80` is obtained by two half-angle steps: `cs_base` bounds `cos (31/320)`, and `cs_step` doubles the argument twice, via `31/160`, to `31/80`. -/
theorem cosT_31 : (0.9257993095 : ℝ) ≤ Real.cos (31 / 80) ∧ Real.cos (31 / 80) ≤ (0.9258566478 : ℝ) := by
  have b0 := cs_base (31 / 320) (0.9953076171 : ℝ) (0.9953112863 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (31 / 160) (31 / 320) (0.9953076171 : ℝ) (0.9953112863 : ℝ) (0.9812745053 : ℝ) (0.9812891133 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (31 / 80) (31 / 160) (0.9812745053 : ℝ) (0.9812891133 : ℝ) (0.9257993095 : ℝ) (0.9258566478 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  exact b2

/-- 0.9110181112 ≤ Real.cos (34 / 80) ≤ 0.9110387382. This entry of the cosine table `cosT_m` at the grid point `34/80` is obtained by three half-angle steps: `cs_base` bounds `cos (34/640)`, and `cs_step` doubles the argument three times, via `34/320` and `34/160`, to `34/80`. -/
theorem cosT_34 : (0.9110181112 : ℝ) ≤ Real.cos (34 / 80) ∧ Real.cos (34 / 80) ≤ (0.9110387382 : ℝ) := by
  have b0 := cs_base (34 / 640) (0.9985888671 : ℝ) (0.9985891991 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (34 / 320) (34 / 640) (0.9985888671 : ℝ) (0.9985891991 : ℝ) (0.9943594509 : ℝ) (0.9943607772 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (34 / 160) (34 / 320) (0.9943594509 : ℝ) (0.9943607772 : ℝ) (0.9775014351 : ℝ) (0.9775067105 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (34 / 80) (34 / 160) (0.9775014351 : ℝ) (0.9775067105 : ℝ) (0.9110181112 : ℝ) (0.9110387382 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.9057905714 ≤ Real.cos (35 / 80) ≤ 0.9058136891. This entry of the cosine table `cosT_m` at the grid point `35/80` is obtained by three half-angle steps: `cs_base` bounds `cos (35/640)`, and `cs_step` doubles the argument three times, via `35/320` and `35/160`, to `35/80`. -/
theorem cosT_35 : (0.9057905714 : ℝ) ≤ Real.cos (35 / 80) ∧ Real.cos (35 / 80) ≤ (0.9058136891 : ℝ) := by
  have b0 := cs_base (35 / 640) (0.9985046386 : ℝ) (0.9985050114 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (35 / 320) (35 / 640) (0.9985046386 : ℝ) (0.9985050114 : ℝ) (0.9940230266 : ℝ) (0.9940245156 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (35 / 160) (35 / 320) (0.9940230266 : ℝ) (0.9940245156 : ℝ) (0.9761635548 : ℝ) (0.9761694753 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (35 / 80) (35 / 160) (0.9761635548 : ℝ) (0.9761694753 : ℝ) (0.9057905714 : ℝ) (0.9058136891 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.9004212826 ≤ Real.cos (36 / 80) ≤ 0.9004471076. This entry of the cosine table `cosT_m` at the grid point `36/80` is obtained by three half-angle steps: `cs_base` bounds `cos (36/640)`, and `cs_step` doubles the argument three times, via `36/320` and `36/160`, to `36/80`. -/
theorem cosT_36 : (0.9004212826 : ℝ) ≤ Real.cos (36 / 80) ∧ Real.cos (36 / 80) ≤ (0.9004471076 : ℝ) := by
  have b0 := cs_base (36 / 640) (0.9984179687 : ℝ) (0.9984183859 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (36 / 320) (36 / 640) (0.9984179687 : ℝ) (0.9984183859 : ℝ) (0.9936768804 : ℝ) (0.9936785467 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (36 / 160) (36 / 320) (0.9936768804 : ℝ) (0.9936785467 : ℝ) (0.9747874852 : ℝ) (0.9747941084 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (36 / 80) (36 / 160) (0.9747874852 : ℝ) (0.9747941084 : ℝ) (0.9004212826 : ℝ) (0.9004471076 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.894911075 ≤ Real.cos (37 / 80) ≤ 0.8949398345. This entry of the cosine table `cosT_m` at the grid point `37/80` is obtained by three half-angle steps: `cs_base` bounds `cos (37/640)`, and `cs_step` doubles the argument three times, via `37/320` and `37/160`, to `37/80`. -/
theorem cosT_37 : (0.894911075 : ℝ) ≤ Real.cos (37 / 80) ∧ Real.cos (37 / 80) ≤ (0.8949398345 : ℝ) := by
  have b0 := cs_base (37 / 640) (0.9983288574 : ℝ) (0.9983293229 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (37 / 320) (37 / 640) (0.9983288574 : ℝ) (0.9983293229 : ℝ) (0.993321015 : ℝ) (0.993322874 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (37 / 160) (37 / 320) (0.993321015 : ℝ) (0.993322874 : ℝ) (0.9733732776 : ℝ) (0.9733806641 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (37 / 80) (37 / 160) (0.9733732776 : ℝ) (0.9733806641 : ℝ) (0.894911075 : ℝ) (0.8949398345 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.8892607897 ≤ Real.cos (38 / 80) ≤ 0.8892927241. This entry of the cosine table `cosT_m` at the grid point `38/80` is obtained by three half-angle steps: `cs_base` bounds `cos (38/640)`, and `cs_step` doubles the argument three times, via `38/320` and `38/160`, to `38/80`. -/
theorem cosT_38 : (0.8892607897 : ℝ) ≤ Real.cos (38 / 80) ∧ Real.cos (38 / 80) ≤ (0.8892927241 : ℝ) := by
  have b0 := cs_base (38 / 640) (0.9982373046 : ℝ) (0.9982378225 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (38 / 320) (38 / 640) (0.9982373046 : ℝ) (0.9982378225 : ℝ) (0.9929554325 : ℝ) (0.9929575006 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (38 / 160) (38 / 320) (0.9929554325 : ℝ) (0.9929575006 : ℝ) (0.9719209818 : ℝ) (0.971929196 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (38 / 80) (38 / 160) (0.9719209818 : ℝ) (0.971929196 : ℝ) (0.8892607897 : ℝ) (0.8892927241 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.8775435245 ≤ Real.cos (40 / 80) ≤ 0.8775825693. This entry of the cosine table `cosT_m` at the grid point `40/80` is obtained by three half-angle steps: `cs_base` bounds `cos (40/640)`, and `cs_step` doubles the argument three times, via `40/320` and `40/160`, to `40/80`. -/
theorem cosT_40 : (0.8775435245 : ℝ) ≤ Real.cos (40 / 80) ∧ Real.cos (40 / 80) ≤ (0.8775825693 : ℝ) := by
  have b0 := cs_base (40 / 640) (0.998046875 : ℝ) (0.9980475108 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (40 / 320) (40 / 640) (0.998046875 : ℝ) (0.9980475108 : ℝ) (0.9921951293 : ℝ) (0.9921976677 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (40 / 160) (40 / 320) (0.9921951293 : ℝ) (0.9921976677 : ℝ) (0.9689023492 : ℝ) (0.9689124236 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (40 / 80) (40 / 160) (0.9689023492 : ℝ) (0.9689124236 : ℝ) (0.8775435245 : ℝ) (0.8775825693 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.8652766901 ≤ Real.cos (42 / 80) ≤ 0.8653239507. This entry of the cosine table `cosT_m` at the grid point `42/80` is obtained by three half-angle steps: `cs_base` bounds `cos (42/640)`, and `cs_step` doubles the argument three times, via `42/320` and `42/160`, to `42/80`. -/
theorem cosT_42 : (0.8652766901 : ℝ) ≤ Real.cos (42 / 80) ∧ Real.cos (42 / 80) ≤ (0.8653239507 : ℝ) := by
  have b0 := cs_base (42 / 640) (0.9978466796 : ℝ) (0.9978474525 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (42 / 320) (42 / 640) (0.9978466796 : ℝ) (0.9978474525 : ℝ) (0.9913959919 : ℝ) (0.991399077 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (42 / 160) (42 / 320) (0.9913959919 : ℝ) (0.991399077 : ℝ) (0.9657320255 : ℝ) (0.9657442598 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (42 / 80) (42 / 160) (0.9657320255 : ℝ) (0.9657442598 : ℝ) (0.8652766901 : ℝ) (0.8653239507 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.8589395455 ≤ Real.cos (43 / 80) ≤ 0.8589913489. This entry of the cosine table `cosT_m` at the grid point `43/80` is obtained by three half-angle steps: `cs_base` bounds `cos (43/640)`, and `cs_step` doubles the argument three times, via `43/320` and `43/160`, to `43/80`. -/
theorem cosT_43 : (0.8589395455 : ℝ) ≤ Real.cos (43 / 80) ∧ Real.cos (43 / 80) ≤ (0.8589913489 : ℝ) := by
  have b0 := cs_base (43 / 640) (0.9977429199 : ℝ) (0.997743769 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (43 / 320) (43 / 640) (0.9977429199 : ℝ) (0.997743769 : ℝ) (0.9909818684 : ℝ) (0.9909852572 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (43 / 160) (43 / 320) (0.9909818684 : ℝ) (0.9909852572 : ℝ) (0.9640901269 : ℝ) (0.96410356 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (43 / 80) (43 / 160) (0.9640901269 : ℝ) (0.96410356 : ℝ) (0.8589395455 : ℝ) (0.8589913489 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.8458626599 ≤ Real.cos (45 / 80) ≤ 0.8459245061. This entry of the cosine table `cosT_m` at the grid point `45/80` is obtained by three half-angle steps: `cs_base` bounds `cos (45/640)`, and `cs_step` doubles the argument three times, via `45/320` and `45/160`, to `45/80`. -/
theorem cosT_45 : (0.8458626599 : ℝ) ≤ Real.cos (45 / 80) ∧ Real.cos (45 / 80) ≤ (0.8459245061 : ℝ) := by
  have b0 := cs_base (45 / 640) (0.9975280761 : ℝ) (0.9975290945 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (45 / 320) (45 / 640) (0.9975280761 : ℝ) (0.9975290945 : ℝ) (0.9901245252 : ℝ) (0.9901285888 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (45 / 160) (45 / 320) (0.9901245252 : ℝ) (0.9901285888 : ℝ) (0.9606931508 : ℝ) (0.9607092448 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (45 / 80) (45 / 160) (0.9606931508 : ℝ) (0.9607092448 : ℝ) (0.8458626599 : ℝ) (0.8459245061 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.8181272101 ≤ Real.cos (49 / 80) ≤ 0.8182133008. This entry of the cosine table `cosT_m` at the grid point `49/80` is obtained by three half-angle steps: `cs_base` bounds `cos (49/640)`, and `cs_step` doubles the argument three times, via `49/320` and `49/160`, to `49/80`. -/
theorem cosT_49 : (0.8181272101 : ℝ) ≤ Real.cos (49 / 80) ∧ Real.cos (49 / 80) ≤ (0.8182133008 : ℝ) := by
  have b0 := cs_base (49 / 640) (0.9970690917 : ℝ) (0.9970705234 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (49 / 320) (49 / 640) (0.9970690917 : ℝ) (0.9970705234 : ℝ) (0.9882935472 : ℝ) (0.9882992573 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (49 / 160) (49 / 320) (0.9882935472 : ℝ) (0.9882992573 : ℝ) (0.9534482708 : ℝ) (0.953470844 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (49 / 80) (49 / 160) (0.9534482708 : ℝ) (0.953470844 : ℝ) (0.8181272101 : ℝ) (0.8182133008 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.7959754991 ≤ Real.cos (52 / 80) ≤ 0.7960838111. This entry of the cosine table `cosT_m` at the grid point `52/80` is obtained by three half-angle steps: `cs_base` bounds `cos (52/640)`, and `cs_step` doubles the argument three times, via `52/320` and `52/160`, to `52/80`. -/
theorem cosT_52 : (0.7959754991 : ℝ) ≤ Real.cos (52 / 80) ∧ Real.cos (52 / 80) ≤ (0.7960838111 : ℝ) := by
  have b0 := cs_base (52 / 640) (0.9966992187 : ℝ) (0.9967010344 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (52 / 320) (52 / 640) (0.9966992187 : ℝ) (0.9967010344 : ℝ) (0.9868186651 : ℝ) (0.986825904 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (52 / 160) (52 / 320) (0.9868186651 : ℝ) (0.986825904 : ℝ) (0.9476221555 : ℝ) (0.9476507297 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (52 / 80) (52 / 160) (0.9476221555 : ℝ) (0.9476507297 : ℝ) (0.7959754991 : ℝ) (0.7960838111 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.7805817079 ≤ Real.cos (54 / 80) ≤ 0.7807069679. This entry of the cosine table `cosT_m` at the grid point `54/80` is obtained by three half-angle steps: `cs_base` bounds `cos (54/640)`, and `cs_step` doubles the argument three times, via `54/320` and `54/160`, to `54/80`. -/
theorem cosT_54 : (0.7805817079 : ℝ) ≤ Real.cos (54 / 80) ∧ Real.cos (54 / 80) ≤ (0.7807069679 : ℝ) := by
  have b0 := cs_base (54 / 640) (0.9964404296 : ℝ) (0.9964425412 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (54 / 320) (54 / 640) (0.9964404296 : ℝ) (0.9964425412 : ℝ) (0.9857870594 : ℝ) (0.9857954759 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (54 / 160) (54 / 320) (0.9857870594 : ℝ) (0.9857954759 : ℝ) (0.9435522529 : ℝ) (0.9435854407 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (54 / 80) (54 / 160) (0.9435522529 : ℝ) (0.9435854407 : ℝ) (0.7805817079 : ℝ) (0.7807069679 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.7727005573 ≤ Real.cos (55 / 80) ≤ 0.7728349608. This entry of the cosine table `cosT_m` at the grid point `55/80` is obtained by three half-angle steps: `cs_base` bounds `cos (55/640)`, and `cs_step` doubles the argument three times, via `55/320` and `55/160`, to `55/80`. -/
theorem cosT_55 : (0.7727005573 : ℝ) ≤ Real.cos (55 / 80) ∧ Real.cos (55 / 80) ≤ (0.7728349608 : ℝ) := by
  have b0 := cs_base (55 / 640) (0.996307373 : ℝ) (0.9963096453 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (55 / 320) (55 / 640) (0.996307373 : ℝ) (0.9963096453 : ℝ) (0.9852567629 : ℝ) (0.9852658187 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (55 / 160) (55 / 320) (0.9852567629 : ℝ) (0.9852658187 : ℝ) (0.9414617776 : ℝ) (0.941497467 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (55 / 80) (55 / 160) (0.9414617776 : ℝ) (0.941497467 : ℝ) (0.7727005573 : ℝ) (0.7728349608 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.7646981842 ≤ Real.cos (56 / 80) ≤ 0.7648422052. This entry of the cosine table `cosT_m` at the grid point `56/80` is obtained by three half-angle steps: `cs_base` bounds `cos (56/640)`, and `cs_step` doubles the argument three times, via `56/320` and `56/160`, to `56/80`. -/
theorem cosT_56 : (0.7646981842 : ℝ) ≤ Real.cos (56 / 80) ∧ Real.cos (56 / 80) ≤ (0.7648422052 : ℝ) := by
  have b0 := cs_base (56 / 640) (0.996171875 : ℝ) (0.9961743171 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (56 / 320) (56 / 640) (0.996171875 : ℝ) (0.9961743171 : ℝ) (0.984716809 : ℝ) (0.9847265401 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (56 / 160) (56 / 320) (0.984716809 : ℝ) (0.9847265401 : ℝ) (0.9393343878 : ℝ) (0.9393727176 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (56 / 80) (56 / 160) (0.9393343878 : ℝ) (0.9393727176 : ℝ) (0.7646981842 : ℝ) (0.7648422052 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.7399761637 ≤ Real.cos (59 / 80) ≤ 0.7401519907. This entry of the cosine table `cosT_m` at the grid point `59/80` is obtained by three half-angle steps: `cs_base` bounds `cos (59/640)`, and `cs_step` doubles the argument three times, via `59/320` and `59/160`, to `59/80`. -/
theorem cosT_59 : (0.7399761637 : ℝ) ≤ Real.cos (59 / 80) ∧ Real.cos (59 / 80) ≤ (0.7401519907 : ℝ) := by
  have b0 := cs_base (59 / 640) (0.9957507324 : ℝ) (0.9957537413 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (59 / 320) (59 / 640) (0.9957507324 : ℝ) (0.9957537413 : ℝ) (0.9830390421 : ℝ) (0.9830510267 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (59 / 160) (59 / 320) (0.9830390421 : ℝ) (0.9830510267 : ℝ) (0.9327315165 : ℝ) (0.9327786422 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (59 / 80) (59 / 160) (0.9327315165 : ℝ) (0.9327786422 : ℝ) (0.7399761637 : ℝ) (0.7401519907 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.731501435 ≤ Real.cos (60 / 80) ≤ 0.7316888953. This entry of the cosine table `cosT_m` at the grid point `60/80` is obtained by three half-angle steps: `cs_base` bounds `cos (60/640)`, and `cs_step` doubles the argument three times, via `60/320` and `60/160`, to `60/80`. -/
theorem cosT_60 : (0.731501435 : ℝ) ≤ Real.cos (60 / 80) ∧ Real.cos (60 / 80) ≤ (0.7316888953 : ℝ) := by
  have b0 := cs_base (60 / 640) (0.9956054687 : ℝ) (0.9956086869 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (60 / 320) (60 / 640) (0.9956054687 : ℝ) (0.9956086869 : ℝ) (0.9824604986 : ℝ) (0.9824733149 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (60 / 160) (60 / 320) (0.9824604986 : ℝ) (0.9824733149 : ℝ) (0.9304572626 : ℝ) (0.930507629 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (60 / 80) (60 / 160) (0.9304572626 : ℝ) (0.930507629 : ℝ) (0.731501435 : ℝ) (0.7316888953 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.7229118449 ≤ Real.cos (61 / 80) ≤ 0.7231114684. This entry of the cosine table `cosT_m` at the grid point `61/80` is obtained by three half-angle steps: `cs_base` bounds `cos (61/640)`, and `cs_step` doubles the argument three times, via `61/320` and `61/160`, to `61/80`. -/
theorem cosT_61 : (0.7229118449 : ℝ) ≤ Real.cos (61 / 80) ∧ Real.cos (61 / 80) ≤ (0.7231114684 : ℝ) := by
  have b0 := cs_base (61 / 640) (0.9954577636 : ℝ) (0.9954612017 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (61 / 320) (61 / 640) (0.9954577636 : ℝ) (0.9954612017 : ℝ) (0.9818723182 : ℝ) (0.9818860082 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (61 / 160) (61 / 320) (0.9818723182 : ℝ) (0.9818860082 : ℝ) (0.9281464984 : ℝ) (0.9282002662 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (61 / 80) (61 / 160) (0.9281464984 : ℝ) (0.9282002662 : ℝ) (0.7229118449 : ℝ) (0.7231114684 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.7053934114 ≤ Real.cos (63 / 80) ≤ 0.7056190264. This entry of the cosine table `cosT_m` at the grid point `63/80` is obtained by three half-angle steps: `cs_base` bounds `cos (63/640)`, and `cs_step` doubles the argument three times, via `63/320` and `63/160`, to `63/80`. -/
theorem cosT_63 : (0.7053934114 : ℝ) ≤ Real.cos (63 / 80) ∧ Real.cos (63 / 80) ≤ (0.7056190264 : ℝ) := by
  have b0 := cs_base (63 / 640) (0.9951550292 : ℝ) (0.9951589408 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (63 / 320) (63 / 640) (0.9951550292 : ℝ) (0.9951589408 : ℝ) (0.9806670642 : ℝ) (0.980682635 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (63 / 160) (63 / 320) (0.9806670642 : ℝ) (0.980682635 : ℝ) (0.9234157816 : ℝ) (0.9234768612 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (63 / 80) (63 / 160) (0.9234157816 : ℝ) (0.9234768612 : ℝ) (0.7053934114 : ℝ) (0.7056190264 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  exact b3

/-- 0.6599079978 ≤ Real.cos (68 / 80) ≤ 0.6599831651. This entry of the cosine table `cosT_m` at the grid point `68/80` is obtained by four half-angle steps: `cs_base` bounds `cos (68/1280)`, and `cs_step` doubles the argument four times, via `68/640`, `68/320` and `68/160`, to `68/80`. -/
theorem cosT_68 : (0.6599079978 : ℝ) ≤ Real.cos (68 / 80) ∧ Real.cos (68 / 80) ≤ (0.6599831651 : ℝ) := by
  have b0 := cs_base (68 / 1280) (0.9985888671 : ℝ) (0.9985891991 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (68 / 640) (68 / 1280) (0.9985888671 : ℝ) (0.9985891991 : ℝ) (0.9943594509 : ℝ) (0.9943607772 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (68 / 320) (68 / 640) (0.9943594509 : ℝ) (0.9943607772 : ℝ) (0.9775014351 : ℝ) (0.9775067105 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (68 / 160) (68 / 320) (0.9775014351 : ℝ) (0.9775067105 : ℝ) (0.9110181112 : ℝ) (0.9110387382 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (68 / 80) (68 / 160) (0.9110181112 : ℝ) (0.9110387382 : ℝ) (0.6599079978 : ℝ) (0.6599831651 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_69 : (0.6504614765 : ℝ) ≤ Real.cos (69 / 80) ∧ Real.cos (69 / 80) ≤ (0.6505408497 : ℝ) := by
  have b0 := cs_base (69 / 1280) (0.9985470581 : ℝ) (0.99854741 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (69 / 640) (69 / 1280) (0.9985470581 : ℝ) (0.99854741 : ℝ) (0.9941924544 : ℝ) (0.9941938601 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (69 / 320) (69 / 640) (0.9941924544 : ℝ) (0.9941938601 : ℝ) (0.9768372727 : ℝ) (0.976842863 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (69 / 160) (69 / 320) (0.9768372727 : ℝ) (0.976842863 : ℝ) (0.9084221146 : ℝ) (0.908443958 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (69 / 80) (69 / 160) (0.9084221146 : ℝ) (0.908443958 : ℝ) (0.6504614765 : ℝ) (0.6505408497 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_70 : (0.6409131184 : ℝ) ≤ Real.cos (70 / 80) ∧ Real.cos (70 / 80) ≤ (0.6409968788 : ℝ) := by
  have b0 := cs_base (70 / 1280) (0.9985046386 : ℝ) (0.9985050114 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (70 / 640) (70 / 1280) (0.9985046386 : ℝ) (0.9985050114 : ℝ) (0.9940230266 : ℝ) (0.9940245156 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (70 / 320) (70 / 640) (0.9940230266 : ℝ) (0.9940245156 : ℝ) (0.9761635548 : ℝ) (0.9761694753 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (70 / 160) (70 / 320) (0.9761635548 : ℝ) (0.9761694753 : ℝ) (0.9057905714 : ℝ) (0.9058136891 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (70 / 80) (70 / 160) (0.9057905714 : ℝ) (0.9058136891 : ℝ) (0.6409131184 : ℝ) (0.6409968788 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_71 : (0.631264443 : ℝ) ≤ Real.cos (71 / 80) ∧ Real.cos (71 / 80) ≤ (0.6313527658 : ℝ) := by
  have b0 := cs_base (71 / 1280) (0.9984616088 : ℝ) (0.9984620034 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (71 / 640) (71 / 1280) (0.9984616088 : ℝ) (0.9984620034 : ℝ) (0.9938511684 : ℝ) (0.9938527445 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (71 / 320) (71 / 640) (0.9938511684 : ℝ) (0.9938527445 : ℝ) (0.9754802898 : ℝ) (0.9754865556 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (71 / 160) (71 / 320) (0.9754802898 : ℝ) (0.9754865556 : ℝ) (0.9031235915 : ℝ) (0.9031480404 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (71 / 80) (71 / 160) (0.9031235915 : ℝ) (0.9031480404 : ℝ) (0.631264443 : ℝ) (0.6313527658 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_74 : (0.6017316643 : ℝ) ≤ Real.cos (74 / 80) ∧ Real.cos (74 / 80) ≤ (0.6018346148 : ℝ) := by
  have b0 := cs_base (74 / 1280) (0.9983288574 : ℝ) (0.9983293229 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (74 / 640) (74 / 1280) (0.9983288574 : ℝ) (0.9983293229 : ℝ) (0.993321015 : ℝ) (0.993322874 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (74 / 320) (74 / 640) (0.993321015 : ℝ) (0.993322874 : ℝ) (0.9733732776 : ℝ) (0.9733806641 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (74 / 160) (74 / 320) (0.9733732776 : ℝ) (0.9733806641 : ℝ) (0.894911075 : ℝ) (0.8949398345 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (74 / 80) (74 / 160) (0.894911075 : ℝ) (0.8949398345 : ℝ) (0.6017316643 : ℝ) (0.6018346148 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_75 : (0.5916969154 : ℝ) ≤ Real.cos (75 / 80) ∧ Real.cos (75 / 80) ≤ (0.5918050995 : ℝ) := by
  have b0 := cs_base (75 / 1280) (0.9982833862 : ℝ) (0.9982838774 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (75 / 640) (75 / 1280) (0.9982833862 : ℝ) (0.9982838774 : ℝ) (0.9931394383 : ℝ) (0.9931413998 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (75 / 320) (75 / 640) (0.9931394383 : ℝ) (0.9931413998 : ℝ) (0.9726518878 : ℝ) (0.97265968 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (75 / 160) (75 / 320) (0.9726518878 : ℝ) (0.97265968 : ℝ) (0.8921033896 : ℝ) (0.8921337062 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (75 / 80) (75 / 160) (0.8921033896 : ℝ) (0.8921337062 : ℝ) (0.5916969154 : ℝ) (0.5918050995 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_77 : (0.5713510423 : ℝ) ≤ Real.cos (77 / 80) ∧ Real.cos (77 / 80) ≤ (0.5714702281 : ℝ) := by
  have b0 := cs_base (77 / 1280) (0.9981906127 : ℝ) (0.9981911584 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (77 / 640) (77 / 1280) (0.9981906127 : ℝ) (0.9981911584 : ℝ) (0.9927689985 : ℝ) (0.9927711775 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (77 / 320) (77 / 640) (0.9927689985 : ℝ) (0.9927711775 : ℝ) (0.9711805687 : ℝ) (0.9711892218 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (77 / 160) (77 / 320) (0.9711805687 : ℝ) (0.9711892218 : ℝ) (0.886383394 : ℝ) (0.8864170091 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (77 / 80) (77 / 160) (0.886383394 : ℝ) (0.8864170091 : ℝ) (0.5713510423 : ℝ) (0.5714702281 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_78 : (0.561043115 : ℝ) ≤ Real.cos (78 / 80) ∧ Real.cos (78 / 80) ≤ (0.5611680747 : ℝ) := by
  have b0 := cs_base (78 / 1280) (0.9981433105 : ℝ) (0.9981438851 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (78 / 640) (78 / 1280) (0.9981433105 : ℝ) (0.9981438851 : ℝ) (0.9925801365 : ℝ) (0.9925824308 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (78 / 320) (78 / 640) (0.9925801365 : ℝ) (0.9925824308 : ℝ) (0.9704306547 : ℝ) (0.9704397639 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (78 / 160) (78 / 320) (0.9704306547 : ℝ) (0.9704397639 : ℝ) (0.8834713111 : ℝ) (0.8835066708 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (78 / 80) (78 / 160) (0.8834713111 : ℝ) (0.8835066708 : ℝ) (0.561043115 : ℝ) (0.5611680747 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_84 : (0.4974075008 : ℝ) ≤ Real.cos (84 / 80) ∧ Real.cos (84 / 80) ≤ (0.4975710794 : ℝ) := by
  have b0 := cs_base (84 / 1280) (0.9978466796 : ℝ) (0.9978474525 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (84 / 640) (84 / 1280) (0.9978466796 : ℝ) (0.9978474525 : ℝ) (0.9913959919 : ℝ) (0.991399077 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (84 / 320) (84 / 640) (0.9913959919 : ℝ) (0.991399077 : ℝ) (0.9657320255 : ℝ) (0.9657442598 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (84 / 160) (84 / 320) (0.9657320255 : ℝ) (0.9657442598 : ℝ) (0.8652766901 : ℝ) (0.8653239507 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (84 / 80) (84 / 160) (0.8652766901 : ℝ) (0.8653239507 : ℝ) (0.4974075008 : ℝ) (0.4975710794 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_101 : (0.3031233977 : ℝ) ≤ Real.cos (101 / 80) ∧ Real.cos (101 / 80) ≤ (0.3034357611 : ℝ) := by
  have b0 := cs_base (101 / 1280) (0.9968869018 : ℝ) (0.9968885169 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (101 / 640) (101 / 1280) (0.9968869018 : ℝ) (0.9968885169 : ℝ) (0.9875669899 : ℝ) (0.9875734303 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (101 / 320) (101 / 640) (0.9875669899 : ℝ) (0.9875734303 : ℝ) (0.950577119 : ℝ) (0.9506025605 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (101 / 160) (101 / 320) (0.950577119 : ℝ) (0.9506025605 : ℝ) (0.8071937183 : ℝ) (0.8072904561 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (101 / 80) (101 / 160) (0.8071937183 : ℝ) (0.8072904561 : ℝ) (0.3031233977 : ℝ) (0.3034357611 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_103 : (0.2791883021 : ℝ) ≤ Real.cos (103 / 80) ∧ Real.cos (103 / 80) ≤ (0.2795221413 : ℝ) := by
  have b0 := cs_base (103 / 1280) (0.9967623901 : ℝ) (0.996764137 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (103 / 640) (103 / 1280) (0.9967623901 : ℝ) (0.996764137 : ℝ) (0.9870705246 : ℝ) (0.9870774897 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (103 / 320) (103 / 640) (0.9870705246 : ℝ) (0.9870774897 : ℝ) (0.948616441 : ℝ) (0.9486439414 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (103 / 160) (103 / 320) (0.948616441 : ℝ) (0.9486439414 : ℝ) (0.7997463042 : ℝ) (0.7998506552 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (103 / 80) (103 / 160) (0.7997463042 : ℝ) (0.7998506552 : ℝ) (0.2791883021 : ℝ) (0.2795221413 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_109 : (0.2063902148 : ℝ) ≤ Real.cos (109 / 80) ∧ Real.cos (109 / 80) ≤ (0.2067933957 : ℝ) := by
  have b0 := cs_base (109 / 1280) (0.9963742065 : ℝ) (0.9963763973 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (109 / 640) (109 / 1280) (0.9963742065 : ℝ) (0.9963763973 : ℝ) (0.9855231187 : ℝ) (0.9855318502 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (109 / 320) (109 / 640) (0.9855231187 : ℝ) (0.9855318502 : ℝ) (0.9425116349 : ℝ) (0.9425460556 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (109 / 160) (109 / 320) (0.9425116349 : ℝ) (0.9425460556 : ℝ) (0.7766563638 : ℝ) (0.7767861339 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (109 / 80) (109 / 160) (0.7766563638 : ℝ) (0.7767861339 : ℝ) (0.2063902148 : ℝ) (0.2067933957 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_111 : (0.1818437891 : ℝ) ≤ Real.cos (111 / 80) ∧ Real.cos (111 / 80) ≤ (0.1822717119 : ℝ) := by
  have b0 := cs_base (111 / 1280) (0.9962399291 : ℝ) (0.9962422852 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (111 / 640) (111 / 1280) (0.9962399291 : ℝ) (0.9962422852 : ℝ) (0.9849879926 : ℝ) (0.9849973817 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (111 / 320) (111 / 640) (0.9849879926 : ℝ) (0.9849973817 : ℝ) (0.9404026911 : ℝ) (0.940439684 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (111 / 160) (111 / 320) (0.9404026911 : ℝ) (0.940439684 : ℝ) (0.7687144428 : ℝ) (0.7688535985 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (111 / 80) (111 / 160) (0.7687144428 : ℝ) (0.7688535985 : ℝ) (0.1818437891 : ℝ) (0.1822717119 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_113 : (0.1571826883 : ℝ) ≤ Real.cos (113 / 80) ∧ Real.cos (113 / 80) ≤ (0.1576361191 : ℝ) := by
  have b0 := cs_base (113 / 1280) (0.9961032104 : ℝ) (0.9961057409 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (113 / 640) (113 / 1280) (0.9961032104 : ℝ) (0.9961057409 : ℝ) (0.9844432115 : ℝ) (0.9844532942 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (113 / 320) (113 / 640) (0.9844432115 : ℝ) (0.9844532942 : ℝ) (0.9382568733 : ℝ) (0.938296577 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (113 / 160) (113 / 320) (0.9382568733 : ℝ) (0.938296577 : ℝ) (0.7606519205 : ℝ) (0.7608009329 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (113 / 80) (113 / 160) (0.7606519205 : ℝ) (0.7608009329 : ℝ) (0.1571826883 : ℝ) (0.1576361191 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_114 : (0.1448139376 : ℝ) ≤ Real.cos (114 / 80) ∧ Real.cos (114 / 80) ≤ (0.145280416 : ℝ) := by
  have b0 := cs_base (114 / 1280) (0.9960339355 : ℝ) (0.9960365568 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (114 / 640) (114 / 1280) (0.9960339355 : ℝ) (0.9960365568 : ℝ) (0.9841672013 : ℝ) (0.984177645 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (114 / 320) (114 / 640) (0.9841672013 : ℝ) (0.984177645 : ℝ) (0.9371701602 : ℝ) (0.9372112739 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (114 / 160) (114 / 320) (0.9371701602 : ℝ) (0.9372112739 : ℝ) (0.7565758183 : ℝ) (0.7567299439 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (114 / 80) (114 / 160) (0.7565758183 : ℝ) (0.7567299439 : ℝ) (0.1448139376 : ℝ) (0.145280416 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_124 : (0.0201881997 : ℝ) ≤ Real.cos (124 / 80) ∧ Real.cos (124 / 80) ≤ (0.0207949151 : ℝ) := by
  have b0 := cs_base (124 / 1280) (0.9953076171 : ℝ) (0.9953112863 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (124 / 640) (124 / 1280) (0.9953076171 : ℝ) (0.9953112863 : ℝ) (0.9812745053 : ℝ) (0.9812891133 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (124 / 320) (124 / 640) (0.9812745053 : ℝ) (0.9812891133 : ℝ) (0.9257993095 : ℝ) (0.9258566478 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (124 / 160) (124 / 320) (0.9257993095 : ℝ) (0.9258566478 : ℝ) (0.7142087229 : ℝ) (0.7144210646 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (124 / 80) (124 / 160) (0.7142087229 : ℝ) (0.7144210646 : ℝ) (0.0201881997 : ℝ) (0.0207949151 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  exact b4

theorem cosT_131 : (-0.0668325473 : ℝ) ≤ Real.cos (131 / 80) ∧ Real.cos (131 / 80) ≤ (-0.0666541969 : ℝ) := by
  have b0 := cs_base (131 / 2560) (0.9986907196 : ℝ) (0.9986910053 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (131 / 1280) (131 / 2560) (0.9986907196 : ℝ) (0.9986910053 : ℝ) (0.9947663068 : ℝ) (0.9947674482 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (131 / 640) (131 / 1280) (0.9947663068 : ℝ) (0.9947674482 : ℝ) (0.9791200102 : ℝ) (0.979124552 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (131 / 320) (131 / 640) (0.9791200102 : ℝ) (0.979124552 : ℝ) (0.9173519887 : ℝ) (0.9173697767 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (131 / 160) (131 / 320) (0.9173519887 : ℝ) (0.9173697767 : ℝ) (0.6830693423 : ℝ) (0.6831346145 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  have b5 := cs_step (131 / 80) (131 / 160) (0.6830693423 : ℝ) (0.6831346145 : ℝ) (-0.0668325473 : ℝ) (-0.0666541969 : ℝ) (by norm_num) (by norm_num) b4.1 b4.2 (by norm_num) (by norm_num)
  exact b5

theorem cosT_143 : (-0.2152386131 : ℝ) ≤ Real.cos (143 / 80) ∧ Real.cos (143 / 80) ≤ (-0.2150115195 : ℝ) := by
  have b0 := cs_base (143 / 2560) (0.9984398651 : ℝ) (0.9984402708 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (143 / 1280) (143 / 2560) (0.9984398651 : ℝ) (0.9984402708 : ℝ) (0.9937643284 : ℝ) (0.9937659488 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (143 / 640) (143 / 1280) (0.9937643284 : ℝ) (0.9937659488 : ℝ) (0.9751350808 : ℝ) (0.975141522 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (143 / 320) (143 / 640) (0.9751350808 : ℝ) (0.975141522 : ℝ) (0.9017768516 : ℝ) (0.9018019759 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (143 / 160) (143 / 320) (0.9017768516 : ℝ) (0.9018019759 : ℝ) (0.6264029801 : ℝ) (0.6264936075 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  have b5 := cs_step (143 / 80) (143 / 160) (0.6264029801 : ℝ) (0.6264936075 : ℝ) (-0.2152386131 : ℝ) (-0.2150115195 : ℝ) (by norm_num) (by norm_num) b4.1 b4.2 (by norm_num) (by norm_num)
  exact b5

theorem cosT_149 : (-0.2878362326 : ℝ) ≤ Real.cos (149 / 80) ∧ Real.cos (149 / 80) ≤ (-0.2875843018 : ℝ) := by
  have b0 := cs_base (149 / 2560) (0.9983061981 : ℝ) (0.9983066763 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (149 / 1280) (149 / 2560) (0.9983061981 : ℝ) (0.9983066763 : ℝ) (0.9932305303 : ℝ) (0.9932324399 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (149 / 640) (149 / 1280) (0.9932305303 : ℝ) (0.9932324399 : ℝ) (0.9730137726 : ℝ) (0.9730213594 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (149 / 320) (149 / 640) (0.9730137726 : ℝ) (0.9730213594 : ℝ) (0.8935116033 : ℝ) (0.8935411317 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (149 / 160) (149 / 320) (0.8935116033 : ℝ) (0.8935411317 : ℝ) (0.5967259704 : ℝ) (0.5968315081 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  have b5 := cs_step (149 / 80) (149 / 160) (0.5967259704 : ℝ) (0.5968315081 : ℝ) (-0.2878362326 : ℝ) (-0.2875843018 : ℝ) (by norm_num) (by norm_num) b4.1 b4.2 (by norm_num) (by norm_num)
  exact b5

theorem cosT_151 : (-0.3116960093 : ℝ) ≤ Real.cos (151 / 80) ∧ Real.cos (151 / 80) ≤ (-0.3114358335 : ℝ) := by
  have b0 := cs_base (151 / 2560) (0.9982604217 : ℝ) (0.9982609261 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (151 / 1280) (151 / 2560) (0.9982604217 : ℝ) (0.9982609261 : ℝ) (0.993047739 : ℝ) (0.9930497532 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (151 / 640) (151 / 1280) (0.993047739 : ℝ) (0.9930497532 : ℝ) (0.9722876238 : ℝ) (0.9722956247 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (151 / 320) (151 / 640) (0.9722876238 : ℝ) (0.9722956247 : ℝ) (0.8906864467 : ℝ) (0.8907175637 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (151 / 160) (151 / 320) (0.8906864467 : ℝ) (0.8907175637 : ℝ) (0.5866446926 : ℝ) (0.5867555566 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  have b5 := cs_step (151 / 80) (151 / 160) (0.5866446926 : ℝ) (0.5867555566 : ℝ) (-0.3116960093 : ℝ) (-0.3114358335 : ℝ) (by norm_num) (by norm_num) b4.1 b4.2 (by norm_num) (by norm_num)
  exact b5

theorem cosT_154 : (-0.347115973 : ℝ) ≤ Real.cos (154 / 80) ∧ Real.cos (154 / 80) ≤ (-0.3468435567 : ℝ) := by
  have b0 := cs_base (154 / 2560) (0.9981906127 : ℝ) (0.9981911584 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := cs_step (154 / 1280) (154 / 2560) (0.9981906127 : ℝ) (0.9981911584 : ℝ) (0.9927689985 : ℝ) (0.9927711775 : ℝ) (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)
  have b2 := cs_step (154 / 640) (154 / 1280) (0.9927689985 : ℝ) (0.9927711775 : ℝ) (0.9711805687 : ℝ) (0.9711892218 : ℝ) (by norm_num) (by norm_num) b1.1 b1.2 (by norm_num) (by norm_num)
  have b3 := cs_step (154 / 320) (154 / 640) (0.9711805687 : ℝ) (0.9711892218 : ℝ) (0.886383394 : ℝ) (0.8864170091 : ℝ) (by norm_num) (by norm_num) b2.1 b2.2 (by norm_num) (by norm_num)
  have b4 := cs_step (154 / 160) (154 / 320) (0.886383394 : ℝ) (0.8864170091 : ℝ) (0.5713510423 : ℝ) (0.5714702281 : ℝ) (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)
  have b5 := cs_step (154 / 80) (154 / 160) (0.5713510423 : ℝ) (0.5714702281 : ℝ) (-0.347115973 : ℝ) (-0.3468435567 : ℝ) (by norm_num) (by norm_num) b4.1 b4.2 (by norm_num) (by norm_num)
  exact b5

/-- Certificate for `n = 4`: `y₁ = π - 84/80`. -/
theorem count_n4 (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / ((4 : ℕ) : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / ((4 : ℕ) : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even (4 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + (((4 : ℕ) : ℝ) / 2 - 1)) ∧
      (Odd (4 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + ((((4 : ℕ) : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hn : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [hn] at hh hR ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hRK_bounds 4 h R (by norm_num) hh hR
  have hhl : (0.9201509339 : ℝ) ≤ h := le_trans (by norm_num) b1
  have hhu : h ≤ (0.920151384 : ℝ) := le_trans b2 (by norm_num)
  have hRl : (1.3811387268 : ℝ) ≤ R := le_trans (by norm_num) b3
  have hRh : R ≤ (1.3811393194 : ℝ) := le_trans b4 (by norm_num)
  have hKl : (0.4537720913 : ℝ) ≤ K := by rw [hK]; nlinarith
  have hKu : K ≤ (0.4537729098 : ℝ) := by rw [hK]; nlinarith
  have h0 : 0 < h := by linarith
  have K0 : 0 < K := by linarith
  have R1 : 1 < R := by linarith
  have p1 := Real.pi_gt_d6
  refine ⟨Real.pi - (84 / 80 : ℝ), by linarith, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ0 hψ1
    split_ifs with hif
    · rcases le_or_gt ψ (30 / 80 : ℝ) with q0 | q0
      · exact absurd hif (c1_thr R K (1.3811393194 : ℝ) (0.4537720913 : ℝ) (30 / 80 : ℝ) (0.9304572626 : ℝ) ψ hRh hKl hψ0 q0 (by linarith) cosT_30.1 (by norm_num))
      rcases le_or_gt ψ (49 / 80 : ℝ) with q1 | q1
      · exact c1_cell h R K (0.9201509339 : ℝ) (1.3811393194 : ℝ) (0.4537720913 : ℝ) (84 / 80 : ℝ) (30 / 80 : ℝ) (49 / 80 : ℝ) (0.8181272101 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_49.1 q0.le q1 (by norm_num)
      rcases le_or_gt ψ (77 / 80 : ℝ) with q2 | q2
      · exact c1_cell h R K (0.9201509339 : ℝ) (1.3811393194 : ℝ) (0.4537720913 : ℝ) (84 / 80 : ℝ) (49 / 80 : ℝ) (77 / 80 : ℝ) (0.5713510423 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_77.1 q1.le q2 (by norm_num)
      · exact c1_cell h R K (0.9201509339 : ℝ) (1.3811393194 : ℝ) (0.4537720913 : ℝ) (84 / 80 : ℝ) (77 / 80 : ℝ) (Real.pi - (84 / 80 : ℝ)) (-0.4975710794 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) (by rw [Real.cos_pi_sub]; linarith [cosT_84.2]) q2.le hψ1 (by norm_num)
    · have hv0 : (3.141593 : ℝ) - (84 / 80 : ℝ) ≤ (0.9201509339 : ℝ) + (1.3811387268 : ℝ) := by norm_num
      exact c1_else h R (84 / 80 : ℝ) ψ hψ0 (by linarith)
  · exact c2_all h R K (0.920151384 : ℝ) (1.3811387268 : ℝ) (0.4537729098 : ℝ) (84 / 80 : ℝ) (-0.288939126 : ℝ) (1.1918590227 : ℝ) K0 hhu hRl hKu (by linarith) (le_trans (by norm_num) cosT_84.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro _ z hz1 hz2
    have cover : ∀ z, Real.pi - (84 / 80 : ℝ) ≤ z → z ≤ Real.pi - (0 : ℝ) → potPhi h R K z - potPhi h R K (Real.pi - (84 / 80 : ℝ)) < ((4 : ℝ) / 2 - 1) := by
      have c0 := phi_cell h R K (0.9201509339 : ℝ) (0.920151384 : ℝ) (1.3811387268 : ℝ) (1.3811393194 : ℝ) (0.4537720913 : ℝ) (0.4537729098 : ℝ) (84 / 80 : ℝ) (84 / 80 : ℝ) (0 : ℝ) (0 : ℝ) (0.9453325445 : ℝ) ((4 : ℝ) / 2 - 1) (0.4974075008 : ℝ) (1 : ℝ) (0.4975710794 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_84.1 (le_of_eq Real.cos_zero) cosT_84.2 (by norm_num) (by simp) (by norm_num) (by norm_num)
      intro z hz1 hz2
      exact c0.2 z hz1 hz2
    have := cover z hz1 (by linarith)
    linarith
  · intro ho; exact absurd ho (by decide)

/-- Certificate for `n = 5`: `y₁ = π - 101/80`. -/
theorem count_n5 (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / ((5 : ℕ) : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / ((5 : ℕ) : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even (5 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + (((5 : ℕ) : ℝ) / 2 - 1)) ∧
      (Odd (5 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + ((((5 : ℕ) : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hn : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [hn] at hh hR ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hRK_bounds 5 h R (by norm_num) hh hR
  have hhl : (0.7361207471 : ℝ) ≤ h := le_trans (by norm_num) b1
  have hhu : h ≤ (0.7361211072 : ℝ) := le_trans b2 (by norm_num)
  have hRl : (1.3049109814 : ℝ) ≤ R := le_trans (by norm_num) b3
  have hRh : R ≤ (1.3049114556 : ℝ) := le_trans b4 (by norm_num)
  have hKl : (0.3513963346 : ℝ) ≤ K := by rw [hK]; nlinarith
  have hKu : K ≤ (0.3513969535 : ℝ) := by rw [hK]; nlinarith
  have h0 : 0 < h := by linarith
  have K0 : 0 < K := by linarith
  have R1 : 1 < R := by linarith
  have p1 := Real.pi_gt_d6
  refine ⟨Real.pi - (101 / 80 : ℝ), by linarith, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ0 hψ1
    split_ifs with hif
    · rcases le_or_gt ψ (24 / 80 : ℝ) with q0 | q0
      · exact absurd hif (c1_thr R K (1.3049114556 : ℝ) (0.3513963346 : ℝ) (24 / 80 : ℝ) (0.9553156947 : ℝ) ψ hRh hKl hψ0 q0 (by linarith) cosT_24.1 (by norm_num))
      rcases le_or_gt ψ (38 / 80 : ℝ) with q1 | q1
      · exact c1_cell h R K (0.7361207471 : ℝ) (1.3049114556 : ℝ) (0.3513963346 : ℝ) (101 / 80 : ℝ) (24 / 80 : ℝ) (38 / 80 : ℝ) (0.8892607897 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_38.1 q0.le q1 (by norm_num)
      rcases le_or_gt ψ (54 / 80 : ℝ) with q2 | q2
      · exact c1_cell h R K (0.7361207471 : ℝ) (1.3049114556 : ℝ) (0.3513963346 : ℝ) (101 / 80 : ℝ) (38 / 80 : ℝ) (54 / 80 : ℝ) (0.7805817079 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_54.1 q1.le q2 (by norm_num)
      rcases le_or_gt ψ (78 / 80 : ℝ) with q3 | q3
      · exact c1_cell h R K (0.7361207471 : ℝ) (1.3049114556 : ℝ) (0.3513963346 : ℝ) (101 / 80 : ℝ) (54 / 80 : ℝ) (78 / 80 : ℝ) (0.561043115 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_78.1 q2.le q3 (by norm_num)
      · exact c1_cell h R K (0.7361207471 : ℝ) (1.3049114556 : ℝ) (0.3513963346 : ℝ) (101 / 80 : ℝ) (78 / 80 : ℝ) (Real.pi - (101 / 80 : ℝ)) (-0.3034357611 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) (by rw [Real.cos_pi_sub]; linarith [cosT_101.2]) q3.le hψ1 (by norm_num)
    · have hv0 : (3.141593 : ℝ) - (101 / 80 : ℝ) ≤ (0.7361207471 : ℝ) + (1.3049109814 : ℝ) := by norm_num
      exact c1_else h R (101 / 80 : ℝ) ψ hψ0 (by linarith)
  · exact c2_all h R K (0.7361211072 : ℝ) (1.3049109814 : ℝ) (0.3513969535 : ℝ) (101 / 80 : ℝ) (-0.3031233977 : ℝ) (0.9546468789 : ℝ) K0 hhu hRl hKu (by linarith) (le_trans (by norm_num) cosT_101.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro he; exact absurd he (by decide)
  · intro _ z hz1 hz2 hlev
    have cover : ∀ z, Real.pi - (101 / 80 : ℝ) ≤ z → z ≤ Real.pi - (35 / 80 : ℝ) → potPhi h R K z - potPhi h R K (Real.pi - (101 / 80 : ℝ)) < (((5 : ℝ) - 1) / 2 - 1) := by
      have c0 := phi_cell h R K (0.7361207471 : ℝ) (0.7361211072 : ℝ) (1.3049109814 : ℝ) (1.3049114556 : ℝ) (0.3513963346 : ℝ) (0.3513969535 : ℝ) (101 / 80 : ℝ) (101 / 80 : ℝ) (35 / 80 : ℝ) (0 : ℝ) (0.9217141181 : ℝ) (((5 : ℝ) - 1) / 2 - 1) (0.3031233977 : ℝ) (0.9058136891 : ℝ) (0.3034357611 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_101.1 cosT_35.2 cosT_101.2 (by norm_num) (by simp) (by norm_num) (by norm_num)
      intro z hz1 hz2
      exact c0.2 z hz1 hz2
    by_contra hcon
    rw [not_le] at hcon
    rcases le_or_gt z (Real.pi - (35 / 80 : ℝ)) with hz | hz
    · have := cover z hz1 hz
      linarith
    · have hA := potA_ge h R K z (0.7361207471 : ℝ) (1.3049114556 : ℝ) (0.3513963346 : ℝ) (-1) hhl hRh hKl (by norm_num) R1 (Real.neg_one_le_cos z)
      have : 2 * (35 / 80 : ℝ) ≤ (0.7361207471 : ℝ) + (0.3513963346 : ℝ) / ((1.3049114556 : ℝ) - -1) := by norm_num
      linarith

/-- Certificate for `n = 6`: `y₁ = π - 113/80`. -/
theorem count_n6 (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / ((6 : ℕ) : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / ((6 : ℕ) : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even (6 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + (((6 : ℕ) : ℝ) / 2 - 1)) ∧
      (Odd (6 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + ((((6 : ℕ) : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hn : ((6 : ℕ) : ℝ) = 6 := by norm_num
  rw [hn] at hh hR ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hRK_bounds 6 h R (by norm_num) hh hR
  have hhl : (0.6134339559 : ℝ) ≤ h := le_trans (by norm_num) b1
  have hhu : h ≤ (0.613434256 : ℝ) := le_trans b2 (by norm_num)
  have hRl : (1.2540924845 : ℝ) ≤ R := le_trans (by norm_num) b3
  have hRh : R ≤ (1.2540928796 : ℝ) := le_trans b4 (by norm_num)
  have hKl : (0.2863739798 : ℝ) ≤ K := by rw [hK]; nlinarith
  have hKu : K ≤ (0.2863744754 : ℝ) := by rw [hK]; nlinarith
  have h0 : 0 < h := by linarith
  have K0 : 0 < K := by linarith
  have R1 : 1 < R := by linarith
  have p1 := Real.pi_gt_d6
  refine ⟨Real.pi - (113 / 80 : ℝ), by linarith, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ0 hψ1
    split_ifs with hif
    · rcases le_or_gt ψ (20 / 80 : ℝ) with q0 | q0
      · exact absurd hif (c1_thr R K (1.2540928796 : ℝ) (0.2863739798 : ℝ) (20 / 80 : ℝ) (0.9689023492 : ℝ) ψ hRh hKl hψ0 q0 (by linarith) cosT_20.1 (by norm_num))
      rcases le_or_gt ψ (31 / 80 : ℝ) with q1 | q1
      · exact c1_cell h R K (0.6134339559 : ℝ) (1.2540928796 : ℝ) (0.2863739798 : ℝ) (113 / 80 : ℝ) (20 / 80 : ℝ) (31 / 80 : ℝ) (0.9257993095 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_31.1 q0.le q1 (by norm_num)
      rcases le_or_gt ψ (42 / 80 : ℝ) with q2 | q2
      · exact c1_cell h R K (0.6134339559 : ℝ) (1.2540928796 : ℝ) (0.2863739798 : ℝ) (113 / 80 : ℝ) (31 / 80 : ℝ) (42 / 80 : ℝ) (0.8652766901 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_42.1 q1.le q2 (by norm_num)
      rcases le_or_gt ψ (55 / 80 : ℝ) with q3 | q3
      · exact c1_cell h R K (0.6134339559 : ℝ) (1.2540928796 : ℝ) (0.2863739798 : ℝ) (113 / 80 : ℝ) (42 / 80 : ℝ) (55 / 80 : ℝ) (0.7727005573 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_55.1 q2.le q3 (by norm_num)
      rcases le_or_gt ψ (75 / 80 : ℝ) with q4 | q4
      · exact c1_cell h R K (0.6134339559 : ℝ) (1.2540928796 : ℝ) (0.2863739798 : ℝ) (113 / 80 : ℝ) (55 / 80 : ℝ) (75 / 80 : ℝ) (0.5916969154 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_75.1 q3.le q4 (by norm_num)
      · exact c1_cell h R K (0.6134339559 : ℝ) (1.2540928796 : ℝ) (0.2863739798 : ℝ) (113 / 80 : ℝ) (75 / 80 : ℝ) (Real.pi - (113 / 80 : ℝ)) (-0.1576361191 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) (by rw [Real.cos_pi_sub]; linarith [cosT_113.2]) q4.le hψ1 (by norm_num)
    · have hv0 : (3.141593 : ℝ) - (113 / 80 : ℝ) ≤ (0.6134339559 : ℝ) + (1.2540924845 : ℝ) := by norm_num
      exact c1_else h R (113 / 80 : ℝ) ψ hψ0 (by linarith)
  · exact c2_all h R K (0.613434256 : ℝ) (1.2540924845 : ℝ) (0.2863744754 : ℝ) (113 / 80 : ℝ) (-0.1571826883 : ℝ) (0.8163532055 : ℝ) K0 hhu hRl hKu (by linarith) (le_trans (by norm_num) cosT_113.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro _ z hz1 hz2
    have cover : ∀ z, Real.pi - (113 / 80 : ℝ) ≤ z → z ≤ Real.pi - (0 : ℝ) → potPhi h R K z - potPhi h R K (Real.pi - (113 / 80 : ℝ)) < ((6 : ℝ) / 2 - 1) := by
      have c0 := phi_cell h R K (0.6134339559 : ℝ) (0.613434256 : ℝ) (1.2540924845 : ℝ) (1.2540928796 : ℝ) (0.2863739798 : ℝ) (0.2863744754 : ℝ) (113 / 80 : ℝ) (113 / 80 : ℝ) (0 : ℝ) (0 : ℝ) (1.9075460034 : ℝ) ((6 : ℝ) / 2 - 1) (0.1571826883 : ℝ) (1 : ℝ) (0.1576361191 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_113.1 (le_of_eq Real.cos_zero) cosT_113.2 (by norm_num) (by simp) (by norm_num) (by norm_num)
      intro z hz1 hz2
      exact c0.2 z hz1 hz2
    have := cover z hz1 (by linarith)
    linarith
  · intro ho; exact absurd ho (by decide)

/-- Certificate for `n = 7`: `y₁ = π - 124/80`. -/
theorem count_n7 (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / ((7 : ℕ) : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / ((7 : ℕ) : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even (7 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + (((7 : ℕ) : ℝ) / 2 - 1)) ∧
      (Odd (7 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + ((((7 : ℕ) : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hn : ((7 : ℕ) : ℝ) = 7 := by norm_num
  rw [hn] at hh hR ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hRK_bounds 7 h R (by norm_num) hh hR
  have hhl : (0.5258005336 : ℝ) ≤ h := le_trans (by norm_num) b1
  have hhu : h ≤ (0.5258007909 : ℝ) := le_trans b2 (by norm_num)
  have hRl : (1.2177935581 : ℝ) ≤ R := le_trans (by norm_num) b3
  have hRh : R ≤ (1.2177938968 : ℝ) := le_trans b4 (by norm_num)
  have hKl : (0.241510575 : ℝ) ≤ K := by rw [hK]; nlinarith
  have hKu : K ≤ (0.2415109876 : ℝ) := by rw [hK]; nlinarith
  have h0 : 0 < h := by linarith
  have K0 : 0 < K := by linarith
  have R1 : 1 < R := by linarith
  have p1 := Real.pi_gt_d6
  refine ⟨Real.pi - (124 / 80 : ℝ), by linarith, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ0 hψ1
    split_ifs with hif
    · rcases le_or_gt ψ (17 / 80 : ℝ) with q0 | q0
      · exact absurd hif (c1_thr R K (1.2177938968 : ℝ) (0.241510575 : ℝ) (17 / 80 : ℝ) (0.9775014351 : ℝ) ψ hRh hKl hψ0 q0 (by linarith) cosT_17.1 (by norm_num))
      rcases le_or_gt ψ (29 / 80 : ℝ) with q1 | q1
      · exact c1_cell h R K (0.5258005336 : ℝ) (1.2177938968 : ℝ) (0.241510575 : ℝ) (124 / 80 : ℝ) (17 / 80 : ℝ) (29 / 80 : ℝ) (0.9349691753 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_29.1 q0.le q1 (by norm_num)
      rcases le_or_gt ψ (40 / 80 : ℝ) with q2 | q2
      · exact c1_cell h R K (0.5258005336 : ℝ) (1.2177938968 : ℝ) (0.241510575 : ℝ) (124 / 80 : ℝ) (29 / 80 : ℝ) (40 / 80 : ℝ) (0.8775435245 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_40.1 q1.le q2 (by norm_num)
      rcases le_or_gt ψ (52 / 80 : ℝ) with q3 | q3
      · exact c1_cell h R K (0.5258005336 : ℝ) (1.2177938968 : ℝ) (0.241510575 : ℝ) (124 / 80 : ℝ) (40 / 80 : ℝ) (52 / 80 : ℝ) (0.7959754991 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_52.1 q2.le q3 (by norm_num)
      rcases le_or_gt ψ (70 / 80 : ℝ) with q4 | q4
      · exact c1_cell h R K (0.5258005336 : ℝ) (1.2177938968 : ℝ) (0.241510575 : ℝ) (124 / 80 : ℝ) (52 / 80 : ℝ) (70 / 80 : ℝ) (0.6409131184 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_70.1 q3.le q4 (by norm_num)
      · exact c1_cell h R K (0.5258005336 : ℝ) (1.2177938968 : ℝ) (0.241510575 : ℝ) (124 / 80 : ℝ) (70 / 80 : ℝ) (Real.pi - (124 / 80 : ℝ)) (-0.0207949151 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) (by rw [Real.cos_pi_sub]; linarith [cosT_124.2]) q4.le hψ1 (by norm_num)
    · have hv0 : (3.141593 : ℝ) - (124 / 80 : ℝ) ≤ (0.5258005336 : ℝ) + (1.2177935581 : ℝ) := by norm_num
      exact c1_else h R (124 / 80 : ℝ) ψ hψ0 (by linarith)
  · exact c2_all h R K (0.5258007909 : ℝ) (1.2177935581 : ℝ) (0.2415109876 : ℝ) (124 / 80 : ℝ) (-0.0201881997 : ℝ) (0.7208852387 : ℝ) K0 hhu hRl hKu (by linarith) (le_trans (by norm_num) cosT_124.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro he; exact absurd he (by decide)
  · intro _ z hz1 hz2 hlev
    have cover : ∀ z, Real.pi - (124 / 80 : ℝ) ≤ z → z ≤ Real.pi - (25 / 80 : ℝ) → potPhi h R K z - potPhi h R K (Real.pi - (124 / 80 : ℝ)) < (((7 : ℝ) - 1) / 2 - 1) := by
      have c0 := phi_cell h R K (0.5258005336 : ℝ) (0.5258007909 : ℝ) (1.2177935581 : ℝ) (1.2177938968 : ℝ) (0.241510575 : ℝ) (0.2415109876 : ℝ) (124 / 80 : ℝ) (124 / 80 : ℝ) (25 / 80 : ℝ) (0 : ℝ) (1.9423084366 : ℝ) (((7 : ℝ) - 1) / 2 - 1) (0.0201881997 : ℝ) (0.9515679504 : ℝ) (0.0207949151 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_124.1 cosT_25.2 cosT_124.2 (by norm_num) (by simp) (by norm_num) (by norm_num)
      intro z hz1 hz2
      exact c0.2 z hz1 hz2
    by_contra hcon
    rw [not_le] at hcon
    rcases le_or_gt z (Real.pi - (25 / 80 : ℝ)) with hz | hz
    · have := cover z hz1 hz
      linarith
    · have hA := potA_ge h R K z (0.5258005336 : ℝ) (1.2177938968 : ℝ) (0.241510575 : ℝ) (-1) hhl hRh hKl (by norm_num) R1 (Real.neg_one_le_cos z)
      have : 2 * (25 / 80 : ℝ) ≤ (0.5258005336 : ℝ) + (0.241510575 : ℝ) / ((1.2177938968 : ℝ) - -1) := by norm_num
      linarith

/-- Certificate for `n = 8`: `y₁ = π - 131/80`. -/
theorem count_n8 (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / ((8 : ℕ) : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / ((8 : ℕ) : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even (8 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + (((8 : ℕ) : ℝ) / 2 - 1)) ∧
      (Odd (8 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + ((((8 : ℕ) : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hn : ((8 : ℕ) : ℝ) = 8 := by norm_num
  rw [hn] at hh hR ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hRK_bounds 8 h R (by norm_num) hh hR
  have hhl : (0.4600754669 : ℝ) ≤ h := le_trans (by norm_num) b1
  have hhu : h ≤ (0.460075692 : ℝ) := le_trans b2 (by norm_num)
  have hRl : (1.1905693634 : ℝ) ≤ R := le_trans (by norm_num) b3
  have hRh : R ≤ (1.1905696597 : ℝ) := le_trans b4 (by norm_num)
  have hKl : (0.2087277045 : ℝ) ≤ K := by rw [hK]; nlinarith
  have hKu : K ≤ (0.2087280573 : ℝ) := by rw [hK]; nlinarith
  have h0 : 0 < h := by linarith
  have K0 : 0 < K := by linarith
  have R1 : 1 < R := by linarith
  have p1 := Real.pi_gt_d6
  refine ⟨Real.pi - (131 / 80 : ℝ), by linarith, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ0 hψ1
    split_ifs with hif
    · rcases le_or_gt ψ (15 / 80 : ℝ) with q0 | q0
      · exact absurd hif (c1_thr R K (1.1905696597 : ℝ) (0.2087277045 : ℝ) (15 / 80 : ℝ) (0.9824604986 : ℝ) ψ hRh hKl hψ0 q0 (by linarith) cosT_15.1 (by norm_num))
      rcases le_or_gt ψ (26 / 80 : ℝ) with q1 | q1
      · exact c1_cell h R K (0.4600754669 : ℝ) (1.1905696597 : ℝ) (0.2087277045 : ℝ) (131 / 80 : ℝ) (15 / 80 : ℝ) (26 / 80 : ℝ) (0.9476221555 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_26.1 q0.le q1 (by norm_num)
      rcases le_or_gt ψ (36 / 80 : ℝ) with q2 | q2
      · exact c1_cell h R K (0.4600754669 : ℝ) (1.1905696597 : ℝ) (0.2087277045 : ℝ) (131 / 80 : ℝ) (26 / 80 : ℝ) (36 / 80 : ℝ) (0.9004212826 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_36.1 q1.le q2 (by norm_num)
      rcases le_or_gt ψ (45 / 80 : ℝ) with q3 | q3
      · exact c1_cell h R K (0.4600754669 : ℝ) (1.1905696597 : ℝ) (0.2087277045 : ℝ) (131 / 80 : ℝ) (36 / 80 : ℝ) (45 / 80 : ℝ) (0.8458626599 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_45.1 q2.le q3 (by norm_num)
      rcases le_or_gt ψ (56 / 80 : ℝ) with q4 | q4
      · exact c1_cell h R K (0.4600754669 : ℝ) (1.1905696597 : ℝ) (0.2087277045 : ℝ) (131 / 80 : ℝ) (45 / 80 : ℝ) (56 / 80 : ℝ) (0.7646981842 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_56.1 q3.le q4 (by norm_num)
      rcases le_or_gt ψ (75 / 80 : ℝ) with q5 | q5
      · exact c1_cell h R K (0.4600754669 : ℝ) (1.1905696597 : ℝ) (0.2087277045 : ℝ) (131 / 80 : ℝ) (56 / 80 : ℝ) (75 / 80 : ℝ) (0.5916969154 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_75.1 q4.le q5 (by norm_num)
      · exact c1_cell h R K (0.4600754669 : ℝ) (1.1905696597 : ℝ) (0.2087277045 : ℝ) (131 / 80 : ℝ) (75 / 80 : ℝ) (Real.pi - (131 / 80 : ℝ)) (0.0666541969 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) (by rw [Real.cos_pi_sub]; linarith [cosT_131.2]) q5.le hψ1 (by norm_num)
    · have hv0 : (3.141593 : ℝ) - (131 / 80 : ℝ) ≤ (0.4600754669 : ℝ) + (1.1905693634 : ℝ) := by norm_num
      exact c1_else h R (131 / 80 : ℝ) ψ hψ0 (by linarith)
  · exact c2_all h R K (0.460075692 : ℝ) (1.1905693634 : ℝ) (0.2087280573 : ℝ) (131 / 80 : ℝ) (0.0668325473 : ℝ) (0.6458203026 : ℝ) K0 hhu hRl hKu (by linarith) (le_trans (by norm_num) cosT_131.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro _ z hz1 hz2
    have cover : ∀ z, Real.pi - (131 / 80 : ℝ) ≤ z → z ≤ Real.pi - (0 : ℝ) → potPhi h R K z - potPhi h R K (Real.pi - (131 / 80 : ℝ)) < ((8 : ℝ) / 2 - 1) := by
      have c0 := phi_cell h R K (0.4600754669 : ℝ) (0.460075692 : ℝ) (1.1905693634 : ℝ) (1.1905696597 : ℝ) (0.2087277045 : ℝ) (0.2087280573 : ℝ) (131 / 80 : ℝ) (131 / 80 : ℝ) (0 : ℝ) (0 : ℝ) (2.9485371649 : ℝ) ((8 : ℝ) / 2 - 1) (-0.0668325473 : ℝ) (1 : ℝ) (-0.0666541969 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_131.1 (le_of_eq Real.cos_zero) cosT_131.2 (by norm_num) (by simp) (by norm_num) (by norm_num)
      intro z hz1 hz2
      exact c0.2 z hz1 hz2
    have := cover z hz1 (by linarith)
    linarith
  · intro ho; exact absurd ho (by decide)

/-- Certificate for `n = 9`: `y₁ = π - 143/80`. -/
theorem count_n9 (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / ((9 : ℕ) : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / ((9 : ℕ) : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even (9 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + (((9 : ℕ) : ℝ) / 2 - 1)) ∧
      (Odd (9 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + ((((9 : ℕ) : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hn : ((9 : ℕ) : ℝ) = 9 := by norm_num
  rw [hn] at hh hR ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hRK_bounds 9 h R (by norm_num) hh hR
  have hhl : (0.4089559706 : ℝ) ≤ h := le_trans (by norm_num) b1
  have hhu : h ≤ (0.4089561707 : ℝ) := le_trans b2 (by norm_num)
  have hRl : (1.1693949897 : ℝ) ≤ R := le_trans (by norm_num) b3
  have hRh : R ≤ (1.1693952531 : ℝ) := le_trans b4 (by norm_num)
  have hKl : (0.1837423209 : ℝ) ≤ K := by rw [hK]; nlinarith
  have hKu : K ≤ (0.183742629 : ℝ) := by rw [hK]; nlinarith
  have h0 : 0 < h := by linarith
  have K0 : 0 < K := by linarith
  have R1 : 1 < R := by linarith
  have p1 := Real.pi_gt_d6
  refine ⟨Real.pi - (143 / 80 : ℝ), by linarith, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ0 hψ1
    split_ifs with hif
    · rcases le_or_gt ψ (13 / 80 : ℝ) with q0 | q0
      · exact absurd hif (c1_thr R K (1.1693952531 : ℝ) (0.1837423209 : ℝ) (13 / 80 : ℝ) (0.9868186651 : ℝ) ψ hRh hKl hψ0 q0 (by linarith) cosT_13.1 (by norm_num))
      rcases le_or_gt ψ (29 / 80 : ℝ) with q1 | q1
      · exact c1_cell h R K (0.4089559706 : ℝ) (1.1693952531 : ℝ) (0.1837423209 : ℝ) (143 / 80 : ℝ) (13 / 80 : ℝ) (29 / 80 : ℝ) (0.9349691753 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_29.1 q0.le q1 (by norm_num)
      rcases le_or_gt ψ (43 / 80 : ℝ) with q2 | q2
      · exact c1_cell h R K (0.4089559706 : ℝ) (1.1693952531 : ℝ) (0.1837423209 : ℝ) (143 / 80 : ℝ) (29 / 80 : ℝ) (43 / 80 : ℝ) (0.8589395455 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_43.1 q1.le q2 (by norm_num)
      rcases le_or_gt ψ (61 / 80 : ℝ) with q3 | q3
      · exact c1_cell h R K (0.4089559706 : ℝ) (1.1693952531 : ℝ) (0.1837423209 : ℝ) (143 / 80 : ℝ) (43 / 80 : ℝ) (61 / 80 : ℝ) (0.7229118449 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_61.1 q2.le q3 (by norm_num)
      · exact c1_cell h R K (0.4089559706 : ℝ) (1.1693952531 : ℝ) (0.1837423209 : ℝ) (143 / 80 : ℝ) (61 / 80 : ℝ) (Real.pi - (143 / 80 : ℝ)) (0.2150115195 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) (by rw [Real.cos_pi_sub]; linarith [cosT_143.2]) q3.le hψ1 (by norm_num)
    · have hv0 : (3.141593 : ℝ) - (143 / 80 : ℝ) ≤ (0.4089559706 : ℝ) + (1.1693949897 : ℝ) := by norm_num
      exact c1_else h R (143 / 80 : ℝ) ψ hψ0 (by linarith)
  · exact c2_all h R K (0.4089561707 : ℝ) (1.1693949897 : ℝ) (0.183742629 : ℝ) (143 / 80 : ℝ) (0.2152386131 : ℝ) (0.6015269416 : ℝ) K0 hhu hRl hKu (by linarith) (le_trans (by norm_num) cosT_143.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro he; exact absurd he (by decide)
  · intro _ z hz1 hz2 hlev
    have cover : ∀ z, Real.pi - (143 / 80 : ℝ) ≤ z → z ≤ Real.pi - (19 / 80 : ℝ) → potPhi h R K z - potPhi h R K (Real.pi - (143 / 80 : ℝ)) < (((9 : ℝ) - 1) / 2 - 1) := by
      have c0 := phi_cell h R K (0.4089559706 : ℝ) (0.4089561707 : ℝ) (1.1693949897 : ℝ) (1.1693952531 : ℝ) (0.1837423209 : ℝ) (0.183742629 : ℝ) (143 / 80 : ℝ) (143 / 80 : ℝ) (103 / 80 : ℝ) (0 : ℝ) (0.933237157 : ℝ) (((9 : ℝ) - 1) / 2 - 1) (-0.2152386131 : ℝ) (0.2795221413 : ℝ) (-0.2150115195 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_143.1 cosT_103.2 cosT_143.2 (by norm_num) (by simp) (by norm_num) (by norm_num)
      have c1 := phi_cell h R K (0.4089559706 : ℝ) (0.4089561707 : ℝ) (1.1693949897 : ℝ) (1.1693952531 : ℝ) (0.1837423209 : ℝ) (0.183742629 : ℝ) (143 / 80 : ℝ) (103 / 80 : ℝ) (63 / 80 : ℝ) (0.933237157 : ℝ) (1.9195255222 : ℝ) (((9 : ℝ) - 1) / 2 - 1) (0.2791883021 : ℝ) (0.7056190264 : ℝ) (-0.2150115195 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_103.1 cosT_63.2 cosT_143.2 (by norm_num) c0.1 (by norm_num) (by norm_num)
      have c2 := phi_cell h R K (0.4089559706 : ℝ) (0.4089561707 : ℝ) (1.1693949897 : ℝ) (1.1693952531 : ℝ) (0.1837423209 : ℝ) (0.183742629 : ℝ) (143 / 80 : ℝ) (63 / 80 : ℝ) (23 / 80 : ℝ) (1.9195255222 : ℝ) (2.9290416129 : ℝ) (((9 : ℝ) - 1) / 2 - 1) (0.7053934114 : ℝ) (0.9589557628 : ℝ) (-0.2150115195 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_63.1 cosT_23.2 cosT_143.2 (by norm_num) c1.1 (by norm_num) (by norm_num)
      have c3 := phi_cell h R K (0.4089559706 : ℝ) (0.4089561707 : ℝ) (1.1693949897 : ℝ) (1.1693952531 : ℝ) (0.1837423209 : ℝ) (0.183742629 : ℝ) (143 / 80 : ℝ) (23 / 80 : ℝ) (19 / 80 : ℝ) (2.9290416129 : ℝ) (3.030099944 : ℝ) (((9 : ℝ) - 1) / 2 - 1) (0.9589381994 : ℝ) (0.971929196 : ℝ) (-0.2150115195 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_23.1 cosT_19.2 cosT_143.2 (by norm_num) c2.1 (by norm_num) (by norm_num)
      intro z hz1 hz2
      rcases le_or_gt z (Real.pi - (103 / 80 : ℝ)) with r0 | r0
      · exact c0.2 z hz1 r0
      rcases le_or_gt z (Real.pi - (63 / 80 : ℝ)) with r1 | r1
      · exact c1.2 z r0.le r1
      rcases le_or_gt z (Real.pi - (23 / 80 : ℝ)) with r2 | r2
      · exact c2.2 z r1.le r2
      exact c3.2 z r2.le hz2
    by_contra hcon
    rw [not_le] at hcon
    rcases le_or_gt z (Real.pi - (19 / 80 : ℝ)) with hz | hz
    · have := cover z hz1 hz
      linarith
    · have hA := potA_ge h R K z (0.4089559706 : ℝ) (1.1693952531 : ℝ) (0.1837423209 : ℝ) (-1) hhl hRh hKl (by norm_num) R1 (Real.neg_one_le_cos z)
      have : 2 * (19 / 80 : ℝ) ≤ (0.4089559706 : ℝ) + (0.1837423209 : ℝ) / ((1.1693952531 : ℝ) - -1) := by norm_num
      linarith

/-- Certificate for `n = 10`: `y₁ = π - 149/80`. -/
theorem count_n10 (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / ((10 : ℕ) : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / ((10 : ℕ) : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even (10 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + (((10 : ℕ) : ℝ) / 2 - 1)) ∧
      (Odd (10 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + ((((10 : ℕ) : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hn : ((10 : ℕ) : ℝ) = 10 := by norm_num
  rw [hn] at hh hR ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hRK_bounds 10 h R (by norm_num) hh hR
  have hhl : (0.3680603735 : ℝ) ≤ h := le_trans (by norm_num) b1
  have hhu : h ≤ (0.3680605536 : ℝ) := le_trans b2 (by norm_num)
  have hRl : (1.1524554907 : ℝ) ≤ R := le_trans (by norm_num) b3
  have hRh : R ≤ (1.1524557278 : ℝ) := le_trans b4 (by norm_num)
  have hKl : (0.164076829 : ℝ) ≤ K := by rw [hK]; nlinarith
  have hKu : K ≤ (0.1640771023 : ℝ) := by rw [hK]; nlinarith
  have h0 : 0 < h := by linarith
  have K0 : 0 < K := by linarith
  have R1 : 1 < R := by linarith
  have p1 := Real.pi_gt_d6
  refine ⟨Real.pi - (149 / 80 : ℝ), by linarith, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ0 hψ1
    split_ifs with hif
    · rcases le_or_gt ψ (12 / 80 : ℝ) with q0 | q0
      · exact absurd hif (c1_thr R K (1.1524557278 : ℝ) (0.164076829 : ℝ) (12 / 80 : ℝ) (0.9887658203 : ℝ) ψ hRh hKl hψ0 q0 (by linarith) cosT_12.1 (by norm_num))
      rcases le_or_gt ψ (28 / 80 : ℝ) with q1 | q1
      · exact c1_cell h R K (0.3680603735 : ℝ) (1.1524557278 : ℝ) (0.164076829 : ℝ) (149 / 80 : ℝ) (12 / 80 : ℝ) (28 / 80 : ℝ) (0.9393343878 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_28.1 q0.le q1 (by norm_num)
      rcases le_or_gt ψ (42 / 80 : ℝ) with q2 | q2
      · exact c1_cell h R K (0.3680603735 : ℝ) (1.1524557278 : ℝ) (0.164076829 : ℝ) (149 / 80 : ℝ) (28 / 80 : ℝ) (42 / 80 : ℝ) (0.8652766901 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_42.1 q1.le q2 (by norm_num)
      rcases le_or_gt ψ (60 / 80 : ℝ) with q3 | q3
      · exact c1_cell h R K (0.3680603735 : ℝ) (1.1524557278 : ℝ) (0.164076829 : ℝ) (149 / 80 : ℝ) (42 / 80 : ℝ) (60 / 80 : ℝ) (0.731501435 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_60.1 q2.le q3 (by norm_num)
      · exact c1_cell h R K (0.3680603735 : ℝ) (1.1524557278 : ℝ) (0.164076829 : ℝ) (149 / 80 : ℝ) (60 / 80 : ℝ) (Real.pi - (149 / 80 : ℝ)) (0.2875843018 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) (by rw [Real.cos_pi_sub]; linarith [cosT_149.2]) q3.le hψ1 (by norm_num)
    · have hv0 : (3.141593 : ℝ) - (149 / 80 : ℝ) ≤ (0.3680603735 : ℝ) + (1.1524554907 : ℝ) := by norm_num
      exact c1_else h R (149 / 80 : ℝ) ψ hψ0 (by linarith)
  · exact c2_all h R K (0.3680605536 : ℝ) (1.1524554907 : ℝ) (0.1640771023 : ℝ) (149 / 80 : ℝ) (0.2878362326 : ℝ) (0.557828594 : ℝ) K0 hhu hRl hKu (by linarith) (le_trans (by norm_num) cosT_149.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro _ z hz1 hz2
    have cover : ∀ z, Real.pi - (149 / 80 : ℝ) ≤ z → z ≤ Real.pi - (0 : ℝ) → potPhi h R K z - potPhi h R K (Real.pi - (149 / 80 : ℝ)) < ((10 : ℝ) / 2 - 1) := by
      have c0 := phi_cell h R K (0.3680603735 : ℝ) (0.3680605536 : ℝ) (1.1524554907 : ℝ) (1.1524557278 : ℝ) (0.164076829 : ℝ) (0.1640771023 : ℝ) (149 / 80 : ℝ) (149 / 80 : ℝ) (109 / 80 : ℝ) (0 : ℝ) (1.022972385 : ℝ) ((10 : ℝ) / 2 - 1) (-0.2878362326 : ℝ) (0.2067933957 : ℝ) (-0.2875843018 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_149.1 cosT_109.2 cosT_149.2 (by norm_num) (by simp) (by norm_num) (by norm_num)
      have c1 := phi_cell h R K (0.3680603735 : ℝ) (0.3680605536 : ℝ) (1.1524554907 : ℝ) (1.1524557278 : ℝ) (0.164076829 : ℝ) (0.1640771023 : ℝ) (149 / 80 : ℝ) (109 / 80 : ℝ) (69 / 80 : ℝ) (1.022972385 : ℝ) (2.1121482923 : ℝ) ((10 : ℝ) / 2 - 1) (0.2063902148 : ℝ) (0.6505408497 : ℝ) (-0.2875843018 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_109.1 cosT_69.2 cosT_149.2 (by norm_num) c0.1 (by norm_num) (by norm_num)
      have c2 := phi_cell h R K (0.3680603735 : ℝ) (0.3680605536 : ℝ) (1.1524554907 : ℝ) (1.1524557278 : ℝ) (0.164076829 : ℝ) (0.1640771023 : ℝ) (149 / 80 : ℝ) (69 / 80 : ℝ) (29 / 80 : ℝ) (2.1121482923 : ℝ) (3.2315649244 : ℝ) ((10 : ℝ) / 2 - 1) (0.6504614765 : ℝ) (0.9350132193 : ℝ) (-0.2875843018 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_69.1 cosT_29.2 cosT_149.2 (by norm_num) c1.1 (by norm_num) (by norm_num)
      have c3 := phi_cell h R K (0.3680603735 : ℝ) (0.3680605536 : ℝ) (1.1524554907 : ℝ) (1.1524557278 : ℝ) (0.164076829 : ℝ) (0.1640771023 : ℝ) (149 / 80 : ℝ) (29 / 80 : ℝ) (0 : ℝ) (3.2315649244 : ℝ) (4.0474769227 : ℝ) ((10 : ℝ) / 2 - 1) (0.9349691753 : ℝ) (1 : ℝ) (-0.2875843018 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_29.1 (le_of_eq Real.cos_zero) cosT_149.2 (by norm_num) c2.1 (by norm_num) (by norm_num)
      intro z hz1 hz2
      rcases le_or_gt z (Real.pi - (109 / 80 : ℝ)) with r0 | r0
      · exact c0.2 z hz1 r0
      rcases le_or_gt z (Real.pi - (69 / 80 : ℝ)) with r1 | r1
      · exact c1.2 z r0.le r1
      rcases le_or_gt z (Real.pi - (29 / 80 : ℝ)) with r2 | r2
      · exact c2.2 z r1.le r2
      exact c3.2 z r2.le hz2
    have := cover z hz1 (by linarith)
    linarith
  · intro ho; exact absurd ho (by decide)

/-- Certificate for `n = 11`: `y₁ = π - 151/80`. -/
theorem count_n11 (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / ((11 : ℕ) : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / ((11 : ℕ) : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even (11 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + (((11 : ℕ) : ℝ) / 2 - 1)) ∧
      (Odd (11 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + ((((11 : ℕ) : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hn : ((11 : ℕ) : ℝ) = 11 := by norm_num
  rw [hn] at hh hR ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hRK_bounds 11 h R (by norm_num) hh hR
  have hhl : (0.3346003396 : ℝ) ≤ h := le_trans (by norm_num) b1
  have hhu : h ≤ (0.3346005033 : ℝ) := le_trans b2 (by norm_num)
  have hRl : (1.1385959006 : ℝ) ≤ R := le_trans (by norm_num) b3
  have hRh : R ≤ (1.1385961162 : ℝ) := le_trans b4 (by norm_num)
  have hKl : (0.1482003124 : ℝ) ≤ K := by rw [hK]; nlinarith
  have hKu : K ≤ (0.148200558 : ℝ) := by rw [hK]; nlinarith
  have h0 : 0 < h := by linarith
  have K0 : 0 < K := by linarith
  have R1 : 1 < R := by linarith
  have p1 := Real.pi_gt_d6
  refine ⟨Real.pi - (151 / 80 : ℝ), by linarith, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ0 hψ1
    split_ifs with hif
    · rcases le_or_gt ψ (11 / 80 : ℝ) with q0 | q0
      · exact absurd hif (c1_thr R K (1.1385961162 : ℝ) (0.1482003124 : ℝ) (11 / 80 : ℝ) (0.9905580449 : ℝ) ψ hRh hKl hψ0 q0 (by linarith) cosT_11.1 (by norm_num))
      rcases le_or_gt ψ (25 / 80 : ℝ) with q1 | q1
      · exact c1_cell h R K (0.3346003396 : ℝ) (1.1385961162 : ℝ) (0.1482003124 : ℝ) (151 / 80 : ℝ) (11 / 80 : ℝ) (25 / 80 : ℝ) (0.9515434936 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_25.1 q0.le q1 (by norm_num)
      rcases le_or_gt ψ (37 / 80 : ℝ) with q2 | q2
      · exact c1_cell h R K (0.3346003396 : ℝ) (1.1385961162 : ℝ) (0.1482003124 : ℝ) (151 / 80 : ℝ) (25 / 80 : ℝ) (37 / 80 : ℝ) (0.894911075 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_37.1 q1.le q2 (by norm_num)
      rcases le_or_gt ψ (49 / 80 : ℝ) with q3 | q3
      · exact c1_cell h R K (0.3346003396 : ℝ) (1.1385961162 : ℝ) (0.1482003124 : ℝ) (151 / 80 : ℝ) (37 / 80 : ℝ) (49 / 80 : ℝ) (0.8181272101 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_49.1 q2.le q3 (by norm_num)
      rcases le_or_gt ψ (68 / 80 : ℝ) with q4 | q4
      · exact c1_cell h R K (0.3346003396 : ℝ) (1.1385961162 : ℝ) (0.1482003124 : ℝ) (151 / 80 : ℝ) (49 / 80 : ℝ) (68 / 80 : ℝ) (0.6599079978 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_68.1 q3.le q4 (by norm_num)
      · exact c1_cell h R K (0.3346003396 : ℝ) (1.1385961162 : ℝ) (0.1482003124 : ℝ) (151 / 80 : ℝ) (68 / 80 : ℝ) (Real.pi - (151 / 80 : ℝ)) (0.3114358335 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) (by rw [Real.cos_pi_sub]; linarith [cosT_151.2]) q4.le hψ1 (by norm_num)
    · have hv0 : (3.141593 : ℝ) - (151 / 80 : ℝ) ≤ (0.3346003396 : ℝ) + (1.1385959006 : ℝ) := by norm_num
      exact c1_else h R (151 / 80 : ℝ) ψ hψ0 (by linarith)
  · exact c2_all h R K (0.3346005033 : ℝ) (1.1385959006 : ℝ) (0.148200558 : ℝ) (151 / 80 : ℝ) (0.3116960093 : ℝ) (0.513824808 : ℝ) K0 hhu hRl hKu (by linarith) (le_trans (by norm_num) cosT_151.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro he; exact absurd he (by decide)
  · intro _ z hz1 hz2 hlev
    have cover : ∀ z, Real.pi - (151 / 80 : ℝ) ≤ z → z ≤ Real.pi - (16 / 80 : ℝ) → potPhi h R K z - potPhi h R K (Real.pi - (151 / 80 : ℝ)) < (((11 : ℝ) - 1) / 2 - 1) := by
      have c0 := phi_cell h R K (0.3346003396 : ℝ) (0.3346005033 : ℝ) (1.1385959006 : ℝ) (1.1385961162 : ℝ) (0.1482003124 : ℝ) (0.148200558 : ℝ) (151 / 80 : ℝ) (151 / 80 : ℝ) (111 / 80 : ℝ) (0 : ℝ) (1.1190700901 : ℝ) (((11 : ℝ) - 1) / 2 - 1) (-0.3116960093 : ℝ) (0.1822717119 : ℝ) (-0.3114358335 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_151.1 cosT_111.2 cosT_151.2 (by norm_num) (by simp) (by norm_num) (by norm_num)
      have c1 := phi_cell h R K (0.3346003396 : ℝ) (0.3346005033 : ℝ) (1.1385959006 : ℝ) (1.1385961162 : ℝ) (0.1482003124 : ℝ) (0.148200558 : ℝ) (151 / 80 : ℝ) (111 / 80 : ℝ) (71 / 80 : ℝ) (1.1190700901 : ℝ) (2.3142937436 : ℝ) (((11 : ℝ) - 1) / 2 - 1) (0.1818437891 : ℝ) (0.6313527658 : ℝ) (-0.3114358335 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_111.1 cosT_71.2 cosT_151.2 (by norm_num) c0.1 (by norm_num) (by norm_num)
      have c2 := phi_cell h R K (0.3346003396 : ℝ) (0.3346005033 : ℝ) (1.1385959006 : ℝ) (1.1385961162 : ℝ) (0.1482003124 : ℝ) (0.148200558 : ℝ) (151 / 80 : ℝ) (71 / 80 : ℝ) (31 / 80 : ℝ) (2.3142937436 : ℝ) (3.5446478515 : ℝ) (((11 : ℝ) - 1) / 2 - 1) (0.631264443 : ℝ) (0.9258566478 : ℝ) (-0.3114358335 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_71.1 cosT_31.2 cosT_151.2 (by norm_num) c1.1 (by norm_num) (by norm_num)
      have c3 := phi_cell h R K (0.3346003396 : ℝ) (0.3346005033 : ℝ) (1.1385959006 : ℝ) (1.1385961162 : ℝ) (0.1482003124 : ℝ) (0.148200558 : ℝ) (151 / 80 : ℝ) (31 / 80 : ℝ) (16 / 80 : ℝ) (3.5446478515 : ℝ) (4.0081254784 : ℝ) (((11 : ℝ) - 1) / 2 - 1) (0.9257993095 : ℝ) (0.98006658 : ℝ) (-0.3114358335 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_31.1 cosT_16.2 cosT_151.2 (by norm_num) c2.1 (by norm_num) (by norm_num)
      intro z hz1 hz2
      rcases le_or_gt z (Real.pi - (111 / 80 : ℝ)) with r0 | r0
      · exact c0.2 z hz1 r0
      rcases le_or_gt z (Real.pi - (71 / 80 : ℝ)) with r1 | r1
      · exact c1.2 z r0.le r1
      rcases le_or_gt z (Real.pi - (31 / 80 : ℝ)) with r2 | r2
      · exact c2.2 z r1.le r2
      exact c3.2 z r2.le hz2
    by_contra hcon
    rw [not_le] at hcon
    rcases le_or_gt z (Real.pi - (16 / 80 : ℝ)) with hz | hz
    · have := cover z hz1 hz
      linarith
    · have hA := potA_ge h R K z (0.3346003396 : ℝ) (1.1385961162 : ℝ) (0.1482003124 : ℝ) (-1) hhl hRh hKl (by norm_num) R1 (Real.neg_one_le_cos z)
      have : 2 * (16 / 80 : ℝ) ≤ (0.3346003396 : ℝ) + (0.1482003124 : ℝ) / ((1.1385961162 : ℝ) - -1) := by norm_num
      linarith

/-- Certificate for `n = 12`: `y₁ = π - 154/80`. -/
theorem count_n12 (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / ((12 : ℕ) : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / ((12 : ℕ) : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even (12 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + (((12 : ℕ) : ℝ) / 2 - 1)) ∧
      (Odd (12 : ℕ) → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + ((((12 : ℕ) : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hn : ((12 : ℕ) : ℝ) = 12 := by norm_num
  rw [hn] at hh hR ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hRK_bounds 12 h R (by norm_num) hh hR
  have hhl : (0.3067169779 : ℝ) ≤ h := le_trans (by norm_num) b1
  have hhu : h ≤ (0.306717128 : ℝ) := le_trans b2 (by norm_num)
  have hRl : (1.1270462422 : ℝ) ≤ R := le_trans (by norm_num) b3
  have hRh : R ≤ (1.1270464398 : ℝ) := le_trans b4 (by norm_num)
  have hKl : (0.135116616 : ℝ) ≤ K := by rw [hK]; nlinarith
  have hKu : K ≤ (0.1351168388 : ℝ) := by rw [hK]; nlinarith
  have h0 : 0 < h := by linarith
  have K0 : 0 < K := by linarith
  have R1 : 1 < R := by linarith
  have p1 := Real.pi_gt_d6
  refine ⟨Real.pi - (154 / 80 : ℝ), by linarith, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ0 hψ1
    split_ifs with hif
    · rcases le_or_gt ψ (10 / 80 : ℝ) with q0 | q0
      · exact absurd hif (c1_thr R K (1.1270464398 : ℝ) (0.135116616 : ℝ) (10 / 80 : ℝ) (0.9921951293 : ℝ) ψ hRh hKl hψ0 q0 (by linarith) cosT_10.1 (by norm_num))
      rcases le_or_gt ψ (24 / 80 : ℝ) with q1 | q1
      · exact c1_cell h R K (0.3067169779 : ℝ) (1.1270464398 : ℝ) (0.135116616 : ℝ) (154 / 80 : ℝ) (10 / 80 : ℝ) (24 / 80 : ℝ) (0.9553156947 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_24.1 q0.le q1 (by norm_num)
      rcases le_or_gt ψ (35 / 80 : ℝ) with q2 | q2
      · exact c1_cell h R K (0.3067169779 : ℝ) (1.1270464398 : ℝ) (0.135116616 : ℝ) (154 / 80 : ℝ) (24 / 80 : ℝ) (35 / 80 : ℝ) (0.9057905714 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_35.1 q1.le q2 (by norm_num)
      rcases le_or_gt ψ (45 / 80 : ℝ) with q3 | q3
      · exact c1_cell h R K (0.3067169779 : ℝ) (1.1270464398 : ℝ) (0.135116616 : ℝ) (154 / 80 : ℝ) (35 / 80 : ℝ) (45 / 80 : ℝ) (0.8458626599 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_45.1 q2.le q3 (by norm_num)
      rcases le_or_gt ψ (59 / 80 : ℝ) with q4 | q4
      · exact c1_cell h R K (0.3067169779 : ℝ) (1.1270464398 : ℝ) (0.135116616 : ℝ) (154 / 80 : ℝ) (45 / 80 : ℝ) (59 / 80 : ℝ) (0.7399761637 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) cosT_59.1 q3.le q4 (by norm_num)
      · exact c1_cell h R K (0.3067169779 : ℝ) (1.1270464398 : ℝ) (0.135116616 : ℝ) (154 / 80 : ℝ) (59 / 80 : ℝ) (Real.pi - (154 / 80 : ℝ)) (0.3468435567 : ℝ) ψ hhl hRh hKl (by norm_num) R1 (by norm_num) (by linarith) (by rw [Real.cos_pi_sub]; linarith [cosT_154.2]) q4.le hψ1 (by norm_num)
    · have hv0 : (3.141593 : ℝ) - (154 / 80 : ℝ) ≤ (0.3067169779 : ℝ) + (1.1270462422 : ℝ) := by norm_num
      exact c1_else h R (154 / 80 : ℝ) ψ hψ0 (by linarith)
  · exact c2_all h R K (0.306717128 : ℝ) (1.1270462422 : ℝ) (0.1351168388 : ℝ) (154 / 80 : ℝ) (0.347115973 : ℝ) (0.479959332 : ℝ) K0 hhu hRl hKu (by linarith) (le_trans (by norm_num) cosT_154.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro _ z hz1 hz2
    have cover : ∀ z, Real.pi - (154 / 80 : ℝ) ≤ z → z ≤ Real.pi - (0 : ℝ) → potPhi h R K z - potPhi h R K (Real.pi - (154 / 80 : ℝ)) < ((12 : ℝ) / 2 - 1) := by
      have c0 := phi_cell h R K (0.3067169779 : ℝ) (0.306717128 : ℝ) (1.1270462422 : ℝ) (1.1270464398 : ℝ) (0.135116616 : ℝ) (0.1351168388 : ℝ) (154 / 80 : ℝ) (154 / 80 : ℝ) (114 / 80 : ℝ) (0 : ℝ) (1.2109075331 : ℝ) ((12 : ℝ) / 2 - 1) (-0.347115973 : ℝ) (0.145280416 : ℝ) (-0.3468435567 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_154.1 cosT_114.2 cosT_154.2 (by norm_num) (by simp) (by norm_num) (by norm_num)
      have c1 := phi_cell h R K (0.3067169779 : ℝ) (0.306717128 : ℝ) (1.1270462422 : ℝ) (1.1270464398 : ℝ) (0.135116616 : ℝ) (0.1351168388 : ℝ) (154 / 80 : ℝ) (114 / 80 : ℝ) (74 / 80 : ℝ) (1.2109075331 : ℝ) (2.5100487975 : ℝ) ((12 : ℝ) / 2 - 1) (0.1448139376 : ℝ) (0.6018346148 : ℝ) (-0.3468435567 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_114.1 cosT_74.2 cosT_154.2 (by norm_num) c0.1 (by norm_num) (by norm_num)
      have c2 := phi_cell h R K (0.3067169779 : ℝ) (0.306717128 : ℝ) (1.1270462422 : ℝ) (1.1270464398 : ℝ) (0.135116616 : ℝ) (0.1351168388 : ℝ) (154 / 80 : ℝ) (74 / 80 : ℝ) (34 / 80 : ℝ) (2.5100487975 : ℝ) (3.850485225 : ℝ) ((12 : ℝ) / 2 - 1) (0.6017316643 : ℝ) (0.9110387382 : ℝ) (-0.3468435567 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_74.1 cosT_34.2 cosT_154.2 (by norm_num) c1.1 (by norm_num) (by norm_num)
      have c3 := phi_cell h R K (0.3067169779 : ℝ) (0.306717128 : ℝ) (1.1270462422 : ℝ) (1.1270464398 : ℝ) (0.135116616 : ℝ) (0.1351168388 : ℝ) (154 / 80 : ℝ) (34 / 80 : ℝ) (0 : ℝ) (3.850485225 : ℝ) (4.9983889987 : ℝ) ((12 : ℝ) / 2 - 1) (0.9110181112 : ℝ) (1 : ℝ) (-0.3468435567 : ℝ) h0 K0 R1 hhl hhu hRl hRh hKl hKu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) cosT_34.1 (le_of_eq Real.cos_zero) cosT_154.2 (by norm_num) c2.1 (by norm_num) (by norm_num)
      intro z hz1 hz2
      rcases le_or_gt z (Real.pi - (114 / 80 : ℝ)) with r0 | r0
      · exact c0.2 z hz1 r0
      rcases le_or_gt z (Real.pi - (74 / 80 : ℝ)) with r1 | r1
      · exact c1.2 z r0.le r1
      rcases le_or_gt z (Real.pi - (34 / 80 : ℝ)) with r2 | r2
      · exact c2.2 z r1.le r2
      exact c3.2 z r2.le hz2
    have := cover z hz1 (by linarith)
    linarith
  · intro ho; exact absurd ho (by decide)


/-- **First servant, greedy steps and the count of servants**, 4 ≤ n ≤ 12. -/
theorem count_small (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 12) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + ((n : ℝ) / 2 - 1)) ∧
      (Odd n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + (((n : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hc : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact count_n4 h R K hh hR hK
  · exact count_n5 h R K hh hR hK
  · exact count_n6 h R K hh hR hK
  · exact count_n7 h R K hh hR hK
  · exact count_n8 h R K hh hR hK
  · exact count_n9 h R K hh hR hK
  · exact count_n10 h R K hh hR hK
  · exact count_n11 h R K hh hR hK
  · exact count_n12 h R K hh hR hK

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
