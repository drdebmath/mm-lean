module

public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityCountLarge
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityCountSmall

@[expose] public section

/-!
# Priority evacuation of the disk: counting servants for [Czyzowicz2018Priority] Thm 1

Hub task 532 (subtask of 531). The geometry of the chains of `DiskPriorityChains.lean` is solved there:
with the queen started at the time `t₀ = 1 + h` (`0 ≤ h ≤ 4(√2 - 1)π/n`), the servant at the angle
`x ≥ ψ` (from `(-1, 0)`) at the time `1` covers the angle `ψ` in time exactly when
`x - ψ ≤ chainAllow n h ψ`, where, with `R = 1 + 4(√2 - 1)π/n - h` and `K = (R² - 1)/2`,
`chainAllow n h ψ = h + K/(R - cos ψ)` if `K ≤ R - cos ψ` (the queen is still walking) and
`h + R - √(2 - 2 cos ψ)` otherwise (the queen has reached `(-1, 0)`).
What remains is pure counting: chains of servants for this allowance with `L₁ + L₂ ≥ 2π`.

Source: [Czyzowicz2018Priority] Thm 1 (p. 6), Algorithm 2 and its analysis (pp. 5-13); the paper
proves the bound only asymptotically, for even `n`; here every `n ≥ 4` is required.

| source | Lean name | status |
| --- | --- | --- |
| Czyzowicz2018Priority Thm 1 (p. 6), Algorithm 2, analysis pp. 5-13: two chains of `m₁ + m₂ ≤ n` servants cover `[0, L₁]` and `[0, L₂]` with `L₁ + L₂ ≥ 2π`, at `h = 2(2 - √2)π/n`, every `n ≥ 4` | `allow_chains` | PROVED (from the four subtask results below, all sorry-free) |
| potential step `Φ(y + potA y) ≥ Φ(y) + 1` on `[0, π]` | `pot_step` (`DiskPriorityPotential.lean`, subtasks 549-551) | PROVED |
| closed form of `∫ dt/potA` (`P = hR + K`) | `integral_inv_potA` (`DiskPriorityPotentialIntegral.lean`, 546) | PROVED |
| first servant, greedy steps and the count, `n ≥ 13` | `count_large` (`DiskPriorityCountLarge.lean`, 547) | PROVED |
| first servant, greedy steps and the count, `4 ≤ n ≤ 12` | `count_small` (`DiskPriorityCountSmall.lean`, 548) | PROVED |

Where the bound comes from. At `h = 2(2 - √2)π/n` the first-order continuum count
`∫₀^π dψ/chainAllow ψ` is exactly tight against the `n/2` budget, so the proof needs the
discrete gain of judging each arc at its lower end; that gain is what the greedy chain
`y ↦ y + potA y` of the walking regime exploits, through the potential
`Φ = ∫₀^ψ dt/potA + (log potA ψ)/2`, which rises by at least `1` per servant (`pot_step`).
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- `R = B - t₀ = 1 + 4(√2 - 1)π/n - h`: the time left after the queen starts at `t₀ = 1 + h`. -/
noncomputable def chainR (n : ℕ) (h : ℝ) : ℝ :=
  1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h

/-- `K = (R² - 1)/2`. -/
noncomputable def chainK (n : ℕ) (h : ℝ) : ℝ :=
  (chainR n h ^ 2 - 1) / 2

/-- The allowance at the angle `ψ`: a servant at the angle `x ≥ ψ` at the time `1` covers `ψ`
within the deadline when `x - ψ ≤ chainAllow n h ψ`. -/
noncomputable def chainAllow (n : ℕ) (h ψ : ℝ) : ℝ :=
  h + if chainK n h ≤ chainR n h - Real.cos ψ then chainK n h / (chainR n h - Real.cos ψ)
    else chainR n h - Real.sqrt (2 - 2 * Real.cos ψ)

/-- `m` servants cover the angles `[0, L]` on one side for the allowance `chainAllow n h`. -/
def AllowCover (n : ℕ) (h : ℝ) (m : ℕ) (L : ℝ) : Prop :=
  ∃ x : ℕ → ℝ, L ≤ x 0 ∧ x m ≤ 0 ∧
    ∀ k < m, ∀ ψ : ℝ, 0 ≤ ψ → x (k + 1) ≤ ψ → ψ ≤ x k → x k - ψ ≤ chainAllow n h ψ

/-! ### Glue (proved here): the greedy chain from the potential

The analytic facts are the subtasks: `pot_step` (DiskPriorityPotential.lean), `count_large` and
`count_small` (DiskPriorityCountLarge/Small.lean, using `integral_inv_potA` of
DiskPriorityPotentialIntegral.lean, all four sorry-free). With them `allow_chains` is PROVED. -/

/-- The greedy step: `y ↦ y + potA y` below `π`, idle from `π` on. -/
noncomputable def potStep (h R K y : ℝ) : ℝ :=
  if y < Real.pi then y + potA h R K y else y


/-- Below `π` the greedy step moves from `y` to `y + potA h R K y`. -/
theorem potStep_of_lt {h R K y : ℝ} (hy : y < Real.pi) : potStep h R K y = y + potA h R K y := by
  unfold potStep; simp [hy]

/-- From `π` on (when `y < π` fails) the greedy step leaves `y` unchanged. -/
theorem potStep_of_not_lt {h R K y : ℝ} (hy : ¬ y < Real.pi) : potStep h R K y = y := by
  unfold potStep; simp [hy]

/-- The greedy chain `0, y₁, step y₁, step² y₁, …` (positions of the servants, from `0` up). -/
noncomputable def potChain (h R K y₁ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (potStep h R K)^[j] y₁

/-- The parameters at `h = 2(2 - √2)π/n`: `0 ≤ h ≤ 4(√2 - 1)π/n` and `1 ≤ R`. -/
theorem chain_params (n : ℕ) (hn : 0 < n) :
    0 ≤ 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ) ∧
      2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ) ≤ (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) ∧
      1 ≤ chainR n (2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith
  have hs43 : 4 / 3 ≤ Real.sqrt 2 := by nlinarith
  have hpi := Real.pi_pos
  refine ⟨by positivity, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ hn'.le
    nlinarith
  · unfold chainR
    have : 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ) ≤ (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn'.le
      nlinarith
    linarith

/-- `potA h R K ψ` is nonnegative for `0 ≤ h`, `1 ≤ R` and `0 ≤ K`. -/
theorem potA_nonneg {h R K : ℝ} (hh : 0 ≤ h) (hR : 1 ≤ R) (hK : 0 ≤ K) (ψ : ℝ) :
    0 ≤ potA h R K ψ := by
  unfold potA
  have : 0 ≤ R - Real.cos ψ := by linarith [Real.cos_le_one ψ]
  positivity

/-- The greedy step never moves backwards: `y ≤ potStep h R K y` (for `0 ≤ h`, `1 ≤ R`, `0 ≤ K`). -/
theorem le_potStep {h R K : ℝ} (hh : 0 ≤ h) (hR : 1 ≤ R) (hK : 0 ≤ K) (y : ℝ) :
    y ≤ potStep h R K y := by
  unfold potStep
  split_ifs
  · linarith [potA_nonneg hh hR hK y]
  · exact le_rfl

/-- Every iterate of the greedy step stays at or above the start: `y ≤ (potStep h R K)^[j] y`. -/
theorem le_iterate_potStep {h R K : ℝ} (hh : 0 ≤ h) (hR : 1 ≤ R) (hK : 0 ≤ K) (y : ℝ) (j : ℕ) :
    y ≤ (potStep h R K)^[j] y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_potStep hh hR hK _)

/-- The iterates of the greedy step are monotone in the number of steps: `step^[j] y ≤ step^[j+1] y`. -/
theorem iterate_potStep_mono {h R K : ℝ} (hh : 0 ≤ h) (hR : 1 ≤ R) (hK : 0 ≤ K) (y : ℝ) (j : ℕ) :
    (potStep h R K)^[j] y ≤ (potStep h R K)^[j + 1] y := by
  rw [Function.iterate_succ_apply']
  exact le_potStep hh hR hK _

/-- Along the chain the potential rises by one per servant while below `π`. -/
theorem potPhi_iterate {h R K y₁ : ℝ} (hh : 0 ≤ h) (hR : 1 ≤ R) (hK : 0 ≤ K) (hy₁ : 0 ≤ y₁)
    (hstep : ∀ y, 0 ≤ y → y ≤ Real.pi → potPhi h R K y + 1 ≤ potPhi h R K (y + potA h R K y))
    (j : ℕ) (hj : (potStep h R K)^[j] y₁ < Real.pi) :
    potPhi h R K y₁ + (j : ℝ) ≤ potPhi h R K ((potStep h R K)^[j] y₁) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hle := iterate_potStep_mono hh hR hK y₁ j
    have hlt : (potStep h R K)^[j] y₁ < Real.pi := lt_of_le_of_lt hle hj
    have h0 : 0 ≤ (potStep h R K)^[j] y₁ := hy₁.trans (le_iterate_potStep hh hR hK y₁ j)
    have := hstep _ h0 hlt.le
    rw [Function.iterate_succ_apply']
    rw [potStep_of_lt hlt]
    push_cast
    linarith [ih hlt]

/-- The chain of the first `m` servants covers `[0, L]` for every `L` below its top. -/
theorem allowCover_potChain (n : ℕ) (h y₁ : ℝ) (hh : 0 ≤ h) (hR : 1 ≤ chainR n h)
    (hy₁π : y₁ < Real.pi)
    (hvalley : ∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + chainAllow n h ψ)
    (hsteps : ∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ →
      ψ ≤ y + potA h (chainR n h) (chainK n h) y →
        y + potA h (chainR n h) (chainK n h) y ≤ ψ + chainAllow n h ψ)
    (m : ℕ) (L : ℝ) (hL : L ≤ potChain h (chainR n h) (chainK n h) y₁ m) :
    AllowCover n h m L := by
  set R := chainR n h with hRdef
  set K := chainK n h with hKdef
  have hK : 0 ≤ K := by
    rw [hKdef]; unfold chainK; rw [← hRdef]; nlinarith
  -- the idle positions have a nonnegative allowance
  have hinv : ∀ i : ℕ, (potStep h R K)^[i] y₁ < Real.pi ∨
      0 ≤ chainAllow n h ((potStep h R K)^[i] y₁) := by
    intro i
    induction i with
    | zero => left; simpa using hy₁π
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      by_cases hlt : (potStep h R K)^[i] y₁ < Real.pi
      · rw [potStep_of_lt hlt]
        right
        have hy : y₁ ≤ (potStep h R K)^[i] y₁ := le_iterate_potStep hh hR hK y₁ i
        have := hsteps _ hy hlt _ (le_add_of_nonneg_right (potA_nonneg hh hR hK _)) le_rfl
        linarith
      · rw [potStep_of_not_lt hlt]
        exact ih
  refine ⟨fun k => potChain h R K y₁ (m - k), ?_, ?_, ?_⟩
  · simpa using hL
  · simp [potChain]
  · intro k hk ψ hψ0 hψ1 hψ2
    simp only at hψ1 hψ2 ⊢
    have e1 : m - k = (m - (k + 1)) + 1 := by omega
    rw [e1] at hψ2 ⊢
    rcases hj : m - (k + 1) with _ | i
    · rw [hj] at hψ2
      simp only [potChain, Function.iterate_zero, id_eq] at hψ2 ⊢
      have := hvalley ψ hψ0 hψ2
      linarith
    · rw [hj] at hψ1 hψ2
      simp only [potChain] at hψ1 hψ2 ⊢
      rw [Function.iterate_succ_apply'] at hψ2 ⊢
      by_cases hlt : (potStep h R K)^[i] y₁ < Real.pi
      · rw [potStep_of_lt hlt] at hψ2 ⊢
        have hy : y₁ ≤ (potStep h R K)^[i] y₁ := le_iterate_potStep hh hR hK y₁ i
        have := hsteps _ hy hlt ψ hψ1 hψ2
        linarith
      · rw [potStep_of_not_lt hlt] at hψ2 ⊢
        have hψ : ψ = (potStep h R K)^[i] y₁ := le_antisymm hψ2 hψ1
        subst hψ
        rcases hinv i with h' | h'
        · exact absurd h' hlt
        · linarith

/-- **Counting servants for [Czyzowicz2018Priority] Theorem 1**: for every `n ≥ 4` there are
`0 ≤ h ≤ 4(√2 - 1)π/n` and two chains of `m₁ + m₂ ≤ n` servants for the allowance
`chainAllow n h` covering `[0, L₁]` and `[0, L₂]` with `L₁ + L₂ ≥ 2π`. -/
theorem allow_chains (n : ℕ) (hn : 4 ≤ n) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) ∧
      ∃ m₁ m₂ : ℕ, 0 < m₁ ∧ 0 < m₂ ∧ m₁ + m₂ ≤ n ∧
        ∃ L₁ L₂ : ℝ, 2 * Real.pi ≤ L₁ + L₂ ∧ AllowCover n h m₁ L₁ ∧ AllowCover n h m₂ L₂ := by
  obtain ⟨hh0, hhc, hR1⟩ := chain_params n (by omega)
  set h := 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ) with hhdef
  set R := chainR n h with hRdef
  set K := chainK n h with hKdef
  have hK : 0 ≤ K := by
    rw [hKdef]; unfold chainK; rw [← hRdef]; nlinarith
  have hRe : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h := rfl
  have hKe : K = (R ^ 2 - 1) / 2 := rfl
  have hcount : ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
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
    rcases le_or_gt n 12 with h12 | h12
    · exact count_small n hn h12 h R K rfl hRe hKe
    · exact count_large n h12 h R K rfl hRe hKe
  obtain ⟨y₁, hy₁, hy₁π, hvalley, hsteps, heven, hodd⟩ := hcount
  have hstep : ∀ y, 0 ≤ y → y ≤ Real.pi → potPhi h R K y + 1 ≤ potPhi h R K (y + potA h R K y) :=
    fun y hy0 hyπ => pot_step n hn h R K rfl hRe hKe y hy0 hyπ
  have hcov := allowCover_potChain n h y₁ hh0 hR1 hy₁π hvalley hsteps
  refine ⟨h, hh0, hhc, ?_⟩
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- even `n = 2m`: two chains of `m` servants reach `π`
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have htop : Real.pi ≤ (potStep h R K)^[j] y₁ := by
      by_contra hlt'
      have hlt := lt_of_not_ge hlt'
      have h1 := potPhi_iterate hh0 hR1 hK hy₁.le hstep j hlt
      have h2 := heven ⟨j + 1, hm⟩ _ (le_iterate_potStep hh0 hR1 hK y₁ j) hlt
      have hnr : (n : ℝ) / 2 - 1 = (j : ℝ) := by rw [hm]; push_cast; ring
      rw [hnr] at h2
      linarith
    refine ⟨j + 1, j + 1, by omega, by omega, by omega, Real.pi, Real.pi, by linarith, ?_, ?_⟩
    · exact hcov _ _ htop
    · exact hcov _ _ htop
  · -- odd `n = 2m + 1`: chains of `m` and `m + 1` servants
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    set z := (potStep h R K)^[j] y₁ with hz
    by_cases hlt : z < Real.pi
    · have h1 := potPhi_iterate hh0 hR1 hK hy₁.le hstep j hlt
      have hnr : ((n : ℝ) - 1) / 2 - 1 = (j : ℝ) := by rw [hm]; push_cast; ring
      have h2 := hodd ⟨j + 1, hm⟩ z (le_iterate_potStep hh0 hR1 hK y₁ j) hlt (by rw [hnr]; exact h1)
      have hnext : (potStep h R K)^[j + 1] y₁ = z + potA h R K z := by
        rw [Function.iterate_succ_apply', ← hz]
        rw [potStep_of_lt hlt]
      refine ⟨j + 1, j + 2, by omega, by omega, by omega, z, z + potA h R K z, by linarith, ?_, ?_⟩
      · exact hcov _ _ le_rfl
      · exact hcov _ _ (by simp only [potChain]; rw [hnext])
    · replace hlt := le_of_not_gt hlt
      have hnext : z ≤ (potStep h R K)^[j + 1] y₁ := iterate_potStep_mono hh0 hR1 hK y₁ j
      refine ⟨j + 1, j + 2, by omega, by omega, by omega, Real.pi, Real.pi, by linarith, ?_, ?_⟩
      · exact hcov _ _ hlt
      · exact hcov _ _ (hlt.trans hnext)

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
