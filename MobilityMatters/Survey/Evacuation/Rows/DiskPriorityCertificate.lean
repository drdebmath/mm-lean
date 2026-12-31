module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.ToIntervalMod
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityChains

@[expose] public section

/-!
# Priority evacuation of the disk: the covering certificate of [Czyzowicz2018Priority] Thm 1

Hub task 519 (subtask); used by `DiskPriorityExploration.priority_exploration`. Pure real analysis behind the exploration of
`DiskPriorityExploration.priority_exploration`. With `n` servants and the bound
`B = 2 + 4(√2 - 1)π/n`:

* the queen waits at the centre until the time `t₀`, then walks at unit speed towards the point
  `(-1, 0)` and stops there; at the time `t` she is at `(-queenS t₀ t, 0)`,
  `queenS t₀ t = max 0 (min 1 (t - t₀))`;
* servant `j` walks to the point of the unit circle at the angle `θ j` (time `1`) and then along
  the circle at unit speed in the direction `σ j = ±1`; at the time `1 + d` it is at the angle
  `θ j + σ j * d`.

The point at the angle `φ` is at the squared distance `1 + s² + 2 s cos φ` from the queen at
`(-s, 0)`. The certificate says: every point of the circle is reached by some servant at a time
`1 + d` at which the queen is within `B - (1 + d)` of it.

Proof: `certificate_of_chains` (bookkeeping: angles reduced modulo `2π`, servants indexed in
`Fin n`) from two chains of servants, `DiskPriorityChains.priority_chains` (subtask hub #531,
PROVED there, the real analysis of the paper's Algorithm 2).

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2018Priority] Thm 1 covering (pp. 4-13), every `n ≥ 4` (finite-n argument, not the paper's asymptotic one) | `priority_certificate` | PROVED (via `priority_chains`, subtask #531, sorry-free) |
| bookkeeping: chains to certificate | `chain_index`, `certificate_of_chains` | PROVED |
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- How far the queen has walked from the centre towards `(-1, 0)` at the time `t`, when she
starts at the time `t₀`. -/
noncomputable def queenS (t₀ t : ℝ) : ℝ := max 0 (min 1 (t - t₀))

/-- A chain with `0 < m` servants reaching from `x 0 ≥ L` down to `x m ≤ 0` has, for each
`ψ ∈ [0, L]`, a servant `k < m` whose arc `[x (k+1), x k]` contains `ψ`. -/
theorem chain_index (x : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (L : ℝ) (hL : L ≤ x 0) (hx : x m ≤ 0)
    (ψ : ℝ) (h0 : 0 ≤ ψ) (hψ : ψ ≤ L) : ∃ k < m, x (k + 1) ≤ ψ ∧ ψ ≤ x k := by
  classical
  have hex : ∃ k, x (k + 1) ≤ ψ := ⟨m - 1, by rw [Nat.sub_add_cancel hm]; linarith⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · have := Nat.find_min' hex (show x (m - 1 + 1) ≤ ψ by rw [Nat.sub_add_cancel hm]; linarith)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; linarith
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel h] at hmin
      linarith [not_le.mp hmin]

/-- Two chains covering `[0, L₁]` and `[0, L₂]` with `L₁ + L₂ ≥ 2π` give the certificate. -/
theorem certificate_of_chains (n : ℕ) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (m₁ m₂ : ℕ) (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (hm : m₁ + m₂ ≤ n) (L₁ L₂ : ℝ) (hL : 2 * Real.pi ≤ L₁ + L₂)
    (c₁ : HalfCover n t₀ m₁ L₁) (c₂ : HalfCover n t₀ m₂ L₂) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∃ θ σ : Fin n → ℝ, (∀ j, σ j = 1 ∨ σ j = -1) ∧
      ∀ φ : ℝ, ∃ j : Fin n, ∃ d : ℝ, 0 ≤ d ∧
        Real.cos (θ j + σ j * d) = Real.cos φ ∧ Real.sin (θ j + σ j * d) = Real.sin φ ∧
        1 + d + Real.sqrt (1 + queenS t₀ (1 + d) ^ 2 + 2 * queenS t₀ (1 + d) * Real.cos φ) ≤
          (2 : ℝ) + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) := by
  classical
  obtain ⟨x₁, hx₁0, hx₁m, hx₁⟩ := c₁
  obtain ⟨x₂, hx₂0, hx₂m, hx₂⟩ := c₂
  refine ⟨t₀, ht₀, fun j => if (j : ℕ) < m₁ then Real.pi - x₁ j else Real.pi + x₂ (j - m₁),
    fun j => if (j : ℕ) < m₁ then 1 else -1, fun j => by by_cases h : (j : ℕ) < m₁ <;> simp [h],
    fun φ => ?_⟩
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set φ' := toIcoMod hp (Real.pi - L₁) φ with hφ'
  have hmem := toIcoMod_mem_Ico hp (Real.pi - L₁) φ
  rw [← hφ'] at hmem
  have hdec := toIcoMod_add_toIcoDiv_zsmul hp (Real.pi - L₁) φ
  rw [← hφ', zsmul_eq_mul] at hdec
  have hcos : Real.cos φ = Real.cos φ' := by
    rw [← hdec, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin φ = Real.sin φ' := by
    rw [← hdec, Real.sin_add_int_mul_two_pi]
  rw [hcos, hsin]
  rcases le_or_gt φ' Real.pi with hle | hlt
  · -- first chain, ψ = π - φ'
    obtain ⟨k, hk, hk1, hk2⟩ :=
      chain_index x₁ m₁ h₁ L₁ hx₁0 hx₁m (Real.pi - φ') (by linarith) (by linarith [hmem.1])
    have hok := hx₁ k hk (Real.pi - φ') (by linarith) hk1 hk2
    refine ⟨⟨k, by omega⟩, x₁ k - (Real.pi - φ'), by linarith, ?_, ?_, ?_⟩
    · simp only [hk, ite_true]; congr 1; ring
    · simp only [hk, ite_true]; congr 1; ring
    · have hc : Real.cos φ' = - Real.cos (Real.pi - φ') := by rw [Real.cos_pi_sub]; ring
      unfold ChainArcOK at hok
      unfold queenS
      rw [hc]
      convert hok using 4; ring_nf
  · -- second chain, ψ = φ' - π
    obtain ⟨k, hk, hk1, hk2⟩ :=
      chain_index x₂ m₂ h₂ L₂ hx₂0 hx₂m (φ' - Real.pi) (by linarith) (by linarith [hmem.2])
    have hok := hx₂ k hk (φ' - Real.pi) (by linarith) hk1 hk2
    have hk' : ¬ (m₁ + k < m₁) := by omega
    refine ⟨⟨m₁ + k, by omega⟩, x₂ k - (φ' - Real.pi), by linarith, ?_, ?_, ?_⟩
    · simp only [hk', ite_false, Nat.add_sub_cancel_left]; congr 1; ring
    · simp only [hk', ite_false, Nat.add_sub_cancel_left]; congr 1; ring
    · have hc : Real.cos φ' = - Real.cos (φ' - Real.pi) := by rw [Real.cos_sub_pi]; ring
      unfold ChainArcOK at hok
      unfold queenS
      rw [hc]
      convert hok using 4; ring_nf

/-- **The covering certificate of [Czyzowicz2018Priority] Theorem 1**, for `n ≥ 4` servants. -/
theorem priority_certificate (n : ℕ) (hn : 4 ≤ n) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∃ θ σ : Fin n → ℝ, (∀ j, σ j = 1 ∨ σ j = -1) ∧
      ∀ φ : ℝ, ∃ j : Fin n, ∃ d : ℝ, 0 ≤ d ∧
        Real.cos (θ j + σ j * d) = Real.cos φ ∧ Real.sin (θ j + σ j * d) = Real.sin φ ∧
        1 + d + Real.sqrt (1 + queenS t₀ (1 + d) ^ 2 + 2 * queenS t₀ (1 + d) * Real.cos φ) ≤
          (2 : ℝ) + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) := by
  obtain ⟨t₀, ht₀, m₁, m₂, h₁, h₂, hm, L₁, L₂, hL, c₁, c₂⟩ := priority_chains n hn
  exact certificate_of_chains n t₀ ht₀ m₁ m₂ h₁ h₂ hm L₁ L₂ hL c₁ c₂

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
