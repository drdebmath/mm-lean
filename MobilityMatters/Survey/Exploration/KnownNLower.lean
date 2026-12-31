module

public import MobilityMatters.Formalization.Claims.Exploration.KnownN
public import MobilityMatters.Survey.Exploration.KnownSize

@[expose] public section

/-!
# The known-n memory lower bound: `(log n)^(1-ε)` bits do not suffice

[Disser2019Pebbles] Corollary 25, p. 33 (with p. 4 crediting Fraigniaud et al. for
`Ω(log n)`): for every `ε > 0` no agent with `O((log n)^(1-ε))` bits of memory explores every
graph with at most `n` nodes.  Here the row is derived from the in-repo counting result
`KnownSize.known_n_memory_question` (`NeedsOmega` of the memory by `log₂ size` in `model_known_n`),
by the one analytic step `(log n)^(1-ε) = o(log n)` (`growth`).

Where the bound comes from: the `Ω(log n)` of `known_n_memory_question` is the one proved in
`KnownMemoryBridge` over the generated model (declared state count: engine finding
GA-boundn-bits, memory under `bound-n` is the declared state count and the entry port is
uncounted storage of `log₂(D+1)` bits; this does not affect a lower bound over the witness
cycles, whose arrival port carries no information, finding E4).  This file adds no new
combinatorics.

The row is Corollary 25 as printed (`¬ O((log n)^(1-ε))`), not the survey's eventual
`ω((log n)^(1-ε))` reading.

| source | Lean name | status |
|---|---|---|
| [Disser2019Pebbles] Cor. 25 p. 33 (via `known_n_memory_question`) | `obligation_lb_known_n` (type: `Claims.exploration.obligation_lb_Disser2019Pebbles_known_n_0`) | PROVED |
| `(log n)^(1-ε) = o(log n)` | `growth` | PROVED |
-/

namespace MobilityMatters.Survey.Exploration.KnownNLower

open MobilityMatters.Formalization
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.KnownSize

/-- For every `ε > 0` and constant `K`, `K * ⌊L^(1-ε)⌋ + K < L` for all large `L`. -/
theorem growth (ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    ∃ m : ℕ, ∀ L : ℕ, m ≤ L → K * ⌊((L : ℝ) ^ (1 - ε))⌋₊ + K < L := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min ε (1 / 2) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact lt_min hε (by norm_num)
  have hδε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - δ := ⟨_, rfl⟩
  refine ⟨⌈((2 * K + 1 : ℝ)) ^ (1 / δ)⌉₊ + 1, fun L hL => ?_⟩
  have hLge : 1 ≤ (L : ℝ) := by
    have : 1 ≤ L := by omega
    exact_mod_cast this
  have hLpos : (0 : ℝ) < L := by linarith
  have hlt : ((2 * K + 1 : ℝ)) ^ (1 / δ) < (L : ℝ) := by
    have h1 : ((2 * K + 1 : ℝ)) ^ (1 / δ) ≤ ⌈((2 * K + 1 : ℝ)) ^ (1 / δ)⌉₊ := Nat.le_ceil _
    have h2 : (⌈((2 * K + 1 : ℝ)) ^ (1 / δ)⌉₊ : ℝ) < L := by
      have : ⌈((2 * K + 1 : ℝ)) ^ (1 / δ)⌉₊ < L := by omega
      exact_mod_cast this
    linarith
  have hpow : (2 * K + 1 : ℝ) < (L : ℝ) ^ δ := by
    have hbase : (0 : ℝ) ≤ ((2 * K + 1 : ℝ)) ^ (1 / δ) := by positivity
    calc (2 * K + 1 : ℝ) = (((2 * K + 1 : ℝ)) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hδpos.ne',
            Real.rpow_one]
      _ < (L : ℝ) ^ δ := Real.rpow_lt_rpow hbase hlt hδpos
  have hmul : (L : ℝ) ^ δ * (L : ℝ) ^ a = L := by
    rw [← Real.rpow_add hLpos]
    have : δ + a = 1 := by rw [ha]; ring
    rw [this, Real.rpow_one]
  have hapos : 0 < (L : ℝ) ^ a := Real.rpow_pos_of_pos hLpos a
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ha1 : 1 ≤ (L : ℝ) ^ a := Real.one_le_rpow hLge ha0
  have hfl : (⌊((L : ℝ) ^ (1 - ε))⌋₊ : ℝ) ≤ (L : ℝ) ^ a := by
    calc (⌊((L : ℝ) ^ (1 - ε))⌋₊ : ℝ) ≤ (L : ℝ) ^ (1 - ε) :=
          Nat.floor_le (Real.rpow_nonneg hLpos.le _)
      _ ≤ (L : ℝ) ^ a :=
          Real.rpow_le_rpow_of_exponent_le hLge (by rw [ha]; linarith)
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have key : (K : ℝ) * ⌊((L : ℝ) ^ (1 - ε))⌋₊ + K < L := by
    have e1 : (K : ℝ) * ⌊((L : ℝ) ^ (1 - ε))⌋₊ ≤ K * (L : ℝ) ^ a :=
      mul_le_mul_of_nonneg_left hfl hK
    have e2 : (K : ℝ) ≤ K * (L : ℝ) ^ a := by nlinarith
    have e3 : (2 * K + 1 : ℝ) * (L : ℝ) ^ a < (L : ℝ) ^ δ * (L : ℝ) ^ a :=
      mul_lt_mul_of_pos_right hpow hapos
    nlinarith [e1, e2, e3, hmul, hapos]
  exact_mod_cast key

/-- **[Disser2019Pebbles] Corollary 25, p. 33**, over `model_known_n`: for every `ε > 0` no
algorithm family meets the goal on all admitted instances with memory
`O(⌊(log₂ n)^(1-ε)⌋)` bits. -/
theorem obligation_lb_known_n :
    Claims.exploration.obligation_lb_Disser2019Pebbles_known_n_0 model_known_n
      model_known_n_assumptions := by
  intro ε hε hclaim
  obtain ⟨alg, C, _, _, ⟨C', hC'⟩, _, hsolve⟩ := hclaim
  have hsol : ∀ w, model_known_n.admits alg w → model_known_n.Solves alg w :=
    fun w hw => hsolve w ⟨hw, trivial⟩
  obtain ⟨c, hc, hN⟩ := known_n_memory_question alg hsol
  obtain ⟨m, hm⟩ := growth ε hε (c * C' + c)
  obtain ⟨w, hadm, hsize, hle⟩ := hN (2 ^ m)
  have hbits : model_known_n.bits alg w ≤
      C' * ⌊((Nat.log2 (model_known_n.size w) : ℝ) ^ (1 - ε))⌋₊ + C' :=
    hC' w ⟨hadm, trivial⟩
  have hle' : Nat.log2 (model_known_n.size w) ≤ c * model_known_n.bits alg w + c := hle
  have hL : m ≤ Nat.log2 (model_known_n.size w) := by
    have hpos : 0 < 2 ^ m := by positivity
    have hne : model_known_n.size w ≠ 0 := by omega
    exact (Nat.le_log2 hne).2 hsize
  have h1 := hm _ hL
  have h2 : c * model_known_n.bits alg w ≤
      c * (C' * ⌊((Nat.log2 (model_known_n.size w) : ℝ) ^ (1 - ε))⌋₊ + C') :=
    Nat.mul_le_mul_left c hbits
  nlinarith [h1, h2, hle']

end MobilityMatters.Survey.Exploration.KnownNLower
