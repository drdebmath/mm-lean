module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 completions, the edge-count step of Lemma 5.2.24 (12 | n)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.24 p. 50 (counting step). Subtask of #1171 (`pt3_centre`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.24 p. 50 (two sectors span exactly three marked edges; antipodal class points on opposite edges) | `p3c_count` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem p3c_count {m N : ℕ} (hm : 0 < m) (h4 : 4 ∣ m) (hN : 2 * N = 3 * m) (B : ℕ → ℤ)
    (hwrap : ∀ k, B (k + m) = B k + N) (h3 : ∀ k, 3 ≤ B (k + 2) - B k) :
    ∀ k, B (k + 2) = B k + 3 ∧ 2 * B (k + m / 2) = 2 * B k + N := by
  have hstep : ∀ k, B (k + 2) = B k + 3 := by
    intro j
    have htel : ∀ t, (∑ i ∈ Finset.range t, (B (j + i + 2) - B (j + i))) =
        B (j + t) + B (j + t + 1) - B j - B (j + 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih]
        have e1 : B (j + (t + 1)) = B (j + t + 1) := by
          rw [show j + (t + 1) = j + t + 1 by omega]
        have e2 : B (j + (t + 1) + 1) = B (j + t + 2) := by
          rw [show j + (t + 1) + 1 = j + t + 2 by omega]
        rw [e1, e2]
        ring
    have hsum := htel m
    have hw0 := hwrap j
    have hw1 := hwrap (j + 1)
    have e3 : j + 1 + m = j + m + 1 := by omega
    rw [e3] at hw1
    rw [hw0, hw1] at hsum
    have hsum' : (∑ i ∈ Finset.range m, (B (j + i + 2) - B (j + i))) =
        ∑ _i ∈ Finset.range m, (3 : ℤ) := by
      rw [hsum, Finset.sum_const, Finset.card_range]
      simp only [nsmul_eq_mul]
      have : (2 * N : ℤ) = 3 * m := by exact_mod_cast hN
      linarith
    have hle : ∀ i ∈ Finset.range m, (3 : ℤ) ≤ B (j + i + 2) - B (j + i) :=
      fun i _ => h3 (j + i)
    have hall := (Finset.sum_eq_sum_iff_of_le hle).1 hsum'.symm
    have h0 := hall 0 (Finset.mem_range.2 hm)
    simp only [add_zero] at h0
    linarith
  have hiter : ∀ k i, B (k + 2 * i) = B k + 3 * i := by
    intro k i
    induction i with
    | zero => simp
    | succ i ih =>
      have e : k + 2 * (i + 1) = k + 2 * i + 2 := by ring
      rw [e, hstep, ih]
      push_cast
      ring
  intro k
  refine ⟨hstep k, ?_⟩
  obtain ⟨q, hq⟩ := h4
  have hm2 : m / 2 = 2 * q := by omega
  have hNq : N = 6 * q := by omega
  rw [hm2, hiter, hNq]
  push_cast
  ring

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
