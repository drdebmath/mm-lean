module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Uniform circle formation: the clockwise gaps of a non-Co-radial set sum to `2π`

Shared proof of the lemma that was copied as `bas_sum`, `eqc_sum`, `p4e_sum`, `p4s_sum`,
`p3e_sum`, `p3s_sum` in the Async pre-regular cover files (cleanup #4822). Source:
[Flocchini2017Uniform] §4.1 (angle sequences).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 (reversing a clockwise angle) | `ucf_cw_rev` | PROVED |
| §4.1 (clockwise angle from `y` increases along `cwSeq`) | `ucf_cw_mono` | PROVED |
| §4.1 (telescoping of the gaps) | `ucf_cw_partial` | PROVED |
| §4.1 (the `|S|` gaps sum to `2π`) | `ucf_cw_sum` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Reversing a nonzero clockwise angle: if `cw c a b ≠ 0`, then `cw c b a = 2 * π - cw c a b`. -/
theorem ucf_cw_rev {c a b : P} (h : cw c a b ≠ 0) : cw c b a = 2 * Real.pi - cw c a b := by
  have hm := fc_cw_mem c a b
  rw [fc_cw_trans c a b a, fc_cw_self, zero_sub,
    fc_tm_neg (by linarith) (by have := lt_of_le_of_ne hm.1 (Ne.symm h); linarith)]
  ring

/-- For a non-Co-radial finite set `S`, the clockwise angle from `y` to `cwSeq S y i` strictly
increases with `i` while `i + 1 < S.card`. -/
theorem ucf_cw_mono {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) {i : ℕ}
    (hi : i + 1 < S.card) :
    cw (center S) y (cwSeq S y i) < cw (center S) y (cwSeq S y (i + 1)) := by
  by_contra h
  push Not at h
  have h1 := fc_seq_rank hC hy i (by omega)
  have h2 := fc_seq_rank hC hy (i + 1) hi
  have hsub : (S.filter fun z => cw (center S) y z < cw (center S) y (cwSeq S y (i + 1))) ⊆
      (S.filter fun z => cw (center S) y z < cw (center S) y (cwSeq S y i)) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_of_lt_of_le hz.2 h⟩
  have := Finset.card_le_card hsub
  omega

/-- The clockwise angle from `y` to `cwSeq S y i` is the telescoping sum of the consecutive
clockwise gaps, for `i < S.card`. -/
theorem ucf_cw_partial {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) :
    ∀ i, i < S.card → cw (center S) y (cwSeq S y i) =
      ∑ l ∈ Finset.range i, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) := by
  intro i
  induction i with
  | zero => intro _; simp [cwSeq, fc_cw_self]
  | succ i ih =>
    intro hi
    rw [Finset.sum_range_succ, ← ih (by omega)]
    have hlt := ucf_cw_mono hC hy hi
    have hm1 := fc_cw_mem (center S) y (cwSeq S y i)
    have hm2 := fc_cw_mem (center S) y (cwSeq S y (i + 1))
    rw [fc_cw_trans (center S) y (cwSeq S y i) (cwSeq S y (i + 1)),
      fc_tm_nonneg (by linarith) (by linarith)]
    ring

/-- In a non-Co-radial set `S` with at least two points, the clockwise gaps around `cwSeq S y`
sum to `2 * π`. -/
theorem ucf_cw_sum {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) (h2 : 2 ≤ S.card) :
    ∑ l ∈ Finset.range S.card, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      2 * Real.pi := by
  obtain ⟨N, hN⟩ : ∃ N, S.card = N + 1 := ⟨S.card - 1, by omega⟩
  rw [hN, Finset.sum_range_succ, ← ucf_cw_partial hC hy N (by omega)]
  have hcard : cwSeq S y (N + 1) = y := by rw [← hN]; exact fc_seq_card hC hy
  rw [hcard]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hlt := ucf_cw_mono hC hy (i := M) (by omega)
  have hm := fc_cw_mem (center S) y (cwSeq S y M)
  rw [ucf_cw_rev (c := center S) (a := y) (b := cwSeq S y (M + 1)) (by linarith)]
  ring

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
