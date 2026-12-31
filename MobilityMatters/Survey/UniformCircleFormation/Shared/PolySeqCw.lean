module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLockedGeom

@[expose] public section

/-!
# Clockwise sequences: injectivity and the polygon angle formula

Source: helper lemmas for [Flocchini2017Uniform] (arXiv version), Observation 4.1.15 p. 27 and
Proposition 4.1.18 pp. 27-29 (no statement of their own in the paper). They replace the private
copies `lc_seq_inj`, `lc_poly_seq_cw` (`AsyncCircleLockedCore`) and `mlbo_seq_inj`,
`mlbo_poly_seq_cw` (`AsyncManyLinkLockedBi`) (hub task #6734).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_seq_inj` | PROVED |
| helper (no paper statement) | `ucf_poly_seq_cw` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If `S` is not co-radial, `cwSeq S x` is injective on indices below `S.card`. -/
theorem ucf_seq_inj {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S)
    {i j : ℕ} (hi : i < S.card) (hj : j < S.card) (h : cwSeq S x i = cwSeq S x j) : i = j := by
  have := fc_seq_rank hC hx i hi
  rw [h, fc_seq_rank hC hx j hj] at this
  exact this.symm

/-- In a regular `n`-gon (`n ≥ 2`), the `m`-th clockwise successor of a vertex, `m < n`, lies at
clockwise angle `2 m π / n` from it. -/
theorem ucf_poly_seq_cw (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {x : P} (hx : x ∈ (Finset.range n).image (polyVertex c r φ n)) :
    ∀ m, m < n → cw c x (cwSeq ((Finset.range n).image (polyVertex c r φ n)) x m) =
      2 * m * Real.pi / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  intro m
  induction m with
  | zero =>
    intro _
    show cw c x x = _
    rw [fc_cw_self]
    simp
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have hstep := lct_poly_step c hr φ hn (fc_seq_mem hx m)
    rw [← fc_seq_succ] at hstep
    have htr := fc_cw_trans c x (cwSeq ((Finset.range n).image (polyVertex c r φ n)) x m)
      (cwSeq ((Finset.range n).image (polyVertex c r φ n)) x (m + 1))
    rw [hstep, ih'] at htr
    have mt := fc_cw_mem c x (cwSeq ((Finset.range n).image (polyVertex c r φ n)) x (m + 1))
    have hm' : ((m : ℝ) + 1) < n := by exact_mod_cast hm
    have hpi := Real.pi_pos
    have e1 : 2 * (m : ℝ) * Real.pi / n + 2 * Real.pi / n = 2 * ((m : ℝ) + 1) * Real.pi / n := by
      field_simp
    have e2 : 2 * ((m : ℝ) + 1) * Real.pi / n < 2 * Real.pi := by
      rw [div_lt_iff₀ hnpos]
      nlinarith
    have e3 : 0 ≤ 2 * (m : ℝ) * Real.pi / n := by positivity
    have e4 : 0 < 2 * Real.pi / n := by positivity
    have mt0 := mt.1
    push_cast
    by_cases hd : 0 ≤ cw c x (cwSeq ((Finset.range n).image (polyVertex c r φ n)) x (m + 1)) -
        2 * (m : ℝ) * Real.pi / n
    · rw [fc_tm_nonneg hd (by linarith)] at htr
      linarith
    · push Not at hd
      rw [fc_tm_neg (by linarith) hd] at htr
      linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
