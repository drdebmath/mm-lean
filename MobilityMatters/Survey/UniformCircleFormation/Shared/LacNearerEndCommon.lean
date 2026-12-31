module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfstepSymmetry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Nearest quarter end and line-distance order on the circle

Helpers for Flocchini2017Uniform, §4.1 (target maps, pp. 25-27); no paper statement of their own.
Shared by the five `AsyncManyLink*` files that each carried a copy (cleanup #6782).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lac_line_le` | PROVED |
| helper (no paper statement) | `ucf_lac_nearer_end` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Comparing line distances is comparing depths: under `hr : 0 < r`, `hs : 0 < s`, `hx : ‖x - c‖ = r` and `hy : ‖y - c‖ = r`, `lineDist c (lacPolar 0 s a) x ≤ lineDist c (lacPolar 0 s a) y` if and only if `ulhsDepth (cw c (lacPolar c r a) x) ≤ ulhsDepth (cw c (lacPolar c r a) y)`. -/
theorem ucf_lac_line_le {c x y : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - c‖ = r) (hy : ‖y - c‖ = r) (a : ℝ) :
    lineDist c (lacPolar 0 s a) x ≤ lineDist c (lacPolar 0 s a) y ↔
      ulhsDepth (cw c (lacPolar c r a) x) ≤ ulhsDepth (cw c (lacPolar c r a) y) := by
  rw [ulhs_line_depth hr hs hx, ulhs_line_depth hr hs hy]
  have hmem (z : P) : ulhsDepth (cw c (lacPolar c r a) z) ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    obtain ⟨h0, h1⟩ := ulhs_depth_bounds (ucf_cw_mem c (lacPolar c r a) z).1
      (ucf_cw_mem c (lacPolar c r a) z).2.le
    exact ⟨by linarith [Real.pi_pos], h1⟩
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left
      (Real.strictMonoOn_sin (hmem y) (hmem x) hn) (mul_pos hs hr))
  · intro h
    exact mul_le_mul_of_nonneg_left
      (Real.strictMonoOn_sin.monotoneOn (hmem x) (hmem y) h) (mul_pos hs hr).le

/-- The quarter representative of `d` in the quarter of `q` is strictly nearer to `q` than any other quarter representative: if `0 < ulhsDepth q < Real.pi / 2`, `0 < d < Real.pi / 2`, `u` is one of `d`, `Real.pi - d`, `Real.pi + d`, `2 * Real.pi - d`, and `u ≠ ulhsEnd q d`, then `Real.cos (q - u) < Real.cos (q - ulhsEnd q d)`. -/
theorem ucf_lac_nearer_end {q d u : ℝ} (hq0 : 0 < ulhsDepth q)
    (hq1 : ulhsDepth q < Real.pi / 2) (hd0 : 0 < d) (hd1 : d < Real.pi / 2)
    (hu : u = d ∨ u = Real.pi - d ∨ u = Real.pi + d ∨ u = 2 * Real.pi - d)
    (hne : u ≠ ulhsEnd q d) :
    Real.cos (q - u) < Real.cos (q - ulhsEnd q d) := by
  have hc := mul_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hq1⟩)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd1⟩ :
      0 < Real.cos d)
  have hs := mul_pos (Real.sin_pos_of_pos_of_lt_pi hq0 (by linarith [Real.pi_pos]))
    (Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos]))
  have hc' : 0 < Real.cos (ulhsDepth q) * Real.cos d := hc
  rcases ulhs_quarters q d with ⟨hq, he⟩ | ⟨hq, he⟩ | ⟨hq, he⟩ | ⟨hq, he⟩
  all_goals
    rw [he] at hne
    rw [he, hq]
    rcases hu with hu | hu | hu | hu
    all_goals
      first
      | exact (hne hu).elim
      | rw [hu]
        simp only [Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add, Real.cos_pi,
          Real.sin_pi, Real.cos_two_pi, Real.sin_two_pi]
        nlinarith only [hc', hs]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
