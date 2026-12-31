module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a robot on one horizontal line hides the line-mates beyond it (line_blocks, plane geometry)

Piece of hub task #3408 (`entrants_s1`, case S1 of #3403 `pivots_unique`, plan of #924), [Bhagat2024Fat] §3.2-3.5, Lemma 3.1 (pp. 87-88). 

Plane geometry for TopMarks: if the centres of d, m, e lie on one horizontal line with m strictly between d and e, then ¬ SeesFatBoundary c d e. Every point of a segment between a boundary point of disc d and one of disc e has |y - c m 1| ≤ 1, and the segment crosses the vertical line x = c m 0, at a point of the closed ball of m (radius 1). No separation hypothesis is needed.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1, case S1 (piece) | `line_blocks` | PROVED (hub task #3449) |

Proof (hub task #3449): for boundary points `p` of `d` and `q` of `e`, if `p` lies right of
`x = c m 0` then `p` itself is in the closed ball of `m` (`|p - c m|² = 1 + a (a + 2 x) < 1`,
`a = c d 0 - c m 0 < 0`); symmetrically for `q`; otherwise the segment crosses `x = c m 0`
at a point whose height is a convex combination of heights within `1` of `c m 1`.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.LineBlocks

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane

/-- The squared distance of two points of the plane in coordinates. -/
theorem lb_dist_sq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

theorem lb_ball (z M : P) (h : (z 0 - M 0) ^ 2 + (z 1 - M 1) ^ 2 ≤ 1) :
    z ∈ Metric.closedBall M 1 := by
  rw [Metric.mem_closedBall]
  have h2 := lb_dist_sq z M
  nlinarith [dist_nonneg (x := z) (y := M)]

/-- A segment between a boundary point of a disc centred at `D` and one of a disc centred at
`E` meets the closed unit ball of `M`, for `M` strictly between `D` and `E` on one horizontal
line. -/
theorem lb_witness (p q D M E : P) (hp : dist p D = 1) (hq : dist q E = 1)
    (hdm : D 1 = M 1) (hem : E 1 = M 1) (h1 : D 0 < M 0) (h2 : M 0 < E 0) :
    ∃ z ∈ segment ℝ p q, z ∈ Metric.closedBall M 1 := by
  have hp2 := lb_dist_sq p D
  have hq2 := lb_dist_sq q E
  rw [hp, hdm] at hp2
  rw [hq, hem] at hq2
  have hu : (p 1 - M 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 0 - D 0)]
  have hv : (q 1 - M 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q 0 - E 0)]
  by_cases hA : M 0 < p 0
  · refine ⟨p, left_mem_segment ℝ p q, lb_ball p M ?_⟩
    nlinarith [mul_pos (sub_pos.2 h1) (show 0 < 2 * p 0 - D 0 - M 0 by linarith)]
  by_cases hB : q 0 < M 0
  · refine ⟨q, right_mem_segment ℝ p q, lb_ball q M ?_⟩
    nlinarith [mul_pos (sub_pos.2 h2) (show 0 < E 0 + M 0 - 2 * q 0 by linarith)]
  rw [not_lt] at hA hB
  rcases eq_or_lt_of_le (hA.trans hB) with heq | hlt
  · have h0 : p 0 = M 0 := by linarith
    refine ⟨p, left_mem_segment ℝ p q, lb_ball p M ?_⟩
    rw [h0, sub_self]
    nlinarith
  · have hpos : 0 < q 0 - p 0 := sub_pos.2 hlt
    set t := (M 0 - p 0) / (q 0 - p 0) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).2 (by linarith)
    have htq : t * (q 0 - p 0) = M 0 - p 0 := div_mul_cancel₀ _ hpos.ne'
    refine ⟨(1 - t) • p + t • q, ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩, lb_ball _ M ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : (1 - t) * p 0 + t * q 0 - M 0 = 0 := by linear_combination htq
    have key : ((1 - t) * p 1 + t * q 1 - M 1) ^ 2 =
        (1 - t) * (p 1 - M 1) ^ 2 + t * (q 1 - M 1) ^ 2 - t * (1 - t) * (p 1 - q 1) ^ 2 := by
      ring
    rw [h0, key]
    nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.2 ht1), mul_le_mul_of_nonneg_left hv ht0,
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sq_nonneg (p 1 - q 1))]

theorem line_blocks {k : ℕ} (c : Fin k → P) (d m e : Fin k)
    (hdm : c d 1 = c m 1) (hem : c e 1 = c m 1) (h1 : c d 0 < c m 0) (h2 : c m 0 < c e 0) :
    ¬ SeesFatBoundary c d e := by
  rintro ⟨p, hp, q, hq, hall⟩
  have hmd : m ≠ d := by rintro rfl; exact lt_irrefl _ h1
  have hme : m ≠ e := by rintro rfl; exact lt_irrefl _ h2
  obtain ⟨z, hz, hzb⟩ := lb_witness p q (c d) (c m) (c e) (Metric.mem_sphere.1 hp)
    (Metric.mem_sphere.1 hq) hdm hem h1 h2
  have hi : z ∈ segment ℝ p q ∩ Metric.closedBall (c m) 1 := ⟨hz, hzb⟩
  rw [hall m hmd hme] at hi
  exact hi

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.LineBlocks
