module

public import MobilityMatters.Survey.EvacuationDiskThreeWireless.Plan
public import MobilityMatters.Survey.EvacuationDiskThreeWireless.Bounds
public import MobilityMatters.Survey.EvacuationDiskThreeWireless.Geometry
public import MobilityMatters.Survey.EvacuationDiskThreeWireless.Motion

@[expose] public section

/-! The A3 budget at the actual discovery positions.  The estimates below use
only the concrete scan/return/outward geometry and the analytical inequalities
in `Bounds`; no evacuation, speed, or fidelity hypothesis is assumed. -/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeWireless

namespace Costs

/-- Recover the circle's inner product from the already established chord
identity and the two unit norms. -/
theorem inner_circlePoint (a b : ℝ) :
    inner ℝ (circlePoint a) (circlePoint b) = Real.cos (a - b) := by
  have h := dist_circlePoint_sq a b
  rw [dist_eq_norm, norm_sub_sq_real] at h
  simp only [ThreeSector.Motion.norm_circlePoint] at h
  linarith

/-- Exact radial-to-boundary chord, including the centre and both endpoints.
The scalar need not be nonnegative for this identity. -/
theorem radialchord_sq (r a b : ℝ) :
    dist (r • circlePoint a) (circlePoint b) ^ 2 =
      1 + r ^ 2 - 2 * r * Real.cos (a - b) := by
  rw [dist_eq_norm, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, ThreeSector.Motion.norm_circlePoint,
    mul_one, sq_abs, real_inner_smul_left, inner_circlePoint]
  ring

/-- The chord joining the two continuing search fronts.  The interval of the
shifted angle is essential: it removes the absolute value from the sine. -/
theorem pairedchord (s : ℝ) (hs0 : 0 ≤ s) (hsEnd : s ≤ searchEnd) :
    dist (circlePoint (y + s)) (circlePoint (-s)) =
      2 * Real.sin (s + y / 2) := by
  have ha0 : 0 ≤ s + y / 2 := by linarith [y_pos]
  have hapi : s + y / 2 ≤ Real.pi := by
    unfold searchEnd at hsEnd
    linarith
  have hsin : 0 ≤ 2 * Real.sin (s + y / 2) :=
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi ha0 hapi)
  have hsq : dist (circlePoint (y + s)) (circlePoint (-s)) ^ 2 =
      (2 * Real.sin (s + y / 2)) ^ 2 := by
    rw [dist_circlePoint_sq,
      show y + s - -s = 2 * (s + y / 2) by ring, Real.cos_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq (s + y / 2)]
  exact (sq_eq_sq₀
    (dist_nonneg (x := circlePoint (y + s)) (y := circlePoint (-s))) hsin).mp hsq

/-- Before the short arc is finished, the diameter estimate suffices for
all three robots, regardless of which robot finds the exit. -/
theorem early_budget (w : OneExit) (i : Fin 3) (hs : offset w ≤ y) :
    discoveryTime w + dist (baseline i (discoveryTime w)) w.exit.pos ≤ bound := by
  have ht : 0 ≤ discoveryTime w := by
    unfold discoveryTime
    linarith [offset_nonneg w]
  have hp : ‖baseline i (discoveryTime w)‖ ≤ 1 := by
    simpa only [Search.unitDisk, Metric.mem_closedBall, dist_zero_right] using
      baseline_mem_unitDisk i ht
  have hd := dist_triangle (baseline i (discoveryTime w)) (0 : Point) w.exit.pos
  rw [dist_zero_right, dist_zero_left, ThreeSector.Motion.norm_exit] at hd
  have hd2 : dist (baseline i (discoveryTime w)) w.exit.pos ≤ 2 := by
    linarith only [hd, hp]
  calc
    discoveryTime w + dist (baseline i (discoveryTime w)) w.exit.pos ≤
        discoveryTime w + 2 := by linarith only [hd2]
    _ ≤ bound := by
      unfold discoveryTime bound
      linarith only [hs]

/-- Once the short arc is finished the exit is on one of the two scan fronts.
Thus a continuing searcher either is at the exit or traverses their chord. -/
theorem scanning_budget (w : OneExit) (i : Fin 3)
    (hi : i = 0 ∨ i = 1) (hy : y < offset w) :
    discoveryTime w + dist (baseline i (discoveryTime w)) w.exit.pos ≤ bound := by
  have hs0 := offset_nonneg w
  have hsEnd := offset_le_searchEnd w
  have hc := pairedchord (offset w) hs0 hsEnd
  have hsin : 0 ≤ 2 * Real.sin (offset w + y / 2) := by
    rw [← hc]
    exact dist_nonneg
  have hd : dist (baseline i (discoveryTime w)) w.exit.pos ≤
      2 * Real.sin (offset w + y / 2) := by
    rcases hi with rfl | rfl
    · change dist (baseline 0 (1 + offset w)) w.exit.pos ≤ _
      rw [baseline_scan0 (offset w) hs0]
      rcases offset_fronts_of_y_lt w hy with he | he
      · rw [he, dist_self]
        exact hsin
      · rw [he]
        exact hc.le
    · change dist (baseline 1 (1 + offset w)) w.exit.pos ≤ _
      rw [baseline_scan1 (offset w) hs0]
      rcases offset_fronts_of_y_lt w hy with he | he
      · rw [he, dist_comm]
        exact hc.le
      · rw [he, dist_self]
        exact hsin
  calc
    discoveryTime w + dist (baseline i (discoveryTime w)) w.exit.pos ≤
        discoveryTime w + 2 * Real.sin (offset w + y / 2) := by linarith only [hd]
    _ ≤ bound := shifted_searcher_cost (offset w) hs0 hsEnd

/-- While the third robot returns to the centre, the triangle inequality
through the centre gives total cost at most `3 + y`. -/
theorem return_budget (w : OneExit) (hy : y ≤ offset w)
    (hs : offset w ≤ y + 1) :
    discoveryTime w + dist (baseline 2 (discoveryTime w)) w.exit.pos ≤ bound := by
  have hn : ‖(1 + y - offset w) • circlePoint y‖ = 1 + y - offset w := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      ThreeSector.Motion.norm_circlePoint, mul_one]
  have hd := dist_triangle ((1 + y - offset w) • circlePoint y)
    (0 : Point) w.exit.pos
  rw [dist_zero_right, dist_zero_left, ThreeSector.Motion.norm_exit, hn] at hd
  change 1 + offset w + dist (baseline 2 (1 + offset w)) w.exit.pos ≤ bound
  rw [baseline_short_return (offset w) hy hs]
  unfold bound
  linarith

/-- For either possible discovering front, its angular difference from the
outward radius has cosine `cos (searchEnd - s)`.  On the clockwise front the
actual difference is `2π - (searchEnd - s)`, not `searchEnd - s`. -/
theorem outward_exit_sq (w : OneExit) (hs : y + 1 ≤ offset w) :
    dist ((offset w - y - 1) • circlePoint qAngle) w.exit.pos ^ 2 =
      (1 - (offset w - y - 1)) ^ 2 +
        2 * (offset w - y - 1) * (1 - Real.cos (searchEnd - offset w)) := by
  have hy : y < offset w := by linarith
  rcases offset_fronts_of_y_lt w hy with he | he
  · rw [he, radialchord_sq]
    have ha : qAngle - (y + offset w) = searchEnd - offset w := by
      unfold qAngle searchEnd
      ring
    rw [ha]
    ring
  · rw [he, radialchord_sq]
    have ha : qAngle - -offset w =
        2 * Real.pi - (searchEnd - offset w) := by
      unfold qAngle searchEnd
      ring
    rw [ha, Real.cos_two_pi_sub]
    ring

/-- On the outward phase put `r = s-y-1` and `beta = searchEnd-s`.
Then `r+beta=alpha`; the exact radial chord meets `outward_budget`. -/
theorem outward_robot_budget (w : OneExit) (hs : y + 1 ≤ offset w) :
    discoveryTime w + dist (baseline 2 (discoveryTime w)) w.exit.pos ≤ bound := by
  have hsEnd := offset_le_searchEnd w
  have hr0 : 0 ≤ offset w - y - 1 := by linarith
  have hrAlpha : offset w - y - 1 ≤ alpha := by
    unfold alpha
    linarith
  have hrThird : offset w - y - 1 ≤ 1 / 3 :=
    le_trans hrAlpha alpha_le_third
  have hb0 : 0 ≤ searchEnd - offset w := by linarith
  have hbThird : searchEnd - offset w ≤ 1 / 3 - (offset w - y - 1) := by
    have ha := alpha_le_third
    unfold alpha at ha
    linarith
  have hsq := outward_exit_sq w hs
  have hb := outward_budget (offset w - y - 1) (searchEnd - offset w)
    (dist ((offset w - y - 1) • circlePoint qAngle) w.exit.pos)
    hr0 hrThird hb0 hbThird dist_nonneg hsq.le
  change 1 + offset w + dist (baseline 2 (1 + offset w)) w.exit.pos ≤ bound
  rw [baseline_short_outward (offset w) hs hsEnd]
  unfold bound
  linarith

end Costs

/-- The actual A3 discovery-and-chord budget, for every boundary exit and
all three robots.  All phase boundaries are included in the case split. -/
theorem budget (w : OneExit) (i : Fin 3) :
    discoveryTime w + dist (baseline i (discoveryTime w)) w.exit.pos ≤ bound := by
  by_cases hs : offset w ≤ y
  · exact Costs.early_budget w i hs
  have hy : y < offset w := lt_of_not_ge hs
  fin_cases i
  · exact Costs.scanning_budget w 0 (Or.inl rfl) hy
  · exact Costs.scanning_budget w 1 (Or.inr rfl) hy
  · by_cases hreturn : offset w ≤ y + 1
    · exact Costs.return_budget w hy.le hreturn
    · exact Costs.outward_robot_budget w (le_of_not_ge hreturn)

end MobilityMatters.Survey.EvacuationDisk.ThreeWireless
