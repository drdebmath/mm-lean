module

public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Plan
public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Motion
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Half-Chord of [Lamprou2020Fast]: the two trajectories before the exit is found

Hub task 435 (subtask), `evacuation` / `disk_two_speeds`.  Source: [Lamprou2020Fast]
(arXiv 1604.04217), §3.1 "The Half-Chord Strategy", printed p. 3 (PDF p. 4), Table 1 and
Figure 1.  `V ≥ 2` is the speed of Fast (the paper's `s`); Slow has speed `1`.

All angles are measured counterclockwise from `B = circlePoint 0`.
`α = hcAlpha V = arccos (-2/V)`, so the arc `BA` has length `2α` and `A = circlePoint (2α)`;
`C = (2/V) • circlePoint (π + 1/2)` (`|OC| = 2/V`, `∠BOC = π + 1/2`);
`M = (2/V) • circlePoint (π + α)` is the midpoint of the chord `AB` (`|OM| = -cos α = 2/V`).

* Fast: for `t ≤ 1/V` radially from `O` towards `B` at speed `V`; then counterclockwise
  along the boundary at speed `V`, at `circlePoint (V t - 1)`.
* Slow, Phase I (`t ≤ 2/V`): radially towards `C` at speed `1`;
  Phase II (`2/V ≤ t ≤ (1 + 2α)/V`): counterclockwise along the circle `(O, 2/V)` from `C`
  to `M` at speed `1` (angular speed `V/2`);
  Phase III (`t ≥ (1 + 2α)/V`): along the segment `MB` at speed `1`, stopping at `B`
  (`TwoWireless.travel`, clamped at both ends).

| statement | content | status |
|---|---|---|
| `fastPath_zero`, `slowPath_zero` | both start at the centre | PROVED (hub task 591) |
| `fastPath_speed` | Fast moves at most at speed `V` | PROVED (hub task 591) |
| `slowPath_speed` | Slow moves at most at speed `1` | PROVED (hub task 591) |
| `fastPath_mem`, `slowPath_mem` | both stay in the closed unit disk | PROVED (hub task 591) |
| `fastPath_angle` | Fast is at `circlePoint θ` at the time `(1 + θ)/V`, for `θ ≥ 0` | PROVED (hub task 591) |

The clamped chord travel of Phase III uses the library lemmas
`TwoWireless.Motion.travel_shift_speedBounded` and `TwoWireless.Motion.travel_mem_unitDisk`
(`EvacuationDiskTwoWireless/Motion.lean`); the former private copies were removed (hub task 598).
-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoSpeeds

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk

/-- `α = arccos (-2/V)`: the arc `BA` explored by Fast before Slow reaches `M` is `2α`. -/
noncomputable def hcAlpha (V : ℝ) : ℝ := Real.arccos (-2 / V)

/-- The Half-Chord time of [Lamprou2020Fast] Theorem 5:
`(1 + 2 arccos (-2/V))/V + √(1 - 4/V²)`. -/
noncomputable def hcBound (V : ℝ) : ℝ := (1 + 2 * hcAlpha V) / V + Real.sqrt (1 - 4 / V ^ 2)

/-- The midpoint `M` of the chord `AB`, on the circle `(O, 2/V)`. -/
noncomputable def hcM (V : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 / V) • circlePoint (Real.pi + hcAlpha V)

/-- **Fast's trajectory** before the exit is found. -/
noncomputable def fastPath (V t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 / V then (V * t) • circlePoint 0 else circlePoint (V * t - 1)

/-- **Slow's trajectory** before the exit is found (Phases I, II, III). -/
noncomputable def slowPath (V t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 2 / V then t • circlePoint (Real.pi + 1 / 2)
  else if t ≤ (1 + 2 * hcAlpha V) / V then
    (2 / V) • circlePoint (Real.pi + 1 / 2 + V / 2 * (t - 2 / V))
  else TwoWireless.travel (hcM V) (circlePoint 0) (t - (1 + 2 * hcAlpha V) / V)

private theorem fastPath_eq_walkPos {V : ℝ} (hV : 0 < V) (t : ℝ) :
    fastPath V t = walkPos (V * t) := by
  have h : t ≤ 1 / V ↔ V * t ≤ 1 := by
    rw [le_div_iff₀ hV, mul_comm t V]
  simp only [fastPath, walkPos, startPoint, h]

private theorem hc_mem_of_norm_le {p : EuclideanSpace ℝ (Fin 2)} (h : ‖p‖ ≤ 1) :
    p ∈ unitDisk := by
  simpa only [unitDisk, Metric.mem_closedBall, dist_zero_right] using h

private theorem hc_smul_mem {r θ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r • circlePoint θ ∈ unitDisk := by
  apply hc_mem_of_norm_le
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    ThreeSector.Motion.norm_circlePoint, mul_one] using hr'

/-- For `V ≥ 2`, Fast starts at the centre `O` (the origin) at time `0`. -/
theorem fastPath_zero {V : ℝ} (hV : 2 ≤ V) : fastPath V 0 = 0 := by
  have hV' : 0 < V := by linarith
  rw [fastPath_eq_walkPos hV' 0, mul_zero, walkPos_zero]

/-- For `V ≥ 2`, Slow starts at the centre `O` (the origin) at time `0`. -/
theorem slowPath_zero {V : ℝ} (hV : 2 ≤ V) : slowPath V 0 = 0 := by
  have hV' : 0 < V := by linarith
  have h : 0 ≤ 2 / V := by positivity
  simp only [slowPath, ite_eq_left h, zero_smul]

/-- For `V ≥ 2`, Fast's trajectory is `SpeedBounded V`: it moves at most at speed `V`. -/
theorem fastPath_speed {V : ℝ} (hV : 2 ≤ V) : SpeedBounded V (fastPath V) := by
  have hV' : 0 < V := by linarith
  intro s t hs hst
  change dist (fastPath V s) (fastPath V t) ≤ V * (t - s)
  rw [fastPath_eq_walkPos hV' s, fastPath_eq_walkPos hV' t, mul_sub]
  exact dist_walkPos_le (mul_nonneg hV'.le hs) (mul_le_mul_of_nonneg_left hst hV'.le)

/-- For `V ≥ 2`, Slow's trajectory is `SpeedBounded 1`: it moves at most at speed `1`, across Phases I, II and III (radial, arc, clamped chord). -/
theorem slowPath_speed {V : ℝ} (hV : 2 ≤ V) : SpeedBounded 1 (slowPath V) := by
  have hV' : 0 < V := by linarith
  let a : ℝ := 2 / V
  let b : ℝ := (1 + 2 * hcAlpha V) / V
  let angle : ℝ → ℝ := fun t => Real.pi + 1 / 2 + V / 2 * (t - a)
  let radial : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    t • circlePoint (Real.pi + 1 / 2)
  let arc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => a • circlePoint (angle t)
  let chord : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    TwoWireless.travel (hcM V) (circlePoint 0) (t - b)
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hneg : -2 / V ≤ 0 := by
    apply (div_le_iff₀ hV').2
    norm_num
  have hα : Real.pi / 2 ≤ hcAlpha V := by
    rw [hcAlpha, ← Real.arccos_zero]
    exact Real.arccos_le_arccos hneg
  have hab : a ≤ b := by
    dsimp [a, b]
    exact div_le_div_of_nonneg_right (by linarith only [hα, Real.pi_gt_three]) hV'.le
  have hb : 0 ≤ b := ha.trans hab
  have hradial : SpeedBounded 1 radial := by
    intro s t _hs hst
    change dist (s • circlePoint (Real.pi + 1 / 2))
      (t • circlePoint (Real.pi + 1 / 2)) ≤ 1 * (t - s)
    rw [one_mul, ThreeSector.Motion.dist_smul_unit
      (ThreeSector.Motion.norm_circlePoint (Real.pi + 1 / 2)),
      abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith
  have hprod : a * (V / 2) = 1 := by
    dsimp [a]
    field_simp [hV'.ne'] <;> ring
  have harc : SpeedBounded 1 arc := by
    intro s t _hs hst
    change dist (a • circlePoint (angle s)) (a • circlePoint (angle t)) ≤ 1 * (t - s)
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, one_mul]
    have h := dist_circlePoint_le (angle s) (angle t)
    have hd : angle s - angle t = -(V / 2 * (t - s)) := by
      dsimp [angle]
      ring
    have hscale : 0 ≤ V / 2 := by positivity
    rw [dist_eq_norm, hd, abs_neg,
      abs_of_nonneg (mul_nonneg hscale (sub_nonneg.mpr hst))] at h
    calc
      a * ‖circlePoint (angle s) - circlePoint (angle t)‖
          ≤ a * (V / 2 * (t - s)) := mul_le_mul_of_nonneg_left h ha
      _ = t - s := by rw [← mul_assoc, hprod, one_mul]
  have hchord : SpeedBounded 1 chord :=
    TwoWireless.Motion.travel_shift_speedBounded (hcM V) (circlePoint 0) b
  have hangle : angle b = Real.pi + hcAlpha V := by
    dsimp [angle, a, b]
    field_simp [hV'.ne'] <;> ring
  have hjoinChord : arc b = chord b := by
    change a • circlePoint (angle b) = TwoWireless.travel (hcM V) (circlePoint 0) (b - b)
    rw [hangle, sub_self]
    change hcM V = TwoWireless.travel (hcM V) (circlePoint 0) 0
    rw [TwoWireless.travel, max_eq_right (le_refl (0 : ℝ)), min_eq_left dist_nonneg]
    simp
  have htail : SpeedBounded 1 (fun t => if t ≤ b then arc t else chord t) :=
    ThreeSector.Motion.speedBounded_concat hb harc hchord hjoinChord
  have hjoinRadial : radial a = (if a ≤ b then arc a else chord a) := by
    simp [ite_eq_left hab, radial, arc, angle]
  change SpeedBounded 1 (fun t => if t ≤ a then radial t else if t ≤ b then arc t else chord t)
  exact ThreeSector.Motion.speedBounded_concat ha hradial htail hjoinRadial

/-- For `V ≥ 2` and `t ≥ 0`, Fast is in the closed unit disk at time `t`. -/
theorem fastPath_mem {V t : ℝ} (hV : 2 ≤ V) (ht : 0 ≤ t) : fastPath V t ∈ unitDisk := by
  have hV' : 0 < V := by linarith
  rw [fastPath_eq_walkPos hV' t]
  exact hc_mem_of_norm_le (norm_walkPos_le (mul_nonneg hV'.le ht))

/-- For `V ≥ 2` and `t ≥ 0`, Slow is in the closed unit disk at time `t`. -/
theorem slowPath_mem {V t : ℝ} (hV : 2 ≤ V) (ht : 0 ≤ t) : slowPath V t ∈ unitDisk := by
  have hV' : 0 < V := by linarith
  have ha : 0 ≤ 2 / V := by positivity
  have ha' : 2 / V ≤ 1 :=
    (div_le_iff₀ hV').2 (by simpa only [one_mul] using hV)
  by_cases h : t ≤ 2 / V
  · rw [slowPath, ite_eq_left h]
    exact hc_smul_mem ht (h.trans ha')
  · by_cases h' : t ≤ (1 + 2 * hcAlpha V) / V
    · rw [slowPath, ite_eq_right h, ite_eq_left h']
      exact hc_smul_mem ha ha'
    · rw [slowPath, ite_eq_right h, ite_eq_right h']
      have hm : hcM V ∈ unitDisk := by
        unfold hcM
        exact hc_smul_mem ha ha'
      have hb : circlePoint 0 ∈ unitDisk :=
        hc_mem_of_norm_le (ThreeSector.Motion.norm_circlePoint 0).le
      exact TwoWireless.Motion.travel_mem_unitDisk hm hb _

/-- For `V ≥ 2` and `θ ≥ 0`, Fast is at the boundary point `circlePoint θ` at time `(1 + θ)/V`. -/
theorem fastPath_angle {V θ : ℝ} (hV : 2 ≤ V) (hθ : 0 ≤ θ) :
    fastPath V ((1 + θ) / V) = circlePoint θ := by
  have hV' : 0 < V := by linarith
  have htime : V * ((1 + θ) / V) = 1 + θ := by
    field_simp [hV'.ne']
  rw [fastPath_eq_walkPos hV' ((1 + θ) / V), htime]
  by_cases hzero : θ = 0
  · simp only [hzero, add_zero, walkPos_one, startPoint]
  · have h : ¬ 1 + θ ≤ 1 := by
      intro hle
      exact hzero (by linarith)
    have hsub : 1 + θ - 1 = θ := by ring
    rw [walkPos, ite_eq_right h, hsub]

end MobilityMatters.Survey.Evacuation.DiskTwoSpeeds
