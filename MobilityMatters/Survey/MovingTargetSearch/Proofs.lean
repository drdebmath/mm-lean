module

public import MobilityMatters.Techniques.LineSearch.Doubling
public import MobilityMatters.Survey.MovingTargetSearch.Models.Common
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwayFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneTowardFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneTowardSpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fAwayFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fTowardFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fTowardSpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoSrTowardSpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoF2fAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoF2fAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoF2fAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoSrAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoSrAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.RaysTwoSrAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneTowardFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoSrAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fTowardSpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoSrAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fAwayFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fTowardFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneTowardNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneAwayFull
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneAwaySpeed
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section

/-!
# The obligations of the family `moving-target-search`, over the generated models

The models are the ones of `MobilityMatters/Survey/MovingTargetSearch/Models.lean`,
assembled by `MobilityMatters/Assemble/MovingTarget.lean`.  This file proves:

* **the three rows of each "toward, `d` known" variant** (one robot, two face-to-face
  robots, a sender and a receiver): the ratio `3` is achieved -- the robots go for time `d`
  to one side and turn [Coleman2022Line, Theorem 14] [Jawhar2026Linear, Theorem 4.3]
  [Jawhar2025Linear] -- and it is optimal: whatever the strategy, a static target (`u = 0`,
  allowed by the survey's statement for a target moving toward the origin) at distance `1`
  on the side opposite to the first point `±1` some robot reaches forces the claimed ratio
  `3` (`toward_lower`); for the one-robot variant the lower row and the lower half of its
  optimality row are read on moving targets (`0 < u`, hub task 283) and are STATED ONLY;
* **the finite claims** (the generator could not read the survey's ratio, so the row asks
  only for a strategy that captures every target): for every variant with a target moving
  toward the origin, the doubling zigzag of [BaezaYates1993Searching] captures the target
  whatever the robots know (`toward_claim_finite`); for every variant with a target moving
  away at a speed the robots know, the smooth zigzag `t sin(ε log(1+t)) / (1+ε)` with
  `ε = (1-u)/2` captures it (`away_speed_claim_finite`); and when they do not know `u`, the
  universal zigzag `t q sin(log q) / (q+2)`, `q = 1 + log(1+t)`, captures it
  (`away_claim_finite`), and on `m` rays the same zigzag, changing ray at the origin, captures
  it (`rays_away_claim_finite`);
* the open questions of the family are comments in the claims file: they name no measure the model can state, so there is no proposition.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (Communication Learns rayPoint starPlane dist_line)
open MobilityMatters.Survey.MovingTargetSearch.Models

/-! ## Facts about instances on the line -/

/-- The side `side w` of the target in instance `w` is `1` when the target starts on ray `0` and `-1` otherwise; in particular it is always one of the two signs `±1`. No hypothesis on `w` is needed. -/
lemma side_cases (w : MTInstance) : side w = 1 ∨ side w = -1 := by
  unfold side; split <;> simp

/-- For a target moving toward the origin (`h : w.toward = true`), the signed distance `targetDist w t` from the origin at time `t` decreases linearly from the initial distance `w.d` at speed `w.u`, i.e. it equals `w.d - w.u * t`. The formula is the `toward` branch of the definition of `targetDist`. -/
lemma targetDist_toward {w : MTInstance} (h : w.toward = true) (t : ℝ) :
    targetDist w t = w.d - w.u * t := by
  simp [targetDist, h]

/-- For a target moving away from the origin (`h : w.toward = false`), the signed distance `targetDist w t` from the origin at time `t` increases linearly from the initial distance `w.d` at speed `w.u`, i.e. it equals `w.d + w.u * t`. The formula is the `away` branch of the definition of `targetDist`. -/
lemma targetDist_away {w : MTInstance} (h : w.toward = false) (t : ℝ) :
    targetDist w t = w.d + w.u * t := by
  simp [targetDist, h]

/-- If the axes have direction `.toward` and `w` is well-formed for them (`WellFormed axes w`, whose direction component requires the instance's flag to agree with the axes), then the instance's flag records that the target moves toward the origin: `w.toward = true`. -/
lemma toward_of_wf {axes : MTAxes} (hdir : axes.direction = .toward) {w : MTInstance}
    (hw : WellFormed axes w) : w.toward = true := by
  have h := hw.2.2.1
  rw [hdir] at h
  exact h

/-- If the axes have direction `.away` and `w` is well-formed for them (`WellFormed axes w`, whose direction component requires the instance's flag to agree with the axes), then the instance's flag records that the target moves away from the origin: `w.toward = false`. -/
lemma away_of_wf {axes : MTAxes} (hdir : axes.direction = .away) {w : MTInstance}
    (hw : WellFormed axes w) : w.toward = false := by
  have h := hw.2.2.1
  rw [hdir] at h
  exact h

/-- For a target moving toward the origin (`h : w.toward = true`), the optimal time `optTime w` — the capture time of robots that know the initial position — is `w.d / (1 + w.u)`: a robot running at speed `1` toward a target approaching at speed `w.u` closes the initial distance `w.d` at relative speed `1 + w.u`. The formula is the `toward` branch of the definition of `optTime`. -/
lemma optTime_toward {w : MTInstance} (h : w.toward = true) : optTime w = w.d / (1 + w.u) := by
  simp [optTime, h]

/-- From `σ · x = D` to `x = σ · D`, for a side `σ = ±1`. -/
lemma eq_side_mul {w : MTInstance} {x D : ℝ} (h : side w * x = D) : x = side w * D := by
  rw [← h, ← mul_assoc, side_sq, one_mul]

/-! ## The toward variants with `d` known: the ratio `3`

The robots walk for time `d` to the side of ray `0`, then turn [Coleman2022Line, Algorithm 6,
Theorem 14]. -/

/-- The plan: out to `d`, then back and beyond. -/
noncomputable def turnPlan (w : MTInstance) (t : ℝ) : ℝ := w.d - |t - w.d|

/-- The turn plan starts at the origin: `turnPlan w 0 = 0`. Well-formedness (`hw`) is used only for its bound `1 ≤ w.d`, which makes `|0 - w.d| = w.d` and cancels the initial distance in the definition `turnPlan w t = w.d - |t - w.d|`. -/
lemma turnPlan_zero {axes : MTAxes} {w : MTInstance} (hw : WellFormed axes w) :
    turnPlan w 0 = 0 := by
  have hd : 1 ≤ w.d := hw.2.2.2.1
  simp only [turnPlan, zero_sub, abs_neg]
  rw [abs_of_nonneg (by linarith)]
  ring

/-- The turn plan is `1`-Lipschitz in time: for `0 ≤ s ≤ t` its displacement over `[s, t]` is at most the elapsed time, `|turnPlan w t - turnPlan w s| ≤ t - s`. This is the speed-at-most-`1` condition for the plan; it holds for every instance `w`, with no hypothesis on `w.d` or `w.u`, because `turnPlan` is `w.d` minus an absolute value. The hypotheses `0 ≤ s` and `s ≤ t` are named `_` in the statement but used to fix the sign of `t - s`. -/
lemma turnPlan_lip (w : MTInstance) (s t : ℝ) (_ : 0 ≤ s) (_ : s ≤ t) :
    |turnPlan w t - turnPlan w s| ≤ t - s := by
  simp only [turnPlan]
  have h := abs_abs_sub_abs_le_abs_sub (s - w.d) (t - w.d)
  rw [show w.d - |t - w.d| - (w.d - |s - w.d|) = |s - w.d| - |t - w.d| by ring]
  calc |(|s - w.d| - |t - w.d|)| ≤ |(s - w.d) - (t - w.d)| := h
    _ = t - s := by rw [show (s - w.d) - (t - w.d) = -(t - s) by ring, abs_neg,
                        abs_of_nonneg (by linarith)]

/-- **The turn plan captures a target moving toward the origin within `3` times the optimal
time** [Coleman2022Line, Theorem 14]. -/
lemma turnPlan_meets {w : MTInstance} (hd : 1 ≤ w.d) (hu : 0 ≤ w.u) (ht : w.toward = true) :
    ∃ t, 0 ≤ t ∧ t ≤ 3 * optTime w ∧ turnPlan w t = side w * targetDist w t := by
  rw [optTime_toward ht]
  have hu1 : 0 < 1 + w.u := by linarith
  rcases side_cases w with hs | hs
  · -- the target is on the side the robots go to first: they meet it at `d/(1+u)`
    refine ⟨w.d / (1 + w.u), by positivity, ?_, ?_⟩
    · have : 0 ≤ w.d / (1 + w.u) := by positivity
      linarith
    · rw [hs, one_mul, targetDist_toward ht, turnPlan]
      have hle : w.d / (1 + w.u) ≤ w.d := by
        rw [div_le_iff₀ hu1]; nlinarith
      rw [abs_of_nonpos (by linarith)]
      field_simp
      ring
  · simp only [hs, targetDist_toward ht]
    by_cases hu2 : w.u ≤ 2
    · -- the robots meet it on their way back, at `3d/(1+u)`
      refine ⟨3 * w.d / (1 + w.u), by positivity, by rw [mul_div_assoc], ?_⟩
      have hge : w.d ≤ 3 * w.d / (1 + w.u) := by
        rw [le_div_iff₀ hu1]; nlinarith
      rw [turnPlan, abs_of_nonneg (by linarith)]
      field_simp
      ring
    · -- a fast target crosses the origin and meets them on their way out, at `d/(u-1)`
      push Not at hu2
      have hu3 : 0 < w.u - 1 := by linarith
      refine ⟨w.d / (w.u - 1), by positivity, ?_, ?_⟩
      · rw [div_le_iff₀ hu3, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hu1]
        nlinarith
      · have hle : w.d / (w.u - 1) ≤ w.d := by
          rw [div_le_iff₀ hu3]; nlinarith
        rw [turnPlan, abs_of_nonpos (by linarith)]
        field_simp
        ring

/-- **The upper bound `3`** (the claimed ratio is exactly `3` in every instance): the robots
of the team all follow the turn plan.  It needs the robots to know `d`. -/
theorem toward_distance_upper (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) (hkn : knowsDistance axes.knowledge = true) :
    RClaim (assemble axes goal) Bound.finite Bound.finite Bound.finite (RBound.exact 3) := by
  have hadm : Admissible axes (lineStrategy k turnPlan (fun _ => 3)) := by
    apply lineStrategy_admissible axes k hk hdom
    · intro w hw; exact turnPlan_zero hw
    · intro w _ s t hs hst; exact turnPlan_lip w s t hs hst
    · intro w w' _ _ hsame
      have hd : w.d = w'.d := hsame.2.2.1 hkn
      funext t
      simp only [turnPlan, hd]
  refine ⟨⟨lineStrategy k turnPlan (fun _ => 3), hadm⟩, trivial, trivial, trivial,
    fun _ => rfl, ?_, ?_⟩
  · obtain ⟨w, hw, hwk⟩ := exists_line_instance axes k hk hdom
    exact ⟨⟨w, hw⟩, hwk⟩
  rintro ⟨w, hw⟩ _
  have hdw := hw.2.1
  rw [hdom] at hdw
  obtain ⟨t, ht0, htT, hmeet⟩ :=
    turnPlan_meets hw.2.2.2.1 hw.2.2.2.2.1 (toward_of_wf hdir hw)
  refine ⟨t, ht0, htT, fun i => ?_⟩
  show (!₂[turnPlan w t, 0] : EuclideanSpace ℝ (Fin 2)) = _
  rw [targetPos_line hdw.1 hdw.2, hmeet]

/-! ## The lower bound `3` for a target moving toward the origin

Whatever the strategy and whatever the robots know: take a static target (`u = 0`) at
distance `1`, on ray `0` or on ray `1`.  The two instances look the same to the robots
until some robot reaches `±1`; let `τ` be the first time a robot reaches the point `±1` of
one of them.  At `τ ≥ 1` that robot is at the target of one instance, so in the other one it
is at distance `2` from the target, and every robot must stand on the target there: the
capture takes at least `τ + 2 ≥ 3`, and the optimal time is `1`. -/

/-- A trajectory of unit speed is continuous on the times `t ≥ 0`. -/
lemma speed_continuousOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : SpeedBounded 1 γ) :
    ContinuousOn γ (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε, hε, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab
  have key : dist (γ a) (γ b) ≤ |a - b| := by
    rcases le_total a b with hab' | hab'
    · have := h a b ha hab'
      rw [one_mul] at this
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact this
    · have := h b a hb hab'
      rw [one_mul, dist_comm] at this
      rw [abs_of_nonneg (by linarith)]
      exact this
  exact lt_of_le_of_lt key hab

/-- **The lower bound `3`**, attained: every strategy that captures every target moving
toward the origin claims the ratio at least `3` in some instance. -/
theorem toward_lower_attained (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) : RNeeds.attained (assemble axes goal) 3 := by
  intro algS hsolve
  set alg : MTStrategy := algS.1 with halg
  obtain ⟨hk, hstart, hspeed, -, hcomm⟩ := algS.2
  have hk1 : 1 ≤ alg.k := one_le_of_robotsOk hk
  let w0 : MTInstance := ⟨alg.k, 2, 0, true, 1, 0⟩
  let w1 : MTInstance := ⟨alg.k, 2, 1, true, 1, 0⟩
  have hwf : ∀ r : ℕ, r < 2 → WellFormed axes ⟨alg.k, 2, r, true, 1, 0⟩ := by
    intro r hr
    refine ⟨hk, ?_, ?_, le_rfl, le_rfl, fun h => absurd h (by simp)⟩
    · rw [hdom]; exact ⟨rfl, hr⟩
    · rw [hdir]; rfl
  have hw0 : WellFormed axes w0 := hwf 0 (by norm_num)
  have hw1 : WellFormed axes w1 := hwf 1 (by norm_num)
  set P0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0] with hP0
  set P1 : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0] with hP1
  have hp0 : ∀ t, targetPos w0 t = P0 := by
    intro t; simp [w0, targetPos, targetDist, rayPoint_two_zero, P0]
  have hp1 : ∀ t, targetPos w1 t = P1 := by
    intro t; simp [w1, targetPos, targetDist, rayPoint_two_one, P1]
  have hopt0 : optTime w0 = 1 := by simp [w0, optTime]
  have hopt1 : optTime w1 = 1 := by simp [w1, optTime]
  obtain ⟨t0, ht00, ht0T, hcap0⟩ := hsolve ⟨w0, hw0⟩ rfl
  obtain ⟨t1, ht10, ht1T, hcap1⟩ := hsolve ⟨w1, hw1⟩ rfl
  let j0 : Fin alg.k := ⟨0, by omega⟩
  -- the times at which some robot is at the target of one of the two instances
  let E : Set ℝ := {v | 0 ≤ v ∧ ∃ j, alg.γ w0 j v = P0 ∨ alg.γ w1 j v = P1}
  have hE : E = ⋃ j : Fin alg.k, ((Set.Ici 0 ∩ alg.γ w0 j ⁻¹' {P0}) ∪
      (Set.Ici 0 ∩ alg.γ w1 j ⁻¹' {P1})) := by
    ext v
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff,
      Set.mem_Ici, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv, j, hj | hj⟩
      · exact ⟨j, Or.inl ⟨hv, hj⟩⟩
      · exact ⟨j, Or.inr ⟨hv, hj⟩⟩
    · rintro ⟨j, ⟨hv, hj⟩ | ⟨hv, hj⟩⟩
      · exact ⟨hv, j, Or.inl hj⟩
      · exact ⟨hv, j, Or.inr hj⟩
  have hclosed : IsClosed E := by
    rw [hE]
    apply isClosed_iUnion_of_finite
    intro j
    apply IsClosed.union
    · exact (speed_continuousOn (hspeed w0 hw0 j)).preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_singleton
    · exact (speed_continuousOn (hspeed w1 hw1 j)).preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_singleton
  have ht0E : t0 ∈ E := ⟨ht00, j0, Or.inl ((hcap0 j0).trans (hp0 t0))⟩
  have ht1E : t1 ∈ E := ⟨ht10, j0, Or.inr ((hcap1 j0).trans (hp1 t1))⟩
  have hbdd : BddBelow E := ⟨0, fun v hv => hv.1⟩
  set τ := sInf E with hτ
  have hτE : τ ∈ E := hclosed.csInf_mem ⟨t0, ht0E⟩ hbdd
  have hτle : ∀ v ∈ E, τ ≤ v := fun v hv => csInf_le hbdd hv
  -- before `τ` the two instances look the same to every robot
  have hsame : SameKnown axes.knowledge w0 w1 := ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hbefore : ∀ i s, 0 ≤ s → s < τ → alg.γ w0 i s = alg.γ w1 i s := by
    intro i s hs hsτ
    by_contra hne
    obtain ⟨j, v, hv0, hvs, hmet⟩ := (hcomm w0 w1 hw0 hw1).met hsame i s hs hne
    have hvE : v ∈ E := by
      refine ⟨hv0, j, ?_⟩
      rcases hmet with h | h
      · exact Or.inl (h.trans (hp0 v))
      · exact Or.inr (h.trans (hp1 v))
    linarith [hτle v hvE]
  -- and at `τ` as well, by continuity
  have hat : ∀ i, alg.γ w0 i τ = alg.γ w1 i τ := by
    intro i
    rcases eq_or_lt_of_le hτE.1 with h0 | hpos
    · rw [← h0, hstart w0 hw0 i, hstart w1 hw1 i]
    · apply dist_le_zero.mp
      by_contra hneg
      push Not at hneg
      set D := dist (alg.γ w0 i τ) (alg.γ w1 i τ)
      set δ := min τ (D / 4) with hδ
      have hδpos : 0 < δ := lt_min hpos (by linarith)
      have hδτ : δ ≤ τ := min_le_left _ _
      have hδD : δ ≤ D / 4 := min_le_right _ _
      have hs0 : 0 ≤ τ - δ := by linarith
      have heq := hbefore i (τ - δ) hs0 (by linarith)
      have h1 := hspeed w0 hw0 i (τ - δ) τ hs0 (by linarith)
      have h2 := hspeed w1 hw1 i (τ - δ) τ hs0 (by linarith)
      have htri : D ≤ dist (alg.γ w0 i τ) (alg.γ w0 i (τ - δ)) +
          dist (alg.γ w1 i (τ - δ)) (alg.γ w1 i τ) := by
        calc D ≤ dist (alg.γ w0 i τ) (alg.γ w0 i (τ - δ)) +
              dist (alg.γ w0 i (τ - δ)) (alg.γ w1 i τ) := dist_triangle _ _ _
          _ = _ := by rw [heq]
      rw [dist_comm] at htri
      linarith
  -- the robot at a target at `τ`: the capture in the other instance takes at least `3`
  have hdist01 : dist P0 P1 = 2 := by
    rw [hP0, hP1, dist_line]; norm_num
  have hdist0 : ∀ P, (P = P0 ∨ P = P1) → dist (0 : EuclideanSpace ℝ (Fin 2)) P = 1 := by
    rintro P (rfl | rfl)
    · rw [← linePoint_zero, hP0, dist_line]; norm_num
    · rw [← linePoint_zero, hP1, dist_line]; norm_num
  obtain ⟨hτ0, j, hj | hj⟩ := hτE
  · -- robot `j` is at `+1` at `τ`; in the instance with the target at `-1`
    have hτ1 : 1 ≤ τ := by
      have h := hspeed w0 hw0 j 0 τ le_rfl hτ0
      rw [hstart w0 hw0 j, hj, hdist0 P0 (Or.inl rfl)] at h
      linarith
    have hτt1 : τ ≤ t1 := hτle t1 ht1E
    have h := hspeed w1 hw1 j τ t1 hτ0 hτt1
    rw [← hat j, hj, hcap1 j, hp1, hdist01] at h
    refine ⟨⟨w1, hw1⟩, ?_⟩
    show 3 ≤ algS.1.T w1
    rw [hopt1, mul_one] at ht1T
    linarith
  · have hτ1 : 1 ≤ τ := by
      have h := hspeed w1 hw1 j 0 τ le_rfl hτ0
      rw [hstart w1 hw1 j, hj, hdist0 P1 (Or.inr rfl)] at h
      linarith
    have hτt0 : τ ≤ t0 := hτle t0 ht0E
    have h := hspeed w0 hw0 j τ t0 hτ0 hτt0
    rw [hat j, hj, hcap0 j, hp0, dist_comm, hdist01] at h
    refine ⟨⟨w0, hw0⟩, ?_⟩
    show 3 ≤ algS.1.T w0
    rw [hopt0, mul_one] at ht0T
    linarith

/-- **The lower bound `3`**, in the supremum reading of the Framework. -/
theorem toward_lower (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) : RNeeds (assemble axes goal) 3 :=
  RNeeds.of_attained (toward_lower_attained axes goal hdom hdir)

/-! ## The finite claims of the toward variants: the doubling zigzag

The robots follow the doubling zigzag of [BaezaYates1993Searching]
(`Survey.LinearSearch.doublingPos`): it reaches every point of the line, so it is, at some
time, at least as far along the target's side as the target's starting distance; the target
moves toward the origin, so the zigzag meets it (intermediate value theorem). -/

open MobilityMatters.Survey.LinearSearch (doublingPos doublingPos_zero doublingPos_lipschitz
  doubling_reaches)

/-- The doubling zigzag `doublingPos` meets a target moving toward the origin: under `hd : 1 ≤ w.d`, `hu : 0 ≤ w.u` and `ht : w.toward = true`, there is a time `t ≥ 0` at which the zigzag, read on the target's side (`side w * doublingPos t`), equals the target's signed distance `side w * targetDist w t`. The zigzag reaches every point of the line and the target approaches the origin, so the intermediate-value argument `meet_of_overtake` applies; no bound on the meeting time is claimed. -/
lemma doubling_meets {w : MTInstance} (hd : 1 ≤ w.d) (hu : 0 ≤ w.u) (ht : w.toward = true) :
    ∃ t, 0 ≤ t ∧ doublingPos t = side w * targetDist w t := by
  have hcont : ContinuousOn doublingPos (Set.Ici 0) :=
    continuousOn_of_lip doublingPos (fun s t hs hst => doublingPos_lipschitz hs hst)
  have habs : 1 ≤ |side w * w.d| := by
    rcases side_cases w with hs | hs <;> rw [hs] <;> simp [abs_of_pos (by linarith : 0 < w.d)] <;>
      linarith
  obtain ⟨T, hT0, -, hT⟩ := doubling_reaches (side w * w.d) habs
  obtain ⟨t, ht0, hmeet⟩ := meet_of_overtake doublingPos (side w) (fun t => w.d - w.u * t)
    hcont (by fun_prop) (by simp [doublingPos_zero]; linarith) hT0
    (by
      show w.d - w.u * T ≤ side w * doublingPos T
      rw [hT, ← mul_assoc, side_sq, one_mul]
      nlinarith)
  exact ⟨t, ht0, by rw [targetDist_toward ht]; exact eq_side_mul hmeet⟩

/-- **The finite claim of every variant on the line with a target moving toward the
origin**: the doubling zigzag captures the target, whatever the robots know. -/
theorem toward_claim_finite (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) :
    Claim (assemble axes goal) Bound.finite Bound.finite Bound.finite Bound.finite :=
  claim_finite_of_plan axes goal k hk hdom (fun _ t => doublingPos t)
    (fun _ _ => doublingPos_zero)
    (fun _ _ _ _ hs hst => doublingPos_lipschitz hs hst)
    (fun _ _ _ _ _ => rfl)
    (fun _ hw => doubling_meets hw.2.2.2.1 hw.2.2.2.2.1 (toward_of_wf hdir hw))

/-! ## The finite claims of the away variants with `u` known: a smooth zigzag

The robot follows `x(t) = t sin(ε log(1+t)) / (1+ε)`.  Its speed is at most `1`, since
`|x'(t)| ≤ (1 + ε t/(1+t)) / (1+ε) ≤ 1`, and at the times where `sin(ε log(1+t)) = ±1` it
is at distance `t/(1+ε)` on the side `±1`.  With `ε = (1-u)/2` the rate `1/(1+ε)` exceeds
the speed `u` of the target, so the zigzag gets beyond the target on its side, and meets it
(intermediate value theorem).  The plan depends on `u`, which the robots know. -/

/-- The smooth zigzag. -/
noncomputable def zig (ε t : ℝ) : ℝ := t * Real.sin (ε * Real.log (1 + t)) / (1 + ε)

/-- The smooth zigzag `zig ε` starts at the origin: `zig ε 0 = 0`, for every parameter `ε`, since the definition `zig ε t = t * Real.sin (ε * Real.log (1 + t)) / (1 + ε)` has the factor `t`. -/
lemma zig_zero (ε : ℝ) : zig ε 0 = 0 := by simp [zig]

/-- The numerator of the smooth zigzag, `y ↦ y * Real.sin (ε * Real.log (1 + y))`, is differentiable at `t ≥ 0`, with derivative `1 * Real.sin (ε * Real.log (1 + t)) + t * (Real.cos (ε * Real.log (1 + t)) * (ε * (1 / (1 + t))))` — the product rule, with the derivative of `log (1 + y)` being `1 / (1 + y)`. The hypothesis `ht : 0 ≤ t` keeps `1 + t` away from `0`, where the logarithm is differentiable. The denominator `1 + ε` of `zig` is not differentiated here. -/
lemma zig_hasDerivAt (ε t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun y => y * Real.sin (ε * Real.log (1 + y)))
      (1 * Real.sin (ε * Real.log (1 + t)) +
        t * (Real.cos (ε * Real.log (1 + t)) * (ε * (1 / (1 + t))))) t := by
  have hne : (1 + t) ≠ 0 := by positivity
  have h := (hasDerivAt_id' t).mul ((((hasDerivAt_id' t).const_add 1).log hne).const_mul ε).sin
  convert h using 1

/-- The derivative of the numerator of `zig ε` at `t ≥ 0` is bounded in absolute value by `1 + ε`, when `hε : 0 ≤ ε`. This follows from `|sin| ≤ 1`, `|cos| ≤ 1` and `t * (1 / (1 + t)) ≤ 1`: the first term contributes at most `1` and the second at most `ε`. Dividing by `1 + ε` then gives the speed bound `≤ 1` for `zig ε` used in `zig_lip`. -/
lemma zig_deriv_le (ε t : ℝ) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    ‖1 * Real.sin (ε * Real.log (1 + t)) +
        t * (Real.cos (ε * Real.log (1 + t)) * (ε * (1 / (1 + t))))‖ ≤ 1 + ε := by
  rw [Real.norm_eq_abs]
  set a := ε * Real.log (1 + t)
  have hs := Real.abs_sin_le_one a
  have hc := Real.abs_cos_le_one a
  have h1t : 0 < 1 + t := by linarith
  have hfrac : t * (1 / (1 + t)) ≤ 1 := by
    rw [mul_one_div, div_le_one h1t]; linarith
  have hfrac0 : 0 ≤ t * (1 / (1 + t)) := by positivity
  have h2 : |t * (Real.cos a * (ε * (1 / (1 + t))))| ≤ ε := by
    rw [show t * (Real.cos a * (ε * (1 / (1 + t)))) = Real.cos a * (ε * (t * (1 / (1 + t)))) by
      ring, abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg hfrac0]
    calc |Real.cos a| * (ε * (t * (1 / (1 + t)))) ≤ 1 * (ε * 1) := by
          apply mul_le_mul hc (mul_le_mul_of_nonneg_left hfrac hε) (by positivity) zero_le_one
      _ = ε := by ring
  calc |1 * Real.sin a + t * (Real.cos a * (ε * (1 / (1 + t))))|
      ≤ |1 * Real.sin a| + |t * (Real.cos a * (ε * (1 / (1 + t))))| := abs_add_le _ _
    _ ≤ 1 + ε := by rw [one_mul]; linarith

/-- The smooth zigzag `zig ε` is `1`-Lipschitz in time for `hε : 0 ≤ ε`: for `0 ≤ s ≤ t` its displacement over `[s, t]` is at most the elapsed time, `|zig ε t - zig ε s| ≤ t - s`. This is the speed-at-most-`1` condition for the plan. It follows from the mean value theorem applied to the numerator, whose derivative is bounded by `1 + ε` (`zig_deriv_le`), after dividing by the constant denominator `1 + ε`. -/
lemma zig_lip (ε : ℝ) (hε : 0 ≤ ε) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    |zig ε t - zig ε s| ≤ t - s := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => y * Real.sin (ε * Real.log (1 + y))) (s := Set.Ici (0 : ℝ))
    (fun x hx => (zig_hasDerivAt ε x hx).hasDerivWithinAt)
    (fun x hx => zig_deriv_le ε x hε hx) (convex_Ici 0) (Set.mem_Ici.mpr hs)
    (Set.mem_Ici.mpr (le_trans hs hst))
  simp only [Real.norm_eq_abs] at hmvt
  have h1ε : 0 < 1 + ε := by linarith
  unfold zig
  rw [← sub_div, abs_div, abs_of_pos h1ε, div_le_iff₀ h1ε]
  rw [abs_of_nonneg (by linarith : 0 ≤ t - s)] at hmvt
  linarith

/-- **The peaks of the zigzag**: for either side `σ = ±1` and every bound `B`, at some time
`T ≥ B` the zigzag is at distance `T/(1+ε)` on the side `σ`. -/
lemma zig_peak (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (B : ℝ) :
    ∃ T, B ≤ T ∧ 0 ≤ T ∧ σ * zig ε T = T / (1 + ε) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((ε * |B| + Real.pi) / (2 * Real.pi))
  have hpi := Real.pi_pos
  set θ := σ * (Real.pi / 2) + n * (2 * Real.pi) with hθ
  have hθlow : ε * |B| ≤ θ := by
    have h1 : ε * |B| + Real.pi < n * (2 * Real.pi) := by
      rw [div_lt_iff₀ (by positivity)] at hn; linarith
    rcases hσ with rfl | rfl <;> simp only [hθ] <;> nlinarith
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθlow
  have hsin : Real.sin θ = σ := by
    rw [hθ, Real.sin_add_nat_mul_two_pi]
    rcases hσ with rfl | rfl
    · simp
    · simp [neg_mul, Real.sin_neg]
  set T := Real.exp (θ / ε) - 1 with hT
  have hTθ : θ / ε ≤ T := by have := Real.add_one_le_exp (θ / ε); rw [hT]; linarith
  have hθε : |B| ≤ θ / ε := by rw [le_div_iff₀ hε]; linarith
  have hlog : ε * Real.log (1 + T) = θ := by
    rw [hT, show 1 + (Real.exp (θ / ε) - 1) = Real.exp (θ / ε) by ring, Real.log_exp]
    field_simp
  refine ⟨T, le_trans (le_abs_self B) (le_trans hθε hTθ),
    le_trans (le_trans (abs_nonneg B) hθε) hTθ, ?_⟩
  unfold zig
  rw [hlog, hsin]
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  field_simp
  linear_combination T * hσσ

/-- The speed rate of the zigzag for the speed `u`. -/
noncomputable def epsOf (u : ℝ) : ℝ := (1 - u) / 2

/-- The smooth zigzag with `ε = epsOf w.u = (1 - w.u) / 2` meets a target moving away from the origin: under `hd : 1 ≤ w.d`, `hu1 : w.u < 1` and `ht : w.toward = false` (so `targetDist w t = w.d + w.u * t`), there is a time `t ≥ 0` at which `zig (epsOf w.u) t = side w * targetDist w t`, i.e. the zigzag, read on the target's side, equals the target's signed distance. The rate `1 / (1 + ε)` of the zigzag exceeds the target speed `w.u`, so by `zig_peak` the zigzag gets beyond the target on its side and the intermediate-value argument `meet_of_overtake` applies. The hypothesis `_hu : 0 ≤ w.u` is unused. -/
lemma zig_meets_away {w : MTInstance} (hd : 1 ≤ w.d) (_hu : 0 ≤ w.u) (hu1 : w.u < 1)
    (ht : w.toward = false) :
    ∃ t, 0 ≤ t ∧ zig (epsOf w.u) t = side w * targetDist w t := by
  set ε := epsOf w.u with hεdef
  have hε : 0 < ε := by rw [hεdef, epsOf]; linarith
  have h1ε : 0 < 1 + ε := by linarith
  -- the rate of the zigzag exceeds the speed of the target
  set c := 1 / (1 + ε) - w.u with hc
  have hcpos : 0 < c := by
    rw [hc, hεdef, epsOf, sub_pos, lt_div_iff₀ (by linarith)]
    nlinarith
  have hcont : ContinuousOn (zig ε) (Set.Ici 0) :=
    continuousOn_of_lip (zig ε) (zig_lip ε hε.le)
  obtain ⟨T, hTB, hT0, hTpeak⟩ := zig_peak ε hε (side w) (side_cases w) (w.d / c)
  obtain ⟨t, ht0, hmeet⟩ := meet_of_overtake (zig ε) (side w) (fun t => w.d + w.u * t)
    hcont (by fun_prop) (by simp [zig_zero]; linarith) hT0
    (by
      show w.d + w.u * T ≤ side w * zig ε T
      rw [hTpeak]
      have h1 : w.d ≤ c * T := by rwa [div_le_iff₀ hcpos, mul_comm] at hTB
      have h2 : T / (1 + ε) = (c + w.u) * T := by rw [hc]; field_simp; ring
      rw [h2]
      nlinarith)
  exact ⟨t, ht0, by rw [targetDist_away ht]; exact eq_side_mul hmeet⟩

/-- **The finite claim of every variant on the line with a target moving away at a speed the
robots know**: the smooth zigzag with `ε = (1-u)/2` captures the target. -/
theorem away_speed_claim_finite (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line)
    (hdir : axes.direction = .away) (hkn : knowsSpeed axes.knowledge = true) :
    Claim (assemble axes goal) Bound.finite Bound.finite Bound.finite Bound.finite :=
  claim_finite_of_plan axes goal k hk hdom (fun w t => zig (epsOf w.u) t)
    (fun _ _ => zig_zero _)
    (fun w hw s t hs hst => zig_lip _ (by
      have := hw.2.2.2.2.2 (away_of_wf hdir hw); unfold epsOf; linarith) s t hs hst)
    (fun w w' _ _ hsame => by
      have hu : w.u = w'.u := hsame.2.2.2 hkn
      funext t; rw [hu])
    (fun w hw => zig_meets_away hw.2.2.2.1 hw.2.2.2.2.1
      (hw.2.2.2.2.2 (away_of_wf hdir hw)) (away_of_wf hdir hw))

/-! ## The finite claims of the away variants with `u` unknown: a universal zigzag

When the robots do not know `u`, the zigzag must outrun every speed `u < 1`.  The robot
follows `x(t) = t q sin(log q) / (q + 2)` with `q = 1 + log(1+t)`: its speed is at most `1`
(`|x'| ≤ (q(q+2) + 2p)/(q+2)² + p/(q+2) ≤ 1` with `p = t/(1+t) ≤ 1`), and at the times where
`sin(log q) = ±1` it is at distance `t q/(q+2) = t (1 - 2/(q+2))` on the side `±1`, a rate
that tends to `1`.  The plan does not depend on the instance, so it is admissible whatever the
robots know. -/

/-- The slowly growing clock of the universal zigzag. -/
noncomputable def qf (t : ℝ) : ℝ := 1 + Real.log (1 + t)

/-- The universal zigzag. -/
noncomputable def uzig (t : ℝ) : ℝ := t * qf t * Real.sin (Real.log (qf t)) / (qf t + 2)

/-- The clock `qf t = 1 + Real.log (1 + t)` of the universal zigzag satisfies `1 ≤ qf t` for `ht : 0 ≤ t`, since `Real.log (1 + t) ≥ 0` when `1 + t ≥ 1`. -/
lemma qf_ge_one {t : ℝ} (ht : 0 ≤ t) : 1 ≤ qf t := by
  unfold qf
  have : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  linarith

/-- The derivative of the universal zigzag `uzig` at `t`: writing `q = qf t` and `p = t / (1 + t)`, it is `sin (log q) * (q * (q + 2) + 2 * p) / (q + 2) ^ 2 + cos (log q) * p / (q + 2)`. It is stated as a definition so that `uzig_hasDerivAt` and `uzigDeriv_le` can name the derivative without unfolding `uzig`. -/
noncomputable def uzigDeriv (t : ℝ) : ℝ :=
  Real.sin (Real.log (qf t)) * (qf t * (qf t + 2) + 2 * (t / (1 + t))) / (qf t + 2) ^ 2 +
    Real.cos (Real.log (qf t)) * (t / (1 + t)) / (qf t + 2)

/-- The universal zigzag `uzig` is differentiable at `t`, with derivative `uzigDeriv t`, for `ht : 0 ≤ t`. The hypothesis keeps `1 + t` away from `0` and, via `qf_ge_one`, keeps `qf t ≥ 1` away from `0`, so the logarithm of `qf` and the division by `qf t + 2` are differentiable. -/
lemma uzig_hasDerivAt {t : ℝ} (ht : 0 ≤ t) : HasDerivAt uzig (uzigDeriv t) t := by
  have h1t : (1 + t) ≠ 0 := by positivity
  have hq1 := qf_ge_one ht
  have hq : HasDerivAt qf (1 / (1 + t)) t := by
    show HasDerivAt (fun y => 1 + Real.log (1 + y)) (1 / (1 + t)) t
    exact (((hasDerivAt_id' t).const_add 1).log h1t).const_add 1
  have hqne : qf t ≠ 0 := by linarith
  have hq2 : qf t + 2 ≠ 0 := by linarith
  have hnum := ((hasDerivAt_id' t).mul hq).mul (hq.log hqne).sin
  have hden := hq.add_const 2
  have h := hnum.div hden hq2
  convert h using 1
  · funext y
    simp only [uzig, Pi.mul_apply, Pi.div_apply]
  · simp only [Pi.mul_apply]
    unfold uzigDeriv
    field_simp
    ring

/-- The derivative of the universal zigzag is bounded in absolute value by `1` for `ht : 0 ≤ t`: `‖uzigDeriv t‖ ≤ 1`. With `q = qf t ≥ 1` and `p = t / (1 + t) ≤ 1`, the sine term contributes at most `(q * (q + 2) + 2 * p) / (q + 2) ^ 2` and the cosine term at most `p / (q + 2)`, and the two bounds sum to at most `1`. This is the speed-at-most-`1` bound for `uzig` used in `uzig_lip`. -/
lemma uzigDeriv_le {t : ℝ} (ht : 0 ≤ t) : ‖uzigDeriv t‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  have hq1 := qf_ge_one ht
  set q := qf t
  set p := t / (1 + t) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by linarith : (0:ℝ) < 1 + t)]; linarith
  set a := Real.log q
  have hs := Real.abs_sin_le_one a
  have hc := Real.abs_cos_le_one a
  have hq2 : 0 < q + 2 := by linarith
  unfold uzigDeriv
  have hA : |Real.sin a * (q * (q + 2) + 2 * p) / (q + 2) ^ 2| ≤ (q * (q + 2) + 2 * p) / (q + 2) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ q * (q + 2) + 2 * p),
      abs_of_pos (by positivity : (0:ℝ) < (q + 2) ^ 2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_left (by positivity) hs
  have hB : |Real.cos a * p / (q + 2)| ≤ p / (q + 2) := by
    rw [abs_div, abs_mul, abs_of_nonneg hp0, abs_of_pos hq2]
    apply div_le_div_of_nonneg_right _ hq2.le
    exact mul_le_of_le_one_left hp0 hc
  have hsum : (q * (q + 2) + 2 * p) / (q + 2) ^ 2 + p / (q + 2) ≤ 1 := by
    rw [div_add_div _ _ (by positivity) hq2.ne', div_le_one (by positivity)]
    nlinarith
  calc |Real.sin a * (q * (q + 2) + 2 * p) / (q + 2) ^ 2 + Real.cos a * p / (q + 2)|
      ≤ |Real.sin a * (q * (q + 2) + 2 * p) / (q + 2) ^ 2| + |Real.cos a * p / (q + 2)| :=
        abs_add_le _ _
    _ ≤ 1 := by linarith

/-- The universal zigzag `uzig` is `1`-Lipschitz in time: for `0 ≤ s ≤ t` its displacement over `[s, t]` is at most the elapsed time, `|uzig t - uzig s| ≤ t - s`. This is the speed-at-most-`1` condition for the plan, obtained from the mean value theorem applied to `uzig_hasDerivAt` with the derivative bound `uzigDeriv_le`. -/
lemma uzig_lip (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : |uzig t - uzig s| ≤ t - s := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := uzig) (f' := uzigDeriv) (s := Set.Ici (0 : ℝ))
    (fun x hx => (uzig_hasDerivAt hx).hasDerivWithinAt)
    (fun x hx => uzigDeriv_le hx) (convex_Ici 0) (Set.mem_Ici.mpr hs)
    (Set.mem_Ici.mpr (le_trans hs hst))
  simp only [Real.norm_eq_abs, one_mul] at hmvt
  rwa [abs_of_nonneg (by linarith : 0 ≤ t - s)] at hmvt

/-- The universal zigzag starts at the origin: `uzig 0 = 0`, since the definition `uzig t = t * qf t * Real.sin (Real.log (qf t)) / (qf t + 2)` has the factor `t`. -/
lemma uzig_zero : uzig 0 = 0 := by simp [uzig]

/-- **The peaks of the universal zigzag**: for either side `σ = ±1` and every bound `B`, there are times `T` and values `Q` with `B ≤ T`, `B ≤ Q`, `0 ≤ T` and `1 ≤ Q` such that `σ * uzig T = T * Q / (Q + 2)`; that is, at time `T` the zigzag is at distance `T * Q / (Q + 2) = T * (1 - 2 / (Q + 2))` on the side `σ`, where `Q = qf T`. The rate `Q / (Q + 2)` tends to `1` as `Q` grows, so taking `Q` large makes the peak outrun any target speed `w.u < 1`. -/
lemma uzig_peak (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (B : ℝ) :
    ∃ T Q, B ≤ T ∧ B ≤ Q ∧ 0 ≤ T ∧ 1 ≤ Q ∧ σ * uzig T = T * Q / (Q + 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((|B| + Real.pi) / (2 * Real.pi))
  have hpi := Real.pi_pos
  set θ := σ * (Real.pi / 2) + n * (2 * Real.pi) with hθ
  have hθlow : |B| ≤ θ := by
    have h1 : |B| + Real.pi < n * (2 * Real.pi) := by
      rw [div_lt_iff₀ (by positivity)] at hn; linarith
    rcases hσ with rfl | rfl <;> simp only [hθ] <;> nlinarith
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg B) hθlow
  have hsin : Real.sin θ = σ := by
    rw [hθ, Real.sin_add_nat_mul_two_pi]
    rcases hσ with rfl | rfl
    · simp
    · simp [neg_mul, Real.sin_neg]
  set Q := Real.exp θ with hQ
  have hQθ : θ + 1 ≤ Q := Real.add_one_le_exp θ
  set T := Real.exp (Q - 1) - 1 with hT
  have hTQ : Q - 1 ≤ T := by have := Real.add_one_le_exp (Q - 1); rw [hT]; linarith
  have hqT : qf T = Q := by
    rw [qf, hT, show 1 + (Real.exp (Q - 1) - 1) = Real.exp (Q - 1) by ring, Real.log_exp]
    ring
  refine ⟨T, Q, by linarith [le_abs_self B], by linarith [le_abs_self B], by linarith,
    by linarith, ?_⟩
  unfold uzig
  rw [hqT, hQ, Real.log_exp, hsin]
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [show σ * (T * Real.exp θ * σ / (Real.exp θ + 2)) =
      T * Real.exp θ * (σ * σ) / (Real.exp θ + 2) by ring, hσσ, mul_one]


/-- The universal zigzag meets a target moving away from the origin: under `hd : 1 ≤ w.d`, `hu1 : w.u < 1` and `ht : w.toward = false` (so `targetDist w t = w.d + w.u * t`), there is a time `t ≥ 0` at which `uzig t = side w * targetDist w t`, i.e. the zigzag, read on the target's side, equals the target's signed distance. By `uzig_peak`, taking the peak height `Q` and time `T` large enough, the zigzag gets beyond the target on its side, and the intermediate-value argument `meet_of_overtake` applies. Unlike `zig_meets_away`, the plan does not depend on `w.u`. The hypothesis `_hu : 0 ≤ w.u` is unused. -/
lemma uzig_meets_away {w : MTInstance} (hd : 1 ≤ w.d) (_hu : 0 ≤ w.u) (hu1 : w.u < 1)
    (ht : w.toward = false) :
    ∃ t, 0 ≤ t ∧ uzig t = side w * targetDist w t := by
  have h1u : 0 < 1 - w.u := by linarith
  have hcont : ContinuousOn uzig (Set.Ici 0) := continuousOn_of_lip uzig uzig_lip
  obtain ⟨T, Q, hTB, hQB, hT0, hQ1, hpeak⟩ :=
    uzig_peak (side w) (side_cases w) (max (4 / (1 - w.u)) (2 * w.d / (1 - w.u)))
  have hQ : 4 ≤ Q * (1 - w.u) := by
    have := le_trans (le_max_left _ _) hQB
    rwa [div_le_iff₀ h1u] at this
  have hT : 2 * w.d ≤ T * (1 - w.u) := by
    have := le_trans (le_max_right _ _) hTB
    rwa [div_le_iff₀ h1u] at this
  have hQ2 : 0 < Q + 2 := by linarith
  obtain ⟨t, ht0, hmeet⟩ := meet_of_overtake uzig (side w) (fun t => w.d + w.u * t)
    hcont (by fun_prop) (by simp [uzig_zero]; linarith) hT0
    (by
      show w.d + w.u * T ≤ side w * uzig T
      rw [hpeak]
      have key : T * Q / (Q + 2) = T - 2 * T / (Q + 2) := by field_simp; ring
      have h2 : 2 * T / (Q + 2) ≤ T * (1 - w.u) / 2 := by
        rw [div_le_iff₀ hQ2]
        nlinarith [mul_le_mul_of_nonneg_left hQ hT0, mul_nonneg hT0 h1u.le]
      rw [key]
      nlinarith)
  exact ⟨t, ht0, by rw [targetDist_away ht]; exact eq_side_mul hmeet⟩

/-- **The finite claim of every variant on the line with a target moving away**, whatever
the robots know: the universal zigzag captures the target. -/
theorem away_claim_finite (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line)
    (hdir : axes.direction = .away) :
    Claim (assemble axes goal) Bound.finite Bound.finite Bound.finite Bound.finite :=
  claim_finite_of_plan axes goal k hk hdom (fun _ t => uzig t)
    (fun _ _ => uzig_zero)
    (fun _ _ _ _ hs hst => uzig_lip _ _ hs hst)
    (fun _ _ _ _ _ => rfl)
    (fun _ hw => uzig_meets_away hw.2.2.2.1 hw.2.2.2.2.1
      (hw.2.2.2.2.2 (away_of_wf hdir hw)) (away_of_wf hdir hw))

/-! ## The finite claims on `m` rays: the universal zigzag on the star

On the star of `m` rays the robot follows the radius `|x(t)|` of the universal zigzag, on the
ray `n mod m` during its `n`-th half-turn (`log q ∈ [nπ, (n+1)π)`): between two half-turns
the radius is `0`, so the robot is at the origin and changes ray there.  Within a half-turn
it moves along one ray at the speed of the zigzag, across half-turns it passes through the
origin, so its speed is at most `1`; in a half-turn `n ≡ ray (mod m)` with `n` large it goes
beyond the target on the target's ray, and meets it (intermediate value theorem).  The plan
depends only on the number of rays, which the robots know. -/

/-- The point of the star of `m` rays at radius `0` along ray `i` is the origin: `rayPoint m i 0 = 0`, for every `m` and `i`, since `rayPoint m i r` is `r` times the unit vector at angle `2 * Real.pi * i / m`. -/
lemma rayPoint_zero_radius (m i : ℕ) : rayPoint m i 0 = 0 := by
  apply PiLp.ext; intro j; fin_cases j <;> simp [rayPoint]

/-- On a fixed ray `i` of the star of `m` rays, distance in the plane is the absolute difference of the radii: `dist (rayPoint m i a) (rayPoint m i b) = |a - b|`, for every `m`, `i`, `a` and `b`. Both points lie on the same line through the origin, at angle `2 * Real.pi * i / m`, so the Euclidean distance reduces to the difference of the signed radii. -/
lemma dist_rayPoint_same (m i : ℕ) (a b : ℝ) :
    dist (rayPoint m i a) (rayPoint m i b) = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [rayPoint, Real.dist_eq]
  set θ := 2 * Real.pi * (i : ℝ) / m
  have h : |a * Real.cos θ - b * Real.cos θ| ^ 2 + |a * Real.sin θ - b * Real.sin θ| ^ 2
      = (a - b) ^ 2 := by
    rw [sq_abs, sq_abs]
    have := Real.sin_sq_add_cos_sq θ
    nlinarith [this]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, Real.sqrt_sq_eq_abs]

/-- The distance from `rayPoint m i a` to the origin is the absolute value of its signed radius: `dist (rayPoint m i a) 0 = |a|`, for every `m`, `i` and `a`. This is `dist_rayPoint_same` applied to `rayPoint m i 0 = 0` (`rayPoint_zero_radius`). No hypothesis on `m`, `i` or `a` is needed. -/
lemma dist_rayPoint_zero (m i : ℕ) (a : ℝ) : dist (rayPoint m i a) 0 = |a| := by
  rw [← rayPoint_zero_radius m i, dist_rayPoint_same, sub_zero]

/-- The clock of the zigzag, `log q`. -/
noncomputable def zigClock (t : ℝ) : ℝ := Real.log (qf t)

/-- The zigzag clock `zigClock t = Real.log (qf t)` is nonnegative for `ht : 0 ≤ t`. The hypothesis gives `1 ≤ qf t` via `qf_ge_one`, and `Real.log` is nonnegative on values at least `1`. -/
lemma zigClock_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ zigClock t := Real.log_nonneg (qf_ge_one ht)

/-- `zigClock` is monotone on nonnegative times: if `0 ≤ s` and `s ≤ t`, then `zigClock s ≤ zigClock t`. The proof unfolds `zigClock` and `qf t = 1 + Real.log (1 + t)` and uses monotonicity of `Real.log` twice. -/
lemma zigClock_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : zigClock s ≤ zigClock t := by
  unfold zigClock qf
  apply Real.log_le_log (by linarith [qf_ge_one hs, show qf s = 1 + Real.log (1 + s) from rfl])
  linarith [Real.log_le_log (by linarith : (0:ℝ) < 1 + s) (by linarith : 1 + s ≤ 1 + t)]

/-- The time at which the clock reads `θ`. -/
noncomputable def clockTime (θ : ℝ) : ℝ := Real.exp (Real.exp θ - 1) - 1

/-- The inverse clock time `clockTime θ = Real.exp (Real.exp θ - 1) - 1` is nonnegative when `hθ : 0 ≤ θ`. The hypothesis gives `1 ≤ Real.exp θ`, hence `0 ≤ Real.exp θ - 1` and `Real.exp (Real.exp θ - 1) ≥ 1`. -/
lemma clockTime_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ clockTime θ := by
  unfold clockTime
  have h1 : 1 ≤ Real.exp θ := Real.one_le_exp hθ
  have h2 : 1 ≤ Real.exp (Real.exp θ - 1) := Real.one_le_exp (by linarith)
  linarith

/-- `qf` evaluated at `clockTime θ` recovers `Real.exp θ`, for every `θ` with no hypothesis. Indeed `1 + clockTime θ = Real.exp (Real.exp θ - 1)`, and `qf` is `1 + Real.log` of that, so the logarithms cancel. -/
lemma qf_clockTime (θ : ℝ) : qf (clockTime θ) = Real.exp θ := by
  rw [qf, clockTime, show 1 + (Real.exp (Real.exp θ - 1) - 1) = Real.exp (Real.exp θ - 1) by ring,
    Real.log_exp]
  ring

/-- `zigClock` and `clockTime` are inverse on the clock scale: `zigClock (clockTime θ) = θ` for every `θ`, with no hypothesis. It follows from `qf_clockTime` (`qf (clockTime θ) = Real.exp θ`) and `Real.log_exp`. -/
lemma zigClock_clockTime (θ : ℝ) : zigClock (clockTime θ) = θ := by rw [zigClock, qf_clockTime, Real.log_exp]

/-- If `hθ : 0 ≤ θ` (and `_hs : 0 ≤ s`, present in the statement) and the clock at `s` is below `θ`, i.e. `zigClock s < θ`, then `s` is earlier than the time at which the clock reads `θ`: `s < clockTime θ`. Proved by contraposition, using monotonicity of `zigClock` and `zigClock_clockTime`. -/
lemma lt_clockTime_of_zigClock_lt {s θ : ℝ} (_hs : 0 ≤ s) (hθ : 0 ≤ θ) (h : zigClock s < θ) : s < clockTime θ := by
  by_contra hle
  push Not at hle
  have := zigClock_mono (clockTime_nonneg hθ) hle
  rw [zigClock_clockTime] at this
  linarith

/-- If `ht : 0 ≤ t`, `_hθ : 0 ≤ θ` (unused in the proof), and `θ ≤ zigClock t`, then the time at which the clock reads `θ` is no later than `t`: `clockTime θ ≤ t`. Proved by contraposition from strict monotonicity of `qf` and `Real.log`, using `zigClock_clockTime`. -/
lemma clockTime_le_of_le_zigClock {t θ : ℝ} (ht : 0 ≤ t) (_hθ : 0 ≤ θ) (h : θ ≤ zigClock t) : clockTime θ ≤ t := by
  by_contra hlt
  push Not at hlt
  -- strict monotonicity of the clock
  have h1 : qf t < qf (clockTime θ) := by
    unfold qf
    have := Real.log_lt_log (by linarith : (0:ℝ) < 1 + t) (by linarith : 1 + t < 1 + clockTime θ)
    linarith
  have h2 := Real.log_lt_log (by linarith [qf_ge_one ht]) h1
  rw [← zigClock, ← zigClock, zigClock_clockTime] at h2
  linarith

/-- The zigPhase of the zigzag: the number of half-turns of `sin (log q)` so far. -/
noncomputable def zigPhase (t : ℝ) : ℕ := ⌊zigClock t / Real.pi⌋₊

/-- The position of the robot on the star of `m` rays: the radius `|uzig t|`, on the ray
`zigPhase t mod m`. -/
noncomputable def starPos (m : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  rayPoint m (zigPhase t % m) |uzig t|

/-- At the multiples of `π` on the clock scale, the universal zigzag vanishes: `uzig (clockTime (n * Real.pi)) = 0` for every `n : ℕ`. Since `zigClock (clockTime (n * Real.pi)) = n * Real.pi` by `zigClock_clockTime`, the sine factor `Real.sin (Real.log (qf …))` in `uzig` is `Real.sin (n * Real.pi) = 0`. -/
lemma uzig_clockTime_mul_pi (n : ℕ) : uzig (clockTime (n * Real.pi)) = 0 := by
  unfold uzig
  rw [← zigClock, zigClock_clockTime, Real.sin_nat_mul_pi]
  simp

/-- The star position at time `0` is the origin: `starPos m 0 = 0` for every `m`. Since `uzig 0 = 0` (`uzig_zero`), its radius `|uzig 0|` is `0`, and `rayPoint m _ 0 = 0` by `rayPoint_zero_radius`. -/
lemma starPos_zero (m : ℕ) : starPos m 0 = 0 := by
  rw [starPos, uzig_zero, abs_zero, rayPoint_zero_radius]

/-- The star position lies on the star of `m` rays: `starPos m t ∈ starPlane m` for every `m` and `t`, with no hypothesis. By definition `starPos m t = rayPoint m (zigPhase t % m) |uzig t|`, which is a point of `starPlane m` at the nonnegative radius `|uzig t|` on ray `zigPhase t % m`. -/
lemma starPos_mem (m : ℕ) (t : ℝ) : starPos m t ∈ starPlane m :=
  ⟨zigPhase t % m, |uzig t|, rfl, abs_nonneg _⟩

/-- The number of half-turns `zigPhase t = ⌊zigClock t / Real.pi⌋₊` is monotone on nonnegative times: if `0 ≤ s` and `s ≤ t`, then `zigPhase s ≤ zigPhase t`. It follows from monotonicity of `zigClock` and of the natural-number floor of a quotient by the positive constant `Real.pi`. -/
lemma zigPhase_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : zigPhase s ≤ zigPhase t :=
  Nat.floor_le_floor (div_le_div_of_nonneg_right (zigClock_mono hs hst) Real.pi_pos.le)

/-- The star zigzag moves at speed at most `1`: for `0 ≤ s ≤ t`, the distance travelled by `starPos m` between `s` and `t` is at most `t - s`. If `zigPhase` is the same at both times, this is the Lipschitz bound `uzig_lip` for `|uzig|`; if the phase increases, the path is split at the next multiple of `Real.pi` on the clock scale, where `uzig` vanishes, and the two legs are bounded separately through the origin. -/
lemma starPos_speed (m : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (starPos m s) (starPos m t) ≤ 1 * (t - s) := by
  rw [one_mul]
  rcases eq_or_lt_of_le (zigPhase_mono hs hst) with heq | hlt
  · rw [starPos, starPos, heq, dist_rayPoint_same]
    calc abs (|uzig s| - |uzig t|) ≤ |uzig s - uzig t| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |uzig t - uzig s| := abs_sub_comm _ _
      _ ≤ t - s := uzig_lip s t hs hst
  · -- the robot passes through the origin at the end of the zigPhase of `s`
    set θ := ((zigPhase s + 1 : ℕ) : ℝ) * Real.pi with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hpi := Real.pi_pos
    have hLs : zigClock s < θ := by
      have := Nat.lt_floor_add_one (zigClock s / Real.pi)
      rw [div_lt_iff₀ hpi] at this
      rw [hθ]; push_cast; unfold zigPhase at *; linarith
    have hLt : θ ≤ zigClock t := by
      have h1 : ((zigPhase s + 1 : ℕ) : ℝ) ≤ (zigPhase t : ℝ) := by exact_mod_cast hlt
      have h2 : (zigPhase t : ℝ) ≤ zigClock t / Real.pi :=
        Nat.floor_le (div_nonneg (zigClock_nonneg (le_trans hs hst)) hpi.le)
      rw [le_div_iff₀ hpi] at h2
      rw [hθ]; nlinarith
    have hsc : s ≤ clockTime θ := (lt_clockTime_of_zigClock_lt hs hθ0 hLs).le
    have hct : clockTime θ ≤ t := clockTime_le_of_le_zigClock (le_trans hs hst) hθ0 hLt
    have hc0 : uzig (clockTime θ) = 0 := by rw [hθ]; exact uzig_clockTime_mul_pi _
    calc dist (starPos m s) (starPos m t) ≤ dist (starPos m s) 0 + dist 0 (starPos m t) :=
          dist_triangle _ _ _
      _ = |uzig s| + |uzig t| := by
          rw [starPos, starPos, dist_rayPoint_zero, dist_comm, dist_rayPoint_zero, abs_abs,
            abs_abs]
      _ = |uzig (clockTime θ) - uzig s| + |uzig t - uzig (clockTime θ)| := by
          rw [hc0, zero_sub, abs_neg, sub_zero]
      _ ≤ (clockTime θ - s) + (t - clockTime θ) := add_le_add (uzig_lip _ _ hs hsc)
          (uzig_lip _ _ (le_trans hs hsc) hct)
      _ = t - s := by ring

/-- The universal zigzag `uzig` is continuous on nonnegative times. This is the continuity form of its `1`-Lipschitz bound `uzig_lip`, obtained by `continuousOn_of_lip`. -/
lemma uzig_continuousOn : ContinuousOn uzig (Set.Ici 0) := continuousOn_of_lip uzig uzig_lip

/-- The star zigzag meets a target moving away on the star of `w.m` rays. The hypotheses say there are at least two rays, `w.ray` is a valid ray, the target starts at distance `1 ≤ w.d`, its speed satisfies `0 ≤ w.u < 1`, and `w.toward = false`. The conclusion is a meeting time `t ≥ 0` with `starPos w.m t = targetPos w t`; the proof chooses a sufficiently large zigzag peak on the target's ray. -/
lemma starPos_meets_away {w : MTInstance} (hm : 2 ≤ w.m) (hr : w.ray < w.m) (hd : 1 ≤ w.d)
    (hu : 0 ≤ w.u) (hu1 : w.u < 1) (htw : w.toward = false) :
    ∃ t, 0 ≤ t ∧ starPos w.m t = targetPos w t := by
  have h1u : 0 < 1 - w.u := by linarith
  have hpi := Real.pi_pos
  set B := max (4 / (1 - w.u)) (2 * w.d / (1 - w.u)) with hB
  obtain ⟨N, hN⟩ := exists_nat_gt (B / Real.pi)
  set n : ℕ := w.ray + w.m * N with hn
  have hnN : (N : ℝ) ≤ n := by
    have : N ≤ n := by rw [hn]; nlinarith
    exact_mod_cast this
  have hnB : B ≤ n * Real.pi := by
    rw [div_lt_iff₀ hpi] at hN; nlinarith
  set θ := (n : ℝ) * Real.pi + Real.pi / 2 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set a := clockTime ((n : ℝ) * Real.pi) with ha
  set T := clockTime θ with hT
  have ha0 : 0 ≤ a := clockTime_nonneg (by positivity)
  have hT0 : 0 ≤ T := clockTime_nonneg hθ0
  have hLT : zigClock T = θ := zigClock_clockTime θ
  have hLa : zigClock a = n * Real.pi := zigClock_clockTime _
  have haT : a ≤ T := clockTime_le_of_le_zigClock hT0 (by positivity) (by rw [hLT, hθ]; linarith)
  -- the peak: the radius is `T Q/(Q+2)` with `Q = exp θ`
  set Q := Real.exp θ with hQ
  have hQθ : θ + 1 ≤ Q := Real.add_one_le_exp θ
  have hTQ : Q - 1 ≤ T := by
    have := Real.add_one_le_exp (Q - 1); rw [hT, clockTime]; linarith
  have hpeak : |uzig T| = T * Q / (Q + 2) := by
    unfold uzig
    rw [← zigClock, hLT, qf_clockTime, hθ, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← hθ, ← hQ]
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg hT0, abs_of_pos (Real.exp_pos θ), abs_of_pos (by positivity : (0:ℝ) < Q + 2)]
  have hQB : 4 ≤ Q * (1 - w.u) := by
    have := le_trans (le_max_left _ _) (le_trans hnB (by linarith : (n:ℝ) * Real.pi ≤ Q))
    rwa [div_le_iff₀ h1u] at this
  have hTB : 2 * w.d ≤ T * (1 - w.u) := by
    have := le_trans (le_max_right _ _) (le_trans hnB (by linarith : (n:ℝ) * Real.pi ≤ T))
    rwa [div_le_iff₀ h1u] at this
  have hQ2 : 0 < Q + 2 := by linarith
  have hover : w.d + w.u * T ≤ |uzig T| := by
    rw [hpeak]
    have key : T * Q / (Q + 2) = T - 2 * T / (Q + 2) := by field_simp; ring
    have h2 : 2 * T / (Q + 2) ≤ T * (1 - w.u) / 2 := by
      rw [div_le_iff₀ hQ2]
      nlinarith [mul_le_mul_of_nonneg_left hQB hT0, mul_nonneg hT0 h1u.le]
    rw [key]
    nlinarith
  -- the intermediate value theorem in the half-turn `n`
  have hcont : ContinuousOn (fun t => |uzig t| - (w.d + w.u * t)) (Set.Icc a T) := by
    apply ContinuousOn.sub
    · exact (uzig_continuousOn.mono (fun x hx => le_trans ha0 hx.1)).abs
    · fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (|uzig a| - (w.d + w.u * a)) (|uzig T| - (w.d + w.u * T)) := by
    rw [ha, uzig_clockTime_mul_pi, abs_zero]
    constructor
    · have : 0 ≤ w.u * clockTime ((n : ℝ) * Real.pi) := mul_nonneg hu ha0
      linarith
    · linarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc haT hcont hmem
  simp only at hft
  have ht0 : 0 ≤ t := le_trans ha0 ht.1
  -- `t` is in the half-turn `n`, so the robot is on the ray `n mod m`, the target's ray
  have hph : zigPhase t = n := by
    have hL1 : (n : ℝ) * Real.pi ≤ zigClock t := hLa ▸ zigClock_mono ha0 ht.1
    have hL2 : zigClock t ≤ θ := hLT ▸ zigClock_mono ht0 ht.2
    unfold zigPhase
    rw [Nat.floor_eq_iff (div_nonneg (zigClock_nonneg ht0) hpi.le), le_div_iff₀ hpi,
      div_lt_iff₀ hpi]
    constructor <;> nlinarith
  have hray : n % w.m = w.ray := by
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  refine ⟨t, ht0, ?_⟩
  rw [starPos, hph, hray, targetPos, targetDist_away htw]
  congr 1
  linarith


/-- The strategy whose `k` robots all follow the star zigzag. -/
noncomputable def starStrategy (k : ℕ) (T : MTInstance → ℝ) : MTStrategy where
  k := k
  senders := ∅
  γ w _ t := starPos w.m t
  T := T

/-- The strategy `starStrategy k T`, in which every robot follows `starPos w.m`, is admissible for `axes` whenever `hk : RobotsOk axes.robots k`. The start, unit-speed and star-plane properties come from `starPos_zero`, `starPos_speed` and `starPos_mem`; indistinguishable instances have the same number of rays, so their robots follow the same path. The ratio function `T` is not used by admissibility. -/
theorem starStrategy_admissible (axes : MTAxes) (k : ℕ) (hk : RobotsOk axes.robots k)
    (T : MTInstance → ℝ) : Admissible axes (starStrategy k T) := by
  refine ⟨hk, fun w _ _ => starPos_zero w.m,
    fun w _ _ s t hs hst => starPos_speed w.m s t hs hst,
    fun w _ _ t _ => starPos_mem w.m t, ?_⟩
  intro w w' _ _ hsame i s _ hne
  exfalso
  apply hne
  show starPos w.m s = starPos w'.m s
  rw [hsame.2.1]

open Classical in
/-- The ratio the star zigzag claims: its capture time divided by the optimal time. -/
noncomputable def starRatio (w : MTInstance) : ℝ :=
  if h : ∃ t, 0 ≤ t ∧ starPos w.m t = targetPos w t then Classical.choose h / optTime w else 0

/-- **The finite claim of every variant on `m` rays with a target moving away**, whatever
the robots know: the star zigzag captures the target. -/
theorem rays_away_claim_finite (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .rays)
    (hdir : axes.direction = .away) :
    Claim (assemble axes goal) Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine ⟨⟨starStrategy k starRatio, starStrategy_admissible axes k hk _⟩,
    trivial, trivial, trivial, trivial, ?_, ?_⟩
  · refine ⟨⟨⟨k, 2, 0, false, 1, 0⟩, hk, ?_, ?_, le_rfl, le_rfl, fun _ => by norm_num⟩, rfl⟩
    · rw [hdom]; exact ⟨le_rfl, by norm_num⟩
    · rw [hdir]; rfl
  rintro ⟨w, hw⟩ _
  have hdw := hw.2.1
  rw [hdom] at hdw
  have htw := away_of_wf hdir hw
  have hmeet := starPos_meets_away hdw.1 hdw.2 hw.2.2.2.1 hw.2.2.2.2.1
    (hw.2.2.2.2.2 htw) htw
  have hopt := optTime_pos hw
  refine ⟨Classical.choose hmeet, (Classical.choose_spec hmeet).1, ?_, fun _ =>
    (Classical.choose_spec hmeet).2⟩
  show Classical.choose hmeet ≤ starRatio w * optTime w
  unfold starRatio
  split_ifs
  rw [div_mul_cancel₀ _ (ne_of_gt hopt)]

/-! ## The rows of the tracker -/

/-! ## The ratios in the real parameters (11 Nov 2026, G7)

The generated rows state the survey's ratio in the target's speed `u` (`Model.realParam`,
`RClaimAt`).  Three strategies meet it exactly:

* **waiting** at the origin [Coleman2022Line, Theorem 4] [Jawhar2026Linear, Theorem 5.3]
  [Jawhar2025Linear, Theorem 8]: a target moving toward the origin at the speed `u > 0` arrives
  there at `d/u`, the ratio `(d/u)/(d/(1+u)) = 1 + 1/u`;
* **going to `d/(1+u)` and turning** [Coleman2022Line, Theorem 2] [Jawhar2026Linear,
  Theorem 2.3], for a target moving toward the origin: met at once on the first side, and at
  `d(3+u)/(1+u)²` on the other, the ratio `(3+u)/(1+u)`;
* **going to `d/(1-u)` and turning** [Coleman2022Line, Theorem 1] [Jawhar2026Linear,
  Theorem 2.1], for a target moving away: met at once on the first side, and at
  `d(3-u)/(1-u)²` on the other, the ratio `(3-u)/(1-u)`. -/

/-- For an instance moving away (`w.toward = false`), the optimal capture time is `w.d / (1 - w.u)`: a robot heading straight for the target closes the gap at relative speed `1 - w.u` over the initial distance `w.d`. No bound on `w.u` is assumed in the statement; it is the unfolding of `optTime` in this case. -/
lemma optTime_away {w : MTInstance} (h : w.toward = false) : optTime w = w.d / (1 - w.u) := by
  simp [optTime, h]

/-- The plan that goes out to `a` on the side of ray `0`, then turns. -/
noncomputable def turnAt (a t : ℝ) : ℝ := a - |t - a|

/-- The turn plan `turnAt a` starts at the origin when `0 ≤ a`: `turnAt a 0 = 0`. The nonnegativity hypothesis makes `|0 - a| = a`, so `a - |0 - a|` cancels. -/
lemma turnAt_zero {a : ℝ} (ha : 0 ≤ a) : turnAt a 0 = 0 := by
  simp only [turnAt, zero_sub, abs_neg, abs_of_nonneg ha, sub_self]

/-- The turn plan `turnAt a` is `1`-Lipschitz on nonnegative times: for `0 ≤ s ≤ t`, `|turnAt a t - turnAt a s| ≤ t - s`. This follows from the `1`-Lipschitz property of the absolute value applied to `s - a` and `t - a`. -/
lemma turnAt_lip (a s t : ℝ) (_ : 0 ≤ s) (_ : s ≤ t) :
    |turnAt a t - turnAt a s| ≤ t - s := by
  simp only [turnAt]
  have h := abs_abs_sub_abs_le_abs_sub (s - a) (t - a)
  rw [show a - |t - a| - (a - |s - a|) = |s - a| - |t - a| by ring]
  calc |(|s - a| - |t - a|)| ≤ |(s - a) - (t - a)| := h
    _ = t - s := by rw [show (s - a) - (t - a) = -(t - s) by ring, abs_neg,
                        abs_of_nonneg (by linarith)]

/-- **A plan on the line that meets every target of the domain `D` within the ratio `T`
discharges `RClaimAt`.** -/
theorem claimAt_of_plan (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line) (plan : MTInstance → ℝ → ℝ)
    (T : MTInstance → ℝ) (D : (assemble axes goal).World → Prop)
    (f : (assemble axes goal).World → ℝ)
    (h0 : ∀ w, WellFormed axes w → plan w 0 = 0)
    (hlip : ∀ w, WellFormed axes w → ∀ s t, 0 ≤ s → s ≤ t → |plan w t - plan w s| ≤ t - s)
    (hknown : ∀ w w', WellFormed axes w → WellFormed axes w' →
      SameKnown axes.knowledge w w' → plan w = plan w')
    (hex : ∃ w : (assemble axes goal).World, w.1.k = k ∧ D w)
    (hmeet : ∀ w : (assemble axes goal).World, D w →
      ∃ t, 0 ≤ t ∧ t ≤ T w.1 * optTime w.1 ∧ plan w.1 t = side w.1 * targetDist w.1 t)
    (hT : ∀ w : (assemble axes goal).World, D w → T w.1 ≤ f w) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite D f := by
  refine ⟨⟨lineStrategy k plan T, lineStrategy_admissible axes k hk hdom plan T h0 hlip hknown⟩,
    trivial, trivial, trivial, ?_, ?_⟩
  · obtain ⟨w, hwk, hD⟩ := hex
    exact ⟨w, hwk, hD⟩
  rintro ⟨w, hw⟩ _ hD
  have hdw := hw.2.1
  rw [hdom] at hdw
  obtain ⟨t, ht0, htT, hm⟩ := hmeet ⟨w, hw⟩ hD
  refine ⟨⟨t, ht0, htT, fun i => ?_⟩, hT ⟨w, hw⟩ hD⟩
  show (!₂[plan w t, 0] : EuclideanSpace ℝ (Fin 2)) = _
  rw [targetPos_line hdw.1 hdw.2, hm]

/-- **Waiting meets a target moving toward the origin at the speed `u > 0`** at `d/u`, within
the ratio `1 + 1/u`. -/
lemma wait_meets {w : MTInstance} (hd : 1 ≤ w.d) (hu : 0 < w.u) (ht : w.toward = true) :
    ∃ t, 0 ≤ t ∧ t ≤ (1 + 1 / w.u) * optTime w ∧ (0 : ℝ) = side w * targetDist w t := by
  refine ⟨w.d / w.u, by positivity, le_of_eq ?_, ?_⟩
  · rw [optTime_toward ht]
    field_simp
    ring
  · rw [targetDist_toward ht]
    field_simp
    ring

/-- **Going to `d/(1+u)` and turning meets a target moving toward the origin** within the
ratio `(3+u)/(1+u)`. -/
lemma turnToward_meets {w : MTInstance} (hd : 1 ≤ w.d) (hu : 0 ≤ w.u) (ht : w.toward = true) :
    ∃ t, 0 ≤ t ∧ t ≤ (3 + w.u) / (1 + w.u) * optTime w ∧
      turnAt (w.d / (1 + w.u)) t = side w * targetDist w t := by
  rw [optTime_toward ht]
  have hu1 : 0 < 1 + w.u := by linarith
  have ha : 0 ≤ w.d / (1 + w.u) := by positivity
  rcases side_cases w with hs | hs
  · refine ⟨w.d / (1 + w.u), ha, ?_, ?_⟩
    · have hr : 1 ≤ (3 + w.u) / (1 + w.u) := by rw [le_div_iff₀ hu1]; linarith
      nlinarith
    · rw [hs, one_mul, targetDist_toward ht, turnAt, sub_self, abs_zero, sub_zero]
      field_simp
      ring
  · refine ⟨(3 + w.u) / (1 + w.u) * (w.d / (1 + w.u)), by positivity, le_rfl, ?_⟩
    have hge : w.d / (1 + w.u) ≤ (3 + w.u) / (1 + w.u) * (w.d / (1 + w.u)) := by
      have hr : 1 ≤ (3 + w.u) / (1 + w.u) := by rw [le_div_iff₀ hu1]; linarith
      nlinarith
    rw [hs, targetDist_toward ht, turnAt, abs_of_nonneg (by linarith)]
    field_simp
    ring

/-- **Going to `d/(1-u)` and turning meets a target moving away** within the ratio
`(3-u)/(1-u)`. -/
lemma turnAway_meets {w : MTInstance} (hd : 1 ≤ w.d) (_hu : 0 ≤ w.u) (hu1 : w.u < 1)
    (ht : w.toward = false) :
    ∃ t, 0 ≤ t ∧ t ≤ (3 - w.u) / (1 - w.u) * optTime w ∧
      turnAt (w.d / (1 - w.u)) t = side w * targetDist w t := by
  rw [optTime_away ht]
  have hv : 0 < 1 - w.u := by linarith
  have ha : 0 ≤ w.d / (1 - w.u) := by positivity
  have hr : 1 ≤ (3 - w.u) / (1 - w.u) := by rw [le_div_iff₀ hv]; linarith
  rcases side_cases w with hs | hs
  · refine ⟨w.d / (1 - w.u), ha, by nlinarith, ?_⟩
    rw [hs, one_mul, targetDist_away ht, turnAt, sub_self, abs_zero, sub_zero]
    field_simp
    ring
  · refine ⟨(3 - w.u) / (1 - w.u) * (w.d / (1 - w.u)), by positivity, le_rfl, ?_⟩
    have hge : w.d / (1 - w.u) ≤ (3 - w.u) / (1 - w.u) * (w.d / (1 - w.u)) := by nlinarith
    rw [hs, targetDist_away ht, turnAt, abs_of_nonneg (by linarith)]
    field_simp
    ring

/-- **The ratio `1 + 1/u` of waiting** (every variant on the line with a target moving
toward the origin, whatever the robots know): on the instances with `u > 0`. -/
theorem toward_none_upper (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite
      (fun w => (0 : ℝ) < (assemble axes goal).realParam .targetSpeed w)
      (fun w => (1 : ℝ) + ((1 : ℝ) / ((assemble axes goal).realParam .targetSpeed w))) := by
  apply claimAt_of_plan axes goal k hk hdom (fun _ _ => 0) (fun w => 1 + 1 / w.u)
  · intro _ _; rfl
  · intro _ _ s t _ hst; simp only [sub_self, abs_zero]; linarith
  · intro _ _ _ _ _; rfl
  · have hw : WellFormed axes ⟨k, 2, 0, true, 1, 1⟩ :=
      ⟨hk, by rw [hdom]; exact ⟨rfl, by norm_num⟩, by rw [hdir]; rfl, le_rfl, zero_le_one,
        fun h => Bool.noConfusion h⟩
    exact ⟨⟨_, hw⟩, rfl, show (0 : ℝ) < 1 by norm_num⟩
  · rintro ⟨w, hw⟩ hD
    change 0 < w.u at hD
    exact wait_meets hw.2.2.2.1 hD (toward_of_wf hdir hw)
  · intro _ _; exact le_rfl

/-- The plan of a robot that knows `d` and `u`, for a target moving toward the origin: turn at
`d/(1+u)` when `u ≤ 1`, wait when `u > 1` [Coleman2022Line, Theorems 2 and 4]. -/
noncomputable def towardFullPlan (w : MTInstance) (t : ℝ) : ℝ :=
  if w.u ≤ 1 then turnAt (w.d / (1 + w.u)) t else 0

/-- **The ratio `(3+u)/(1+u)` for `u ≤ 1`, `1 + 1/u` for `u ≥ 1`**, when the robots know `d`
and `u` and the target moves toward the origin. -/
theorem toward_full_upper (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) (hkn : axes.knowledge = .full) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite
      (fun w => ((assemble axes goal).realParam .targetSpeed w ≤ (1 : ℝ) ∨
        (assemble axes goal).realParam .targetSpeed w ≥ (1 : ℝ)))
      (fun w => if (assemble axes goal).realParam .targetSpeed w ≤ (1 : ℝ) then
        (((3 : ℝ) + (assemble axes goal).realParam .targetSpeed w) /
          ((1 : ℝ) + (assemble axes goal).realParam .targetSpeed w))
        else (1 : ℝ) + ((1 : ℝ) / ((assemble axes goal).realParam .targetSpeed w))) := by
  apply claimAt_of_plan axes goal k hk hdom towardFullPlan
    (fun w => if w.u ≤ 1 then (3 + w.u) / (1 + w.u) else 1 + 1 / w.u)
  · intro w hw
    have : 0 ≤ w.d / (1 + w.u) := by
      have := hw.2.2.2.2.1; have := hw.2.2.2.1; positivity
    unfold towardFullPlan; split_ifs <;> simp [turnAt_zero this]
  · intro w _ s t hs hst
    unfold towardFullPlan; split_ifs
    · exact turnAt_lip _ s t hs hst
    · simp only [sub_self, abs_zero]; linarith
  · intro w w' _ _ hsame
    have hd : w.d = w'.d := hsame.2.2.1 (by rw [hkn]; rfl)
    have hu : w.u = w'.u := hsame.2.2.2 (by rw [hkn]; rfl)
    funext t
    simp only [towardFullPlan, hd, hu]
  · have hw : WellFormed axes ⟨k, 2, 0, true, 1, 0⟩ :=
      ⟨hk, by rw [hdom]; exact ⟨rfl, by norm_num⟩, by rw [hdir]; rfl, le_rfl, le_rfl,
        fun h => Bool.noConfusion h⟩
    exact ⟨⟨_, hw⟩, rfl, Or.inl (show (0 : ℝ) ≤ 1 by norm_num)⟩
  · rintro ⟨w, hw⟩ _
    have ht := toward_of_wf hdir hw
    have hd := hw.2.2.2.1
    have hu := hw.2.2.2.2.1
    show ∃ t, 0 ≤ t ∧ t ≤ (if w.u ≤ 1 then (3 + w.u) / (1 + w.u) else 1 + 1 / w.u) * optTime w ∧
      towardFullPlan w t = side w * targetDist w t
    by_cases h1 : w.u ≤ 1
    · simp only [towardFullPlan, h1, ↓reduceIte]
      exact turnToward_meets hd hu ht
    · simp only [towardFullPlan, h1, ↓reduceIte]
      exact wait_meets hd (by linarith) ht
  · intro _ _; exact le_rfl

/-- **The ratio `(3-u)/(1-u)`**, when the robots know `d` and `u` and the target moves away. -/
theorem away_full_upper (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line)
    (hdir : axes.direction = .away) (hkn : axes.knowledge = .full) :
    RClaimAt (assemble axes goal) Bound.finite Bound.finite Bound.finite (fun _ => True)
      (fun w => (((3 : ℝ) - (assemble axes goal).realParam .targetSpeed w) /
        ((1 : ℝ) - (assemble axes goal).realParam .targetSpeed w))) := by
  apply claimAt_of_plan axes goal k hk hdom (fun w t => turnAt (w.d / (1 - w.u)) t)
    (fun w => (3 - w.u) / (1 - w.u))
  · intro w hw
    have hu1 : 0 < 1 - w.u := by have := hw.2.2.2.2.2 (away_of_wf hdir hw); linarith
    have : 0 ≤ w.d / (1 - w.u) := by have := hw.2.2.2.1; positivity
    exact turnAt_zero this
  · intro w _ s t hs hst; exact turnAt_lip _ s t hs hst
  · intro w w' _ _ hsame
    have hd : w.d = w'.d := hsame.2.2.1 (by rw [hkn]; rfl)
    have hu : w.u = w'.u := hsame.2.2.2 (by rw [hkn]; rfl)
    funext t
    simp only [hd, hu]
  · have hw : WellFormed axes ⟨k, 2, 0, false, 1, 0⟩ :=
      ⟨hk, by rw [hdom]; exact ⟨rfl, by norm_num⟩, by rw [hdir]; rfl, le_rfl, le_rfl,
        fun _ => by norm_num⟩
    exact ⟨⟨_, hw⟩, rfl, trivial⟩
  · rintro ⟨w, hw⟩ _
    have ht := away_of_wf hdir hw
    exact turnAway_meets hw.2.2.2.1 hw.2.2.2.2.1 (hw.2.2.2.2.2 ht) ht
  · intro _ _; exact le_rfl

/-! ## The lower bound `(3-u)/(1-u)` for a target moving away (11 Nov 2026, G7)

[Coleman2022Line, Theorem 1] [Jawhar2026Linear, Theorem 2.2]: whatever the strategy and
whatever the robots know, take the target at distance `1` with the speed `u`, on ray `0` or on
ray `1`.  The two instances look the same to the robots until some robot meets the target of
one of them, at the time `τ`; that robot is then at distance `1 + uτ ≤ τ` from the origin, so
`τ ≥ 1/(1-u)`.  In the other instance it must reach the target, which runs away on the other
side: the capture takes `t` with `(1-u) t ≥ 2 + (1+u) τ`, so the ratio is at least
`(1-u) t ≥ (3-u)/(1-u)`. -/

/-- The point `!₂[x, 0]` on the first coordinate axis is the scalar multiple `x • !₂[1, 0]` in `EuclideanSpace ℝ (Fin 2)`, checked coordinate by coordinate. -/
lemma linePoint_eq_smul (x : ℝ) :
    (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) = x • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

/-- **The lower bound `(3-u)/(1-u)`**, attained at an instance with the same speed. -/
theorem away_lower_attained (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .away) (algS : (assemble axes goal).Algo)
    (hsolve : ∀ w, (assemble axes goal).admits algS w → (assemble axes goal).Solves algS w)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∃ w : (assemble axes goal).World, (assemble axes goal).admits algS w ∧ w.1.u = u ∧
      (3 - u) / (1 - u) ≤ algS.1.T w.1 := by
  set alg : MTStrategy := algS.1 with halg
  obtain ⟨hk, hstart, hspeed, -, hcomm⟩ := algS.2
  have hk1 : 1 ≤ alg.k := one_le_of_robotsOk hk
  let w0 : MTInstance := ⟨alg.k, 2, 0, false, 1, u⟩
  let w1 : MTInstance := ⟨alg.k, 2, 1, false, 1, u⟩
  have hwf : ∀ r : ℕ, r < 2 → WellFormed axes ⟨alg.k, 2, r, false, 1, u⟩ := by
    intro r hr
    refine ⟨hk, ?_, ?_, le_rfl, hu0, fun _ => hu1⟩
    · rw [hdom]; exact ⟨rfl, hr⟩
    · rw [hdir]; rfl
  have hw0 : WellFormed axes w0 := hwf 0 (by norm_num)
  have hw1 : WellFormed axes w1 := hwf 1 (by norm_num)
  have hp0 : ∀ t, targetPos w0 t = !₂[1 + u * t, 0] := by
    intro t; simp [w0, targetPos, targetDist, rayPoint_two_zero]
  have hp1 : ∀ t, targetPos w1 t = !₂[-(1 + u * t), 0] := by
    intro t; simp [w1, targetPos, targetDist, rayPoint_two_one]
  have hv : 0 < 1 - u := by linarith
  have hopt : ∀ w : MTInstance, w.toward = false → w.d = 1 → w.u = u → optTime w = 1 / (1 - u) := by
    intro w ht hd hu; rw [optTime_away ht, hd, hu]
  obtain ⟨t0, ht00, ht0T, hcap0⟩ := hsolve ⟨w0, hw0⟩ rfl
  obtain ⟨t1, ht10, ht1T, hcap1⟩ := hsolve ⟨w1, hw1⟩ rfl
  let j0 : Fin alg.k := ⟨0, by omega⟩
  have hc0 : Continuous fun t : ℝ => targetPos w0 t := by
    have h : (fun t : ℝ => targetPos w0 t) =
        fun t => (1 + u * t) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
      funext t; rw [hp0, linePoint_eq_smul]
    rw [h]; fun_prop
  have hc1 : Continuous fun t : ℝ => targetPos w1 t := by
    have h : (fun t : ℝ => targetPos w1 t) =
        fun t => (-(1 + u * t)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
      funext t; rw [hp1, linePoint_eq_smul]
    rw [h]; fun_prop
  let E : Set ℝ := {v | 0 ≤ v ∧ ∃ j, alg.γ w0 j v = targetPos w0 v ∨
    alg.γ w1 j v = targetPos w1 v}
  have hE : E = ⋃ j : Fin alg.k,
      ((Set.Ici 0 ∩ (fun v => alg.γ w0 j v - targetPos w0 v) ⁻¹' {0}) ∪
        (Set.Ici 0 ∩ (fun v => alg.γ w1 j v - targetPos w1 v) ⁻¹' {0})) := by
    ext v
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff,
      Set.mem_Ici, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
    constructor
    · rintro ⟨hv, j, hj | hj⟩
      · exact ⟨j, Or.inl ⟨hv, hj⟩⟩
      · exact ⟨j, Or.inr ⟨hv, hj⟩⟩
    · rintro ⟨j, ⟨hv, hj⟩ | ⟨hv, hj⟩⟩
      · exact ⟨hv, j, Or.inl hj⟩
      · exact ⟨hv, j, Or.inr hj⟩
  have hclosed : IsClosed E := by
    rw [hE]
    apply isClosed_iUnion_of_finite
    intro j
    apply IsClosed.union
    · exact ((speed_continuousOn (hspeed w0 hw0 j)).sub hc0.continuousOn
        ).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
    · exact ((speed_continuousOn (hspeed w1 hw1 j)).sub hc1.continuousOn
        ).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have ht0E : t0 ∈ E := ⟨ht00, j0, Or.inl (hcap0 j0)⟩
  have ht1E : t1 ∈ E := ⟨ht10, j0, Or.inr (hcap1 j0)⟩
  have hbdd : BddBelow E := ⟨0, fun v hv => hv.1⟩
  set τ := sInf E with hτ
  have hτE : τ ∈ E := hclosed.csInf_mem ⟨t0, ht0E⟩ hbdd
  have hτle : ∀ v ∈ E, τ ≤ v := fun v hv => csInf_le hbdd hv
  have hsame : SameKnown axes.knowledge w0 w1 := ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hbefore : ∀ i s, 0 ≤ s → s < τ → alg.γ w0 i s = alg.γ w1 i s := by
    intro i s hs hsτ
    by_contra hne
    obtain ⟨j, v, hv0, hvs, hmet⟩ := (hcomm w0 w1 hw0 hw1).met hsame i s hs hne
    have hvE : v ∈ E := ⟨hv0, j, hmet⟩
    linarith [hτle v hvE]
  have hat : ∀ i, alg.γ w0 i τ = alg.γ w1 i τ := by
    intro i
    rcases eq_or_lt_of_le hτE.1 with h0 | hpos
    · rw [← h0, hstart w0 hw0 i, hstart w1 hw1 i]
    · apply dist_le_zero.mp
      by_contra hneg
      push Not at hneg
      set D := dist (alg.γ w0 i τ) (alg.γ w1 i τ)
      set δ := min τ (D / 4) with hδ
      have hδpos : 0 < δ := lt_min hpos (by linarith)
      have hδτ : δ ≤ τ := min_le_left _ _
      have hδD : δ ≤ D / 4 := min_le_right _ _
      have hs0 : 0 ≤ τ - δ := by linarith
      have heq := hbefore i (τ - δ) hs0 (by linarith)
      have h1 := hspeed w0 hw0 i (τ - δ) τ hs0 (by linarith)
      have h2 := hspeed w1 hw1 i (τ - δ) τ hs0 (by linarith)
      have htri : D ≤ dist (alg.γ w0 i τ) (alg.γ w0 i (τ - δ)) +
          dist (alg.γ w1 i (τ - δ)) (alg.γ w1 i τ) := by
        calc D ≤ dist (alg.γ w0 i τ) (alg.γ w0 i (τ - δ)) +
              dist (alg.γ w0 i (τ - δ)) (alg.γ w1 i τ) := dist_triangle _ _ _
          _ = _ := by rw [heq]
      rw [dist_comm] at htri
      linarith
  have hnn : ∀ s, 0 ≤ s → 0 ≤ 1 + u * s := fun s hs => by nlinarith
  -- the arithmetic of the bound, from the two inequalities of the speed
  have key : ∀ T t, t ≤ T * (1 / (1 - u)) → 1 + u * τ ≤ τ →
      (1 + u * τ) + (1 + u * t) ≤ t - τ → (3 - u) / (1 - u) ≤ T := by
    intro T t hT h1 h2
    rw [div_le_iff₀ hv]
    have ht : t ≤ T / (1 - u) := by rwa [mul_one_div] at hT
    rw [le_div_iff₀ hv] at ht
    have hτ1 : 1 ≤ (1 - u) * τ := by nlinarith
    nlinarith
  obtain ⟨hτ0, j, hj | hj⟩ := hτE
  · -- robot `j` meets the target on ray `0` at `τ`; in the instance with the target on ray `1`
    have h1 := hspeed w0 hw0 j 0 τ le_rfl hτ0
    rw [hstart w0 hw0 j, hj, hp0, ← linePoint_zero, dist_line, one_mul, zero_sub, abs_neg,
      abs_of_nonneg (hnn τ hτ0), sub_zero] at h1
    have hτt1 : τ ≤ t1 := hτle t1 ht1E
    have h2 := hspeed w1 hw1 j τ t1 hτ0 hτt1
    rw [← hat j, hj, hcap1 j, hp0, hp1, dist_line, one_mul] at h2
    rw [show 1 + u * τ - -(1 + u * t1) = (1 + u * τ) + (1 + u * t1) by ring,
      abs_of_nonneg (by linarith [hnn τ hτ0, hnn t1 ht10])] at h2
    refine ⟨⟨w1, hw1⟩, rfl, rfl, key _ t1 ?_ h1 h2⟩
    rw [← hopt w1 rfl rfl rfl]; exact ht1T
  · have h1 := hspeed w1 hw1 j 0 τ le_rfl hτ0
    rw [hstart w1 hw1 j, hj, hp1, ← linePoint_zero, dist_line, one_mul, zero_sub, neg_neg,
      abs_of_nonneg (hnn τ hτ0), sub_zero] at h1
    have hτt0 : τ ≤ t0 := hτle t0 ht0E
    have h2 := hspeed w0 hw0 j τ t0 hτ0 hτt0
    rw [hat j, hj, hcap0 j, hp0, hp1, dist_line, one_mul] at h2
    rw [show -(1 + u * τ) - (1 + u * t0) = -((1 + u * τ) + (1 + u * t0)) by ring, abs_neg,
      abs_of_nonneg (by linarith [hnn τ hτ0, hnn t0 ht00])] at h2
    refine ⟨⟨w0, hw0⟩, rfl, rfl, key _ t0 ?_ h1 h2⟩
    rw [← hopt w0 rfl rfl rfl]; exact ht0T

/-- **The lower bound `(3-u)/(1-u)`**, for each speed `u`, in the supremum reading
(`RNeedsAt`): every variant on the line with a target moving away, whatever the robots know. -/
theorem away_lower (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .away) :
    RNeedsAt (assemble axes goal) (fun w => (assemble axes goal).realParam .targetSpeed w)
      (fun _ => True)
      (fun w => (((3 : ℝ) - (assemble axes goal).realParam .targetSpeed w) /
        ((1 : ℝ) - (assemble axes goal).realParam .targetSpeed w))) := by
  apply RNeedsAt.of_attained
  rintro algS hsolve ⟨w₀, hw₀⟩ _ _
  have hu1 := hw₀.2.2.2.2.2 (away_of_wf hdir hw₀)
  obtain ⟨w, hadm, hu, hT⟩ :=
    away_lower_attained axes goal hdom hdir algS hsolve w₀.u hw₀.2.2.2.2.1 hu1
  exact ⟨w, hadm, hu, hT⟩

/-- The same bound as the survey writes it for a sender and a receiver [Jawhar2025Linear]:
`1 + 2/(1-u) = (3-u)/(1-u)`. -/
theorem away_lower' (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .away) :
    RNeedsAt (assemble axes goal) (fun w => (assemble axes goal).realParam .targetSpeed w)
      (fun _ => True)
      (fun w => (1 : ℝ) + ((2 : ℝ) / ((1 : ℝ) - (assemble axes goal).realParam .targetSpeed w))) := by
  intro algS hsolve w₀ hw₀ hD ε hε
  obtain ⟨w, hw, hp, hf⟩ := away_lower axes goal hdom hdir algS hsolve w₀ hw₀ hD ε hε
  refine ⟨w, hw, hp, ?_⟩
  have hu1 : w₀.1.u < 1 := w₀.2.2.2.2.2.2 (away_of_wf hdir w₀.2)
  have hv : (1 : ℝ) - w₀.1.u ≠ 0 := by linarith
  have : (1 : ℝ) + 2 / (1 - w₀.1.u) = (3 - w₀.1.u) / (1 - w₀.1.u) := by
    field_simp; ring
  change (1 : ℝ) + 2 / (1 - w₀.1.u) - ε ≤ _
  rw [this]; exact hf

/-! ## The first meeting of two instances that look the same (12 Nov 2026)

The argument of `away_lower_attained`, for any two instances that look the same to the robots
and whose targets move continuously: the first time `τ` some robot stands on the target of one
of them is attained, and at `τ` that robot is at the same point in both runs. -/

/-- **The first meeting.** -/
theorem first_meeting (axes : MTAxes) (goal : MTGoal) (algS : (assemble axes goal).Algo)
    (w0 w1 : MTInstance) (hw0 : WellFormed axes w0) (hw1 : WellFormed axes w1)
    (hsame : SameKnown axes.knowledge w0 w1)
    (hc0 : Continuous fun t => targetPos w0 t) (hc1 : Continuous fun t => targetPos w1 t)
    (t0 t1 : ℝ) (ht00 : 0 ≤ t0) (ht10 : 0 ≤ t1)
    (hcap0 : Captured algS.1 w0 t0) (hcap1 : Captured algS.1 w1 t1) :
    ∃ τ : ℝ, ∃ j : Fin algS.1.k, 0 ≤ τ ∧ τ ≤ t0 ∧ τ ≤ t1 ∧
      ((algS.1.γ w0 j τ = targetPos w0 τ ∧ algS.1.γ w1 j τ = targetPos w0 τ) ∨
        (algS.1.γ w1 j τ = targetPos w1 τ ∧ algS.1.γ w0 j τ = targetPos w1 τ)) := by
  set alg : MTStrategy := algS.1 with halg
  obtain ⟨hk, hstart, hspeed, -, hcomm⟩ := algS.2
  have hk1 : 1 ≤ alg.k := one_le_of_robotsOk hk
  let j0 : Fin alg.k := ⟨0, by omega⟩
  let E : Set ℝ := {v | 0 ≤ v ∧ ∃ j, alg.γ w0 j v = targetPos w0 v ∨
    alg.γ w1 j v = targetPos w1 v}
  have hE : E = ⋃ j : Fin alg.k,
      ((Set.Ici 0 ∩ (fun v => alg.γ w0 j v - targetPos w0 v) ⁻¹' {0}) ∪
        (Set.Ici 0 ∩ (fun v => alg.γ w1 j v - targetPos w1 v) ⁻¹' {0})) := by
    ext v
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff,
      Set.mem_Ici, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
    constructor
    · rintro ⟨hv, j, hj | hj⟩
      · exact ⟨j, Or.inl ⟨hv, hj⟩⟩
      · exact ⟨j, Or.inr ⟨hv, hj⟩⟩
    · rintro ⟨j, ⟨hv, hj⟩ | ⟨hv, hj⟩⟩
      · exact ⟨hv, j, Or.inl hj⟩
      · exact ⟨hv, j, Or.inr hj⟩
  have hclosed : IsClosed E := by
    rw [hE]
    apply isClosed_iUnion_of_finite
    intro j
    apply IsClosed.union
    · exact ((speed_continuousOn (hspeed w0 hw0 j)).sub hc0.continuousOn
        ).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
    · exact ((speed_continuousOn (hspeed w1 hw1 j)).sub hc1.continuousOn
        ).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have ht0E : t0 ∈ E := ⟨ht00, j0, Or.inl (hcap0 j0)⟩
  have ht1E : t1 ∈ E := ⟨ht10, j0, Or.inr (hcap1 j0)⟩
  have hbdd : BddBelow E := ⟨0, fun v hv => hv.1⟩
  set τ := sInf E with hτ
  have hτE : τ ∈ E := hclosed.csInf_mem ⟨t0, ht0E⟩ hbdd
  have hτle : ∀ v ∈ E, τ ≤ v := fun v hv => csInf_le hbdd hv
  have hbefore : ∀ i s, 0 ≤ s → s < τ → alg.γ w0 i s = alg.γ w1 i s := by
    intro i s hs hsτ
    by_contra hne
    obtain ⟨j, v, hv0, hvs, hmet⟩ := (hcomm w0 w1 hw0 hw1).met hsame i s hs hne
    have hvE : v ∈ E := ⟨hv0, j, hmet⟩
    linarith [hτle v hvE]
  have hat : ∀ i, alg.γ w0 i τ = alg.γ w1 i τ := by
    intro i
    rcases eq_or_lt_of_le hτE.1 with h0 | hpos
    · rw [← h0, hstart w0 hw0 i, hstart w1 hw1 i]
    · apply dist_le_zero.mp
      by_contra hneg
      push Not at hneg
      set D := dist (alg.γ w0 i τ) (alg.γ w1 i τ)
      set δ := min τ (D / 4) with hδ
      have hδpos : 0 < δ := lt_min hpos (by linarith)
      have hδτ : δ ≤ τ := min_le_left _ _
      have hδD : δ ≤ D / 4 := min_le_right _ _
      have hs0 : 0 ≤ τ - δ := by linarith
      have heq := hbefore i (τ - δ) hs0 (by linarith)
      have h1 := hspeed w0 hw0 i (τ - δ) τ hs0 (by linarith)
      have h2 := hspeed w1 hw1 i (τ - δ) τ hs0 (by linarith)
      have htri : D ≤ dist (alg.γ w0 i τ) (alg.γ w0 i (τ - δ)) +
          dist (alg.γ w1 i (τ - δ)) (alg.γ w1 i τ) := by
        calc D ≤ dist (alg.γ w0 i τ) (alg.γ w0 i (τ - δ)) +
              dist (alg.γ w0 i (τ - δ)) (alg.γ w1 i τ) := dist_triangle _ _ _
          _ = _ := by rw [heq]
      rw [dist_comm] at htri
      linarith
  obtain ⟨hτ0, j, hj | hj⟩ := hτE
  · exact ⟨τ, j, hτ0, hτle t0 ht0E, hτle t1 ht1E, Or.inl ⟨hj, (hat j).symm.trans hj⟩⟩
  · exact ⟨τ, j, hτ0, hτle t0 ht0E, hτle t1 ht1E, Or.inr ⟨hj, (hat j).trans hj⟩⟩

/-! ## The lower bound for a target moving toward the origin (12 Nov 2026)

[Coleman2022Line, Theorems 3 and 4] [Jawhar2026Linear]: whatever the strategy and whatever
the robots know, the targets at distance `1` with the speed `u` on the two rays look the same
until the first meeting `τ`, when the robot that met one is at `±(1 - uτ)`: from the origin,
`1 - uτ ≤ τ`; in the other run it must reach `∓(1 - ut)`, so `2 - u(τ+t) ≤ t - τ`.  For `u ≤ 1`
this gives the ratio `(1+u) t ≥ (3+u)/(1+u)`, for `u ≥ 1` the ratio `(1+u)/u = 1 + 1/u`. -/

/-- The arithmetic of the toward bound. -/
lemma toward_key (u T τ t : ℝ) (hu : 0 ≤ u) (hT : t ≤ T * (1 / (1 + u)))
    (h1 : 1 - u * τ ≤ τ) (h2 : 2 - u * (τ + t) ≤ t - τ) (hτt : τ ≤ t) :
    (if u ≤ (1 : ℝ) then ((3 : ℝ) + u) / ((1 : ℝ) + u) else (1 : ℝ) + (1 : ℝ) / u) ≤ T := by
  have hv : 0 < 1 + u := by linarith
  have ht : t * (1 + u) ≤ T := by
    rw [mul_one_div, le_div_iff₀ hv] at hT; linarith
  split_ifs with hu1
  · rw [div_le_iff₀ hv]
    have hτ1 : 1 ≤ (1 + u) * τ := by nlinarith
    have h3 : 2 + (1 - u) * τ ≤ (1 + u) * t := by nlinarith
    have h4 : (1 - u) * 1 ≤ (1 - u) * ((1 + u) * τ) := mul_le_mul_of_nonneg_left hτ1 (by linarith)
    nlinarith
  · push Not at hu1
    have hu0 : 0 < u := by linarith
    have h3 : 1 ≤ u * t := by nlinarith
    have h4 : 1 + 1 / u ≤ (1 + u) * t := by
      rw [show (1 : ℝ) + 1 / u = (u + 1) / u by field_simp, div_le_iff₀ hu0]; nlinarith
    linarith

/-- **The toward lower bound**, attained at an instance with the same speed. -/
theorem toward_lower_attained' (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) (algS : (assemble axes goal).Algo)
    (hsolve : ∀ w, (assemble axes goal).admits algS w → (assemble axes goal).Solves algS w)
    (u : ℝ) (hu0 : 0 ≤ u) :
    ∃ w : (assemble axes goal).World, (assemble axes goal).admits algS w ∧ w.1.u = u ∧
      (if u ≤ (1 : ℝ) then ((3 : ℝ) + u) / ((1 : ℝ) + u) else (1 : ℝ) + (1 : ℝ) / u) ≤
        algS.1.T w.1 := by
  set alg : MTStrategy := algS.1 with halg
  obtain ⟨hk, hstart, hspeed, -, -⟩ := algS.2
  let w0 : MTInstance := ⟨alg.k, 2, 0, true, 1, u⟩
  let w1 : MTInstance := ⟨alg.k, 2, 1, true, 1, u⟩
  have hwf : ∀ r : ℕ, r < 2 → WellFormed axes ⟨alg.k, 2, r, true, 1, u⟩ := by
    intro r hr
    refine ⟨hk, ?_, ?_, le_rfl, hu0, fun h => Bool.noConfusion h⟩
    · rw [hdom]; exact ⟨rfl, hr⟩
    · rw [hdir]; rfl
  have hw0 : WellFormed axes w0 := hwf 0 (by norm_num)
  have hw1 : WellFormed axes w1 := hwf 1 (by norm_num)
  have hp0 : ∀ t, targetPos w0 t = !₂[1 - u * t, 0] := by
    intro t; simp [w0, targetPos, targetDist, rayPoint_two_zero]
  have hp1 : ∀ t, targetPos w1 t = !₂[-(1 - u * t), 0] := by
    intro t; simp [w1, targetPos, targetDist, rayPoint_two_one]
  have hc0 : Continuous fun t : ℝ => targetPos w0 t := by
    have h : (fun t : ℝ => targetPos w0 t) =
        fun t => (1 - u * t) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
      funext t; rw [hp0, linePoint_eq_smul]
    rw [h]; fun_prop
  have hc1 : Continuous fun t : ℝ => targetPos w1 t := by
    have h : (fun t : ℝ => targetPos w1 t) =
        fun t => (-(1 - u * t)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
      funext t; rw [hp1, linePoint_eq_smul]
    rw [h]; fun_prop
  have hopt : ∀ w : MTInstance, w.toward = true → w.d = 1 → w.u = u →
      optTime w = 1 / (1 + u) := by
    intro w ht hd hu; rw [optTime_toward ht, hd, hu]
  obtain ⟨t0, ht00, ht0T, hcap0⟩ := hsolve ⟨w0, hw0⟩ rfl
  obtain ⟨t1, ht10, ht1T, hcap1⟩ := hsolve ⟨w1, hw1⟩ rfl
  have hsame : SameKnown axes.knowledge w0 w1 := ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨τ, j, hτ0, hτt0, hτt1, hcase⟩ :=
    first_meeting axes goal algS w0 w1 hw0 hw1 hsame hc0 hc1 t0 t1 ht00 ht10 hcap0 hcap1
  rcases hcase with ⟨hj0, hj1⟩ | ⟨hj1, hj0⟩
  · have h1 := hspeed w0 hw0 j 0 τ le_rfl hτ0
    rw [hstart w0 hw0 j, hj0, hp0, ← linePoint_zero, dist_line, one_mul, zero_sub, abs_neg,
      sub_zero] at h1
    have h2 := hspeed w1 hw1 j τ t1 hτ0 hτt1
    rw [hj1, hcap1 j, hp0, hp1, dist_line, one_mul] at h2
    refine ⟨⟨w1, hw1⟩, rfl, rfl, toward_key u _ τ t1 hu0 ?_ ((le_abs_self _).trans h1)
      ((le_of_eq (by ring)).trans ((le_abs_self _).trans h2)) hτt1⟩
    rw [← hopt w1 rfl rfl rfl]; exact ht1T
  · have h1 := hspeed w1 hw1 j 0 τ le_rfl hτ0
    rw [hstart w1 hw1 j, hj1, hp1, ← linePoint_zero, dist_line, one_mul, zero_sub, neg_neg,
      sub_zero] at h1
    have h2 := hspeed w0 hw0 j τ t0 hτ0 hτt0
    rw [hj0, hcap0 j, hp0, hp1, dist_line, one_mul] at h2
    refine ⟨⟨w0, hw0⟩, rfl, rfl, toward_key u _ τ t0 hu0 ?_ ((le_abs_self _).trans h1)
      ((le_of_eq (by ring)).trans ((neg_le_abs _).trans h2)) hτt0⟩
    rw [← hopt w0 rfl rfl rfl]; exact ht0T

/-- **The toward lower bound** `(3+u)/(1+u)` for `u ≤ 1`, `1 + 1/u` for `u ≥ 1`, for each
speed `u`, in the supremum reading (`RNeedsAt`): every variant on the line with a target moving
toward the origin, whatever the robots know. -/
theorem toward_lower_piecewise (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) :
    RNeedsAt (assemble axes goal) (fun w => (assemble axes goal).realParam .targetSpeed w)
      (fun w => ((assemble axes goal).realParam .targetSpeed w ≤ (1 : ℝ) ∨
        (assemble axes goal).realParam .targetSpeed w ≥ (1 : ℝ)))
      (fun w => if (assemble axes goal).realParam .targetSpeed w ≤ (1 : ℝ) then
        (((3 : ℝ) + (assemble axes goal).realParam .targetSpeed w) /
          ((1 : ℝ) + (assemble axes goal).realParam .targetSpeed w))
        else (1 : ℝ) + ((1 : ℝ) / ((assemble axes goal).realParam .targetSpeed w))) := by
  apply RNeedsAt.of_attained
  rintro algS hsolve ⟨w₀, hw₀⟩ _ _
  obtain ⟨w, hadm, hu, hT⟩ :=
    toward_lower_attained' axes goal hdom hdir algS hsolve w₀.u hw₀.2.2.2.2.1
  exact ⟨w, hadm, hu, hT⟩

namespace Rows


/-! ### Toward, `d` known: the ratio `3`, its optimality -/

/-- Discharges the Coleman 2022 line, one robot, toward, distance-known row. It packages `toward_distance_upper` for the one-robot line variant with a target moving toward the origin and `d` known, giving the exact competitive ratio `3`, together with the admissibility and capture data of that upper bound. -/
theorem obligation_Coleman2022Line_line_one_toward_distance_0 :
    Claims.moving_target_search.obligation_Coleman2022Line_line_one_toward_distance_0
      model_line_one_toward_distance model_line_one_toward_distance_assumptions := by
  obtain ⟨alg, ha, hc, hb, ht, hs⟩ :=
    toward_distance_upper axes_line_one_toward_distance familyGoal 1 rfl rfl rfl rfl
  exact ⟨alg, ha, hc, hb, RBound.exact_atMost ht, hs⟩

/-! The lower row `obligation_lb_Coleman2022Line_line_one_toward_distance_0` and the lower half
of `obligation_optimal_time_line_one_toward_distance` are read on **moving** targets only
(`RNeedsAt … (0 < u) … 3`, reviewed table `MOVING_LOWER` of `scripts/formalize.py`, hub task
283): [Coleman2022Line] §1.1 has v > 0, and its Theorem 14 reaches `3` with slow targets of speed
`v = ε/3`.  `toward_lower` attains `3` at the static target (`u = 0`), which no longer discharges
them: both rows are STATED ONLY until a follow-up proves them from Theorem 14.  The upper half,
`toward_distance_upper`, still holds (row `obligation_Coleman2022Line_line_one_toward_distance_0`
above). -/

/-- Discharges the Jawhar 2026 linear, two-robot free-for-all, toward, distance-known row. It packages `toward_distance_upper` for the two-robot line variant with a target moving toward the origin and `d` known, giving the exact competitive ratio `3`. -/
theorem obligation_Jawhar2026Linear_line_two_f2f_toward_distance_0 :
    Claims.moving_target_search.obligation_Jawhar2026Linear_line_two_f2f_toward_distance_0
      model_line_two_f2f_toward_distance model_line_two_f2f_toward_distance_assumptions := by
  obtain ⟨alg, ha, hc, hb, ht, hs⟩ :=
    toward_distance_upper axes_line_two_f2f_toward_distance familyGoal 2 rfl rfl rfl rfl
  exact ⟨alg, ha, hc, hb, RBound.exact_atMost ht, hs⟩

/-- Discharges the lower-bound row for the Jawhar 2026 linear, two-robot free-for-all, toward, distance-known variant. It is the lower bound `toward_lower` for a line domain with a target moving toward the origin: every strategy needs competitive ratio at least `3`. -/
theorem obligation_lb_Jawhar2026Linear_line_two_f2f_toward_distance_0 :
    Claims.moving_target_search.obligation_lb_Jawhar2026Linear_line_two_f2f_toward_distance_0
      model_line_two_f2f_toward_distance model_line_two_f2f_toward_distance_assumptions :=
  toward_lower axes_line_two_f2f_toward_distance familyGoal rfl rfl

/-- Optimality of the ratio `3` for the Jawhar 2026 linear, two-robot free-for-all, toward, distance-known variant: the upper half is `toward_distance_upper` and the lower half is `toward_lower`, for the line domain with a target moving toward the origin. -/
theorem obligation_optimal_time_line_two_f2f_toward_distance :
    Claims.moving_target_search.obligation_optimal_time_line_two_f2f_toward_distance
      model_line_two_f2f_toward_distance model_line_two_f2f_toward_distance_assumptions :=
  ⟨toward_distance_upper axes_line_two_f2f_toward_distance familyGoal 2 rfl rfl rfl rfl,
    toward_lower axes_line_two_f2f_toward_distance familyGoal rfl rfl⟩

/-- Discharges the Jawhar 2025 linear, two-robot sender-and-receiver, toward, distance-known row. It packages `toward_distance_upper` for the line variant with a target moving toward the origin and `d` known, giving the exact competitive ratio `3` for the two robots, together with the admissibility and capture data of that upper bound. -/
theorem obligation_Jawhar2025Linear_line_two_sr_toward_distance_0 :
    Claims.moving_target_search.obligation_Jawhar2025Linear_line_two_sr_toward_distance_0
      model_line_two_sr_toward_distance model_line_two_sr_toward_distance_assumptions := by
  obtain ⟨alg, ha, hc, hb, ht, hs⟩ :=
    toward_distance_upper axes_line_two_sr_toward_distance familyGoal 2 rfl rfl rfl rfl
  exact ⟨alg, ha, hc, hb, RBound.exact_atMost ht, hs⟩

/-- Discharges the lower-bound row for the Jawhar 2025 linear, two-robot sender-and-receiver, toward, distance-known variant. It is the lower bound `toward_lower` for a line domain with a target moving toward the origin: every strategy needs competitive ratio at least `3`, whatever the robots know. -/
theorem obligation_lb_Jawhar2025Linear_line_two_sr_toward_distance_0 :
    Claims.moving_target_search.obligation_lb_Jawhar2025Linear_line_two_sr_toward_distance_0
      model_line_two_sr_toward_distance model_line_two_sr_toward_distance_assumptions :=
  toward_lower axes_line_two_sr_toward_distance familyGoal rfl rfl

/-- Optimality of the ratio `3` for the Jawhar 2025 linear, two-robot sender-and-receiver, toward, distance-known variant: the upper half is `toward_distance_upper` and the lower half is `toward_lower`, for the line domain with a target moving toward the origin and `d` known. -/
theorem obligation_optimal_time_line_two_sr_toward_distance :
    Claims.moving_target_search.obligation_optimal_time_line_two_sr_toward_distance
      model_line_two_sr_toward_distance model_line_two_sr_toward_distance_assumptions :=
  ⟨toward_distance_upper axes_line_two_sr_toward_distance familyGoal 2 rfl rfl rfl rfl,
    toward_lower axes_line_two_sr_toward_distance familyGoal rfl rfl⟩

/-! ### The finite claims: toward -/

/-- Discharges the Coleman 2022 line, one-robot, toward, full-knowledge row. It is `toward_full_upper` for the line variant with a target moving toward the origin when the robots know both `d` and `u`: the competitive ratio is `(3 + u) / (1 + u)` when `u ≤ 1` and `1 + 1 / u` when `u ≥ 1`, on instances satisfying the corresponding side condition in the statement. -/
theorem obligation_Coleman2022Line_line_one_toward_full_0 :
    Claims.moving_target_search.obligation_Coleman2022Line_line_one_toward_full_0
      model_line_one_toward_full model_line_one_toward_full_assumptions :=
  toward_full_upper axes_line_one_toward_full familyGoal 1 rfl rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Coleman2022Line_line_one_toward_speed_0_weakened :
    Claim model_line_one_toward_speed Bound.finite Bound.finite Bound.finite Bound.finite :=
  toward_claim_finite axes_line_one_toward_speed familyGoal 1 rfl rfl rfl

/-- Discharges the Coleman 2022 line, one-robot, toward, no-knowledge row. It is `toward_none_upper` for the line variant with a target moving toward the origin: the waiting strategy achieves ratio `1 + 1 / u` on instances with `0 < u`, whatever the robots know. -/
theorem obligation_Coleman2022Line_line_one_toward_none_0 :
    Claims.moving_target_search.obligation_Coleman2022Line_line_one_toward_none_0
      model_line_one_toward_none model_line_one_toward_none_assumptions :=
  toward_none_upper axes_line_one_toward_none familyGoal 1 rfl rfl rfl

/-- Discharges the Jawhar 2026 linear, two-robot free-for-all, toward, full-knowledge row. It is `toward_full_upper` for the line variant with a target moving toward the origin when the robots know both `d` and `u`: the competitive ratio is `(3 + u) / (1 + u)` when `u ≤ 1` and `1 + 1 / u` when `u ≥ 1`, on instances satisfying the corresponding side condition in the statement. -/
theorem obligation_Jawhar2026Linear_line_two_f2f_toward_full_0 :
    Claims.moving_target_search.obligation_Jawhar2026Linear_line_two_f2f_toward_full_0
      model_line_two_f2f_toward_full model_line_two_f2f_toward_full_assumptions :=
  toward_full_upper axes_line_two_f2f_toward_full familyGoal 2 rfl rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2026Linear_line_two_f2f_toward_speed_0_weakened :
    Claim model_line_two_f2f_toward_speed Bound.finite Bound.finite Bound.finite Bound.finite :=
  toward_claim_finite axes_line_two_f2f_toward_speed familyGoal 2 rfl rfl rfl

/-- Discharges the Jawhar 2026 linear, two-robot free-for-all, toward, no-knowledge row. It is `toward_none_upper` for the line variant with a target moving toward the origin: the waiting strategy achieves ratio `1 + 1 / u` on instances with `0 < u`, whatever the robots know. -/
theorem obligation_Jawhar2026Linear_line_two_f2f_toward_none_0 :
    Claims.moving_target_search.obligation_Jawhar2026Linear_line_two_f2f_toward_none_0
      model_line_two_f2f_toward_none model_line_two_f2f_toward_none_assumptions :=
  toward_none_upper axes_line_two_f2f_toward_none familyGoal 2 rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2025Linear_line_two_sr_toward_speed_0_weakened :
    Claim model_line_two_sr_toward_speed Bound.finite Bound.finite Bound.finite Bound.finite :=
  toward_claim_finite axes_line_two_sr_toward_speed familyGoal 2 rfl rfl rfl

/-- Discharges the Jawhar 2025 linear, two-robot sender-and-receiver, toward, no-knowledge row. It is `toward_none_upper` for the line variant with a target moving toward the origin: the waiting strategy achieves ratio `1 + 1 / u` on instances with `0 < u`, whatever the robots know. -/
theorem obligation_Jawhar2025Linear_line_two_sr_toward_none_0 :
    Claims.moving_target_search.obligation_Jawhar2025Linear_line_two_sr_toward_none_0
      model_line_two_sr_toward_none model_line_two_sr_toward_none_assumptions :=
  toward_none_upper axes_line_two_sr_toward_none familyGoal 2 rfl rfl rfl

/-! ### The finite claims: away, `u` known -/

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Alpern2003Theory_line_one_away_speed_0_weakened :
    Claim model_line_one_away_speed Bound.finite Bound.finite Bound.finite Bound.finite :=
  away_speed_claim_finite axes_line_one_away_speed familyGoal 1 rfl rfl rfl rfl

/-- Discharges the Coleman 2022 line, one-robot, away, full-knowledge row. It is `away_full_upper` for the line variant with a target moving away from the origin when the robots know both `d` and `u`: the competitive ratio is `(3 - u) / (1 - u)`, on all well-formed instances of the variant. -/
theorem obligation_Coleman2022Line_line_one_away_full_0 :
    Claims.moving_target_search.obligation_Coleman2022Line_line_one_away_full_0
      model_line_one_away_full model_line_one_away_full_assumptions :=
  away_full_upper axes_line_one_away_full familyGoal 1 rfl rfl rfl rfl

/-- Discharges the Jawhar 2026 linear, two-robot free-for-all, away, full-knowledge row. It is `away_full_upper` for the line variant with a target moving away from the origin when the robots know both `d` and `u`: the competitive ratio is `(3 - u) / (1 - u)`, on all well-formed instances of the variant. -/
theorem obligation_Jawhar2026Linear_line_two_f2f_away_full_0 :
    Claims.moving_target_search.obligation_Jawhar2026Linear_line_two_f2f_away_full_0
      model_line_two_f2f_away_full model_line_two_f2f_away_full_assumptions :=
  away_full_upper axes_line_two_f2f_away_full familyGoal 2 rfl rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2026Linear_line_two_f2f_away_speed_0_weakened :
    Claim model_line_two_f2f_away_speed Bound.finite Bound.finite Bound.finite Bound.finite :=
  away_speed_claim_finite axes_line_two_f2f_away_speed familyGoal 2 rfl rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2025Linear_line_two_sr_away_speed_0_weakened :
    Claim model_line_two_sr_away_speed Bound.finite Bound.finite Bound.finite Bound.finite :=
  away_speed_claim_finite axes_line_two_sr_away_speed familyGoal 2 rfl rfl rfl rfl

/-! ### The finite claims: away, `u` unknown -/

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Coleman2022Line_line_one_away_distance_0_weakened :
    Claim model_line_one_away_distance Bound.finite Bound.finite Bound.finite Bound.finite :=
  away_claim_finite axes_line_one_away_distance familyGoal 1 rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Coleman2024Linear_line_one_away_distance_1_weakened :
    Claim model_line_one_away_distance Bound.finite Bound.finite Bound.finite Bound.finite :=
  away_claim_finite axes_line_one_away_distance familyGoal 1 rfl rfl rfl

/-- Discharges the Coleman 2022 line, one-robot, away, no-knowledge row as a finite claim only. It is `away_claim_finite` for the line variant with a target moving away from the origin: the universal zigzag captures every such target, so all bounds in the claim are finite, with no competitive ratio asserted, whatever the robots know (in particular, `u` is unknown). -/
theorem obligation_Coleman2022Line_line_one_away_none_0_weakened :
    Claim model_line_one_away_none Bound.finite Bound.finite Bound.finite Bound.finite :=
  away_claim_finite axes_line_one_away_none familyGoal 1 rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Coleman2024Linear_line_one_away_none_1_weakened :
    Claim model_line_one_away_none Bound.finite Bound.finite Bound.finite Bound.finite :=
  away_claim_finite axes_line_one_away_none familyGoal 1 rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2026Linear_line_two_f2f_away_distance_0_weakened :
    Claim model_line_two_f2f_away_distance Bound.finite Bound.finite Bound.finite Bound.finite :=
  away_claim_finite axes_line_two_f2f_away_distance familyGoal 2 rfl rfl rfl

/-- Discharges the Jawhar 2026 linear, two-robot free-for-all, away, no-knowledge row as a finite claim only. It is `away_claim_finite` for the line variant with a target moving away from the origin: the universal zigzag captures every such target, so all bounds in the claim are finite, with no competitive ratio asserted, whatever the robots know (in particular, `u` is unknown). -/
theorem obligation_Jawhar2026Linear_line_two_f2f_away_none_0_weakened :
    Claim model_line_two_f2f_away_none Bound.finite Bound.finite Bound.finite Bound.finite :=
  away_claim_finite axes_line_two_f2f_away_none familyGoal 2 rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2025Linear_line_two_sr_away_distance_0_weakened :
    Claim model_line_two_sr_away_distance Bound.finite Bound.finite Bound.finite Bound.finite :=
  away_claim_finite axes_line_two_sr_away_distance familyGoal 2 rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2025Linear_line_two_sr_away_none_0_weakened :
    Claim model_line_two_sr_away_none Bound.finite Bound.finite Bound.finite Bound.finite :=
  away_claim_finite axes_line_two_sr_away_none familyGoal 2 rfl rfl rfl

/-! ### The finite claims: `m` rays, away -/

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2026Capturing_rays_two_f2f_away_speed_0_weakened :
    Claim model_rays_two_f2f_away_speed Bound.finite Bound.finite Bound.finite Bound.finite :=
  rays_away_claim_finite axes_rays_two_f2f_away_speed familyGoal 2 rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2026Capturing_rays_two_f2f_away_distance_0_weakened :
    Claim model_rays_two_f2f_away_distance Bound.finite Bound.finite Bound.finite Bound.finite :=
  rays_away_claim_finite axes_rays_two_f2f_away_distance familyGoal 2 rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2026Capturing_rays_two_f2f_away_none_0_weakened :
    Claim model_rays_two_f2f_away_none Bound.finite Bound.finite Bound.finite Bound.finite :=
  rays_away_claim_finite axes_rays_two_f2f_away_none familyGoal 2 rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2026Capturing_rays_two_sr_away_speed_0_weakened :
    Claim model_rays_two_sr_away_speed Bound.finite Bound.finite Bound.finite Bound.finite :=
  rays_away_claim_finite axes_rays_two_sr_away_speed familyGoal 2 rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2026Capturing_rays_two_sr_away_distance_0_weakened :
    Claim model_rays_two_sr_away_distance Bound.finite Bound.finite Bound.finite Bound.finite :=
  rays_away_claim_finite axes_rays_two_sr_away_distance familyGoal 2 rfl rfl rfl

/-- The row's statement before 11 Nov 2026 (G7), when the generator could not read the
survey's ratio: only capture.  The restored statement is STATED ONLY. -/
theorem obligation_Jawhar2026Capturing_rays_two_sr_away_none_0_weakened :
    Claim model_rays_two_sr_away_none Bound.finite Bound.finite Bound.finite Bound.finite :=
  rays_away_claim_finite axes_rays_two_sr_away_none familyGoal 2 rfl rfl rfl

/-! ### The lower bound `(3-u)/(1-u)` of the away variants, and two optimalities (G7) -/

theorem obligation_lb_Coleman2022Line_line_one_away_full_0 :
    Claims.moving_target_search.obligation_lb_Coleman2022Line_line_one_away_full_0
      model_line_one_away_full model_line_one_away_full_assumptions :=
  away_lower axes_line_one_away_full familyGoal rfl rfl

theorem obligation_lb_Coleman2022Line_line_one_away_distance_1 :
    Claims.moving_target_search.obligation_lb_Coleman2022Line_line_one_away_distance_1
      model_line_one_away_distance model_line_one_away_distance_assumptions :=
  away_lower axes_line_one_away_distance familyGoal rfl rfl

theorem obligation_lb_Coleman2022Line_line_one_away_none_2 :
    Claims.moving_target_search.obligation_lb_Coleman2022Line_line_one_away_none_2
      model_line_one_away_none model_line_one_away_none_assumptions :=
  away_lower axes_line_one_away_none familyGoal rfl rfl

theorem obligation_lb_Jawhar2026Linear_line_two_f2f_away_full_0 :
    Claims.moving_target_search.obligation_lb_Jawhar2026Linear_line_two_f2f_away_full_0
      model_line_two_f2f_away_full model_line_two_f2f_away_full_assumptions :=
  away_lower axes_line_two_f2f_away_full familyGoal rfl rfl

theorem obligation_lb_Jawhar2026Linear_line_two_f2f_away_speed_0 :
    Claims.moving_target_search.obligation_lb_Jawhar2026Linear_line_two_f2f_away_speed_0
      model_line_two_f2f_away_speed model_line_two_f2f_away_speed_assumptions :=
  away_lower axes_line_two_f2f_away_speed familyGoal rfl rfl

theorem obligation_lb_Jawhar2026Linear_line_two_f2f_away_distance_0 :
    Claims.moving_target_search.obligation_lb_Jawhar2026Linear_line_two_f2f_away_distance_0
      model_line_two_f2f_away_distance model_line_two_f2f_away_distance_assumptions :=
  away_lower axes_line_two_f2f_away_distance familyGoal rfl rfl

theorem obligation_lb_Jawhar2025Linear_line_two_sr_away_distance_0 :
    Claims.moving_target_search.obligation_lb_Jawhar2025Linear_line_two_sr_away_distance_0
      model_line_two_sr_away_distance model_line_two_sr_away_distance_assumptions :=
  away_lower' axes_line_two_sr_away_distance familyGoal rfl rfl

theorem obligation_optimal_time_line_one_away_full :
    Claims.moving_target_search.obligation_optimal_time_line_one_away_full
      model_line_one_away_full model_line_one_away_full_assumptions :=
  ⟨away_full_upper axes_line_one_away_full familyGoal 1 rfl rfl rfl rfl,
    away_lower axes_line_one_away_full familyGoal rfl rfl⟩

theorem obligation_optimal_time_line_two_f2f_away_full :
    Claims.moving_target_search.obligation_optimal_time_line_two_f2f_away_full
      model_line_two_f2f_away_full model_line_two_f2f_away_full_assumptions :=
  ⟨away_full_upper axes_line_two_f2f_away_full familyGoal 2 rfl rfl rfl rfl,
    away_lower axes_line_two_f2f_away_full familyGoal rfl rfl⟩

/-! ### The toward lower bound and two optimalities (12 Nov 2026) -/

theorem obligation_lb_Coleman2022Line_line_one_toward_full_0 :
    Claims.moving_target_search.obligation_lb_Coleman2022Line_line_one_toward_full_0
      model_line_one_toward_full model_line_one_toward_full_assumptions :=
  toward_lower_piecewise axes_line_one_toward_full familyGoal rfl rfl

theorem obligation_lb_Jawhar2026Linear_line_two_f2f_toward_full_0 :
    Claims.moving_target_search.obligation_lb_Jawhar2026Linear_line_two_f2f_toward_full_0
      model_line_two_f2f_toward_full model_line_two_f2f_toward_full_assumptions :=
  toward_lower_piecewise axes_line_two_f2f_toward_full familyGoal rfl rfl

theorem obligation_lb_Jawhar2026Linear_line_two_f2f_toward_speed_0 :
    Claims.moving_target_search.obligation_lb_Jawhar2026Linear_line_two_f2f_toward_speed_0
      model_line_two_f2f_toward_speed model_line_two_f2f_toward_speed_assumptions :=
  toward_lower_piecewise axes_line_two_f2f_toward_speed familyGoal rfl rfl

theorem obligation_optimal_time_line_one_toward_full :
    Claims.moving_target_search.obligation_optimal_time_line_one_toward_full
      model_line_one_toward_full model_line_one_toward_full_assumptions :=
  ⟨toward_full_upper axes_line_one_toward_full familyGoal 1 rfl rfl rfl rfl,
    toward_lower_piecewise axes_line_one_toward_full familyGoal rfl rfl⟩

theorem obligation_optimal_time_line_two_f2f_toward_full :
    Claims.moving_target_search.obligation_optimal_time_line_two_f2f_toward_full
      model_line_two_f2f_toward_full model_line_two_f2f_toward_full_assumptions :=
  ⟨toward_full_upper axes_line_two_f2f_toward_full familyGoal 2 rfl rfl rfl rfl,
    toward_lower_piecewise axes_line_two_f2f_toward_full familyGoal rfl rfl⟩

end Rows

end MobilityMatters.Survey.MovingTargetSearch.Proofs
