module

public import MobilityMatters.Techniques.Search.Star
public import MobilityMatters.Techniques.Trajectories.Hits
public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneTowardDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneTowardDistance
public import MobilityMatters.Formalization.Bound.MovingTargetSearch.LineOneTowardDistance

@[expose] public section

/-!
# One robot on the line, target moving toward the origin, `d` known: ratio `3` on moving targets (`line_one_toward_distance`)

[Coleman2022Line], Section 1.1 (p. 12:2): the target moves "with constant speed v > 0".
Theorem 14 (p. 12:14): "For the NoSpeed/Toward model, Algorithm 6 achieves an optimal
competitive ratio at most 3"; its lower half lets a slow target, of speed `v = ε/3`, start on the
side opposite to the first of the points `±(d - ε)` that the robot reaches.

**The proof.**  For every speed `0 ≤ u ≤ 1`, two targets of speed `u` that start at distance `1` on the two
sides look the same until the first meeting `τ` with one of them (`towardDistanceMoving_first`).  The
robot is then at `±(1 - uτ)`, so `1 - uτ ≤ τ`, and it meets the other target at a time `t` with
`2 - u(τ + t) ≤ t - τ`: the ratio is at least `(3 + u)/(1 + u)` when `u ≤ 1`
(`towardDistanceMoving_speed`).  Since
`3 - (3 + u)/(1 + u) = 2u/(1 + u) ≤ 2u`, the paper's slow target `u = ε/3` (`u = 1` when `ε > 3`) has a
ratio at least `3 - ε`.  No static target is used.

The upper half is Algorithm 6 (p. 12:14): go for time `d` to one side, then turn.

**Difference from the source's proof** (not from its statement).  The paper takes the first visit to
`±(d - ε)`; here it is the first meeting with one of the two moving targets, so the paper's separate
case of a robot that never visits `±d` does not arise.

**Reading of the rows.**  `RNeedsAt` asks for a supremum: for every `ε > 0` an admitted instance with
`0 < u` and ratio at least `3 - ε`.  The value `3` is not claimed to be attained at a moving target.
The adversary uses `d = 1`, which the model admits (`d ≥ 1`).

**Restated lemmas.**  `Proofs.first_meeting`, `Proofs.toward_lower_attained'` and
`Proofs.toward_distance_upper` prove the same facts for every variant, but `Proofs.lean` imports every
model of the family (96 files, above the budget of 85 of this file).  This file therefore proves
what it needs from the engine and from `Techniques/`.

## Status

The theorems have no hypothesis beyond the axes named in the table; the two rows have none.

| source | Lean name | status |
|---|---|---|
| [Coleman2022Line] Thm 14, p. 12:14, upper half, Algorithm 6 (hypotheses: team size `k` of the axes, domain = line, direction = toward, `d` known) | `towardDistanceMoving_upper` | **PROVED** |
| [Coleman2022Line] Thm 14, p. 12:14, lower half, any team and knowledge (hypotheses: domain = line, direction = toward) | `towardDistanceMoving_lower` | **PROVED** |
| [Coleman2022Line] Thm 14, p. 12:14, lower half, one robot, `d` known | `obligation_lb_Coleman2022Line_line_one_toward_distance_0` | **PROVED** |
| [Coleman2022Line] Thm 14, p. 12:14, both halves (upper half: `towardDistanceMoving_upper`) | `obligation_optimal_time_line_one_toward_distance` | **PROVED** |
-/

namespace MobilityMatters.Survey.MovingTargetSearch.RowsTowardDistanceMoving

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (rayPoint dist_line)
open MobilityMatters.Survey.MovingTargetSearch.Models

/-! ## The lower half: two slow targets, one on each side -/

/-- A continuous motion on the first coordinate axis. -/
lemma towardDistanceMoving_line_cont {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun t => (!₂[f t, 0] : EuclideanSpace ℝ (Fin 2)) := by
  have h : (fun t => (!₂[f t, 0] : EuclideanSpace ℝ (Fin 2))) =
      fun t => f t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
    funext t
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  rw [h]; fun_prop

/-- **The first meeting.**  Two unit-speed runs `g`, `h` of a team start at the same points and may
differ only after some robot has met the moving point `p` in `g` or `q` in `h`.  Then a first such
meeting time `τ` exists, and at `τ` the robot that meets is at the same point in both runs. -/
theorem towardDistanceMoving_first {k : ℕ} {g h : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {p q : ℝ → EuclideanSpace ℝ (Fin 2)} (hg : ∀ i, SpeedBounded 1 (g i))
    (hh : ∀ i, SpeedBounded 1 (h i)) (h0 : ∀ i, g i 0 = h i 0) (hp : Continuous p)
    (hq : Continuous q)
    (hcomm : ∀ i s, 0 ≤ s → g i s ≠ h i s →
      ∃ j v, 0 ≤ v ∧ v ≤ s ∧ (g j v = p v ∨ h j v = q v))
    (hex : ∃ t, 0 ≤ t ∧ ∃ j, g j t = p t ∨ h j t = q t) :
    ∃ τ j, 0 ≤ τ ∧ (∀ t, 0 ≤ t → ∀ i, (g i t = p t ∨ h i t = q t) → τ ≤ t) ∧
      g j τ = h j τ ∧ (g j τ = p τ ∨ h j τ = q τ) := by
  set S : Set ℝ := ⋃ j, ((Set.Ici 0 ∩ (fun v => g j v - p v) ⁻¹' {0}) ∪
    (Set.Ici 0 ∩ (fun v => h j v - q v) ⁻¹' {0})) with hS
  have hmem : ∀ t, t ∈ S ↔ 0 ≤ t ∧ ∃ j, g j t = p t ∨ h j t = q t := by
    intro t
    simp only [hS, Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff, Set.mem_Ici,
      Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero, ← and_or_left, exists_and_left]
  have hcont : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 2)}, SpeedBounded 1 f →
      ContinuousOn f (Set.Ici 0) := fun hf =>
    MobilityMatters.Techniques.Search.Star.continuousOn_of_lip fun s t hs hst => by
      simpa using hf s t hs hst
  have hcl : IsClosed S := by
    apply isClosed_iUnion_of_finite
    intro j
    exact (((hcont (hg j)).sub hp.continuousOn).preimage_isClosed_of_isClosed isClosed_Ici
      isClosed_singleton).union (((hcont (hh j)).sub hq.continuousOn
      ).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton)
  have hbdd : BddBelow S := ⟨0, fun s hs => ((hmem s).1 hs).1⟩
  obtain ⟨t, ht⟩ := hex
  obtain ⟨hτ0, j, hj⟩ := (hmem _).1 (hcl.csInf_mem ⟨t, (hmem t).2 ht⟩ hbdd)
  have hle : ∀ t, 0 ≤ t → ∀ i, (g i t = p t ∨ h i t = q t) → sInf S ≤ t :=
    fun t ht i hi => csInf_le hbdd ((hmem t).2 ⟨ht, i, hi⟩)
  refine ⟨sInf S, j, hτ0, hle, ?_, hj⟩
  rcases hτ0.eq_or_lt with hz | hpos
  · rw [← hz, h0 j]
  · refine MobilityMatters.Survey.EvacuationDisk.WirelessLower.agree_at_limit (hg j) (hh j) hpos
      fun s hs hsτ => ?_
    by_contra hne
    obtain ⟨i, v, hv0, hvs, hm⟩ := hcomm j s hs hne
    linarith [hle v hv0 i hm]

/-- The arithmetic of the lower half: the first meeting at `τ`, the other target captured at `t`
within `T` times the optimal time `1/(1 + u)`. -/
lemma towardDistanceMoving_key {u T τ t : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hT : t ≤ T * (1 / (1 + u))) (h1 : 1 - u * τ ≤ τ) (h2 : 2 - u * (τ + t) ≤ t - τ) :
    (3 + u) / (1 + u) ≤ T := by
  have hv : 0 < 1 + u := by linarith
  have ht : t * (1 + u) ≤ T := by
    rw [mul_one_div, le_div_iff₀ hv] at hT; exact hT
  rw [div_le_iff₀ hv]
  have h4 : (1 - u) * 1 ≤ (1 - u) * ((1 + u) * τ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- **The ratio `(3 + u)/(1 + u)` is needed at every speed `0 ≤ u ≤ 1`**: one of the two targets of
speed `u` that start at distance `1` on the two sides forces it. -/
theorem towardDistanceMoving_speed (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) (algS : (assemble axes goal).Algo)
    (hsolve : ∀ w, (assemble axes goal).admits algS w → (assemble axes goal).Solves algS w)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ w : (assemble axes goal).World, (assemble axes goal).admits algS w ∧ w.1.u = u ∧
      (3 + u) / (1 + u) ≤ algS.1.T w.1 := by
  obtain ⟨hk, hstart, hspeed, -, hcomm⟩ := algS.2
  have hk1 : 1 ≤ algS.1.k := one_le_of_robotsOk hk
  have hwf : ∀ r : ℕ, r < 2 → WellFormed axes ⟨algS.1.k, 2, r, true, 1, u⟩ := by
    intro r hr
    refine ⟨hk, ?_, ?_, le_rfl, hu0, fun h => Bool.noConfusion h⟩
    · rw [hdom]; exact ⟨rfl, hr⟩
    · rw [hdir]; rfl
  let w0 : MTInstance := ⟨algS.1.k, 2, 0, true, 1, u⟩
  let w1 : MTInstance := ⟨algS.1.k, 2, 1, true, 1, u⟩
  have hw0 : WellFormed axes w0 := hwf 0 (by norm_num)
  have hw1 : WellFormed axes w1 := hwf 1 (by norm_num)
  have hp0 : targetPos w0 = fun t => !₂[1 - u * t, 0] := by
    funext t; simp [w0, targetPos, targetDist, rayPoint_two_zero]
  have hp1 : targetPos w1 = fun t => !₂[-(1 - u * t), 0] := by
    funext t; simp [w1, targetPos, targetDist, rayPoint_two_one]
  have hc0 : Continuous (targetPos w0) := by
    rw [hp0]; exact towardDistanceMoving_line_cont (by fun_prop)
  have hc1 : Continuous (targetPos w1) := by
    rw [hp1]; exact towardDistanceMoving_line_cont (by fun_prop)
  obtain ⟨t0, ht00, ht0T, hcap0⟩ := hsolve ⟨w0, hw0⟩ rfl
  obtain ⟨t1, ht10, ht1T, hcap1⟩ := hsolve ⟨w1, hw1⟩ rfl
  have hopt0 : optTime w0 = 1 / (1 + u) := by simp [w0, optTime]
  have hopt1 : optTime w1 = 1 / (1 + u) := by simp [w1, optTime]
  rw [hopt0] at ht0T
  rw [hopt1] at ht1T
  obtain ⟨τ, j, hτ0, hτle, hat, hj⟩ := towardDistanceMoving_first (hspeed w0 hw0) (hspeed w1 hw1)
    (fun i => (hstart w0 hw0 i).trans (hstart w1 hw1 i).symm) hc0 hc1
    (fun i s hs hne => (hcomm w0 w1 hw0 hw1).met ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩ i s hs hne)
    ⟨t0, ht00, ⟨0, hk1⟩, Or.inl (hcap0 _)⟩
  have hτ0' : τ ≤ t0 := hτle t0 ht00 j (Or.inl (hcap0 j))
  have hτ1' : τ ≤ t1 := hτle t1 ht10 j (Or.inr (hcap1 j))
  have hs0 := hspeed w0 hw0 j 0 τ le_rfl hτ0
  have hs1 := hspeed w1 hw1 j 0 τ le_rfl hτ0
  have he0 := hspeed w0 hw0 j τ t0 hτ0 hτ0'
  have he1 := hspeed w1 hw1 j τ t1 hτ0 hτ1'
  rw [hstart w0 hw0 j, ← linePoint_zero] at hs0
  rw [hstart w1 hw1 j, ← linePoint_zero] at hs1
  rw [hcap0 j, hp0] at he0
  rw [hcap1 j, hp1] at he1
  rcases hj with hj | hj
  · rw [hj, hp0, dist_line] at hs0
    rw [← hat, hj, hp0, dist_line] at he1
    exact ⟨⟨w1, hw1⟩, rfl, rfl, towardDistanceMoving_key (τ := τ) hu0 hu1 ht1T
      (by linarith [neg_abs_le (0 - (1 - u * τ))])
      (by linarith [le_abs_self (1 - u * τ - -(1 - u * t1))])⟩
  · rw [hj, hp1, dist_line] at hs1
    rw [hat, hj, hp1, dist_line] at he0
    exact ⟨⟨w0, hw0⟩, rfl, rfl, towardDistanceMoving_key (τ := τ) hu0 hu1 ht0T
      (by linarith [le_abs_self (0 - -(1 - u * τ))])
      (by linarith [neg_abs_le (-(1 - u * τ) - (1 - u * t0))])⟩

/-- A slow target costs little: for every `ε > 0` some speed `0 < u ≤ 1` has
`3 - ε ≤ (3 + u)/(1 + u)`. -/
lemma towardDistanceMoving_slow {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ 3 - ε ≤ (3 + u) / (1 + u) := by
  refine ⟨min (ε / 3) 1, lt_min (by linarith) one_pos, min_le_right _ _, ?_⟩
  have h0 : 0 < min (ε / 3) 1 := lt_min (by linarith) one_pos
  have h1 : min (ε / 3) 1 ≤ ε / 3 := min_le_left _ _
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_pos hε h0]

/-- **The lower bound `3` on moving targets** ([Coleman2022Line], Theorem 14): every strategy on the
line that captures every target moving toward the origin has, for every `ε > 0`, an admitted instance
with target speed `0 < u` whose ratio is at least `3 - ε`, whatever the robots know. -/
theorem towardDistanceMoving_lower (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) :
    RNeedsAt (assemble axes goal)
      (fun w => (0 < (assemble axes goal).realParam .targetSpeed w : Prop))
      (fun w => 0 < (assemble axes goal).realParam .targetSpeed w) (fun _ => 3) := by
  intro algS hsolve w₀ _ hw₀ ε hε
  obtain ⟨u, hu0, hu1, hu⟩ := towardDistanceMoving_slow hε
  obtain ⟨w, hadm, hwu, hT⟩ :=
    towardDistanceMoving_speed axes goal hdom hdir algS hsolve hu0.le hu1
  have hw : 0 < (assemble axes goal).realParam .targetSpeed w := by
    show 0 < w.1.u
    rw [hwu]; exact hu0
  exact ⟨w, hadm, propext ⟨fun _ => hw₀, fun _ => hw⟩, hu.trans hT⟩

/-! ## The upper half: Algorithm 6 -/

/-- The plan of Algorithm 6: go for time `d` to the side of ray `0`, then turn. -/
noncomputable def towardDistanceMoving_plan (w : MTInstance) (t : ℝ) : ℝ := w.d - |t - w.d|

/-- **Algorithm 6 meets every target moving toward the origin within `3` times the optimal time.** -/
lemma towardDistanceMoving_plan_meets {w : MTInstance} (hd : 1 ≤ w.d) (hu : 0 ≤ w.u)
    (ht : w.toward = true) :
    ∃ t, 0 ≤ t ∧ t ≤ 3 * optTime w ∧
      towardDistanceMoving_plan w t = side w * targetDist w t := by
  have hopt : optTime w = w.d / (1 + w.u) := by simp [optTime, ht]
  have hdist : ∀ t, targetDist w t = w.d - w.u * t := fun t => by simp [targetDist, ht]
  have hu1 : 0 < 1 + w.u := by linarith
  simp only [hopt, hdist, towardDistanceMoving_plan]
  by_cases hr : w.ray = 0
  · -- the target is on the side the robot goes to first
    have hle : w.d / (1 + w.u) ≤ w.d := div_le_self (by linarith) (by linarith)
    have h0 : 0 ≤ w.d / (1 + w.u) := by positivity
    refine ⟨w.d / (1 + w.u), h0, by linarith, ?_⟩
    rw [side, ite_eq_left hr, abs_of_nonpos (by linarith)]
    field_simp
    ring
  · rw [side, ite_eq_right hr]
    by_cases hu2 : w.u ≤ 2
    · -- the robot meets it on its way back
      have hge : w.d ≤ 3 * w.d / (1 + w.u) := by
        rw [le_div_iff₀ hu1]; nlinarith
      refine ⟨3 * w.d / (1 + w.u), by positivity, by rw [mul_div_assoc], ?_⟩
      rw [abs_of_nonneg (by linarith)]
      field_simp
      ring
    · -- a fast target crosses the origin and meets the robot on its way out
      have hu3 : 0 < w.u - 1 := by linarith
      have hle : w.d / (w.u - 1) ≤ w.d := div_le_self (by linarith) (by linarith)
      refine ⟨w.d / (w.u - 1), by positivity, ?_, ?_⟩
      · rw [div_le_iff₀ hu3, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hu1]
        nlinarith
      · rw [abs_of_nonpos (by linarith)]
        field_simp
        ring

/-- **The upper half** ([Coleman2022Line], Theorem 14, Algorithm 6): the ratio is exactly `3` when `d`
is known; the static target is included. -/
theorem towardDistanceMoving_upper (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) (hkn : knowsDistance axes.knowledge = true) :
    RClaim (assemble axes goal) Bound.finite Bound.finite Bound.finite (RBound.exact 3) := by
  have hadm : Admissible axes (lineStrategy k towardDistanceMoving_plan (fun _ => 3)) := by
    apply lineStrategy_admissible axes k hk hdom
    · intro w hw
      have hd : 1 ≤ w.d := hw.2.2.2.1
      rw [towardDistanceMoving_plan, zero_sub, abs_neg, abs_of_nonneg (by linarith), sub_self]
    · intro w _ s t _ hst
      have h := abs_abs_sub_abs_le_abs_sub (s - w.d) (t - w.d)
      rw [show s - w.d - (t - w.d) = -(t - s) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.2 hst)] at h
      simpa only [towardDistanceMoving_plan, sub_sub_sub_cancel_left] using h
    · intro w w' _ _ hsame
      funext t
      simp only [towardDistanceMoving_plan, hsame.2.2.1 hkn]
  refine ⟨⟨lineStrategy k towardDistanceMoving_plan (fun _ => 3), hadm⟩, trivial, trivial,
    trivial, fun _ => rfl, ?_, ?_⟩
  · obtain ⟨w, hw, hwk⟩ := exists_line_instance axes k hk hdom
    exact ⟨⟨w, hw⟩, hwk⟩
  rintro ⟨w, hw⟩ _
  have hdw := hw.2.1
  rw [hdom] at hdw
  have ht : w.toward = true := by
    have h := hw.2.2.1
    rw [hdir] at h
    exact h
  obtain ⟨t, ht0, htT, hmeet⟩ := towardDistanceMoving_plan_meets hw.2.2.2.1 hw.2.2.2.2.1 ht
  refine ⟨t, ht0, htT, fun i => ?_⟩
  show (!₂[towardDistanceMoving_plan w t, 0] : EuclideanSpace ℝ (Fin 2)) = _
  rw [targetPos_line hdw.1 hdw.2, hmeet]

/-! ## The two rows -/

/-- **[Coleman2022Line], Theorem 14, lower half** (one robot, `d` known): the ratio is at least `3`
on moving targets. -/
theorem obligation_lb_Coleman2022Line_line_one_toward_distance_0 :
    Claims.moving_target_search.obligation_lb_Coleman2022Line_line_one_toward_distance_0_at_model :=
  towardDistanceMoving_lower axes_line_one_toward_distance familyGoal rfl rfl

/-- **[Coleman2022Line], Theorem 14, both halves** (one robot, `d` known): the ratio `3` is reached by
Algorithm 6 on every instance, and no strategy has a smaller one on moving targets. -/
theorem obligation_optimal_time_line_one_toward_distance :
    Claims.moving_target_search.obligation_optimal_time_line_one_toward_distance_at_model :=
  ⟨towardDistanceMoving_upper axes_line_one_toward_distance familyGoal 1 rfl rfl rfl rfl,
    towardDistanceMoving_lower axes_line_one_toward_distance familyGoal rfl rfl⟩

end MobilityMatters.Survey.MovingTargetSearch.RowsTowardDistanceMoving
