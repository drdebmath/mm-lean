module

public import MobilityMatters.Survey.MovingTargetSearch.Proofs

@[expose] public section

/-!
# Two robots, target moving toward the origin, nothing known: the lower bound `1 + 1/u`
(11 Nov 2026)

[Jawhar2026Linear] Theorem 5.3 (face-to-face) and [Jawhar2025Linear] Theorem 8 (sender/receiver),
as generated since the fix of defect queue item 12: one speed `u₀` fixed from the strategy before
the slack `ε`.  Here `u₀ = 1` and `d = 1` (`optTime = 1/2`): of the two instances with the target on
either side, one is captured by every robot no earlier than time `1` (`capture_late`), so the
claimed ratio there is at least `2 = 1 + 1/u₀`.  The source's argument is informal; the rigorous one
(`proof/moving-target-strategies.md`, the section of 11 Nov 2026): before the first meeting `τ` in
either run the robots are at the same places in both runs (causality, `CommOk.met`), so a robot that
meets the target on one side just after `τ` is too far from the other side's target.  The argument
uses neither the communication model nor the team, only causality and unit speed.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.TowardNoneTwoLower

open MobilityMatters.Formalization MobilityMatters.Search MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (dist_line)
open MobilityMatters.Survey.MovingTargetSearch.Models MobilityMatters.Survey.MovingTargetSearch.Proofs

/-! ## (a) The instances -/

/-- The target at distance `1` on the ray `r`, at speed `1`, toward the origin. -/
def inst (k r : ℕ) : MTInstance := ⟨k, 2, r, true, 1, 1⟩

theorem inst_wf (axes : MTAxes) (hdom : axes.domain = .line) (hdir : axes.direction = .toward)
    {k : ℕ} (hk : RobotsOk axes.robots k) {r : ℕ} (hr : r < 2) : WellFormed axes (inst k r) := by
  refine ⟨hk, ?_, ?_, le_rfl, zero_le_one, fun h => by simp [inst] at h⟩
  · rw [hdom]; exact ⟨rfl, hr⟩
  · rw [hdir]; rfl

theorem pos0 (k : ℕ) (t : ℝ) : targetPos (inst k 0) t = !₂[1 - t, 0] := by
  rw [targetPos_line (w := inst k 0) rfl (show (inst k 0).ray < 2 by simp [inst])]
  simp [side, targetDist, inst]

theorem pos1 (k : ℕ) (t : ℝ) : targetPos (inst k 1) t = !₂[-(1 - t), 0] := by
  rw [targetPos_line (w := inst k 1) rfl (show (inst k 1).ray < 2 by simp [inst])]
  simp [side, targetDist, inst]

theorem optTime_inst (k r : ℕ) : optTime (inst k r) = 1 / 2 := by
  simp [optTime, inst]
  norm_num

/-! ## (b), (c) One of the two instances is captured late -/

/-- **One of the two instances is captured no earlier than time `1`.** -/
theorem capture_late (axes : MTAxes) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) (alg : MTStrategy) (hadm : Admissible axes alg)
    {tp tm : ℝ} (htp0 : 0 ≤ tp) (htm0 : 0 ≤ tm) (hcp : Captured alg (inst alg.k 0) tp)
    (hcm : Captured alg (inst alg.k 1) tm) : 1 ≤ tp ∨ 1 ≤ tm := by
  by_contra hcon
  push Not at hcon
  obtain ⟨htp, htm⟩ := hcon
  have hwp := inst_wf axes hdom hdir hadm.1 (r := 0) (by norm_num)
  have hwm := inst_wf axes hdom hdir hadm.1 (r := 1) (by norm_num)
  have hk : 0 < alg.k := one_le_of_robotsOk hadm.1
  let j0 : Fin alg.k := ⟨0, hk⟩
  let S : Set ℝ := {v | 0 ≤ v ∧ ∃ j, Met alg (inst alg.k 0) j v ∨ Met alg (inst alg.k 1) j v}
  have hpS : tp ∈ S := ⟨htp0, j0, Or.inl (hcp j0)⟩
  have hmS : tm ∈ S := ⟨htm0, j0, Or.inr (hcm j0)⟩
  have hbdd : BddBelow S := ⟨0, fun v hv => hv.1⟩
  have hτ0 : 0 ≤ sInf S := le_csInf ⟨tp, hpS⟩ (fun v hv => hv.1)
  have hτp : sInf S ≤ tp := csInf_le hbdd hpS
  have hτm : sInf S ≤ tm := csInf_le hbdd hmS
  have hsame : SameKnown axes.knowledge (inst alg.k 0) (inst alg.k 1) :=
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hcomm := hadm.2.2.2.2 _ _ hwp hwm
  -- (b) agreement before the first meeting
  have hbefore : ∀ i s, 0 ≤ s → s < sInf S →
      alg.γ (inst alg.k 0) i s = alg.γ (inst alg.k 1) i s := by
    intro i s hs hsτ
    by_contra hne
    obtain ⟨j, v, hv0, hvs, hm⟩ := hcomm.met hsame i s hs hne
    have : sInf S ≤ v := csInf_le hbdd ⟨hv0, j, hm⟩
    linarith
  have hsp : ∀ w, WellFormed axes w → ∀ i s t, 0 ≤ s → s ≤ t →
      dist (alg.γ w i s) (alg.γ w i t) ≤ t - s := fun w hw i s t hs hst => by
    have := hadm.2.2.1 w hw i s t hs hst
    linarith
  -- and at the first meeting, by unit speed
  have hat : ∀ i, alg.γ (inst alg.k 0) i (sInf S) = alg.γ (inst alg.k 1) i (sInf S) := by
    intro i
    rcases eq_or_lt_of_le hτ0 with h0 | hpos
    · rw [← h0, hadm.2.1 _ hwp i, hadm.2.1 _ hwm i]
    · apply dist_le_zero.1
      by_contra hd
      push Not at hd
      set D := dist (alg.γ (inst alg.k 0) i (sInf S)) (alg.γ (inst alg.k 1) i (sInf S))
      have hδpos : 0 < min (sInf S) (D / 4) := lt_min hpos (by linarith)
      have hδτ : min (sInf S) (D / 4) ≤ sInf S := min_le_left _ _
      have hδD : min (sInf S) (D / 4) ≤ D / 4 := min_le_right _ _
      set δ := min (sInf S) (D / 4)
      have e := hbefore i (sInf S - δ) (by linarith) (by linarith)
      have h1 := hsp _ hwp i (sInf S - δ) (sInf S) (by linarith) (by linarith)
      have h2 := hsp _ hwm i (sInf S - δ) (sInf S) (by linarith) (by linarith)
      have hbc : dist (alg.γ (inst alg.k 0) i (sInf S - δ)) (alg.γ (inst alg.k 1) i (sInf S - δ))
          = 0 := by rw [e, dist_self]
      have tri := dist_triangle4 (alg.γ (inst alg.k 0) i (sInf S))
        (alg.γ (inst alg.k 0) i (sInf S - δ)) (alg.γ (inst alg.k 1) i (sInf S - δ))
        (alg.γ (inst alg.k 1) i (sInf S))
      rw [dist_comm (alg.γ (inst alg.k 0) i (sInf S)) (alg.γ (inst alg.k 0) i (sInf S - δ))] at tri
      linarith
  -- (c) a meeting just after the first one
  have hη : 0 < min (1 - tp) (1 - tm) / 2 := by
    have := lt_min (by linarith : (0 : ℝ) < 1 - tp) (by linarith : (0 : ℝ) < 1 - tm)
    linarith
  have hηp : min (1 - tp) (1 - tm) / 2 ≤ (1 - tp) / 2 := by
    have := min_le_left (1 - tp) (1 - tm); linarith
  have hηm : min (1 - tp) (1 - tm) / 2 ≤ (1 - tm) / 2 := by
    have := min_le_right (1 - tp) (1 - tm); linarith
  obtain ⟨v, ⟨hv0, j, hm⟩, hvlt⟩ := exists_lt_of_csInf_lt ⟨tp, hpS⟩
    (show sInf S < sInf S + min (1 - tp) (1 - tm) / 2 by linarith)
  have hτv : sInf S ≤ v := csInf_le hbdd ⟨hv0, j, hm⟩
  rcases hm with hm | hm
  · -- met on ray `0` at `v`; the robot is too far from the target of ray `1`
    have e1 := hsp _ hwp j (sInf S) v hτ0 hτv
    have e2 := hsp _ hwm j (sInf S) tm hτ0 hτm
    have hmv : alg.γ (inst alg.k 0) j v = !₂[1 - v, 0] :=
      (show alg.γ (inst alg.k 0) j v = targetPos (inst alg.k 0) v from hm).trans (pos0 _ _)
    have hct : alg.γ (inst alg.k 1) j tm = !₂[-(1 - tm), 0] := (hcm j).trans (pos1 _ _)
    rw [hmv] at e1
    rw [hct, ← hat j] at e2
    have tri := dist_triangle (!₂[1 - v, 0] : EuclideanSpace ℝ (Fin 2))
      (alg.γ (inst alg.k 0) j (sInf S)) (!₂[-(1 - tm), 0])
    rw [dist_line, dist_comm (!₂[1 - v, 0] : EuclideanSpace ℝ (Fin 2))] at tri
    have := le_abs_self (1 - v - -(1 - tm))
    linarith
  · -- met on ray `1` at `v`; symmetric
    have e1 := hsp _ hwm j (sInf S) v hτ0 hτv
    have e2 := hsp _ hwp j (sInf S) tp hτ0 hτp
    have hmv : alg.γ (inst alg.k 1) j v = !₂[-(1 - v), 0] :=
      (show alg.γ (inst alg.k 1) j v = targetPos (inst alg.k 1) v from hm).trans (pos1 _ _)
    have hct : alg.γ (inst alg.k 0) j tp = !₂[1 - tp, 0] := (hcp j).trans (pos0 _ _)
    rw [hmv] at e1
    rw [hct, hat j] at e2
    have tri := dist_triangle (!₂[-(1 - v), 0] : EuclideanSpace ℝ (Fin 2))
      (alg.γ (inst alg.k 1) j (sInf S)) (!₂[1 - tp, 0])
    rw [dist_line, dist_comm (!₂[-(1 - v), 0] : EuclideanSpace ℝ (Fin 2))] at tri
    have := neg_abs_le (-(1 - v) - (1 - tp))
    linarith

/-! ## (d) The rows -/

/-- **The lower bound `1 + 1/u₀` at the speed `u₀ = 1`**, for every variant on the line with a
target moving toward the origin. -/
theorem lb_toward (axes : MTAxes) (goal : MTGoal) (hdom : axes.domain = .line)
    (hdir : axes.direction = .toward) :
    ∀ alg : (assemble axes goal).Algo,
      (∃ w : (assemble axes goal).World, (assemble axes goal).admits alg w ∧
        (0 : ℝ) < (assemble axes goal).realParam .targetSpeed w) →
      (∀ w : (assemble axes goal).World, (assemble axes goal).admits alg w →
        (0 : ℝ) < (assemble axes goal).realParam .targetSpeed w →
        (assemble axes goal).Solves alg w) →
      ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ ε > 0, ∃ w : (assemble axes goal).World,
        (assemble axes goal).admits alg w ∧
        (assemble axes goal).realParam .targetSpeed w = u₀ ∧
        (1 : ℝ) + ((1 : ℝ) / u₀) - ε ≤ (assemble axes goal).cost alg w := by
  intro alg _ hsol
  refine ⟨1, one_pos, fun ε hε => ?_⟩
  let wp : (assemble axes goal).World :=
    ⟨inst alg.1.k 0, inst_wf axes hdom hdir alg.2.1 (by norm_num)⟩
  let wm : (assemble axes goal).World :=
    ⟨inst alg.1.k 1, inst_wf axes hdom hdir alg.2.1 (by norm_num)⟩
  obtain ⟨tp, htp0, htpT, hcp⟩ := hsol wp rfl (show (0 : ℝ) < 1 from one_pos)
  obtain ⟨tm, htm0, htmT, hcm⟩ := hsol wm rfl (show (0 : ℝ) < 1 from one_pos)
  rw [optTime_inst] at htpT htmT
  rcases capture_late axes hdom hdir alg.1 alg.2 htp0 htm0 hcp hcm with h | h
  · refine ⟨wp, rfl, rfl, ?_⟩
    show (1 : ℝ) + 1 / 1 - ε ≤ alg.1.T (inst alg.1.k 0)
    linarith
  · refine ⟨wm, rfl, rfl, ?_⟩
    show (1 : ℝ) + 1 / 1 - ε ≤ alg.1.T (inst alg.1.k 1)
    linarith

/-- The doubling zigzag solves every admitted instance: a solver in the same model. -/
theorem solver (axes : MTAxes) (goal : MTGoal) (k : ℕ) (hk : RobotsOk axes.robots k)
    (hdom : axes.domain = .line) (hdir : axes.direction = .toward) :
    ∃ u : (assemble axes goal).Algo, ∀ w, (assemble axes goal).admits u w →
      (assemble axes goal).Solves u w := by
  obtain ⟨u, -, -, -, -, -, hs⟩ := toward_claim_finite axes goal k hk hdom hdir
  exact ⟨u, hs⟩

/-- **Row `lb_Jawhar2026Linear_line_two_f2f_toward_none_0`** ([Jawhar2026Linear] Theorem 5.3),
exactly as generated, with a solver in the same model. -/
theorem obligation_lb_Jawhar2026Linear_line_two_f2f_toward_none_0_nonvacuous :
    Claims.moving_target_search.obligation_lb_Jawhar2026Linear_line_two_f2f_toward_none_0
        model_line_two_f2f_toward_none model_line_two_f2f_toward_none_assumptions ∧
      ∃ u : model_line_two_f2f_toward_none.Algo, ∀ w, model_line_two_f2f_toward_none.admits u w →
        model_line_two_f2f_toward_none.Solves u w :=
  ⟨lb_toward axes_line_two_f2f_toward_none familyGoal rfl rfl,
    solver axes_line_two_f2f_toward_none familyGoal 2 rfl rfl rfl⟩

/-- **Row `lb_Jawhar2025Linear_line_two_sr_toward_none_0`** ([Jawhar2025Linear] Theorem 8),
exactly as generated, with a solver in the same model. -/
theorem obligation_lb_Jawhar2025Linear_line_two_sr_toward_none_0_nonvacuous :
    Claims.moving_target_search.obligation_lb_Jawhar2025Linear_line_two_sr_toward_none_0
        model_line_two_sr_toward_none model_line_two_sr_toward_none_assumptions ∧
      ∃ u : model_line_two_sr_toward_none.Algo, ∀ w, model_line_two_sr_toward_none.admits u w →
        model_line_two_sr_toward_none.Solves u w :=
  ⟨lb_toward axes_line_two_sr_toward_none familyGoal rfl rfl,
    solver axes_line_two_sr_toward_none familyGoal 2 rfl rfl rfl⟩

/-- **Row `optimal_time_line_two_f2f_toward_none`** (`1 + 1/u`, tight), exactly as generated. -/
theorem obligation_optimal_time_line_two_f2f_toward_none :
    Claims.moving_target_search.obligation_optimal_time_line_two_f2f_toward_none
      model_line_two_f2f_toward_none model_line_two_f2f_toward_none_assumptions :=
  ⟨Rows.obligation_Jawhar2026Linear_line_two_f2f_toward_none_0,
    lb_toward axes_line_two_f2f_toward_none familyGoal rfl rfl⟩

/-- **Row `optimal_time_line_two_sr_toward_none`** (`1 + 1/u`, tight), exactly as generated. -/
theorem obligation_optimal_time_line_two_sr_toward_none :
    Claims.moving_target_search.obligation_optimal_time_line_two_sr_toward_none
      model_line_two_sr_toward_none model_line_two_sr_toward_none_assumptions :=
  ⟨Rows.obligation_Jawhar2025Linear_line_two_sr_toward_none_0,
    lb_toward axes_line_two_sr_toward_none familyGoal rfl rfl⟩

#print axioms obligation_lb_Jawhar2026Linear_line_two_f2f_toward_none_0_nonvacuous
#print axioms obligation_lb_Jawhar2025Linear_line_two_sr_toward_none_0_nonvacuous
#print axioms obligation_optimal_time_line_two_f2f_toward_none
#print axioms obligation_optimal_time_line_two_sr_toward_none

end MobilityMatters.Survey.MovingTargetSearch.TowardNoneTwoLower
