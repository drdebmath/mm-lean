module

public import MobilityMatters.Survey.Gathering.FaultGoalWitness
public import MobilityMatters.Plane.CommonTargetContraction

@[expose] public section

/-!
# Robust fixed-world and distinct-start certificates for faulty gathering

For each model this file pairs two different witnesses:

* the idle program solves the gathered world against every consistent run,
  including every allowed faulty run and every allowed frame;
* a program and a distinct-start world have an actual native execution reaching
  the model's goal, as constructed in `FaultGoalWitness`.

The first witness alone would only exhibit a gathered world. The second alone
would only exhibit one successful execution. The conjunction records both facts,
with admitted algorithms and the actual team and colour measures. Neither
certificate asserts a uniform solver on every admitted world. A uniform solver on the team-three Byzantine class or on the two-robot
indulgent class is ruled out by the corresponding impossibility theorem.
-/

namespace MobilityMatters.Survey.Gathering.FaultNonvacuity

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Plane MobilityMatters.Survey.Gathering.Models

noncomputable section

abbrev byzantineIdle := idlePlaneAlgo axes_byzantine_ssync 3
abbrev indulgentIdle := idlePlaneAlgo axes_two_lights_crash 2

def byzantineGathered : PlaneInstance 3 := ⟨fun _ => (0 : P), 0⟩
def indulgentGathered : PlaneInstance 2 := ⟨fun _ => (0 : P), 0⟩

/-- The three-robot idle algorithm `byzantineIdle` is admissible for `parts_byzantine_ssync`: it
meets the light constraint of the memory and the algorithm assumption, and three robots form an
allowed team. Used to state `byzantine_gathered_solves` and as part of the witness in
`byzantine_nonvacuity`. -/
theorem byzantineIdle_admissible :
    parts_byzantine_ssync.AlgoAdmissible axes_byzantine_ssync goal_byzantine_ssync byzantineIdle :=
  Compose.Parts.idle_algoAdmissible parts_byzantine_ssync rfl (by change 3 ≤ 3; omega)

/-- The two-robot idle algorithm `indulgentIdle` is admissible for `parts_two_lights_crash`: it
meets the light constraint of the memory and the algorithm assumption, and two robots form an
allowed team. Used to state `indulgent_gathered_solves` and as part of the witness in
`indulgent_nonvacuity`. -/
theorem indulgentIdle_admissible :
    parts_two_lights_crash.AlgoAdmissible axes_two_lights_crash goal_two_lights_crash
        indulgentIdle :=
  Compose.Parts.idle_algoAdmissible parts_two_lights_crash rfl rfl

/-- The instance `byzantineGathered`, three robots all at the origin, is a well-formed input for
`parts_byzantine_ssync`. Hence it is a world of the composed model, the one solved in
`byzantine_gathered_solves` and used as the first witness in `byzantine_nonvacuity`. -/
theorem byzantineGathered_wellFormed :
    parts_byzantine_ssync.WellFormed axes_byzantine_ssync goal_byzantine_ssync
      ⟨3, byzantineGathered⟩ :=
  ⟨by change 3 ≤ 3; omega, trivial, trivial⟩

/-- The instance `indulgentGathered`, two robots both at the origin, is a well-formed input for
`parts_two_lights_crash`. Hence it is a world of the composed model, the one solved in
`indulgent_gathered_solves` and used as the first witness in `indulgent_nonvacuity`. -/
theorem indulgentGathered_wellFormed :
    parts_two_lights_crash.WellFormed axes_two_lights_crash goal_two_lights_crash
      ⟨2, indulgentGathered⟩ := ⟨rfl, trivial, trivial⟩

/-- Idling preserves position for every activation and every non-rigid stop,
including arbitrary origins, scales, and rotations of the native frame. -/
theorem byzantineIdle_step_position
    (A : Set (Fin 3)) (adv : (PlaneAlgo.system axes_byzantine_ssync byzantineIdle).Adv)
    (c : Configuration (PlaneAlgo.system axes_byzantine_ssync byzantineIdle)
      (planeState axes_byzantine_ssync.memory)) (i : Fin 3) :
    (step _ (PlaneAlgo.algorithm axes_byzantine_ssync byzantineIdle) A adv c i).1.1 =
      (c i).1.1 := by
  classical
  have hself (p : P) (τ : ℝ) : stopPoint p p τ 1 = p :=
    stopPoint_eq_target_of_dist_le one_pos (by simp)
  by_cases hi : i ∈ A
  · rw [step_active_position (PlaneAlgo.system axes_byzantine_ssync byzantineIdle)
      (PlaneAlgo.algorithm axes_byzantine_ssync byzantineIdle) A adv c hi]
    change stopPoint (c i).1.1
      ((adv.frames i).toGlobal ((adv.frames i).toLocal (c i).1.1))
      (adv.travel i) 1 = (c i).1.1
    exact (congrArg (fun x : P => stopPoint (c i).1.1 x (adv.travel i) 1)
      (Frame.toGlobal_toLocal (adv.frames i) (c i).1.1)).trans
        (hself _ _)
  · rw [step_inactive (PlaneAlgo.system axes_byzantine_ssync byzantineIdle)
      (PlaneAlgo.algorithm axes_byzantine_ssync byzantineIdle) A adv c hi]

/-- The same native position invariant for the rigid full-light model. -/
theorem indulgentIdle_step_position
    (A : Set (Fin 2)) (adv : (PlaneAlgo.system axes_two_lights_crash indulgentIdle).Adv)
    (c : Configuration (PlaneAlgo.system axes_two_lights_crash indulgentIdle)
      (planeState axes_two_lights_crash.memory)) (i : Fin 2) :
    (step _ (PlaneAlgo.algorithm axes_two_lights_crash indulgentIdle) A adv c i).1.1 =
      (c i).1.1 := by
  classical
  by_cases hi : i ∈ A
  · rw [step_active_position (PlaneAlgo.system axes_two_lights_crash indulgentIdle)
      (PlaneAlgo.algorithm axes_two_lights_crash indulgentIdle) A adv c hi]
    change (adv.frames i).toGlobal ((adv.frames i).toLocal (c i).1.1) = (c i).1.1
    exact Frame.toGlobal_toLocal _ _
  · rw [step_inactive (PlaneAlgo.system axes_two_lights_crash indulgentIdle)
      (PlaneAlgo.algorithm axes_two_lights_crash indulgentIdle) A adv c hi]

/-- The idle algorithm solves the gathered Byzantine world on every consistent
run. The same fault set is used for step correctness and correct gathering. -/
theorem byzantine_gathered_solves :
    (Compose.compose axes_byzantine_ssync goal_byzantine_ssync parts_byzantine_ssync).Solves
      ⟨3, PlaneProgram.ofAlgo byzantineIdle, (Compose.Parts.admissible_ofAlgo _ _
          byzantineIdle_admissible.1 byzantineIdle_admissible.2.1 byzantineIdle_admissible.2.2)⟩
      ⟨⟨3, byzantineGathered⟩, byzantineGathered_wellFormed⟩ := by
  refine ⟨rfl, ?_⟩
  intro h e h0 _hsched _hframes _hfaults
  change ∀ F : Set (Fin 3), AtMostFaulty 1 F →
    (∀ t i, i ∉ F → e.FollowsStep t i) →
    Survey.Gathering.CorrectGathers (correctRobots F) (fun t i => (e.conf t i).1.1)
  intro F _hF hsteps
  have hp : ∀ t i, i ∉ F → (e.conf t i).1.1 = (0 : P) := by
    intro t i hi
    induction t with
    | zero =>
      have he := congrArg (fun c => c.1.1) (congrFun h0 i)
      exact he
    | succ t ih =>
      have he := congrArg (fun c => c.1.1) (hsteps t i hi)
      exact he.trans ((byzantineIdle_step_position (e.sched t) (e.adv t) (e.conf t) i).trans ih)
  refine ⟨0, 0, ?_⟩
  intro t _ht i hi
  exact hp t i (by simpa [correctRobots] using hi)

/-- All robots, including the robots that later crash, remain at the origin.
Before crashing they follow the idle program; after crashing they are frozen. -/
theorem indulgent_idle_positions
    (e : PlaneRun axes_two_lights_crash indulgentIdle)
    (h0 : e.conf 0 = PlaneInstance.initialConf axes_two_lights_crash indulgentIdle
      rfl indulgentGathered) (d : CrashData e) :
    ∀ t i, (e.conf t i).1.1 = (0 : P) := by
  intro t i
  induction t with
  | zero => exact congrArg (fun c => c.1.1) (congrFun h0 i)
  | succ t ih =>
    have he : (e.conf (t + 1) i).1.1 = (e.conf t i).1.1 := by
      by_cases hi : i ∈ d.crashed
      · by_cases ht : t < d.crashAt i
        · have hh := congrArg (fun c => c.1.1) (d.follows_before hi ht)
          rw [indulgentIdle_step_position (e.sched t) (e.adv t) (e.conf t) i] at hh
          exact hh
        · exact congrArg (fun c => c.1.1) (d.frozen_from hi (t := t) (by omega))
      · have hh := congrArg (fun c => c.1.1) (d.correct t i hi)
        rw [indulgentIdle_step_position (e.sched t) (e.adv t) (e.conf t) i] at hh
        exact hh
    exact he.trans ih

/-- The idle algorithm solves the gathered indulgent world on every consistent
run, for every consistent crash witness and its actual crash point. -/
theorem indulgent_gathered_solves :
    (Compose.compose axes_two_lights_crash goal_two_lights_crash parts_two_lights_crash).Solves
      ⟨2, PlaneProgram.ofAlgo indulgentIdle, (Compose.Parts.admissible_ofAlgo _ _
          indulgentIdle_admissible.1 indulgentIdle_admissible.2.1 indulgentIdle_admissible.2.2)⟩
      ⟨⟨2, indulgentGathered⟩, indulgentGathered_wellFormed⟩ := by
  refine ⟨rfl, ?_⟩
  intro h e h0 _hsched _hframes _hfaults
  change axes_two_lights_crash.faults = .crash ∧ _
  refine ⟨rfl, ?_⟩
  intro d _hd
  have hp := indulgent_idle_positions e h0 d
  constructor
  · intro _hempty
    exact ⟨0, 0, fun t _ht i => hp t i⟩
  · intro i _hi j _hj
    exact ⟨0, fun t _ht => (hp t i).trans (hp (d.crashAt j) j).symm⟩

/-- The Byzantine model has both a robust solved gathered world and an actual
successful native execution from a distinct world. Neither fact is asserted
as a uniform solver; they jointly certify the intended non-vacuity checks. -/
theorem byzantine_nonvacuity :
    (∃ a : (Compose.compose axes_byzantine_ssync goal_byzantine_ssync parts_byzantine_ssync).Algo,
        ∃ w : (Compose.compose axes_byzantine_ssync goal_byzantine_ssync
        parts_byzantine_ssync).World,
      (Compose.compose axes_byzantine_ssync goal_byzantine_ssync parts_byzantine_ssync).admits a w
          ∧ (Compose.compose axes_byzantine_ssync goal_byzantine_ssync
          parts_byzantine_ssync).team w = 3 ∧
      (Compose.compose axes_byzantine_ssync goal_byzantine_ssync parts_byzantine_ssync).colours a =
          0 ∧ (Compose.compose axes_byzantine_ssync goal_byzantine_ssync
          parts_byzantine_ssync).Solves a w) ∧
    (∃ a : (Compose.compose axes_byzantine_ssync goal_byzantine_ssync parts_byzantine_ssync).Algo,
        ∃ w : (Compose.compose axes_byzantine_ssync goal_byzantine_ssync
        parts_byzantine_ssync).World,
      (Compose.compose axes_byzantine_ssync goal_byzantine_ssync parts_byzantine_ssync).admits a w
          ∧ Function.Injective w.1.2.start ∧
      (Compose.compose axes_byzantine_ssync goal_byzantine_ssync
          parts_byzantine_ssync).goal a w) := by
  refine ⟨?_, FaultGoalWitness.model_goal_reachable_from_distinct_start⟩
  exact ⟨⟨3, PlaneProgram.ofAlgo byzantineIdle, (Compose.Parts.admissible_ofAlgo _ _
      byzantineIdle_admissible.1 byzantineIdle_admissible.2.1 byzantineIdle_admissible.2.2)⟩,
    ⟨⟨3, byzantineGathered⟩, byzantineGathered_wellFormed⟩,
    rfl, rfl, rfl, byzantine_gathered_solves⟩

/-- The corresponding paired certificate for two-robot indulgent rendezvous.
The admitted idle algorithm has one colour and robustly solves its gathered
world; the separate distinct-start native witness reaches the full crash goal. -/
theorem indulgent_nonvacuity :
    (∃ a : (Compose.compose axes_two_lights_crash goal_two_lights_crash
        parts_two_lights_crash).Algo, ∃ w : (Compose.compose axes_two_lights_crash
        goal_two_lights_crash parts_two_lights_crash).World,
      (Compose.compose axes_two_lights_crash goal_two_lights_crash parts_two_lights_crash).admits a
          w ∧ (Compose.compose axes_two_lights_crash goal_two_lights_crash
          parts_two_lights_crash).team w = 2 ∧
      (Compose.compose axes_two_lights_crash goal_two_lights_crash parts_two_lights_crash).colours
          a = 1 ∧ (Compose.compose axes_two_lights_crash goal_two_lights_crash
          parts_two_lights_crash).Solves a w) ∧
    (∃ a : (Compose.compose axes_two_lights_crash goal_two_lights_crash
        parts_two_lights_crash).Algo, ∃ w : (Compose.compose axes_two_lights_crash
        goal_two_lights_crash parts_two_lights_crash).World,
      (Compose.compose axes_two_lights_crash goal_two_lights_crash parts_two_lights_crash).admits a
          w ∧ Function.Injective w.1.2.start ∧
      (Compose.compose axes_two_lights_crash goal_two_lights_crash
          parts_two_lights_crash).goal a w) := by
  refine ⟨?_, FaultGoalWitness.indulgent_model_goal_reachable_from_distinct_start⟩
  exact ⟨⟨2, PlaneProgram.ofAlgo indulgentIdle, (Compose.Parts.admissible_ofAlgo _ _
      indulgentIdle_admissible.1 indulgentIdle_admissible.2.1 indulgentIdle_admissible.2.2)⟩,
    ⟨⟨2, indulgentGathered⟩, indulgentGathered_wellFormed⟩,
    rfl, rfl, rfl, indulgent_gathered_solves⟩

/-- The exact team-three class is met in the Framework's strong, all-run sense
on an admitted world. Distinct-start goal reachability is certified separately. -/
theorem byzantine_class_met :
    MobilityMatters.Formalization.QuestionOn.Met (Compose.compose axes_byzantine_ssync
        goal_byzantine_ssync parts_byzantine_ssync)
      (fun w => (Compose.compose axes_byzantine_ssync goal_byzantine_ssync
          parts_byzantine_ssync).team w = 3) := by
  obtain ⟨a, w, ha, ht, _, hs⟩ := byzantine_nonvacuity.1
  exact ⟨a, w, ha, ht, hs⟩

/-- Indulgent rendezvous also has a robust solved admitted instance. This does
not assert the uniform solver ruled out by the impossibility theorem. -/
theorem indulgent_class_met :
    MobilityMatters.Formalization.QuestionOn.Met (Compose.compose axes_two_lights_crash
        goal_two_lights_crash parts_two_lights_crash)
      (fun _ => True) := by
  obtain ⟨a, w, ha, _, _, hs⟩ := indulgent_nonvacuity.1
  exact ⟨a, w, ha, trivial, hs⟩

end

end MobilityMatters.Survey.Gathering.FaultNonvacuity
