module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Survey.Scattering.ExecutionFacts
public import MobilityMatters.Survey.PatternFormation.ExecutionAssumptions

@[expose] public section

/-! # Scattering's co-located adversary over the assumption meanings.

The ASYNC, fault-free scattering obstruction is proved directly using the actual
execution and the goal meaning. The old assembler and its model equalities are absent.
-/

namespace MobilityMatters.Survey.Scattering.AssumptionProofs

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane MobilityMatters.Specs

/-- Every uniform starting configuration has an allowed home execution that fails to scatter,
for the ASYNC and no-fault meanings, any frame group, and any nonnegative visibility radius. -/
theorem uniform_start_unsolvable (X : Compose.Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (hs : X.scheduler = Assumptions.Model.Scheduler.Async.meaning)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning)
    (hg : X.goal = Assumptions.Family.Scattering.Goal.meaning goal)
    (ho : axes.opacity = .transparent)
    (hr : ∀ V, goal.scatterRadius = some V → 0 ≤ V)
    {k : ℕ} (hk : 2 ≤ k) (alg : PlaneAlgo axes k)
    (c0 : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (h0 : ∀ i j, c0 i = c0 j) (pattern : Multiset P) :
    ∃ e : PlaneRun axes alg,
      e.conf 0 = c0 ∧
      (X.readings axes goal).sched k alg e ∧
      (X.readings axes goal).frames k alg e ∧
      (X.readings axes goal).faults k alg e ∧
      ¬ (X.readings axes goal).goalRun k alg e pattern := by
  let e := (Survey.PatternFormation.Scope.homeExec axes alg c0).toRun
  obtain ⟨hsch, hfr, hfl⟩ := Survey.PatternFormation.Scope.homeExec_admitted_parts
    X axes goal hs hf alg (by omega) c0
  refine ⟨e, rfl, hsch, hfr, hfl, ?_⟩
  change ¬ X.goal.holdsRun X.faults e pattern
  rw [hg, hf]
  exact Proofs.home_not_scatteringHolds axes ho hk alg c0 h0 goal.scatterRadius hr

/-- A stationary injective configuration satisfies both scattering readings. -/
theorem scatteringHolds_const_parts (r : Option ℝ) {k : ℕ} {c : Config k}
    (hinj : Function.Injective c) : scatteringHolds r (fun _ => c) := by
  apply scatteringHolds_of_from (T := 0)
  cases r with
  | none => exact ⟨hinj, fun _ _ => rfl⟩
  | some V => exact fun h0 => ⟨⟨hinj, fun _ _ => rfl⟩, fun _ => h0⟩

/-- The idle algorithm meets the actual scattering goal on every fault-free round run
starting at an injective configuration. -/
theorem idle_scattering_round_parts (X : Compose.Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning)
    (hg : X.goal = Assumptions.Family.Scattering.Goal.meaning goal)
    {k : ℕ} (e : PlaneRun axes (idlePlaneAlgo axes k)) (pattern : Multiset P)
    (hfl : (X.readings axes goal).faults k _ e)
    (hinj : Function.Injective (fun i => (e.conf 0 i).1.1 : Config k)) :
    (X.readings axes goal).goalRun k _ e pattern := by
  have hnf : NoFaults e := by
    change X.faults.holds (X.faults.budget axes k) e at hfl
    rw [hf] at hfl
    exact hfl
  have hpos : (fun t i => (e.conf t i).1.1 : ℕ → Config k) =
      fun _ i => (e.conf 0 i).1.1 := by
    funext t i
    exact Survey.PatternFormation.Scope.idle_positions_const axes e hnf t i
  change X.goal.holdsRun X.faults e pattern
  rw [hg, hf]
  change scatteringHolds goal.scatterRadius (fun t i => (e.conf t i).1.1)
  rw [hpos]
  exact scatteringHolds_const_parts _ hinj

/-- The same invariant applies to the event semantics, including arbitrary crash data. -/
theorem idle_scattering_event_parts (X : Compose.Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning)
    (hg : X.goal = Assumptions.Family.Scattering.Goal.meaning goal)
    {k : ℕ} (r : PlaneEventRun axes (idlePlaneAlgo axes k)) (d : PlaneEventCrash r)
    (pattern : Multiset P) (hinj : Function.Injective (r.posAt 0)) :
    X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt pattern := by
  have hpos : r.posAt = fun _ => r.posAt 0 := by
    funext t i
    exact Survey.PatternFormation.Scope.idle_event_pos_parts axes r t i
  rw [hg, hf]
  change scatteringHolds goal.scatterRadius r.posAt
  rw [hpos]
  exact scatteringHolds_const_parts _ hinj


/-- In the composed model, the idle program solves every well-formed injective start,
with both the round and event branches interpreted by the parts. -/
theorem idle_solves_parts (X : Compose.Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (hm : X.memory.access = axes.memory.access)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning)
    (hg : X.goal = Assumptions.Family.Scattering.Goal.meaning goal)
    {k : ℕ} (hk : TeamOk goal.team k) (inst : PlaneInstance k)
    (hwf : (X.readings axes goal).wellFormed ⟨k, inst⟩)
    (hinj : Function.Injective inst.start) :
    (Compose.compose axes goal X).Solves
      ⟨k, PlaneProgram.ofAlgo (idlePlaneAlgo axes k), X.admitsIdle axes goal hm k hk⟩
      ⟨⟨k, inst⟩, hwf⟩ := by
  refine ⟨rfl, ?_⟩
  by_cases hev : (X.readings axes goal).events
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hev)]
    intro h r d hadmE
    obtain ⟨hr0, -, -, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadmE
    apply idle_scattering_event_parts X axes goal hf hg r d inst.pattern
    change Function.Injective (fun i => (r.c₀ i).1.1)
    rw [hr0]
    exact hinj
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hev)]
    intro h e he0 _ _ hfl
    apply idle_scattering_round_parts X axes goal hf hg e inst.pattern hfl
    rw [he0]
    exact hinj


/-- Two point robots placed at distinct points. -/
noncomputable def scatteringTwoInstance : PlaneInstance 2 :=
  ⟨![!₂[0, 0], !₂[1, 0]], 0⟩

theorem scatteringTwoInstance_injective : Function.Injective scatteringTwoInstance.start := by
  have hne : (!₂[0, 0] : P) ≠ !₂[1, 0] := by
    intro h
    have hcoord := congrArg (fun x : P => x 0) h
    norm_num at hcoord
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd h hne
  · exact absurd h.symm hne
  · rfl

/-- An actual well-formed, solved two-robot world for point-body scattering parts. -/
theorem scattering_two_witness_parts (X : Compose.Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (hm : X.memory.access = axes.memory.access)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning)
    (hg : X.goal = Assumptions.Family.Scattering.Goal.meaning goal)
    (hb : X.body = Assumptions.Model.Body.Point.meaning)
    (hk : TeamOk goal.team 2) :
    ∃ (alg : (Compose.compose axes goal X).Algo) (w : (Compose.compose axes goal X).World),
      (Compose.compose axes goal X).admits alg w ∧
      (Compose.compose axes goal X).Solves alg w ∧ Function.Injective w.1.2.start := by
  have hwf : (X.readings axes goal).wellFormed ⟨2, scatteringTwoInstance⟩ := by
    change TeamOk goal.team 2 ∧ X.body.holds scatteringTwoInstance.start ∧
      X.startCondition.guard scatteringTwoInstance.start
        (X.goal.start axes X.visibility ⟨2, scatteringTwoInstance⟩)
    rw [hb, hg]
    exact ⟨hk, trivial, StartCondition.guard_of_distinct _ scatteringTwoInstance_injective trivial⟩
  exact ⟨⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes 2), X.admitsIdle axes goal hm 2 hk⟩,
    ⟨⟨2, scatteringTwoInstance⟩, hwf⟩, rfl,
    idle_solves_parts X axes goal hm hf hg hk scatteringTwoInstance hwf
      scatteringTwoInstance_injective, scatteringTwoInstance_injective⟩


end MobilityMatters.Survey.Scattering.AssumptionProofs
