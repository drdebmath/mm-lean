module

public import MobilityMatters.Survey.ObliviousExploration.RepairedThreeWitness

@[expose] public section

/-!
# Fixed-ring repaired fair SSYNC team-size consequence

This combines existing endpoints only. For each fixed ring in the indicated
range, the corrected three-robot program solves the repaired round task in
strong multiplicity, whereas every one- or two-robot algorithm fails, even
with arbitrary common private memory. The positive task covers all tower-free
starts and all initialized fault-free fair SSYNC runs. This is not a uniform
assembled survey theorem or a source-model equivalence claim.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RepairedRingThreshold

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Variants.ObliviousExploration.CorrectedThree

/-- Implement any formal multiplicity interface on exact-count views, without
adding state. The same common deterministic program is used by all robots. -/
def upgradeMultiplicity {n k : ℕ} {S : Type*} {d : Multiplicity}
    (alg : Algorithm (obliviousRingSystem n k d) S) :
    Algorithm (obliviousRingSystem n k .strong) S where
  init := alg.init
  initLight := alg.initLight
  compute := fun s v => alg.compute s (fun x => multiplicityReading d (v x))

/-- Every transition is preserved, including towers, arbitrary configurations,
activation subsets and frames. No safety assumption is used. -/
theorem upgradeMultiplicity_step {n k : ℕ} {S : Type*} {d : Multiplicity}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (active : Set (Fin k)) (adv : Fin k → Bool)
    (cfg : Configuration (obliviousRingSystem n k d) S) :
    step (obliviousRingSystem n k d) alg active adv cfg =
      step (obliviousRingSystem n k .strong) (upgradeMultiplicity alg) active adv cfg := rfl

/-- Initialization also agrees, for every start, whether or not it has a tower. -/
theorem upgradeMultiplicity_initial {n k : ℕ} {S : Type*} {d : Multiplicity}
    (alg : Algorithm (obliviousRingSystem n k d) S) (pos : Fin k → ZMod n) :
    initialConfiguration (obliviousRingSystem n k d) alg pos =
      initialConfiguration (obliviousRingSystem n k .strong) (upgradeMultiplicity alg) pos := rfl

/-- The whole strong execution is also an execution of the original program. -/
def originalExecution {n k : ℕ} {S : Type*} {d : Multiplicity}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (e : Execution (obliviousRingSystem n k .strong) (upgradeMultiplicity alg)) :
    Execution (obliviousRingSystem n k d) alg where
  conf := e.conf
  sched := e.sched
  adv := e.adv
  step_eq := e.step_eq

/-- Conversely every original round execution is a strong simulation run,
with identical configurations, schedule and frames. -/
def simulatedExecution {n k : ℕ} {S : Type*} {d : Multiplicity}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (e : Execution (obliviousRingSystem n k d) alg) :
    Execution (obliviousRingSystem n k .strong) (upgradeMultiplicity alg) where
  conf := e.conf
  sched := e.sched
  adv := e.adv
  step_eq := e.step_eq

/-- Both task goals, including collision and exchange safety, are unchanged. -/
theorem originalExecution_goal_iff {n k : ℕ} {S : Type*} {d : Multiplicity}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (e : Execution (obliviousRingSystem n k .strong) (upgradeMultiplicity alg))
    (kind : SourceOperational.SourceGoal) :
    SourceOperational.RoundGoal kind (originalExecution alg e) ↔
      SourceOperational.RoundGoal kind e := Iff.rfl

/-- Correctness transfers from the weaker interface to its strong simulation;
therefore a strong impossibility applies to every formal mode. -/
theorem repaired_upgrade {n k : ℕ} {S : Type*} {d : Multiplicity}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (scheduler : RoundSchedule (Fin k) → Prop) (kind : SourceOperational.SourceGoal)
    (h : RingSafetyAdapter.RepairedAlgorithmRoundTask scheduler kind alg) :
    RingSafetyAdapter.RepairedAlgorithmRoundTask scheduler kind (upgradeMultiplicity alg) := by
  apply (RingSafetyAdapter.repairedAlgorithmRoundTask_iff_source _ _ _).mpr
  have hs := (RingSafetyAdapter.repairedAlgorithmRoundTask_iff_source _ _ _).mp h
  intro pos hp e hi hsch
  exact hs pos hp (originalExecution alg e) hi hsch

/-- The threshold is for positive team sizes 1, 2 and 3 on one fixed ring;
private memory in the negative clauses is not restricted to finite types. -/
theorem fixed_ring_threshold {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n) :
    RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual
        (program.toAlgorithm n .strong) ∧
    (∀ (S : Type) (alg : Algorithm (obliviousRingSystem n 1 .strong) S),
      ¬ RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual alg) ∧
    (∀ (S : Type) (alg : Algorithm (obliviousRingSystem n 2 .strong) S),
      ¬ RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual alg) := by
  refine ⟨RepairedThreeWitness.correctedThree_repaired_strong hn hdiv, ?_, ?_⟩
  · intro S alg
    apply RingSafetyAdapter.repaired_periodic_impossible_ssync
      (n := n) (k := 1) ?_ alg
    exact ⟨by omega, by omega, one_dvd n, by omega⟩
  · intro S alg
    apply RingSafetyAdapter.repaired_even_team_impossible_ssync
      (n := n) (k := 2) (by omega) (by omega) ?_ (by omega) alg
    exact ⟨1, by decide⟩

/-- All formal multiplicity modes, using the existing strong negative clauses
and the existing mode-parametric positive witness. -/
theorem fixed_ring_threshold_all {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n)
    (d : Multiplicity) :
    RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual
        (program.toAlgorithm n d) ∧
    (∀ (S : Type) (alg : Algorithm (obliviousRingSystem n 1 d) S),
      ¬ RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual alg) ∧
    (∀ (S : Type) (alg : Algorithm (obliviousRingSystem n 2 d) S),
      ¬ RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual alg) := by
  refine ⟨RepairedThreeWitness.correctedThree_repaired hn hdiv d, ?_, ?_⟩
  · intro S alg h
    exact (fixed_ring_threshold hn hdiv).2.1 S (upgradeMultiplicity alg)
      (repaired_upgrade alg IsSSync .exclusivePerpetual h)
  · intro S alg h
    exact (fixed_ring_threshold hn hdiv).2.2 S (upgradeMultiplicity alg)
      (repaired_upgrade alg IsSSync .exclusivePerpetual h)

/-- On each ring in the threshold range, the universal solver has an actual
initialized, fault-free, fair all-active execution from an injective start. -/
theorem nonvacuous {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n) (d : Multiplicity) :
    RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual
        (program.toAlgorithm n d) ∧
    ∃ pos : Fin 3 → ZMod n, Function.Injective pos ∧
      ∃ e : RelaxedExecution (obliviousRingSystem n 3 d) (program.toAlgorithm n d),
        e.conf 0 = initialConfiguration (obliviousRingSystem n 3 d)
          (program.toAlgorithm n d) pos ∧
        NoFaults e ∧ IsSSync e.sched ∧
        RingSafetyAdapter.RepairedGoal .exclusivePerpetual e :=
  RepairedThreeWitness.nonvacuous hn hdiv d

/-- At size ten the positive component is accompanied by an actual tower-free
start and initialized fault-free fair execution, via the existing witness. -/
theorem ten_nonvacuous (d : Multiplicity) :
    RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual
        (program.toAlgorithm 10 d) ∧
    ∃ pos : Fin 3 → ZMod 10, Function.Injective pos ∧
      ∃ e : RelaxedExecution (obliviousRingSystem 10 3 d) (program.toAlgorithm 10 d),
        e.conf 0 = initialConfiguration (obliviousRingSystem 10 3 d)
          (program.toAlgorithm 10 d) pos ∧
        NoFaults e ∧ IsSSync e.sched ∧
        RingSafetyAdapter.RepairedGoal .exclusivePerpetual e :=
  RepairedThreeWitness.ten_nonvacuous d

end MobilityMatters.Survey.ObliviousExploration.RepairedRingThreshold
