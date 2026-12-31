module

public import MobilityMatters.Survey.ObliviousExploration.BatchRoundBridge
public import MobilityMatters.Survey.ObliviousExploration.RingSafetyAdapter
public import MobilityMatters.Survey.ObliviousExploration.RingExclusiveViews
public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeSource

@[expose] public section

/-! The repaired fair-SSYNC task is derived from the existing strong-mode batch
contract, then transferred one way across native exclusive views. The concrete
witness exhibits an initialized fault-free fair execution. This is not an
independent algorithm or an ASYNC or source-model equivalence claim. -/

namespace MobilityMatters.Survey.ObliviousExploration.RepairedThreeWitness

open Classical MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Variants.ObliviousExploration.CorrectedThree

/-- Strong-mode core, exported from the existing batch theorem; not a separate
algorithm or independent result. -/
theorem correctedThree_repaired_strong {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n) :
    RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual
      (program.toAlgorithm n .strong) :=
  (RingSafetyAdapter.repairedAlgorithmRoundTask_iff_source _ _ _).mpr
    (RingAsyncBatches.task_implies_fair_ssync (correctedThree_sourceTask hn hdiv .strong))

/-- All tower-free starts and all initialized fault-free fair SSYNC runs. -/
theorem correctedThree_repaired {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n)
    (d : Multiplicity) :
    RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual
      (program.toAlgorithm n d) := by
  let w : ObliviousRingInstance := ⟨n, Nat.le_trans (by decide : 3 ≤ 10) hn⟩
  apply (RingSafetyAdapter.repairedAlgorithmRoundTask_iff_source _ _ _).mpr
  apply RingExclusiveViews.sourceRoundTask_of_strong program w d IsSSync
  exact (RingSafetyAdapter.repairedAlgorithmRoundTask_iff_source _ _ _).mp
    (correctedThree_repaired_strong hn hdiv)

/-- The first three nodes form a tower-free start on every sufficiently large ring. -/
def start (n : ℕ) (i : Fin 3) : ZMod n := (i.val : ZMod n)

theorem start_injective {n : ℕ} (hn : 10 ≤ n) : Function.Injective (start n) := by
  intro i j h
  apply Fin.ext
  have hm := (ZMod.natCast_eq_natCast_iff' i.val j.val n).mp h
  simpa only [Nat.mod_eq_of_lt (show i.val < n by omega),
    Nat.mod_eq_of_lt (show j.val < n by omega)] using hm

/-- The genuine execution obtained by activating every robot in every round. -/
noncomputable def execution (n : ℕ) (d : Multiplicity) :
    Execution (obliviousRingSystem n 3 d) (program.toAlgorithm n d) where
  conf := Nat.rec (initialConfiguration (obliviousRingSystem n 3 d)
    (program.toAlgorithm n d) (start n))
    (fun _ c => step (obliviousRingSystem n 3 d) (program.toAlgorithm n d)
      Set.univ (fun _ => false) c)
  sched := fun _ => Set.univ
  adv := fun _ _ => false
  step_eq := fun _ => rfl

/-- The solver is universal; the second conjunct supplies one admissible run. -/
theorem nonvacuous {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n) (d : Multiplicity) :
    RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual
        (program.toAlgorithm n d) ∧
    ∃ pos : Fin 3 → ZMod n, Function.Injective pos ∧
      ∃ e : RelaxedExecution (obliviousRingSystem n 3 d) (program.toAlgorithm n d),
        e.conf 0 = initialConfiguration (obliviousRingSystem n 3 d)
          (program.toAlgorithm n d) pos ∧
        NoFaults e ∧ IsSSync e.sched ∧
        RingSafetyAdapter.RepairedGoal .exclusivePerpetual e := by
  have ht := correctedThree_repaired hn hdiv d
  letI : Nonempty (Fin program.robots) := ⟨⟨0, by decide⟩⟩
  refine ⟨ht, start n, start_injective hn, (execution n d).toRelaxed, rfl,
    (execution n d).noFaults, ?_, ?_⟩
  · exact IsFSync.isSSync (fun _ => rfl)
  · apply ht (start n) (start_injective hn) (execution n d).toRelaxed rfl
      (execution n d).noFaults
    exact IsFSync.isSSync (fun _ => rfl)

/-- Three distinct nodes on the ten-node ring. -/
def start10 (i : Fin 3) : ZMod 10 := (i.val : ZMod 10)

theorem start10_injective : Function.Injective start10 := by
  unfold Function.Injective start10
  decide

/-- A concrete all-active run with constant local frames. -/
noncomputable def execution10 (d : Multiplicity) :
    Execution (obliviousRingSystem 10 3 d) (program.toAlgorithm 10 d) where
  conf := Nat.rec (initialConfiguration (obliviousRingSystem 10 3 d)
    (program.toAlgorithm 10 d) start10)
    (fun _ c => step (obliviousRingSystem 10 3 d) (program.toAlgorithm 10 d)
      Set.univ (fun _ => false) c)
  sched := fun _ => Set.univ
  adv := fun _ _ => false
  step_eq := fun _ => rfl

/-- At size ten, both the task and a genuine fair initialized execution exist. -/
theorem ten_nonvacuous (d : Multiplicity) :
    RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual
        (program.toAlgorithm 10 d) ∧
    ∃ pos : Fin 3 → ZMod 10, Function.Injective pos ∧
      ∃ e : RelaxedExecution (obliviousRingSystem 10 3 d) (program.toAlgorithm 10 d),
        e.conf 0 = initialConfiguration (obliviousRingSystem 10 3 d)
          (program.toAlgorithm 10 d) pos ∧
        NoFaults e ∧ IsSSync e.sched ∧
        RingSafetyAdapter.RepairedGoal .exclusivePerpetual e := by
  have ht := correctedThree_repaired (n := 10) (by decide) (by decide) d
  letI : Nonempty (Fin program.robots) := ⟨⟨0, by decide⟩⟩
  refine ⟨ht, start10, start10_injective, (execution10 d).toRelaxed, rfl,
    (execution10 d).noFaults, ?_, ?_⟩
  · exact IsFSync.isSSync (fun _ => rfl)
  · apply ht start10 start10_injective (execution10 d).toRelaxed rfl
      (execution10 d).noFaults
    exact IsFSync.isSSync (fun _ => rfl)

end MobilityMatters.Survey.ObliviousExploration.RepairedThreeWitness
