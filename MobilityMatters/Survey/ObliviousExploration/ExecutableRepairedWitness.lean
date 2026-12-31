module

public import MobilityMatters.Survey.ObliviousExploration.RepairedScopedModel
public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecutable

@[expose] public section

/-! The explicitly computable program is the canonical corrected program, so
its repaired fair-SSYNC properties follow by equality, not a new algorithm proof.
The resource fields of the scoped model are placeholders; this export asserts no
space or time bound, native binary execution, ASYNC, or paper-model fidelity. -/

namespace MobilityMatters.Survey.ObliviousExploration.ExecutableRepairedWitness

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

/-- One explicit program, independent of multiplicity, solves every admitted
world of the uniform nondivisible scope. -/
theorem executable_uniform :
    let p := MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecutable.program
    p.robots = 3 ∧ ∀ d : Multiplicity,
      (RepairedScopedModel.nondivisibleScope d 3).inhabitedFor p ∧
      ∀ w, (RepairedScopedModel.nondivisibleScope d 3).admitted p w →
        (RepairedScopedModel.model d).Solves p w := by
  dsimp only
  rw [MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecutable.program_eq]
  refine ⟨rfl, fun d => ⟨?_, ?_⟩⟩
  · exact ⟨⟨10, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide⟩
  · intro w hw
    apply (RepairedScopedModel.model_solves_iff_repaired d _ w).mpr
    exact RepairedThreeWitness.correctedThree_repaired hw.2.1 hw.2.2 d

/-- Every ring in the scope also has an actual initialized, fault-free, fair
successful execution of the executable program. -/
theorem executable_nonvacuous {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n)
    (d : Multiplicity) :
    ∃ pos : Fin 3 → ZMod n, Function.Injective pos ∧
      ∃ e : RelaxedExecution (obliviousRingSystem n 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecutable.program.toAlgorithm n d),
        e.conf 0 = initialConfiguration (obliviousRingSystem n 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecutable.program.toAlgorithm n d) pos ∧
        NoFaults e ∧ IsSSync e.sched ∧
        RingSafetyAdapter.RepairedGoal .exclusivePerpetual e := by
  have hc : MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecutable.compute =
      MobilityMatters.Variants.ObliviousExploration.CorrectedThree.compute :=
    funext fun n => funext fun v =>
      MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecutable.compute_eq n v
  have halg :
      (MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecutable.program.toAlgorithm n d :
        Algorithm (obliviousRingSystem n 3 d) Unit) =
      MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm n d := by
    unfold ObliviousRingProgram.toAlgorithm
      MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecutable.program
      MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program
    simp only [hc]
  rw [halg]
  exact (RepairedThreeWitness.nonvacuous hn hdiv d).2

#print axioms executable_uniform
#print axioms executable_nonvacuous

end MobilityMatters.Survey.ObliviousExploration.ExecutableRepairedWitness
