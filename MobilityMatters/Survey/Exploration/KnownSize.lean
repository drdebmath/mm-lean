module

public import MobilityMatters.Assemble.GraphAgents.MemoryFacts
public import MobilityMatters.Survey.Exploration.KnownMemoryBridge
public import MobilityMatters.Survey.Exploration.KnownCycleWitness
public import MobilityMatters.Survey.Exploration.KnownGraphWitness
public import MobilityMatters.Survey.Exploration.Models.Assumptions.KnownN

@[expose] public section

/-!
# The known-size memory question in its generated model

The lower bound and its admission witnesses are in `KnownMemoryBridge`. This file adds
nondegeneracy checks in exactly the same generated model: an actual counter program solves
each cycle of at least three nodes under every fair admitted execution, with logarithmic
working memory; zero-working-memory programs are also admitted on these instances.
`KnownGraphWitness` supplies a family solving every admitted graph, so the universal
lower-bound premise is inhabited. The finite universal-word construction has unrestricted
finite memory and does not discharge Reingold's upper bound.
This file then applies the lower bound to the generated survey obligation.
-/

namespace MobilityMatters.Survey.Exploration.KnownSize

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.StopImpossible
open MobilityMatters.Survey.Exploration.KnownCycleWitness

/-- The cycle counter program, packaged for the composed knowledge-bearing base model.
The composed base and memory readings are definitionally equal to the legacy ones at these axes. -/
noncomputable def cycleKnownBase (m : ℕ) : (Compose.compose axes_known_n familyGoal false parts_known_n).Algo :=
  ⟨cycleAlgorithm m, fun _ => cycleProgram_silent m⟩

/-- The same program may be used at any supplied bound, with a fixed one-agent team. -/
noncomputable def cycleKnownFamily (m : ℕ) : model_known_n.Algo :=
  BoundedFamily.constant (Compose.compose axes_known_n familyGoal false parts_known_n) (cycleKnownBase m)

/-- A nondegenerate admitted instance solved in the actual known-size model.
The execution quantifier includes arbitrary inactive rounds subject to fairness. -/
theorem admitted_cycle_solved (m : ℕ) :
    model_known_n.admits (cycleKnownFamily m) (cycInst m 1 le_rfl, m + 3) ∧
      model_known_n.Solves (cycleKnownFamily m) (cycInst m 1 le_rfl, m + 3) := by
  constructor
  · change m + 3 ≤ m + 3 ∧ 1 = (cycleProgram m).agents ∧
      parts_known_n.instanceOk axes_known_n (cycInst m 1 le_rfl)
    exact ⟨le_rfl, rfl, cycInst_ok m 1 le_rfl⟩
  · exact cycleAlgorithm_solves_stop_instance m

/-- The actual counter witness uses logarithmic counted working memory. -/
theorem cycle_counter_bits (m : ℕ) :
    model_known_n.bits (cycleKnownFamily m) (cycInst m 1 le_rfl, m + 3) =
      Nat.clog 2 (m + 3) := by
  change Common.bits (S := Fin (m + 3)) + Common.bits (S := Fin 1) +
    parts_known_n.registerBits axes_known_n (cycInst m 1 le_rfl) (cycleProgram m) = _
  rw [parts_known_n.registerBits_of_not_usesReg axes_known_n (cycInst m 1 le_rfl)
    (cycleProgram m) rfl]
  simp [Common.bits_fin]

/-- A zero-memory algorithm family, included to verify that smaller values exist. -/
noncomputable def zeroMemoryFamily : model_known_n.Algo :=
  BoundedFamily.constant (Compose.compose axes_known_n familyGoal false parts_known_n)
    ⟨idleAlgorithm 1 le_rfl, fun _ => idleProgram_silent 1 le_rfl⟩

/-- Zero-working-memory programs are admitted on the same nontrivial witness cycles. -/
theorem zero_memory_admitted (m : ℕ) :
    model_known_n.admits zeroMemoryFamily (cycInst m 1 le_rfl, m + 3) ∧
      model_known_n.bits zeroMemoryFamily (cycInst m 1 le_rfl, m + 3) = 0 := by
  constructor
  · change m + 3 ≤ m + 3 ∧ 1 = 1 ∧ parts_known_n.instanceOk axes_known_n (cycInst m 1 le_rfl)
    exact ⟨le_rfl, rfl, cycInst_ok m 1 le_rfl⟩
  · change Common.bits (S := Fin 1) + Common.bits (S := Fin 1) +
      parts_known_n.registerBits axes_known_n (cycInst m 1 le_rfl) (idleProgram 1 le_rfl) = 0
    rw [parts_known_n.registerBits_of_not_usesReg axes_known_n (cycInst m 1 le_rfl)
      (idleProgram 1 le_rfl) rfl]
    simp [Common.bits_fin]

/-- Both requirements for a nonvacuous lower bound hold in the generated model:
some family solves every admitted graph, and smaller memory values are admitted. -/
theorem known_n_nonvacuous :
    (∃ f : model_known_n.Algo,
      ∀ w, model_known_n.admits f w → model_known_n.Solves f w) ∧
    (∀ m, ∃ f : model_known_n.Algo,
      model_known_n.admits f (cycInst m 1 le_rfl, m + 3) ∧
      model_known_n.bits f (cycInst m 1 le_rfl, m + 3) = 0) :=
  ⟨KnownGraphWitness.exists_solving_family, fun m => ⟨zeroMemoryFamily, zero_memory_admitted m⟩⟩

/-- The generated question is a proved logarithmic memory lower bound, with admitted
arbitrarily large witness cycles. It is no longer a placeholder proposition. -/
theorem known_n_memory_question :
    Claims.exploration.open_known_n_exploration_0 model_known_n model_known_n_assumptions :=
  KnownMemoryBridge.known_n_needsOmega_bits

end MobilityMatters.Survey.Exploration.KnownSize
