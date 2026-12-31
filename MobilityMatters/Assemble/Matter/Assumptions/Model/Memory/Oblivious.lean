module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory

@[expose] public section

/-!
# Programmable matter: memory `oblivious`

The value `oblivious`: silent, state-blind particles (SILBOT): the action is a function of
the view alone, and the particle carries at most one state.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Oblivious**: at most one state, and the action does not read the state or the flags. -/
def meaning : Memory.Meaning where
  admissible {k} init compute :=
    k ≤ 1 ∧ ∀ v s m, (compute v s m).1 = (compute v init (fun _ => none)).1

/-- The rule of the value: `Matter.ObliviousRule`. -/
def rule (View Act Q : Type) [Fintype Q] : Type := ObliviousRule View Act

end MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious
