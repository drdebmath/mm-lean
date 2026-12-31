module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity

@[expose] public section

/-!
# The robots on graphs: exclusivity `towers`

The value `towers`: two robots may share a node (towers are allowed).

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers

open MobilityMatters.Common

/-- **Towers**. -/
def meaning : Exclusivity.Meaning where
  clause _ := True

/-- With towers allowed every run is allowed. -/
theorem clause_holds {ι : Type} {sys : System ι} {S : Type} {alg : Algorithm sys S}
    (e : RelaxedExecution sys alg) : meaning.clause e := trivial

/-- Towers allow the runs of a single robot. -/
theorem admitsSolo : meaning.AdmitsSolo := fun _ => trivial

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
