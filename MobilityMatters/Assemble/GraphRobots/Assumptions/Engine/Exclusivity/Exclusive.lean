module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity

@[expose] public section

/-!
# The robots on graphs: exclusivity `exclusive`

The value `exclusive`: no two robots ever stand on the same node ([Blin2010Exclusive]).

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Exclusive

open MobilityMatters.Common

/-- **Exclusive**. -/
def meaning : Exclusivity.Meaning where
  clause {ι} {_} {_} {_} e := ∀ (t : ℕ) (i j : ι), i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1

/-- The exclusive runs are the ones in which no two robots share a node. -/
theorem clause_iff {ι : Type} {sys : System ι} {S : Type} {alg : Algorithm sys S}
    (e : RelaxedExecution sys alg) : meaning.clause e ↔
      ∀ (t : ℕ) (i j : ι), i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1 :=
  Iff.rfl

/-- Exclusivity allows the runs of a single robot: no two robots exist to share a node. -/
theorem admitsSolo : meaning.AdmitsSolo :=
  fun _ _ i j hij => absurd (Subsingleton.elim i j) hij

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Exclusive
