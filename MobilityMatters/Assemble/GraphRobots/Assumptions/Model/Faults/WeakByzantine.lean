module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults

@[expose] public section

/-!
# The robots on graphs: the faults `weak-byzantine`

The value `weak-byzantine`: at most `f` robots behave arbitrarily (the robots are anonymous, so there is no
identifier to forge).

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.WeakByzantine

open MobilityMatters.Common

/-- **The faults `weak-byzantine`**. -/
def meaning : Faults.Meaning where
  noFaults _ := True
  crash _ {_} {_} {_} {_} _ := True
  weak f {_} {_} {_} {_} e := Byzantine f e
  strong _ {_} {_} {_} {_} _ := True

/-- The four clauses of the faults `weak-byzantine` say `Byzantine f e`. -/
theorem clauses_iff {ι : Type} {sys : System ι} {S : Type} {alg : Algorithm sys S}
    (f : ℕ) (e : RelaxedExecution sys alg) :
    (meaning.noFaults e ∧ meaning.crash f e ∧ meaning.weak f e ∧ meaning.strong f e) ↔
      Byzantine f e :=
  ⟨fun h => h.2.2.1, fun h => ⟨trivial, trivial, h, trivial⟩⟩

/-- The faults `weak-byzantine` admit the fault-free executions. -/
theorem admitsFaultFree : meaning.AdmitsFaultFree :=
  fun f _ _ _ _ e => ⟨trivial, trivial, (e.faultsOk f).2.2, trivial⟩

end MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.WeakByzantine
