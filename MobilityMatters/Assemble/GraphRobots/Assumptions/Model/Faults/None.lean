module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults

@[expose] public section

/-!
# The robots on graphs: the faults `none`

The value `none`: no robot deviates from the algorithm.

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None

open MobilityMatters.Common

/-- **The faults `none`**. -/
def meaning : Faults.Meaning where
  noFaults e := NoFaults e
  crash _ {_} {_} {_} {_} _ := True
  weak _ {_} {_} {_} {_} _ := True
  strong _ {_} {_} {_} {_} _ := True

/-- The four clauses of the faults `none` say `NoFaults e`. -/
theorem clauses_iff {ι : Type} {sys : System ι} {S : Type} {alg : Algorithm sys S}
    (f : ℕ) (e : RelaxedExecution sys alg) :
    (meaning.noFaults e ∧ meaning.crash f e ∧ meaning.weak f e ∧ meaning.strong f e) ↔
      NoFaults e :=
  ⟨fun h => h.1, fun h => ⟨h, trivial, trivial, trivial⟩⟩

/-- The faults `none` admit the fault-free executions. -/
theorem admitsFaultFree : meaning.AdmitsFaultFree :=
  fun f _ _ _ _ e => ⟨(e.faultsOk f).1, trivial, trivial, trivial⟩

end MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
