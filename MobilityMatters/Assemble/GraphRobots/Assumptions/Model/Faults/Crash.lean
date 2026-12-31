module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults

@[expose] public section

/-!
# The robots on graphs: the faults `crash`

The value `crash`: at most `f` robots crash; a crashed robot stops for good and stays visible
([Ooshita2024Crash]).

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.Crash

open MobilityMatters.Common

/-- **The faults `crash`**. -/
def meaning : Faults.Meaning where
  noFaults _ := True
  crash f {_} {_} {_} {_} e := CrashFaults f e
  weak _ {_} {_} {_} {_} _ := True
  strong _ {_} {_} {_} {_} _ := True

/-- The four clauses of the faults `crash` say `CrashFaults f e`. -/
theorem clauses_iff {ι : Type} {sys : System ι} {S : Type} {alg : Algorithm sys S}
    (f : ℕ) (e : RelaxedExecution sys alg) :
    (meaning.noFaults e ∧ meaning.crash f e ∧ meaning.weak f e ∧ meaning.strong f e) ↔
      CrashFaults f e :=
  ⟨fun h => h.2.1, fun h => ⟨trivial, h, trivial, trivial⟩⟩

/-- The faults `crash` admit the fault-free executions. -/
theorem admitsFaultFree : meaning.AdmitsFaultFree :=
  fun f _ _ _ _ e => ⟨trivial, (e.faultsOk f).2.1, trivial, trivial⟩

end MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.Crash
