module

public import MobilityMatters.Assemble.GraphRobots.Core

@[expose] public section

/-!
# The robots on graphs: the axis `faults`

The axis `faults` of the model *mobile agents on graphs* (survey ids `none`, `crash`,
`weak-byzantine`, `strong-byzantine`), read with the crash budget `f` of the variant: which
robots may deviate from the algorithm, and how.  The engine reads four clauses, one per
kind of fault.

Part of the split of the graph-robot engine by assumption
(`ownscratch/assumption-split/design.md`): the **axis** file defines what the engine reads
of the axis (the structure `Meaning`), and imports the core only; each **value** has its
own file, which imports this one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults

open MobilityMatters.Common

/-- What the engine reads of the faults: four clauses on a run, the last three for the
budget `f`. -/
structure Meaning where
  /-- the clause of the fault-free runs -/
  noFaults : ∀ {ι : Type} {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type} {alg : Algorithm sys S},
    RelaxedExecution sys alg → Prop
  /-- the clause of the crashes -/
  crash : ℕ → ∀ {ι : Type} {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type} {alg : Algorithm sys S},
    RelaxedExecution sys alg → Prop
  /-- the clause of the weak Byzantine faults -/
  weak : ℕ → ∀ {ι : Type} {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type} {alg : Algorithm sys S},
    RelaxedExecution sys alg → Prop
  /-- the clause of the strong Byzantine faults -/
  strong : ℕ → ∀ {ι : Type} {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type} {alg : Algorithm sys S},
    RelaxedExecution sys alg → Prop

end MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults

/-! ## Two facts about every value of the faults axis

Moved verbatim from `Assemble/GraphRobots/Ring.lean` on 13 Nov 2026 (full names unchanged): the crash
data of a fault-free run, and the fact that a fault-free execution meets every fault model.  They
are stated over `Common`'s fault conditions and read no value file. -/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common

/-- The **crash data** of an execution in which no robot crashes: the empty
set of crashed robots.  The hypothesis says that the execution follows the
algorithm in every round, which is what the `correct` condition of a crash data
asks for. -/
def emptyCrashData {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : RelaxedExecution sys alg) (h : ∀ t i, e.FollowsStep t i) : CrashData e where
  crashed := ∅
  crashAt := fun _ => 0
  correct := fun t i _ => h t i
  crashes := by
    intro i hi
    exact absurd hi (by simp)

/-- **A fault-free execution meets every fault model of the axes**: no robot is faulty,
so the crash data and the set of the Byzantine robots are empty. -/
theorem _root_.MobilityMatters.Common.Execution.faultsOk {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (f : ℕ) :
    NoFaults e.toRelaxed ∧ CrashFaults f e.toRelaxed ∧ Byzantine f e.toRelaxed :=
  ⟨e.noFaults, ⟨emptyCrashData e.toRelaxed e.noFaults, AtMostFaulty.empty f⟩,
    ⟨∅, AtMostFaulty.empty f, fun t i _ => e.noFaults t i⟩⟩

end MobilityMatters.Assemble.GraphRobots

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults

open MobilityMatters.Common

/-- A faults meaning **admits the fault-free executions** when an execution that follows the
algorithm in every round meets its four clauses, for every budget.  Every value has it
(`None/Crash/WeakByzantine/StrongByzantine.admitsFaultFree`, from `Execution.faultsOk`).  A lemma
that held for every value of the old engine's faults axis because it only looked at fault-free
executions takes this hypothesis instead of the value (stage 3 of the split, 13 Nov 2026). -/
def Meaning.AdmitsFaultFree (M : Meaning) : Prop :=
  ∀ (f : ℕ) {ι : Type} {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type} {alg : Algorithm sys S}
    (e : Execution sys alg),
    M.noFaults e.toRelaxed ∧ M.crash f e.toRelaxed ∧ M.weak f e.toRelaxed ∧ M.strong f e.toRelaxed

end MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults
