module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.Base

@[expose] public section

/-!
# The robots on graphs: the ring with the papers' whole view, for every multiplicity detection

The system of the oblivious robots on a ring with the papers' view, **as a function of the value of
the multiplicity axis** (`multiplicityReading`, `obliviousRingSystem n k d`), the algorithm of a
program and its runs.  Moved verbatim from `Assemble/GraphRobots/Ring.lean` on 13 Nov 2026 (full
names unchanged; the old engine imports this file).

Why this file is over the value type of `Core` and not over one value file: the proofs of the
family `oblivious-exploration` genuinely **vary the multiplicity detection** -- the papers'
bridge reads the weak detection while the variants carry the strong one, and the round adapters
are stated for every detection `d` (some by `cases d`) -- so the parameter they need is the value,
not one value's meaning.  The composed assembler of the topology reads the multiplicity through
its meaning (`Topology/RingWholeView.lean`, `system n k read`), and
`Assemble/GraphRobots/SplitCheck.lean` proves `system n k (multiplicityReading d) =
obliviousRingSystem n k d` (`rfl`) and `Engine.Multiplicity.<V>.meaning.reading =
multiplicityReading .<v>` (`rfl`).

Part of the split of the graph-robot engine by assumption (`ownscratch/assumption-split-2/`).
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open AtlasAxis

/-- The **reading of a node**, under each value of the multiplicity axis, as a function
of the number `c` of robots on the node: `min c 1` (empty or not) without multiplicity
detection, `min c 2` (`0`, `1`, or `2` for a tower) with the **weak** detection of the
papers ([Flocchini2013Ring], §2.1: "`d_i ∈ {0, 1, 2}`"), and `c` itself with the strong
one. -/
def multiplicityReading : Multiplicity → ℕ → ℕ
  | .none => fun c => min c 1
  | .weak => fun c => min c 2
  | .strong => fun c => c

/-- The **system of the oblivious robots on a ring** of `n` nodes, with the multiplicity
detection `d`: the positions are the nodes of `ZMod n`, there is no light, the view is the
reading of the whole ring in the orientation the adversary chooses, and a move is one
step forward or backward in that orientation. -/
def obliviousRingSystem (n k : ℕ) (d : Multiplicity) : System (Fin k) where
  Pos := ZMod n
  Light := Unit
  Snap := RingView n
  Act := RingStep
  Adv := Fin k → Bool
  look := fun adv c i x =>
    multiplicityReading d (ringCount (fun j => (c j).1) ((c i).1 + ringSign n (adv i) * x))
  move := fun adv c i a =>
    match a with
    | .stay => (c i).1
    | .forward => (c i).1 + ringSign n (adv i)
    | .backward => (c i).1 - ringSign n (adv i)

/-- **The view has no orientation**: the view a robot gets in the other orientation is
the mirror image of its view, `x ↦ v (-x)` -- the two orientations give the papers' two
readings `δ⁺` and `δ⁻` ([Flocchini2013Ring], §2.1), and the adversary chooses which one
the program reads first. -/
theorem obliviousRingSystem_look_flip (n k : ℕ) (d : Multiplicity)
    (adv : Fin k → Bool) (c : Fin k → ZMod n × Unit) (i : Fin k) (x : ZMod n) :
    (obliviousRingSystem n k d).look (Function.update adv i (!adv i)) c i x =
      (obliviousRingSystem n k d).look adv c i (-x) := by
  simp only [obliviousRingSystem, Function.update_self, ringSign_not]
  congr 2
  ring

/-- **The papers' weak multiplicity**: under the weak detection every reading is `0`, `1`
or `2`. -/
theorem obliviousRingSystem_look_weak (n k : ℕ) (adv : Fin k → Bool)
    (c : Fin k → ZMod n × Unit) (i : Fin k) (x : ZMod n) :
    (obliviousRingSystem n k .weak).look adv c i x ≤ 2 := by
  simp only [obliviousRingSystem, multiplicityReading]
  exact min_le_right _ _

/-- The **algorithm** a program gives on a ring of `n` nodes: no state, no light, and the
action of the program. -/
def ObliviousRingProgram.toAlgorithm (p : ObliviousRingProgram) (n : ℕ) (d : Multiplicity) :
    Algorithm (obliviousRingSystem n p.robots d) Unit where
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), p.compute n v)

/-- A **run** of a program on a ring of `n` nodes (S1): a relaxed execution, in which only
the correct robots must follow the algorithm. -/
abbrev ObliviousRingProgram.Run (p : ObliviousRingProgram) (n : ℕ) (d : Multiplicity) :
    Type :=
  RelaxedExecution (obliviousRingSystem n p.robots d) (p.toAlgorithm n d)

end MobilityMatters.Assemble.GraphRobots
