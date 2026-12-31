module

public import MobilityMatters.Assemble.Matter.Amoebot.Base

@[expose] public section

/-!
# Programmable matter: the goal of a family

The goal of an amoebot family: the family's task on an execution of the amoebot system, the same
task with its success witness fixed at a step (for the measured time), and the **input** condition
on the instances (what the family's sources need of an instance: a finite connected target of the
right size for shape formation, a factor `α > 1` for compression and separation, …).  One file per
family under `Goal/`, which imports this one and the family's own goal (`Survey/<Family>/Goal.lean`).

Part of the split of the programmable-matter engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`).
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter

/-- What the amoebot engine reads of the goal of a family. -/
structure Meaning where
  /-- the family's task, on an execution of the program on the instance -/
  task : ∀ {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance),
    Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n) → Prop
  /-- the family's task with its success witness fixed at the given step -/
  taskAt : ∀ {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance),
    Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n) → ℕ → Prop
  /-- the input condition of the family on an instance -/
  input : MatterInstance → Prop

end MobilityMatters.Assemble.Matter.Assumptions.Goal
