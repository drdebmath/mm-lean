module

public import MobilityMatters.Assemble.GraphRobots.Core

@[expose] public section

/-!
# The robots on graphs: the axis `goal`

The axis `goal` of the families `exploration-luminous` (`terminating`, `perpetual`, `both`)
and `oblivious-exploration` (`terminating`, `exclusive-perpetual`, `both`): what the robots
must achieve, read on a run.  The goal is the family's, so each family has its own value
files (`Goal/ExplorationLuminous/…`, `Goal/ObliviousExploration/…`); the number is the
crash budget of the variant, which the perpetual goal with crashes reads.

Part of the split of the graph-robot engine by assumption
(`ownscratch/assumption-split/design.md`): the **axis** file defines what the engine reads
of the axis (the structure `Meaning`), and imports the core only; each **value** has its
own file, which imports this one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal

open MobilityMatters.Common

/-- What the engine reads of the goal: the condition on a run, given the crash budget. -/
structure Meaning where
  /-- the runs that meet the goal, for the crash budget `f` -/
  run : ℕ → ∀ {ι : Type} {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type} {alg : Algorithm sys S},
    RelaxedExecution sys alg → Prop

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
