module

public import MobilityMatters.Assemble.GraphRobots.Core

@[expose] public section

/-!
# The robots on graphs: exclusivity

Whether two robots may stand on the same node (`towers`, `exclusive`).  Not an axis the
survey records per variant of these families: the generator sets it from the variant's
name (`GRAPHROBOT_OVERRIDES`: `ring-exclusive-perpetual`).

Part of the split of the graph-robot engine by assumption
(`ownscratch/assumption-split/design.md`): the **axis** file defines what the engine reads
of the axis (the structure `Meaning`), and imports the core only; each **value** has its
own file, which imports this one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity

open MobilityMatters.Common

/-- What the engine reads of the exclusivity: a condition on a run. -/
structure Meaning where
  /-- the runs the exclusivity allows -/
  clause : ∀ {ι : Type} {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type} {alg : Algorithm sys S},
    RelaxedExecution sys alg → Prop

/-- An exclusivity **admits the runs of a single robot** when it allows every run whose robots
are at most one (an index type with at most one element): one robot cannot share a node with
another.  Both values have it (`Towers.admitsSolo`, `Exclusive.admitsSolo`).  A lemma about a team
of at most one robot that held for every value of the old engine's exclusivity axis takes this
hypothesis instead of the value (stage 3 of the split, 13 Nov 2026). -/
def Meaning.AdmitsSolo (M : Meaning) : Prop :=
  ∀ {ι : Type} [Subsingleton ι] {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type}
    {alg : Algorithm sys S} (e : RelaxedExecution sys alg), M.clause e

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity
