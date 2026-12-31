module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm.Randomized

@[expose] public section

/-!
# Programmable matter: inclusions between algorithms

The inclusions between the values of the axis (the old engine's section "The inclusions between
the values of the axes", restated over the meanings).  A separate file, so that a value file
imports no other value: nothing imports it but the root.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm

open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter

/-- A deterministic rule is a randomized rule that ignores the coin. -/
def randomized_ofDeterministic {I O : Type} (f : Deterministic.meaning.rule I O) :
    Randomized.meaning.rule I O :=
  fun i _ => f i

end MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm
