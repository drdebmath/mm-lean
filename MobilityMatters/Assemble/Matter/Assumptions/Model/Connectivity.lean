module

public import MobilityMatters.Assemble.Matter.Amoebot.Base

@[expose] public section

/-!
# Programmable matter: the axis `connectivity`

The axis `connectivity` of the model `programmable-matter` (survey ids `connected`,
`may-disconnect`): whether the system must stay connected.  Its meaning is a correctness
condition on the occupied nodes of a run (with the program's declared endpoint).

Part of the split of the programmable-matter engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`): the **axis** file defines what the engine
reads of the axis (the structure `Meaning`) and the properties of meanings that generic lemmas
use; each **value** has its own file, which imports this one.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- What the engine reads of the connectivity: the condition on the occupied nodes of a run. -/
structure Meaning where
  /-- the runs the axis accepts, given the program's endpoint -/
  holds : ℕ → (ℕ → Set Node) → Prop

/-- A system that **stays connected** meets the condition.  Both values have it. -/
def Meaning.OfStays (M : Meaning) : Prop := ∀ T S, StaysConnected S → M.holds T S

end MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity
