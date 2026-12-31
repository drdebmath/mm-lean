module

public import MobilityMatters.Assemble.Matter.Amoebot.Base

@[expose] public section

/-!
# Programmable matter: the axis `shape`

The axis `shape` of the model `programmable-matter` (survey ids `holes`, `simply-connected`):
the shape the particles start in.  Its meaning is a condition on the occupied nodes of the
initial configuration.

Part of the split of the programmable-matter engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`): the **axis** file defines what the engine
reads of the axis (the structure `Meaning`) and the properties of meanings that generic lemmas
use; each **value** has its own file, which imports this one.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Shape

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- What the engine reads of the shape: the condition on the initial occupied nodes. -/
structure Meaning where
  /-- the initial shapes the axis allows -/
  holds : Set Node → Prop

/-- The allowed shapes are **connected**.  Both values have it. -/
def Meaning.Connected (M : Meaning) : Prop := ∀ S, M.holds S → ConnectedShape S

/-- **Every connected shape is allowed** (holes allowed).  The value `holes` has it. -/
def Meaning.OfConnected (M : Meaning) : Prop := ∀ S, ConnectedShape S → M.holds S

end MobilityMatters.Assemble.Matter.Assumptions.Model.Shape
