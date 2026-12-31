module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement

@[expose] public section

/-!
# Movement `rigid`

Rigid movement: a robot reaches its destination.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--movement--rigid.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Movement `rigid`**. -/
def meaning : Meaning where
  movement := .rigid

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
