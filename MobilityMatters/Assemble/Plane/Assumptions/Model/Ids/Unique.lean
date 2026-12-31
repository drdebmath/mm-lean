module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids

@[expose] public section

/-!
# Ids `unique`

Unique identifiers.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--ids--unique.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Unique

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Ids `unique`**. -/
def meaning : Meaning where
  holds := fun alg => UniqueRobotIds alg

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Unique
