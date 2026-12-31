module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body

@[expose] public section

/-!
# Body `point`

Point robots: no condition on the start; the opaque sight is `SeesOpaque`.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--body--point.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Body `point`**. -/
def meaning : Meaning where
  holds := fun c => PointConfig c
  sight := fun c i j => SeesOpaque c i j

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
