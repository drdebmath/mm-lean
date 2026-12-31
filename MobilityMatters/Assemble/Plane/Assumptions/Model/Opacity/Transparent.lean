module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity

@[expose] public section

/-!
# Opacity `transparent`

Transparent robots: the *Look* sees every robot in reach.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--opacity--transparent.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Opacity `transparent`**. -/
def meaning : Meaning where
  isOpaque := false
  sees := fun c i j => SeesTransparent c i j

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
