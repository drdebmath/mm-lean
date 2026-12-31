module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity

@[expose] public section

/-!
# Opacity `opaque`

Opaque robots: a robot hides the robots behind it.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--opacity--opaque.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Opacity `opaque`**. -/
def meaning : Meaning where
  isOpaque := true
  sees := fun c i j => SeesOpaque c i j

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
