module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames

@[expose] public section

/-!
# Frames `compass`

Common compass: the frames differ by translation and scale only.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--frames--compass.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Frames `compass`**. -/
def meaning : Meaning where
  group := Common.Plane.compass

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass
