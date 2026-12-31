module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames

@[expose] public section

/-!
# Frames `one-axis`

One-axis agreement: the stabiliser of the North direction.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--frames--one-axis.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Frames `one-axis`**. -/
def meaning : Meaning where
  group := Common.Plane.oneAxis

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
