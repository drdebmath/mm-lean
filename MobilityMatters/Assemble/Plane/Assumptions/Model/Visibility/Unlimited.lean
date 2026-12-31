module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility

@[expose] public section

/-!
# Visibility `unlimited`

Unlimited visibility; every start is connected.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--visibility--unlimited.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Visibility `unlimited`**. -/
def meaning : Meaning where
  visibility := .unlimited
  connected := fun _ => True

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
