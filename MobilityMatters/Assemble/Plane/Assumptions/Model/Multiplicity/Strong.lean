module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity

@[expose] public section

/-!
# Multiplicity `strong`

Strong multiplicity detection.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--multiplicity--strong.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Multiplicity `strong`**. -/
def meaning : Meaning where
  level := .strong

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong
