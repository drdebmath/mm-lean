module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity

@[expose] public section

/-!
# Multiplicity `none`

No multiplicity detection.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--multiplicity--none.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Multiplicity `none`**. -/
def meaning : Meaning where
  level := .none

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
