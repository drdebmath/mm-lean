module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory

@[expose] public section

/-!
# Memory `lights`

Luminous robots: a robot sees every light.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--memory--lights.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Memory `lights`**. -/
def meaning : Meaning where
  access := .both
  state := ℕ → Bool
  colours := fun c => c

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
