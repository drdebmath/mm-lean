module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory

@[expose] public section

/-!
# Memory `oblivious`

Oblivious robots: no light, no state; no colour is scored.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--memory--oblivious.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Memory `oblivious`**. -/
def meaning : Meaning where
  access := .none
  state := Unit
  colours := fun _ => 0

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
