module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility

@[expose] public section

/-!
# Visibility `limited`

Limited visibility of radius `V`; a start is connected when its visibility graph at radius `V` is (`Survey.Scattering.visibilityGraph`).

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--visibility--limited.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Visibility `limited`**. -/
def meaning (V : ℝ) : Meaning where
  visibility := .limited V
  connected := fun c => (Survey.Scattering.visibilityGraph V c).Connected

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited
