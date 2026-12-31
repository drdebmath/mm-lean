module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement

@[expose] public section

/-!
# Movement `non-rigid`

Non-rigid movement: a robot moves at least `δ` towards its destination.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--movement--non-rigid.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Movement `non-rigid`**. -/
def meaning (δ : ℝ) : Meaning where
  movement := .nonRigid δ

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
