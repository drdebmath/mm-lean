module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# The frames axis of the model `mobile-robots-in-the-plane`

The **meaning** of an agreement on the coordinates: the subgroup of the similarities the adversary's frames are taken from (`Common.FramesAllowed`).

The value files are `Frames/{None,Chirality,OneAxis,Compass}.lean`.  Part of the split of the plane engine by assumption
(13 Nov 2026).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Frames

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the group of the frames -/
  group : AxisValue Common.Plane.Similarity

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Frames
