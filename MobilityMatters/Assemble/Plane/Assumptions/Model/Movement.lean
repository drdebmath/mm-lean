module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# The movement axis of the model `mobile-robots-in-the-plane`

The **meaning** of a movement model: the movement of the plane's system (a type-level reading of the core's system).

The value files are `Movement/{Rigid,NonRigid}.lean`.  Part of the split of the plane engine by assumption
(13 Nov 2026).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Movement

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the movement of the system -/
  movement : MobilityMatters.Plane.Movement

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Movement
