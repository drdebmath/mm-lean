module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# The multiplicity axis of the model `mobile-robots-in-the-plane`

The **meaning** of a multiplicity detection: the level of the snapshot (a type-level reading of the core: the view of a program).

The value files are `Multiplicity/{None,Weak,Strong}.lean`.  Part of the split of the plane engine by assumption
(13 Nov 2026).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the level of the snapshot -/
  level : Common.Multiplicity

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity
