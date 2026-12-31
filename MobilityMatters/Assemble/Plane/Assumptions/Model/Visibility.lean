module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# The visibility axis of the model `mobile-robots-in-the-plane`

The **meaning** of a visibility: the radius of the *Look* (a type-level reading of the core's system) and the connectivity of a start at that radius (read by the gathering goal of the variants with a connected start).

The value files are `Visibility/{Unlimited,Limited}.lean`.  Part of the split of the plane engine by assumption
(13 Nov 2026).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the radius of the *Look* -/
  visibility : MobilityMatters.Plane.Visibility
  /-- a start is connected at the radius -/
  connected : ∀ {k : ℕ}, Config k → Prop

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility
