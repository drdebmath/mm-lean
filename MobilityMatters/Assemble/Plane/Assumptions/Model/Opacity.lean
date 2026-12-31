module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# The opacity axis of the model `mobile-robots-in-the-plane`

The **meaning** of an opacity: whether the *Look* cuts the view by the sight of the body (a type-level reading of the core's system), and the sight relation of the atlas.

The value files are `Opacity/{Transparent,Opaque}.lean`.  Part of the split of the plane engine by assumption
(13 Nov 2026).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the *Look* is the opaque one -/
  isOpaque : Bool
  /-- the sight relation of the atlas (`PlaneOpacity.holds`) -/
  sees : ∀ {n : ℕ}, Config n → Fin n → Fin n → Prop

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity
