module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# The body axis of the model `mobile-robots-in-the-plane`

The **meaning** of a body: the condition the initial configuration satisfies, and the sight relation of an opaque *Look* (read by the core's system through `PlaneBody.sight`; it is a type-level reading, recorded here and checked against the core in `SplitCheck`).

The value files are `Body/{Point,Fat}.lean`.  Part of the split of the plane engine by assumption
(13 Nov 2026).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Body

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the condition the initial configuration satisfies -/
  holds : ∀ {n : ℕ}, Config n → Prop
  /-- the sight relation of an opaque *Look* -/
  sight : ∀ {n : ℕ}, Config n → Fin n → Fin n → Prop

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Body
