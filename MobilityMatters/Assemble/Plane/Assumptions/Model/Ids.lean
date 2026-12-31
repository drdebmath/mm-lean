module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# The ids axis of the model `mobile-robots-in-the-plane`

The **meaning** of the identifiers: the condition on the programs of the robots (`PlaneIds.holds`).  The axis is **not assembled**: the engine runs one program for all the robots, so the model is the anonymous one whatever the value; the meaning is recorded, and read by no model.

The value files are `Ids/{Anonymous,Homonymous,Unique}.lean`.  Part of the split of the plane engine by assumption
(13 Nov 2026).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Ids

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the condition on the programs of the robots -/
  holds : ∀ {n : ℕ} {Alg : Type}, (Fin n → Alg) → Prop

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Ids
