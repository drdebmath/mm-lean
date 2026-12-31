module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# The memory axis of the model `mobile-robots-in-the-plane`

The **meaning** of a memory model: the access of the *Look* to the lights (`LightConstraint`), the state type of a program (a type-level reading of the core, `planeState`) and the colour count the model scores (`0` for oblivious robots).

The value files are `Memory/{Oblivious,Fsta,Fcom,Lights}.lean`.  Part of the split of the plane engine by assumption
(13 Nov 2026).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Memory

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- what the *Look* reads of the lights -/
  access : LightAccess
  /-- the state a robot carries (the core's `planeState`) -/
  state : Type
  /-- the number of colours scored, from the program's number of colours -/
  colours : ℕ → ℕ

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Memory
