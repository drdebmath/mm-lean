module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.MayDisconnect
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Free

@[expose] public section

/-!
# Programmable matter: inclusions between connectivities

The inclusions between the values of the axis (the old engine's section "The inclusions between
the values of the axes", restated over the meanings).  A separate file, so that a value file
imports no other value: nothing imports it but the root.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- A system that stays connected is connected at the two ends. -/
theorem connected_toMayDisconnect {T : ℕ} {S : ℕ → Set Node} (h : Connected.meaning.holds T S) :
    MayDisconnect.meaning.holds T S := h.connectedAtEnds T

theorem mayDisconnect_toFree {T : ℕ} {S : ℕ → Set Node} (_h : MayDisconnect.meaning.holds T S) :
    Free.meaning.holds T S := trivial

end MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity
