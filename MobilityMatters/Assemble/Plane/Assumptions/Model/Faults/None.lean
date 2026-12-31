module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults

@[expose] public section

/-!
# Faults `none`

No fault: the run is fault-free, the budget is `0`, a goal is read on every robot.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--faults--none.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Faults `none`**. -/
def meaning : Meaning where
  budget := fun _ _ => 0
  holds := fun _ e => NoFaults e
  ifNone := fun a _ => a
  correctly := fun _ _ plain => plain
  isCrash := (PlaneFaults.none = .crash)

/-- The plain reading of the crash guard. -/
theorem isCrash_iff : meaning.isCrash ↔ False := by
  simp [meaning]

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
