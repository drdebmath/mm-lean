module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults

@[expose] public section

/-!
# Faults `crash`

Crash faults: up to the budget (`crashBudget`) robots stop for ever; a goal on the correct robots is read for every crash witness of the run.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--faults--crash.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Faults `crash`**. -/
def meaning : Meaning where
  budget := crashBudget
  holds := fun b e => CrashFaults b e
  ifNone := fun _ b => b
  correctly := @fun axes k _ e Q _ => ∀ d : CrashData e,
    AtMostFaulty (crashBudget axes k) d.crashed → Q (correctRobots d.crashed)
  isCrash := (PlaneFaults.crash = .crash)

/-- The plain reading of the crash guard. -/
theorem isCrash_iff : meaning.isCrash ↔ True := by
  simp [meaning]

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash
