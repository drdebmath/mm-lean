module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler

@[expose] public section

/-!
# Scheduler `async`

ASYNC: a round run is the trace of a fair asynchronous execution (`PlaneAsync.holdsRun`; the atomic reading); the variant's runs are the event runs (the event guard).

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--scheduler--async.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Scheduler `async`**. -/
def meaning : Meaning where
  round := fun e => PlaneAsync.holdsRun e
  eventGuard := (PlaneScheduler.async = .async)
  eventDec := inferInstance

/-- The plain reading of the event guard. -/
theorem eventGuard_iff : meaning.eventGuard ↔ True := by
  simp [meaning]

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
