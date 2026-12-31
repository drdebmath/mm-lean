module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler

@[expose] public section

/-!
# Scheduler `ssync`

SSYNC: a nonempty set of robots is activated in every round (`IsSSync`).

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--scheduler--ssync.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Scheduler `ssync`**. -/
def meaning : Meaning where
  round := fun e => IsSSync e.sched
  eventGuard := (PlaneScheduler.ssync = .async)
  eventDec := inferInstance

/-- The plain reading of the event guard. -/
theorem eventGuard_iff : meaning.eventGuard ↔ False := by
  simp [meaning]

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
