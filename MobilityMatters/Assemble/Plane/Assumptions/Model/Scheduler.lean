module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.EventCore

@[expose] public section

/-!
# The scheduler axis of the model `mobile-robots-in-the-plane`

The **meaning** of a scheduler: the constraint on a round run, and the **event guard**: whether the variant's runs are the event runs of `Assemble/PlaneEventModel.lean` (together with the routing field `atomicAsync = false`).  The guard is kept in the old engine's form (`PlaneScheduler.<v> = .async`, a decidable proposition) so that the composed models are definitionally the old ones; its plain reading is the lemma `eventGuard_iff` of each value file.

The value files are `Scheduler/{Fsync,Ssync,Sequential,Async,KAsync}.lean`.  The optional
**event-run constraint** `eventRun` (hub task 368) is conjoined to the event admission
(`Compose.Parts.eventAdmitted`) when it is `some`; only `KAsync` sets it.  Part of the split of the plane engine by assumption
(13 Nov 2026).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the constraint on a round run -/
  round : ∀ {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}, PlaneRun axes alg → Prop
  /-- the event guard (old form) -/
  eventGuard : Prop
  /-- the guard is decided -/
  eventDec : Decidable eventGuard
  /-- an optional constraint on an event run and its crash data (k-ASYNC, hub task 368); `none`
  (the default, and the value of every scheduler but `kAsync`): no constraint, and the event
  admission is `Compose.Parts.eventAdmittedCore` itself, definitionally -/
  eventRun : Option (∀ {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg), PlaneEventCrash r → Prop) := none

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler
