module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.MobilityFault

@[expose] public section

/-!
# The mobility-fault event branch of the plane models (hub task 350, coordinator 2b of 11 Dec 2026)

The value `mobility` of the faults axis (`PlaneFaults.mobility`, `Assumptions/Model/Faults/Mobility.lean`)
reads the **round runs** through its meaning.  Its **event runs** are not the crash-data event runs
of `Compose.Parts.events`: they are the runs of `Assemble/Plane/MobilityFault.lean`
(`PlaneMobilityRun`, effect `EState.mrun`), in which a faulty robot keeps looking, computing and
setting its light but its moves have no effect from its fault time on.  This leaf builds the event
branch on them and the builders `composeMobility` / `composeMobilityT`: the readings of the parts
with the event branch replaced, so `Compose.lean` and every other model are unchanged (option 1 of
the #350 2b patch, with the event branch in a leaf instead of a branch of `Parts.readings`).

* **Admission** (`Parts.mobilityAdmitted`): the run starts in the instance, the frames meet the
  frames meaning, at most the faults' budget of robots are faulty (`r.data.faulty`), every robot that
  never terminates, faulty ones included, completes infinitely many cycles, and a robot that
  terminates has no event after its terminating *Compute*.  The scheduler's event-run constraint
  (`Scheduler.Meaning.eventRun`, k-ASYNC) is not read: no variant combines the two.
* **Goal**: the goal's event reading with the faults meaning, the faulty robots `r.data.faulty`
  and their fault times `r.data.faultAt` in place of the crash data.
* **Epochs** count every robot (`Set.univ`): a faulty robot still completes cycles
  ([Pramanick2025Mobility] §2).
-/

namespace MobilityMatters.Assemble.Plane.Compose

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- A **mobility event run is admitted** by the parts from `c₀`. -/
def Parts.mobilityAdmitted (X : Parts) (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (r : PlaneMobilityRun axes alg) : Prop :=
  r.c₀ = c₀ ∧ X.framesOkRun axes alg r.adv ∧
    AtMostFaulty (X.faults.budget axes k) r.data.faulty ∧
    (∀ i, (¬ ∃ t, PlaneMobilityRun.HaltsAt r t i) →
      ∀ T, ∃ t ≥ T, PlaneEvents.MRun.Completes r t i) ∧
    ∀ i t, PlaneMobilityRun.HaltsAt r t i → ∀ t' > t, (r.ev t').robot ≠ some i

/-- The **mobility event branch** of the parts: the goal's event reading in some / every admitted
mobility run, and the uniform time bounds in epochs of all the robots. -/
def Parts.mobilityEvents (X : Parts) (axes : PlaneAxes)
    (contact : Option ContactRule := none) : EventReadings axes where
  meets k prog w :=
    ∃ h : w.1 = k, ∃ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      X.mobilityAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r ∧
      withContact contact r.posAt
        (X.goal.holdsEv X.faults r.posAt r.data.faulty r.data.faultAt w.2.pattern)
  solves k prog w :=
    ∀ h : w.1 = k, ∀ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      X.mobilityAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r →
      withContact contact r.posAt
        (X.goal.holdsEv X.faults r.posAt r.data.faulty r.data.faultAt w.2.pattern)
  timeBound k prog w m :=
    ∀ h : w.1 = k, ∀ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      X.mobilityAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r →
      ∀ T, PlaneMobilityRun.EpochsOn r Set.univ m 0 T →
        withContact contact r.posAt
          (X.goal.holdsEvFrom X.faults r.posAt r.data.faulty r.data.faultAt w.2.pattern T)

/-- The **readings of the parts with the mobility event branch**. -/
def Parts.mobilityReadings (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (contact : Option ContactRule := none) : Readings axes :=
  { X.readings axes goal contact with ev := X.mobilityEvents axes contact }

/-- Only the event branch differs from the parts' readings. -/
theorem Parts.mobilityReadings_events (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (contact : Option ContactRule) :
    (X.mobilityReadings axes goal contact).events = (X.readings axes goal contact).events := rfl

/-- The mobility readings admit the idle program when the parts' light access is the core's. -/
theorem Parts.mobilityReadings_admitsIdle (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (h : X.memory.access = axes.memory.access) (contact : Option ContactRule := none) :
    (X.mobilityReadings axes goal contact).AdmitsIdle goal :=
  X.admitsIdle axes goal h

/-- The **composed model with mobility faults**. -/
def composeMobility (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (contact : Option ContactRule := none) : Model :=
  modelOf axes goal (X.mobilityReadings axes goal contact)

/-- The **composed model with mobility faults and the team in the instance**. -/
noncomputable def composeMobilityT (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) (contact : Option ContactRule := none) : Model :=
  modelOfT axes goal (X.mobilityReadings axes goal contact)
    (X.mobilityReadings_admitsIdle axes goal h contact)

/-- The model with mobility faults carries the assumptions of the variant. -/
theorem composeMobilityT_assumptions (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) :
    (composeMobilityT axes goal X h).assumptions = axesToAssumptions axes goal := rfl

end

end MobilityMatters.Assemble.Plane.Compose
