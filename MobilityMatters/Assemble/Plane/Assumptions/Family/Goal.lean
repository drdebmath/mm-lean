module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility

@[expose] public section

/-!
# The goal of a family of the model `mobile-robots-in-the-plane`

The **meaning** of a family's goal: the condition on an instance (with the variant's axes, for the
routing field `connectedGatheringStart`, and the visibility meaning, for the connected start), the
goal on a round run and the goal from a time on (both read with the faults meaning: the fault-free
reading, or the goal on the correct robots), and the same two on the positions of an event run
(the event semantics of the `async` scheduler; with the crash data of the event run).  The goal files are `Family/<Family>/Goal.lean`; each
takes the variant's goal record (`PlaneGoal`: team, readings, kind, radius).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.Goal

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a family's goal. -/
structure Meaning where
  /-- the condition on an instance -/
  start : PlaneAxes → Model.Visibility.Meaning → PlaneWorld → Prop
  /-- the goal on a round run, with the pattern of the instance -/
  holdsRun : Model.Faults.Meaning → ∀ {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k},
    PlaneRun axes alg → Multiset P → Prop
  /-- the goal from the time `T` on -/
  holdsRunFrom : Model.Faults.Meaning → ∀ {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k},
    PlaneRun axes alg → Multiset P → ℕ → Prop
  /-- the goal on the positions of an **event run** (Stage C1), with the robots that crash and
  their crash times, and the pattern of the instance -/
  holdsEv : Model.Faults.Meaning → ∀ {k : ℕ}, (ℕ → Config k) → Set (Fin k) → (Fin k → ℕ) →
    Multiset P → Prop
  /-- the goal on the positions of an event run from the time `T` on -/
  holdsEvFrom : Model.Faults.Meaning → ∀ {k : ℕ}, (ℕ → Config k) → Set (Fin k) → (Fin k → ℕ) →
    Multiset P → ℕ → Prop

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.Goal
