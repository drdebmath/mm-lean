module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family `gathering`

All the robots meet at one point and stay there; with faults, the goal is read on the correct robots (`correct`) or asks the correct robots to reach the crashed ones (`reachesCrashed`).

The goal record of the variant (`PlaneGoal`) is the argument.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

/-! ## The goal predicates (moved verbatim from `Assemble/Plane.lean`, full names kept) -/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane

noncomputable section

/-- The **goal** of the family `gathering`, on a run of the robots: from some
round on, every robot stands at the same point, and they all stay there. -/
def gatheringHolds {m : ℕ} (c : ℕ → Config m) : Prop :=
  Survey.Gathering.Gathers c

end

end MobilityMatters.Assemble.Plane

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **The goal of the family `gathering`**, for the goal record `goal`. -/
def meaning (goal : PlaneGoal) : Family.Goal.Meaning where
  start axes V w := if axes.connectedGatheringStart then V.connected w.2.start else True
  holdsRun F {axes} {k} {_} e _ :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (gatheringHolds pos) (match goal.gatheringKind with
      | .all => gatheringHolds pos
      | .correct => F.correctly e (fun S => Survey.Gathering.CorrectGathers S pos) (gatheringHolds pos)
      | .reachesCrashed => F.isCrash ∧
          ∀ d : CrashData e, AtMostFaulty (Model.Faults.crashBudget axes k) d.crashed →
            ((d.crashed = ∅ → gatheringHolds pos) ∧
             ∀ i, i ∉ d.crashed → ∀ j, j ∈ d.crashed →
               Survey.Gathering.ReachesCrashed i (pos (d.crashAt j) j) pos))
  holdsRunFrom F {axes} {k} {_} e _ T :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    let gat : Prop := ∃ p, ∀ t ≥ T, ∀ i, pos t i = p
    let cg : Finset (Fin k) → Prop := fun correct => ∃ p, ∀ t ≥ T, ∀ i ∈ correct, pos t i = p
    F.ifNone gat (match goal.gatheringKind with
      | .all => gat
      | .correct => F.correctly e cg gat
      | .reachesCrashed => F.isCrash ∧
          ∀ d : CrashData e, AtMostFaulty (Model.Faults.crashBudget axes k) d.crashed →
            ((d.crashed = ∅ → gat) ∧
             ∀ i, i ∉ d.crashed → ∀ j, j ∈ d.crashed → ∀ t ≥ T, pos t i = pos (d.crashAt j) j))
  holdsEv F {_} pos Fs crashAt _ :=
    F.ifNone (gatheringHolds pos) (match goal.gatheringKind with
      | .all => gatheringHolds pos
      | .correct => Survey.Gathering.CorrectGathers (correctRobots Fs) pos
      | .reachesCrashed => F.isCrash ∧
          ((Fs = ∅ → gatheringHolds pos) ∧
           ∀ i, i ∉ Fs → ∀ j, j ∈ Fs → Survey.Gathering.ReachesCrashed i (pos (crashAt j) j) pos))
  holdsEvFrom F {k} pos Fs crashAt _ T :=
    let gat : Prop := ∃ p, ∀ t ≥ T, ∀ i, pos t i = p
    let cg : Finset (Fin k) → Prop := fun correct => ∃ p, ∀ t ≥ T, ∀ i ∈ correct, pos t i = p
    F.ifNone gat (match goal.gatheringKind with
      | .all => gat
      | .correct => cg (correctRobots Fs)
      | .reachesCrashed => F.isCrash ∧
          ((Fs = ∅ → gat) ∧ ∀ i, i ∉ Fs → ∀ j, j ∈ Fs → ∀ t ≥ T, pos t i = pos (crashAt j) j))

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
