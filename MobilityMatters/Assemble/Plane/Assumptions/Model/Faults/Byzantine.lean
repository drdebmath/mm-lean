module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults

@[expose] public section

/-!
# Faults `byzantine`

Byzantine faults: up to the variant's budget robots behave arbitrarily; a goal on the correct robots is read for every fault witness consistent with the run.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--faults--byzantine.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Byzantine

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Faults `byzantine`**. -/
def meaning : Meaning where
  budget := fun axes _ => axes.faultBudget
  holds := fun b e => Byzantine b e
  ifNone := fun _ b => b
  correctly := @fun axes _ _ e Q _ => ∀ F : Set (Fin _),
    AtMostFaulty axes.faultBudget F → (∀ t i, i ∉ F → e.FollowsStep t i) → Q (correctRobots F)
  isCrash := (PlaneFaults.byzantine = .crash)

/-- The plain reading of the crash guard. -/
theorem isCrash_iff : meaning.isCrash ↔ False := by
  simp [meaning]

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Byzantine
