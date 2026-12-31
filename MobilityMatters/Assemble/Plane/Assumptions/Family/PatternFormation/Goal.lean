module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family `pattern-formation`

The robots form the pattern of the instance (in the reading of the variant) and stay there; the robots start on distinct points and the pattern has as many points as there are robots.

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

/-- The **goal** of the family `pattern-formation**, on a run of the robots: the
configuration of the robots is similar to the pattern of the instance, and it
keeps being so.  The reading of the goal says which similarity is allowed and
whether the robots stop at the pattern. -/
def patternFormationHolds (reading : PatternReading) {m : ℕ} (c : ℕ → Config m)
    (F : Multiset P) : Prop :=
  match reading with
  | .goal => Survey.PatternFormation.Goal c F
  | .direct => Survey.PatternFormation.GoalDirect c F
  | .terminating => Survey.PatternFormation.GoalTerminating c F
  | .multiplicity => Survey.PatternFormation.GoalMultiplicity c F
  | .fat => Survey.PatternFormation.GoalFat c F

end

end MobilityMatters.Assemble.Plane

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **The goal of the family `pattern-formation`**, for the goal record `goal`. -/
def meaning (goal : PlaneGoal) : Family.Goal.Meaning where
  start _ _ w := w.2.pattern.card = w.1 ∧ Function.Injective w.2.start ∧
      (goal.patternSet = true → w.2.pattern.Nodup)
  holdsRun F {_} {_} {_} e pattern :=
    F.ifNone (patternFormationHolds goal.reading (fun t i => (e.conf t i).1.1) pattern)
      (patternFormationHolds goal.reading (fun t i => (e.conf t i).1.1) pattern)
  holdsRunFrom F {_} {k} {_} e pattern T :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    let pf : Prop := match goal.reading with
      | .goal => ∀ t ≥ T, Specs.SimilarTo (pos t) pattern
      | .direct => ∀ t ≥ T, Survey.PatternFormation.SimilarToDirect (pos t) pattern
      | .terminating => (∀ i, Survey.PatternFormation.StoppedFrom pos i T) ∧
          Specs.SimilarTo (pos T) pattern
      | .multiplicity => (∀ t ≥ T, Specs.SimilarTo (pos t) pattern) ∧
          Survey.PatternFormation.HasMultiplicityPoint pattern ∧
          ¬ Survey.PatternFormation.IsGathering k pattern
      | .fat => (∀ t, FatConfig (pos t)) ∧ (∀ i, Survey.PatternFormation.StoppedFrom pos i T) ∧
          Specs.SimilarTo (pos T) pattern
    F.ifNone pf pf
  holdsEv F {_} pos _ _ pattern :=
    F.ifNone (patternFormationHolds goal.reading pos pattern)
      (patternFormationHolds goal.reading pos pattern)
  holdsEvFrom F {k} pos _ _ pattern T :=
    let pf : Prop := match goal.reading with
      | .goal => ∀ t ≥ T, Specs.SimilarTo (pos t) pattern
      | .direct => ∀ t ≥ T, Survey.PatternFormation.SimilarToDirect (pos t) pattern
      | .terminating => (∀ i, Survey.PatternFormation.StoppedFrom pos i T) ∧
          Specs.SimilarTo (pos T) pattern
      | .multiplicity => (∀ t ≥ T, Specs.SimilarTo (pos t) pattern) ∧
          Survey.PatternFormation.HasMultiplicityPoint pattern ∧
          ¬ Survey.PatternFormation.IsGathering k pattern
      | .fat => (∀ t, FatConfig (pos t)) ∧ (∀ i, Survey.PatternFormation.StoppedFrom pos i T) ∧
          Specs.SimilarTo (pos T) pattern
    F.ifNone pf pf

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal
