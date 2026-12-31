module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquarePlans
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareMotion
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareNoStallLow
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareNoStallHigh
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass6
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass7
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareExitFinish

@[expose] public section

/-!
# Cautious moves and class transitions for square formation

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §§4–5, Lemmas 4–7 and Theorem 8 | `mamino_maneuvers` | PROVED |

The rule is our own repaired program (`SquarePolicyTwo.twoAct squareVocab`, tasks #6923, #6953 to #6963),
not the printed cautious moves of the paper: the first interface, `CautiousPolicy`, is refuted.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquareManeuvers

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquareMotion

/-- The single exceptional Thin Hexagon exit goes to a finishing Scissors episode.
Reserve a rank between Orthogonal and Thin Hexagon for that episode. -/
noncomputable def maneuverRank {act : Finset P → P} (r : MotionRun act) (t : ℕ) : ℕ := by
  classical
  exact if classOf (r.pos t) = 1 then 1
    else if ∃ s < t, classOf (r.pos s) = 2 ∧ classOf (r.pos (s + 1)) = 5 then 2
    else classOf (r.pos t) + 1

/-- All proof tasks of the replacement interface hold for `squareVocab`, our own repaired rule. -/
theorem squareVocab_tasks : SquarePolicyTwo.Tasks SquarePolicyTwo.squareVocab where
  vocab := SquarePolicyTwo.squareVocab_ok
  frame := SquarePolicyTwo.squareVocab_wayFrame
  way k h1 h7 := by
    interval_cases k
    exacts [SquarePolicyTwo.squareVocab_way_one, SquarePolicyTwo.squareVocab_way_two,
      SquarePolicyTwo.squareVocab_way_three, SquarePolicyTwo.squareVocab_way_four,
      SquarePolicyTwo.squareVocab_way_five, SquarePolicyTwo.squareVocab_way_six,
      SquarePolicyTwo.squareVocab_way_seven]
  step k h1 h7 := by
    interval_cases k
    exacts [SquarePolicyTwo.squareVocab_step_one, SquarePolicyTwo.squareVocab_step_two,
      SquarePolicyTwo.squareVocab_step_three, SquarePolicyTwo.squareVocab_step_four,
      SquarePolicyTwo.squareVocab_step_five, SquarePolicyTwo.squareVocab_step_six,
      SquarePolicyTwo.squareVocab_step_seven]
  keep k h1 h7 := by
    interval_cases k
    exacts [SquarePolicyTwo.squareVocab_keep_one, SquarePolicyTwo.squareVocab_keep_two,
      SquarePolicyTwo.squareVocab_keep_three, SquarePolicyTwo.squareVocab_keep_four,
      SquarePolicyTwo.squareVocab_keep_five, SquarePolicyTwo.squareVocab_keep_six,
      SquarePolicyTwo.squareVocab_keep_seven]
  exit_once := SquarePolicyTwo.squareVocab_exitOnce
  no_stall k h2 h7 := by
    interval_cases k
    exacts [SquarePolicyTwo.squareVocab_noStall_two, SquarePolicyTwo.squareVocab_noStall_three,
      SquarePolicyTwo.squareVocab_noStall_four, SquarePolicyTwo.squareVocab_noStall_five,
      SquarePolicyTwo.squareVocab_noStall_six, SquarePolicyTwo.squareVocab_noStall_seven]
  finish := SquarePolicyTwo.squareVocab_finishOne

/-- Implement the cautious waypoints and establish the safety and transition
invariants, including reservations made from a Look before a class change. -/
theorem mamino_maneuvers :
    ∃ act : Finset P → P,
      (∀ (x : Config 4) (F : Frame) (i : Fin 4), Function.Injective x →
        PaperWaypoint x i (worldTarget act F x i)) ∧
      (∀ (r : MotionRun act) (t : ℕ),
        (∀ s ≤ t, Function.Injective (r.pos s)) → Function.Injective (r.pos (t + 1))) ∧
      (∀ (r : MotionRun act), (∀ t, Function.Injective (r.pos t)) →
        ∀ t, maneuverRank r (t + 1) ≤ maneuverRank r t) ∧
      (∀ (r : MotionRun act), r.Fair → (∀ t, Function.Injective (r.pos t)) →
        ∀ T, (∀ t ≥ T, maneuverRank r t = maneuverRank r T) →
        ∃ U ≥ T, ∃ z : Config 4, IsRegularPolygon z ∧
          ∀ t ≥ U, ∀ (F : Frame) (i : Fin 4), worldTarget act F (r.pos t) i = z i) := by
  exact SquarePolicyTwo.maneuvers_of_tasks squareVocab_tasks

end MobilityMatters.Survey.UniformCircleFormation.SquareManeuvers
