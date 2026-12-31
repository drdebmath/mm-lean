module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Algo
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Route
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Solo
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Sync
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2JointCover

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: coverage and stop (hub task 495)

| source | Lean name | status |
|---|---|---|
| [Papin2026Deterministic] §6, §8 (liveness, termination), for `TwoRadius2Algo.r2Algo` | `r2_covers` | PROVED (via subtasks 556-558 of hub task 537, all sorry-free) |
| [Papin2026Deterministic] §8 (both robots terminate) | `r2_allStop` | PROVED (via subtasks 556-558 of hub task 537, all sorry-free) |
| the case split at the first approach | `covers_stops` | PROVED (from the subtask lemmas) |

Proof (hub task 537): if no agent ever leaves exploration, wait or done
(`TwoRadius2PreJoint.Low` at every round), `TwoRadius2Solo.solo_agent` (subtask 556). Otherwise,
at the first round with an agent in the handshake, `TwoRadius2Sync.first_sees_joint`
(subtask 557) gives a `JointStart`; at the first one the agents are on distinct nodes
(`TwoRadius2PreJoint.r2_noCollision_preJoint`) and `TwoRadius2JointCover.joint_covers_stops`
(subtask 558) gives the visits and the stop. The nodes are anonymous, so the labelled return of
`AllStop` is vacuous.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Cover

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo

open TwoRadius2Run TwoRadius2PreJoint in
/-- Each agent visits every node and stops: the case split at the first approach. -/
theorem covers_stops (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (i : Fin w.k) :
    (∀ v : Fin w.g.n, ∃ t, (st w t i).pos = v) ∧ ∃ t, (st w t i).stopped = true := by
  classical
  by_cases hall : ∀ t i, Low w t i
  · exact TwoRadius2Solo.solo_agent w hw hall i
  · push Not at hall
    have hE : ∃ s, ∃ j, ¬ Low w s j := hall
    obtain ⟨A, hA⟩ := Nat.find_spec hE
    have hmin : ∀ t' < Nat.find hE, ∀ j, Low w t' j := by
      intro t' ht' j
      have h := Nat.find_min hE ht'
      push Not at h
      exact h j
    obtain ⟨t1, -, h1⟩ := TwoRadius2Sync.first_sees_joint w hw _ hmin A hA
    have hJ : ∃ t, JointStart w t := ⟨t1, h1⟩
    exact TwoRadius2JointCover.joint_covers_stops w hw _ (Nat.find_spec hJ)
      (r2_noCollision_preJoint w hw _ (fun t' ht' => Nat.find_min hJ ht')) i

/-- **Each agent visits every node.** -/
theorem r2_covers (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) :
    Covers axes_two_radius_2 r2Algo w := by
  intro i v
  exact (covers_stops w hw i).1 v

/-- **Each agent stops.** -/
theorem r2_allStop (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) :
    AllStop axes_two_radius_2 r2Algo w := by
  intro i
  obtain ⟨t, ht⟩ := (covers_stops w hw i).2
  exact ⟨t, ht, fun h => absurd h (by decide)⟩

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Cover
