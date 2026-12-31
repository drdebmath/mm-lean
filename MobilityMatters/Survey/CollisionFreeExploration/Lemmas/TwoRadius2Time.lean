module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Cover

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the run settles in finite time (hub task 635)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (follow-up of hub
tasks 411 and 495). Every run of `TwoRadius2Algo.r2Algo` on an admitted instance settles after
finitely many rounds counted from the later wake-up (`SettledBy`): each agent stops
(`TwoRadius2Cover.r2_allStop`), a stopped agent stays stopped where it is (the engine never
un-stops an agent, `run_add_of_stopped` of `Assemble/CollisionFree.lean`), so after the latest
stop round every agent has stopped (`StoppedBy`) and no agent moves (`settledBy_of_stoppedBy`).

The generated rows of the variant have the time slot `Bound.finite`, and `TimeHoldsOn .finite`
is `True`, so the row theorem `TwoRadius2Protocol.two_radius_2_explore` does not need this lemma;
it documents that the algorithm terminates in finite time. No explicit bound (such as the
`O(R(N) log N)` of [Papin2026Deterministic] Thm 9.1) is claimed.

| source | Lean name | status |
|---|---|---|
| [Papin2026Deterministic] Thm 9.1 (finite time only), for `r2Algo` | `r2_stoppedBy`, `r2_timeBounded` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Time

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

/-- **Every agent has stopped** some finite number of rounds after the later wake-up. -/
theorem r2_stoppedBy (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) :
    ∃ T, StoppedBy axes_two_radius_2 TwoRadius2Algo.r2Algo w T := by
  classical
  choose t ht using TwoRadius2Cover.r2_allStop w hw
  refine ⟨Finset.univ.sup t, fun i => ?_⟩
  have hle : t i ≤ lastWake w + Finset.univ.sup t :=
    le_trans (Finset.le_sup (f := t) (Finset.mem_univ i)) (Nat.le_add_left _ _)
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hle
  rw [hs, run_add_of_stopped _ _ _ _ i (ht i).1 s]
  exact (ht i).1

/-- **The two_radius_2 algorithm settles in finite time** on every admitted instance. -/
theorem r2_timeBounded (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) :
    ∃ T, SettledBy axes_two_radius_2 TwoRadius2Algo.r2Algo w T := by
  obtain ⟨T, hT⟩ := r2_stoppedBy w hw
  exact ⟨T, settledBy_of_stoppedBy _ _ _ hT⟩

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Time
