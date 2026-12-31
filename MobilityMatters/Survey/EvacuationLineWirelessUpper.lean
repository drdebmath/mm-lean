module

public import MobilityMatters.Survey.EvacuationLine

@[expose] public section

/-!
# Cloning the existing wireless line upper-bound strategy

For every `k ≥ 2`, robot of rank zero follows `oppositePos` robot zero,
while every other robot follows robot one. Both original trajectories are
represented. This surjectivity matters for causality: an undiscovered exit
for the cloned team must also be undiscovered for the original team.

This is reuse of the existing upper bound, not a newly counted upper result.
The real model cost is the claimed `T`, not its natural-number ceiling.
`cloned_real_exact` certifies cost exactly three and universal success; it
makes no optimality or lower-bound claim. The same physical trajectories
also define an admitted strategy claiming two, without asserting success.
`GoalAll` requires visits, not permanent occupancy at the exit.

This is a parameter extension of the existing upper witness, not an independent
algorithm or lower bound.
-/

namespace MobilityMatters.Survey.EvacuationLine.WirelessClonedUpper

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Formalization

/-- Rank zero uses robot zero; every other rank uses robot one. -/
def cloneRank {k : ℕ} (i : Fin k) : Fin 2 :=
  if i.val = 0 then 0 else 1

/-- For `k ≥ 2`, neither of the two original trajectories is lost. -/
theorem cloneRank_surjective {k : ℕ} (hk : 2 ≤ k) :
    Function.Surjective (cloneRank : Fin k → Fin 2) := by
  intro j
  fin_cases j
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [cloneRank]
  · refine ⟨⟨1, by omega⟩, ?_⟩
    simp [cloneRank]

/-- Cloning changes only the robot index, not the exit or time. -/
noncomputable def clonedPos (k : ℕ) (x : ℝ) (i : Fin k) (t : ℝ) : ℝ :=
  oppositePos x (cloneRank i) t

/-- The cloned team and the original team discover exactly the same exits
at exactly the same times, including nonlegal exits and negative times. -/
theorem cloned_reached_iff {k : ℕ} (hk : 2 ≤ k) (x t : ℝ) :
    Reached (clonedPos k x) x t ↔ Reached (oppositePos x) x t := by
  constructor
  · rintro ⟨i, s, hs0, hst, hpos⟩
    exact ⟨cloneRank i, s, hs0, hst, hpos⟩
  · rintro ⟨j, s, hs0, hst, hpos⟩
    obtain ⟨i, hi⟩ := cloneRank_surjective hk j
    refine ⟨i, s, hs0, hst, ?_⟩
    change oppositePos x (cloneRank i) s = x
    rw [hi]
    exact hpos

/-- The common origin is inherited robot by robot. -/
theorem cloned_zero (k : ℕ) (x : ℝ) (i : Fin k) :
    clonedPos k x i 0 = 0 := by
  exact oppositeStrategy.physical.1 x (cloneRank i)

/-- The actual unit speed bound is inherited, on all nonnegative times. -/
theorem cloned_speed (k : ℕ) (x : ℝ) : EqualSpeeds (clonedPos k x) := by
  intro i
  exact oppositeStrategy.physical.2.1 x (cloneRank i)

/-- Causality uses surjectivity to transfer BOTH no-discovery hypotheses.
It is proved for all real exit positions, not merely legal instances. -/
theorem cloned_causal {k : ℕ} (hk : 2 ≤ k) : Causal (clonedPos k) := by
  intro x x' t hx hx' i s hs
  have hnot : ¬ Reached (oppositePos x) x t := by
    intro h
    exact hx ((cloned_reached_iff hk x t).2 h)
  have hnot' : ¬ Reached (oppositePos x') x' t := by
    intro h
    exact hx' ((cloned_reached_iff hk x' t).2 h)
  exact opposite_causal x x' t hnot hnot' (cloneRank i) s hs

/-- Common origin, speed and physical causality, with no extra assumptions. -/
theorem cloned_physical {k : ℕ} (hk : 2 ≤ k) :
    EqualSpeedPhysical (clonedPos k) 0 :=
  ⟨cloned_zero k, cloned_speed k, cloned_causal hk⟩

/-- In this model wireless communication is precisely physical causality. -/
theorem cloned_wireless {k : ℕ} (hk : 2 ≤ k) :
    WirelessComm (clonedPos k) :=
  cloned_causal hk

/-- One uniform construction for every team size at least two. The claimed
ratio does not depend on the exit, and physicality holds on all real exits. -/
noncomputable def clonedStrategy (k : ℕ) (hk : 2 ≤ k) :
    LineWirelessStrategy k where
  γ := clonedPos k
  T := 3
  physical := cloned_physical hk
  comm := cloned_wireless hk

/-- Every clone inherits its original robot's evacuation time witness. -/
theorem cloned_goal (k : ℕ) (x : ℝ) : GoalAll (clonedPos k) 3 |x| x := by
  intro i
  exact opposite_goal x (cloneRank i)

/-- Both original robots are simultaneously at the exit by the common deadline.
This is stronger than the model's separate-visit goal, but not permanence. -/
theorem opposite_all_at_deadline (x : ℝ) (i : Fin 2) :
    oppositePos x i (3 * |x|) = x := by
  fin_cases i
  · by_cases hx : 0 ≤ x
    · change opp0 x (3 * |x|) = x
      rw [opp0, ite_eq_left hx, abs_of_nonneg hx]
      exact min_eq_right (by linarith)
    · exact opp0_far x (by linarith)
  · by_cases hx : x ≤ 0
    · change opp1 x (3 * |x|) = x
      rw [opp1, ite_eq_left hx, abs_of_nonpos hx]
      exact max_eq_right (by linarith)
    · exact opp1_far x (by linarith)

/-- The entire cloned team is at the exit at one common evacuation time. -/
theorem cloned_all_at_deadline (k : ℕ) (x : ℝ) (i : Fin k) :
    clonedPos k x i (3 * |x|) = x :=
  opposite_all_at_deadline x (cloneRank i)

/-- In particular, the single strategy for `k` solves EVERY legal exit. -/
theorem cloned_strategy_goal {k : ℕ} (hk : 2 ≤ k) (w : LineInstance) :
    GoalAll (clonedStrategy k hk).γ (clonedStrategy k hk).T |w.val| w.val :=
  cloned_goal k w.val

/-- Exact REAL model cost, not just an upper bound on the rounded time. -/
theorem cloned_cost {k : ℕ} (hk : 2 ≤ k) (w : LineInstance) :
    (model_line_wireless k).cost (clonedStrategy k hk) w = 3 := by
  rfl

/-- Reassembly of the existing ratio-three solver for arbitrary `k ≥ 2`.
Exactness here concerns the witness's cost; no lower bound is asserted. -/
theorem cloned_real_exact {k : ℕ} (hk : 2 ≤ k) :
    RClaim (model_line_wireless k) Bound.finite Bound.finite Bound.finite
      (RBound.exact 3) := by
  refine ⟨clonedStrategy k hk, trivial, trivial, trivial, ?_, ⟨(⟨1, by simp [LineExit]⟩ : LineInstance), trivial⟩, ?_⟩
  · intro w
    exact cloned_cost hk w
  · intro w _
    exact cloned_strategy_goal hk w

/-- Strong nonvacuity: one physical wireless algorithm solves all worlds,
and every one of those worlds is admitted. -/
theorem cloned_uniform_solver {k : ℕ} (hk : 2 ≤ k) :
    ∃ alg : (model_line_wireless k).Algo,
      ∀ w : (model_line_wireless k).World,
        (model_line_wireless k).admits alg w ∧
        (model_line_wireless k).Solves alg w := by
  refine ⟨clonedStrategy k hk, ?_⟩
  intro w
  exact ⟨trivial, cloned_strategy_goal hk w⟩

/-- Changing the claimed cost does not alter the physical trajectories or
wireless causality. This definition does NOT certify evacuation at ratio two. -/
noncomputable def belowThreeStrategy (k : ℕ) (hk : 2 ≤ k) :
    LineWirelessStrategy k :=
  { clonedStrategy k hk with T := 2 }

theorem belowThree_same_trajectories {k : ℕ} (hk : 2 ≤ k) :
    (belowThreeStrategy k hk).γ = (clonedStrategy k hk).γ := by
  rfl

/-- Explicit physicality of the smaller-cost algorithm in the SAME type. -/
theorem belowThree_physical {k : ℕ} (hk : 2 ≤ k) :
    EqualSpeedPhysical (belowThreeStrategy k hk).γ 0 :=
  (belowThreeStrategy k hk).physical

theorem belowThree_cost {k : ℕ} (hk : 2 ≤ k) (w : LineInstance) :
    (model_line_wireless k).cost (belowThreeStrategy k hk) w = 2 := by
  rfl

/-- Smaller costs are admitted in every world, not excluded by the model.
The witness is explicitly the same trajectory family as the universal solver. -/
theorem smaller_cost_allowed {k : ℕ} (hk : 2 ≤ k) :
    ∃ alg : (model_line_wireless k).Algo,
      alg.γ = (clonedStrategy k hk).γ ∧
      ∀ w : (model_line_wireless k).World,
        (model_line_wireless k).admits alg w ∧
        (model_line_wireless k).cost alg w = 2 ∧
        (model_line_wireless k).cost alg w < 3 := by
  refine ⟨belowThreeStrategy k hk, belowThree_same_trajectories hk, ?_⟩
  intro w
  refine ⟨trivial, belowThree_cost hk w, ?_⟩
  change (2 : ℝ) < 3
  norm_num

/-- A concrete legal world witnesses actual availability of a smaller cost;
this is not an empty-world nonvacuity assertion. -/
theorem smaller_cost_admitted {k : ℕ} (hk : 2 ≤ k) :
    ∃ alg : (model_line_wireless k).Algo,
      ∃ w : (model_line_wireless k).World,
        (model_line_wireless k).admits alg w ∧
        (model_line_wireless k).cost alg w < 3 := by
  refine ⟨belowThreeStrategy k hk,
    (⟨1, by norm_num [LineExit]⟩ : LineInstance), trivial, ?_⟩
  change (2 : ℝ) < 3
  norm_num

end MobilityMatters.Survey.EvacuationLine.WirelessClonedUpper
