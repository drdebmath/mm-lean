module

public import MobilityMatters.Assemble.Plane.Compose

@[expose] public section

/-!
# Every plane program has an FSYNC execution with admitted frames (hub task #6419)

| Source | Lean name | Status |
|---|---|---|
| engine fact, no paper | `exists_fsyncExec_frames` | PROVED |

For every program and every initial configuration there is a fault-free execution in which every
robot is active in every round and which meets the frame condition of the parts, for every
agreement on the frames, both frame persistences and every unit of distance: all robots use the
global compass frame (`compassFrame`, unit one) in every round.

This file states the engine fact without a family's definitions.  The family file
`Survey/PatternFormation/ExecutionAssumptions.lean` has the fact for the execution `homeExec` with
frames centred at the robots; `homeExec` is defined in `Survey/PatternFormation/ExecutionFacts.lean`,
so that statement cannot move to the engine layer before its definitions do.
-/

namespace MobilityMatters.Assemble.Plane.Compose

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- **An FSYNC execution with admitted frames exists** from every initial configuration `c₀` of
every program: it starts at `c₀`, every robot is active in every round, and its frames satisfy the
frame condition of the readings of the parts `X`. -/
theorem exists_fsyncExec_frames (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) {k : ℕ}
    (alg : PlaneAlgo axes k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    ∃ e : Execution (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg),
      e.conf 0 = c₀ ∧ IsFSync e.sched ∧ (X.readings axes goal).frames k alg e.toRun := by
  let adv : PlaneAdv k := ⟨fun _ => compassFrame, fun _ => 1⟩
  let e : Execution (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) :=
    { conf := fun t => Nat.rec c₀ (fun _ c =>
        step (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) Set.univ adv c) t
      sched := fun _ => Set.univ
      adv := fun _ => adv
      step_eq := fun _ => rfl }
  refine ⟨e, rfl, fun _ => rfl, ?_⟩
  apply PlaneUnit.withUnit_intro
  · exact Assumptions.Model.FramePersistence.framesAllowed_intro
      (fun _ _ => X.frames.group.frames.one_mem) (fun _ _ => rfl)
  · exact PlaneUnit.holds_of_one _ (fun _ _ => rfl)

end MobilityMatters.Assemble.Plane.Compose
