module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupFivetowerfreezeV0t
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12

@[expose] public section

/-!
# The 5-ring tower start: the rule lets every robot stay

Piece of hub task 1375 (`RingRRUC.fiveTower_never`, [Navarra2025Oblivious] Theorem III.3, p.5;
k = 4 repaired by `RingRRFive.no_rule_gathers_five_four`).  Normalised start on the 5-ring: every
robot on `0`, `1` or `3`, at least two robots on `0` (the tower), at least one on `1` and on `3`
(`k ≥ 4`, any team).  No multiplicity detection.  Views (frame `z`, node `p + sign o * z`):
`V1 = {0,1,3}` (a robot of the pair `0, 1` whose partner is at `+1`), `V2 = {0,2,4}` (partner at
`-1`), `V3 = {0,2,3}` (the robot on `3`; symmetric, so the adversary picks the side of a move).
For a robot of the pair, `V1`/`fwd` and `V2`/`bwd` move toward the partner, `V1`/`bwd` and
`V2`/`fwd` move away (to the empty neighbour).
The robot on `3` stays and a pair robot can be made to stay: nothing ever moves.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, rule case Freeze | `fiveTower_freeze` | PROVED |

Proof (hub task 1399): the robot on `3` sees `V3` with orientation `+1`; a robot on `0` sees `V1`
with `+1` and `V2` with `-1`, a robot on `1` the reverse (`decide` on `ZMod 5`).  The adversary
gives each pair robot the orientation of the staying view; under the round-robin order
`0, 1, …, k − 1` nobody moves, and `0 ≠ 1` keeps the robots apart.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- View of a robot on node `0` of the 5-ring with orientation `true` (no multiplicity detection): the indicator of occupied nodes `{0, 1, 3}` read in its own frame `z` equals the indicator of `{0, 1, 3}`, i.e. view `V1`. Proved by `decide` on `ZMod 5`. -/
theorem fiveTowerFreeze_v0t :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign true * z = 0 ∨ (0 : ZMod 5) + sign true * z = 1 ∨
      (0 : ZMod 5) + sign true * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_v0t

/-- View of a robot on node `0` of the 5-ring with orientation `false`: the occupied nodes `{0, 1, 3}` read in its own frame `z` give the indicator of `{0, 2, 4}`, i.e. view `V2` (the mirror image of `V1`). Proved by `decide` on `ZMod 5`. -/
theorem fiveTowerFreeze_v0f :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign false * z = 0 ∨ (0 : ZMod 5) + sign false * z = 1 ∨
      (0 : ZMod 5) + sign false * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_v0f

/-- View of a robot on node `1` of the 5-ring with orientation `true`: the occupied nodes `{0, 1, 3}` read in its own frame `z` give the indicator of `{0, 2, 4}`, i.e. view `V2`. Proved by `decide` on `ZMod 5`. -/
theorem fiveTowerFreeze_v1t :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign true * z = 0 ∨ (1 : ZMod 5) + sign true * z = 1 ∨
      (1 : ZMod 5) + sign true * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_v1t

/-- View of a robot on node `1` of the 5-ring with orientation `false`: the occupied nodes `{0, 1, 3}` read in its own frame `z` give the indicator of `{0, 1, 3}`, i.e. view `V1`. Proved by `decide` on `ZMod 5`. -/
theorem fiveTowerFreeze_v1f :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign false * z = 0 ∨ (1 : ZMod 5) + sign false * z = 1 ∨
      (1 : ZMod 5) + sign false * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_v1f

/-- **Orientations under which every robot of the start answers stay.** -/
theorem fiveTowerFreeze_orient {n k : ℕ} (hn : n = 5) (move : (ZMod n → ℕ) → Move)
    (s : Fin k → ZMod n) (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) (h0 : ∃ j, s j = 0)
    (h1 : ∃ j, s j = 1) (h3e : ∃ j, s j = 3)
    (h3 : move (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (hS : move (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      move (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ ob : Fin k → Bool, ∀ j, move (view .none s (s j) (ob j)) = .stay := by
  classical
  subst hn
  have hv := view_eq_ite_three s 0 1 3 hall h0 h1 h3e
  rcases hS with hS | hS
  · refine ⟨fun j => if s j = 1 then false else true, fun j => ?_⟩
    rcases hall j with h | h | h
    · have h' : ¬ s j = 1 := by rw [h]; decide
      simp only [if_neg h']
      rw [hv, h, fiveTowerFreeze_v0t]
      exact hS
    · simp only [if_pos h]
      rw [hv, h, fiveTowerFreeze_v1f]
      exact hS
    · have h' : ¬ s j = 1 := by rw [h]; decide
      simp only [if_neg h']
      rw [hv, h, tower5_v3_true]
      exact h3
  · refine ⟨fun j => if s j = 0 then false else true, fun j => ?_⟩
    rcases hall j with h | h | h
    · simp only [if_pos h]
      rw [hv, h, fiveTowerFreeze_v0f]
      exact hS
    · have h' : ¬ s j = 0 := by rw [h]; decide
      simp only [if_neg h']
      rw [hv, h, fiveTowerFreeze_v1t]
      exact hS
    · have h' : ¬ s j = 0 := by rw [h]; decide
      simp only [if_neg h']
      rw [hv, h, tower5_v3_true]
      exact h3

/-- **The 5-ring tower start: the rule lets every robot stay** ([Navarra2025Oblivious] Theorem III.3). Nothing moves. -/
theorem fiveTower_freeze (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨j1, hj1⟩, h3e⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) j1.isLt
  obtain ⟨ob, hob⟩ := fiveTowerFreeze_orient h5 (alg.move w.n) (w.start alg.robots) hall
    ⟨i0, hi0⟩ ⟨j1, hj1⟩ h3e h3 hS
  refine ⟨{ pos := fun _ => w.start alg.robots
            active := rrSchedule alg.robots hk
            orient := fun _ j => ob j
            start := rfl
            step_active := fun t j _ => ?_
            step_idle := fun _ _ _ => rfl
            sched := ?_ }, ?_⟩
  · show w.start alg.robots j = dest axes.multiplicity alg (w.start alg.robots) (ob j) j
    rw [hm]
    show w.start alg.robots j = w.start alg.robots j + sign (ob j) *
      (alg.move w.n (view .none (w.start alg.robots) (w.start alg.robots j) (ob j))).delta
    rw [hob j]
    simp [Move.delta]
  · rw [hs, ho]
    exact ⟨⟨fun t => ⟨_, rfl⟩, rrSchedule_fair _ hk⟩,
      ⟨Equiv.refl _, fun t j htj => by
        simp only [rrSchedule, Equiv.refl_apply]
        congr 1
        exact Fin.ext htj⟩⟩
  · refine not_gathers_of_forall fun t hg => ?_
    have h10 : w.start alg.robots i0 = w.start alg.robots j1 := hg i0 j1
    rw [hi0, hj1] at h10
    haveI : Fact (1 < w.n) := ⟨by omega⟩
    exact zero_ne_one h10

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
