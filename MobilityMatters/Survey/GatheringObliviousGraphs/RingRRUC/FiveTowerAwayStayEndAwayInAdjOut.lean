module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AwsinadjoutPreservesSplit

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, EndAway: InAdjOut

| Source | Lean | Status |
|---|---|---|
| [Navarra2025Oblivious] Theorem III.3, p.5 (5-ring tower start, case: V3 stays, adjacent two-node views move away) | `fiveTower_awayStay_endAway_InAdjOut` | PROVED (CONDITIONAL: the case hypotheses of the stub; only `hadjOut` is used) |

A single activation can first gather the robots only by joining the other robots
on an adjacent node. Both adjacent views force a move away from that node, so the
fixed round-robin order by robot index and a constant orientation suffice.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- A single activation cannot gather a split team when both adjacent views move outward
(thin application of `adjOut_preserves_split_shared`). -/
private theorem awsInAdjOut_preserves_split (alg : RingProgram)
    (hfront : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 1 then 1 else 0) = .bwd)
    (hback : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 4 then 1 else 0) = .fwd)
    {c : Fin alg.robots → ZMod 5} (hc : ¬ Gathered c) (i : Fin alg.robots) :
    ¬ Gathered (Function.update c i (dest .none alg c true i)) :=
  adjOut_preserves_split_shared alg hfront hback hc i

theorem fiveTower_awayStay_endAway_InAdjOut
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceIn : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd))
    (hadjOut : (alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .bwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = 4 then 1 else 0) = .fwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnge, start⟩
  change n = 5 at h5
  subst n
  let w : RingInstance := ⟨5, hnge, start⟩
  obtain ⟨-, ⟨i0, -, -, hi0, -⟩, ⟨i1, hi1⟩, -⟩ := hn
  have hstart : ¬ Gathered (start alg.robots) := by
    intro hg
    exact (by decide : (0 : ZMod 5) ≠ 1) ((hi0.symm.trans (hg i0 i1)).trans hi1)
  have hk : 0 < alg.robots := Nat.zero_lt_of_lt i1.isLt
  let activeRobot (t : ℕ) : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt t hk⟩
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (start alg.robots) fun t c =>
      Function.update c (activeRobot t) (dest .none alg c true (activeRobot t))
  have hinv : ∀ t, ¬ Gathered (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih => exact awsInAdjOut_preserves_split alg hadjOut.1 hadjOut.2 ih (activeRobot t)
  let e : Execution axes w alg := {
    pos := pos
    active := rrSchedule alg.robots hk
    orient := fun _ _ => true
    start := rfl
    step_active := by
      intro t i hi
      change i ∈ ({activeRobot t} : Set (Fin alg.robots)) at hi
      obtain rfl := Set.mem_singleton_iff.mp hi
      rw [hm]
      change Function.update (pos t) (activeRobot t) _ (activeRobot t) = _
      exact Function.update_self _ _ _
    step_idle := by
      intro t i hi
      change i ∉ ({activeRobot t} : Set (Fin alg.robots)) at hi
      change Function.update (pos t) (activeRobot t) _ i = pos t i
      exact Function.update_of_ne (fun h => hi (Set.mem_singleton_iff.mpr h)) _ _
    sched := by
      rw [hs, ho]
      refine ⟨⟨fun t => ⟨activeRobot t, rfl⟩, rrSchedule_fair _ hk⟩,
        Equiv.refl _, fun t j hj => ?_⟩
      change ({activeRobot t} : Set (Fin alg.robots)) = {j}
      rw [show activeRobot t = j from Fin.ext hj]
  }
  exact ⟨e, not_gathers_of_forall hinv⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
