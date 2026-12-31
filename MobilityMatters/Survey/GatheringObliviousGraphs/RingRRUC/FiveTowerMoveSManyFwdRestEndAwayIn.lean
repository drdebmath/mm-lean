module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayInRules
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayInOrder
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayInLift
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayInTemplates

@[expose] public section

/-!
# Five-ring tower start: three-consecutive ends go outward and four-node ends go inward

Navarra2025Oblivious, Theorem III.3, p.5 → `fiveTowerMoveS_manyFwd_rest_endAwayIn` → PROVED.
This branch uses the no-multiplicity sequential round-robin model and the normalized tower start.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The fixed-order adversary for this branch of the five-ring tower start. -/
theorem fiveTowerMoveS_manyFwd_rest_endAwayIn (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (hnE : alg.move w.n (fun z => if z = -2 then 0 else 1) ≠ .bwd ∧ alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .fwd) (hnS : alg.move w.n (fun z => if z = 1 then 0 else 1) ≠ .stay)
    (hnH : alg.move w.n (fun z => if z = 1 then 0 else 1) = .fwd → alg.move w.n (fun z => if z = -2 then 0 else 1) ≠ .stay ∧ alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .stay)
    (hNoIn : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .fwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .bwd)
    (hCenter : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) ≠ .stay)
    (hNoStay : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .stay ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hInFour : alg.move w.n (fun z => if z = 1 then 0 else 1) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, hn3, st⟩ := w
  change n = 5 at h5
  subst n
  have hk : 0 < alg.robots := by
    obtain ⟨i, _⟩ := hn.2.2.1
    exact Nat.zero_lt_of_lt i.isLt
  have hsize : TowerAwayIn.StartSizes (TowerAwayIn.sizeAt (st alg.robots)) := by
    obtain ⟨hall, ⟨i0, j0, hij0, hi0, hj0⟩, ⟨j1, hj1⟩, _⟩ := hn
    obtain ⟨i3, j3, hij3, hi3, hj3⟩ := hc2
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Finset.one_lt_card_iff.mpr
      exact ⟨i0, j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩, hij0⟩
    · apply Finset.card_pos.mpr
      exact ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩⟩
    · apply Finset.one_lt_card_iff.mpr
      exact ⟨i3, j3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi3⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj3⟩, hij3⟩
    · intro x hx0 hx1 hx3
      unfold TowerAwayIn.sizeAt
      rw [Finset.filter_eq_empty_iff.mpr]
      · rfl
      · intro j _ hj
        rcases hall j with h | h | h
        · exact hx0 (hj.symm.trans h)
        · exact hx1 (hj.symm.trans h)
        · exact hx3 (hj.symm.trans h)
  obtain ⟨cross, moves⟩ :=
    TowerAwayIn.realizesMoves alg h3 hS hF1 hnE hNoIn hCenter hNoStay hInFour
  obtain ⟨m, hm', stretch, p, trace, fits⟩ := TowerAwayIn.templates cross _ hsize
  obtain ⟨order⟩ := TowerAwayIn.blockOrder (st alg.robots) (p 0) stretch fits
  exact TowerAwayIn.liftBlockTrace axes hm hs ho alg ⟨5, hn3, st⟩ rfl hk hm'
    cross stretch p moves trace order

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
