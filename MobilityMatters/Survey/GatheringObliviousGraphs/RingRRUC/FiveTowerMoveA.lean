module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveAInnerAcross
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveAInnerNear
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveAEndHole
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveAEndAway
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveAAllHoleAcross
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveAAllHoleNear
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveAAllAwayAcross
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveAAllAwayNear
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start: the robot on 3 moves, the pair robots must step away

Piece of hub task 1375 (`RingRRUC.fiveTower_never`, [Navarra2025Oblivious] Theorem III.3, p.5;
k = 4 repaired by `RingRRFive.no_rule_gathers_five_four`).  Normalised start on the 5-ring: every
robot on `0`, `1` or `3`, at least two robots on `0` (the tower), at least one on `1` and on `3`
(`k ≥ 4`, any team).  No multiplicity detection.  Views (frame `z`, node `p + sign o * z`):
`V1 = {0,1,3}` (a robot of the pair `0, 1` whose partner is at `+1`), `V2 = {0,2,4}` (partner at
`-1`), `V3 = {0,2,3}` (the robot on `3`; symmetric, so the adversary picks the side of a move).
For a robot of the pair, `V1`/`fwd` and `V2`/`bwd` move toward the partner, `V1`/`bwd` and
`V2`/`fwd` move away (to the empty neighbour).
Hard case (unbounded team).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On a ring with `n = 5`, the nodes `0`, `1`, `3` and `4` are pairwise distinct from each other in the listed comparisons: `0 ≠ 4`, `0 ≠ 2`, `1 ≠ 2`, `3 ≠ 2` and `4 ≠ 2` in `ZMod n`. This separates the tower start nodes and the destination `4` from the empty node `2` used in the freeze argument. -/
private theorem ftma_node_ne : ∀ n, n = 5 →
    (0 : ZMod n) ≠ 4 ∧ (0 : ZMod n) ≠ 2 ∧ (1 : ZMod n) ≠ 2 ∧
      (3 : ZMod n) ≠ 2 ∧ (4 : ZMod n) ≠ 2 := by
  rintro n rfl
  decide

/-- Freeze-after-one-step case for the 5-ring tower start. Assume no multiplicity detection, a sequential round-robin scheduler, `w.n = 5`, and a start `hn` supported on `0`, `1` and `3` with at least two robots on `0`, at least one on `1` and at least one on `3`. Assume `h1`, that the move for the view occupying `0`, `1` and `3` is `.bwd`, and that at least one of the two end views occupying `0`, `1`, `2`, `3` or `0`, `2`, `3`, `4` gives `.stay` (`hEs`), and at least one of the two inner views occupying `0`, `1`, `2`, `4` or `0`, `1`, `3`, `4` gives `.stay` (`hIs`). Then there is an execution of `alg` on `w` that never gathers: a robot from the tower at `0` first moves to `4`, after which every robot has a frame making it stay, while both `0` and `4` remain occupied. -/
private theorem ftma_freeze_after_step (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧
      (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hEs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨hall, ⟨r, i0, hri, hr, hi0⟩, ⟨i1, hi1⟩, ⟨i3, hi3⟩⟩ := hn
  obtain ⟨n01, n03, hcov, hfirst⟩ := eh_f_start w.n h5
  obtain ⟨n04, n02, n12, n32, n42⟩ := ftma_node_ne w.n h5
  let start := w.start alg.robots
  let next := Function.update start r 4
  have hstart : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, start j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨r, hr⟩, ⟨i1, hi1⟩, ⟨i3, hi3⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  have hmove : dest .none alg start true r = 4 :=
    (tower5_dest_of alg start _ hstart r 0 hr true _ (tower5_f_v1 w.n h5) _ h1).trans hfirst
  have hi0r : i0 ≠ r := Ne.symm hri
  have hi1r : i1 ≠ r := fun h => n01 (by rw [← hr, ← hi1, h])
  have hi3r : i3 ≠ r := fun h => n03 (by rw [← hr, ← hi3, h])
  have hnext : ∀ x, x ≠ 2 ↔ ∃ j, next j = x := by
    intro x
    constructor
    · intro hx
      by_cases hx4 : x = 4
      · exact ⟨r, by simp only [next, Function.update_self, hx4]⟩
      rcases hcov x hx4 hx with rfl | rfl | rfl
      · exact ⟨i0, by simpa only [next, Function.update_of_ne hi0r] using hi0⟩
      · exact ⟨i1, by simpa only [next, Function.update_of_ne hi1r] using hi1⟩
      · exact ⟨i3, by simpa only [next, Function.update_of_ne hi3r] using hi3⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = r
      · subst j
        simpa only [next, Function.update_self] using n42
      · simp only [next, Function.update_of_ne hj]
        rcases hall j with h | h | h
        · exact fun he => n02 (h.symm.trans he)
        · exact fun he => n12 (h.symm.trans he)
        · exact fun he => n32 (h.symm.trans he)
  have hfix (j : Fin alg.robots) : ∃ o, dest .none alg next o j = next j := by
    have hj : next j ≠ 2 := (hnext _).2 ⟨j, rfl⟩
    rcases eh_f_part w.n h5 2 (next j) hj with hp | hp | hp | hp
    · rcases hEs with hE | hE
      · exact ⟨true, tower5_stay_of alg next _ hnext j _ hp true _ (eh_f_e1t w.n h5 2) hE⟩
      · exact ⟨false, tower5_stay_of alg next _ hnext j _ hp false _ (eh_f_e1f w.n h5 2) hE⟩
    · rcases hIs with hI | hI
      · exact ⟨true, tower5_stay_of alg next _ hnext j _ hp true _ (eh_f_i2t w.n h5 2) hI⟩
      · exact ⟨false, tower5_stay_of alg next _ hnext j _ hp false _ (eh_f_i2f w.n h5 2) hI⟩
    · rcases hIs with hI | hI
      · exact ⟨false, tower5_stay_of alg next _ hnext j _ hp false _ (eh_f_i3f w.n h5 2) hI⟩
      · exact ⟨true, tower5_stay_of alg next _ hnext j _ hp true _ (eh_f_i3t w.n h5 2) hI⟩
    · rcases hEs with hE | hE
      · exact ⟨false, tower5_stay_of alg next _ hnext j _ hp false _ (eh_f_e4f w.n h5 2) hE⟩
      · exact ⟨true, tower5_stay_of alg next _ hnext j _ hp true _ (eh_f_e4t w.n h5 2) hE⟩
  choose orientation hstay using hfix
  have hk : 0 < alg.robots := Nat.zero_lt_of_lt r.isLt
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ r
  have hturn : ehAct alg.robots hk π 0 = r := by simp [ehAct, π]
  let pos : ℕ → Fin alg.robots → ZMod w.n
    | 0 => start
    | _ + 1 => next
  let frame : ℕ → Fin alg.robots → Bool
    | 0, _ => true
    | _ + 1, j => orientation j
  refine ⟨⟨pos, ehSched alg.robots hk π, frame, rfl, ?_, ?_,
    ehSched_allows axes hs ho _ hk π⟩, ?_⟩
  · intro t j hj
    simp only [ehSched, Set.mem_singleton_iff] at hj
    rw [hm]
    cases t with
    | zero =>
      rw [hturn] at hj
      subst j
      change next r = dest .none alg start true r
      simpa only [next, Function.update_self] using hmove.symm
    | succ t =>
      exact (hstay j).symm
  · intro t j hj
    simp only [ehSched, Set.mem_singleton_iff] at hj
    cases t with
    | zero =>
      rw [hturn] at hj
      change next j = start j
      simp only [next, Function.update_of_ne hj]
    | succ t =>
      rfl
  · apply not_gathers_of_forall
    intro t hg
    cases t with
    | zero =>
      change Gathered start at hg
      exact n01 (hr.symm.trans ((hg r i1).trans hi1))
    | succ t =>
      change Gathered next at hg
      have h : next r = next i0 := hg r i0
      have h0 : start i0 = 0 := hi0
      simp only [next, Function.update_self, Function.update_of_ne hi0r, h0] at h
      exact n04 h.symm

/-- Exhaustive case split for the two end-view moves `a` and `b`: either one of them is `.stay`, or both are non-stay and `a = .bwd` or `b = .fwd`, or `a = .fwd` and `b = .bwd`. Used to dispatch the end-view cases in `fiveTower_moveA`. -/
private theorem ftma_end_cases (a b : Move) :
    (a = .stay ∨ b = .stay) ∨
      (a ≠ .stay ∧ b ≠ .stay ∧ (a = .bwd ∨ b = .fwd)) ∨
      (a = .fwd ∧ b = .bwd) := by
  cases a <;> cases b <;> decide

/-- Exhaustive case split for the two inner-view moves `a` and `b`: either one of them is `.stay`, or both are non-stay and `a = .fwd` or `b = .bwd`, or `a = .bwd` and `b = .fwd`. Used to dispatch the inner-view cases in `fiveTower_moveA`. -/
private theorem ftma_inner_cases (a b : Move) :
    (a = .stay ∨ b = .stay) ∨
      (a ≠ .stay ∧ b ≠ .stay ∧ (a = .fwd ∨ b = .bwd)) ∨
      (a = .bwd ∧ b = .fwd) := by
  cases a <;> cases b <;> decide

/-- **The 5-ring tower start: the robot on 3 moves, the pair robots must step away** ([Navarra2025Oblivious] Theorem III.3). Everyone must move. -/
theorem fiveTower_moveA (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases ftma_end_cases
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0))
      (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0))
    with hEs | ⟨hE1, hE2, hH⟩ | ⟨hE1, hE2⟩ <;>
    rcases ftma_inner_cases
        (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0))
        (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0))
      with hIs | ⟨hI1, hI2, hX⟩ | ⟨hI1, hI2⟩
  · exact ftma_freeze_after_step axes hm hs ho alg w h5 hn h1 hEs hIs
  · exact fiveTower_moveA_innerAcross axes hm hs ho alg w h5 hn h3 h1 h2 hEs hI1 hI2 hX
  · exact fiveTower_moveA_innerNear axes hm hs ho alg w h5 hn h3 h1 h2 hEs hI1 hI2
  · exact fiveTower_moveA_endHole axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hH hIs
  · exact fiveTower_moveA_allHoleAcross axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hH hI1 hI2 hX
  · exact fiveTower_moveA_allHoleNear axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hH hI1 hI2
  · exact fiveTower_moveA_endAway axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hIs
  · exact fiveTower_moveA_allAwayAcross axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hI1 hI2 hX
  · exact fiveTower_moveA_allAwayNear axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hI1 hI2

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
