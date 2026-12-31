module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardOneAdjacentEscape
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardOneEndsIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardOneDistanceEscape
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardOneEndsOut
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardOneFreeze
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardOneShuttle

@[expose] public section

/-!
# The 5-ring tower start: the robot on 3 moves, pair robots only toward the partner, one robot on 3

Piece of hub task 1403 (`RingRRUC.fiveTower_moveT`, itself a piece of 1375 `fiveTower_never`, [Navarra2025Oblivious] Theorem III.3, p.5; proof only sketched there for k = 5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1` and on `3`, any team (k >= 4).  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Views (frame `z`, node `p + sign o * z`): `V1 = {0,1,3}` and `V2 = {0,2,4}` are the two views of a robot of the pair `0, 1` (partner at `+1` resp. `-1`; `V1`/`fwd` and `V2`/`bwd` move toward the partner, `V1`/`bwd` and `V2`/`fwd` move away); `V3 = {0,2,3}` is the (symmetric) view of a robot on the isolated node, and here it moves (the adversary picks the side).

Case of this file: the pair robots can only move toward the partner (`move V1 = fwd`, `move V2 = bwd`), and
exactly one robot is on `3`.  Activating that robot gives three consecutive occupied nodes, so the
adversary depends on the rule at the three-consecutive views (centre `{0,1,4}`, ends `{0,1,2}`/`{0,3,4}`) and
possibly the two-node views.  PROVED for every team, by a split on those rule values into six cases, one file each
(`FiveTowerMoveTTowardOne` with the endings `AdjacentEscape`, `EndsIn`, `DistanceEscape`, `EndsOut`, `Freeze`, `Shuttle`).  The from-start
theorems `threeConsecutive_never` etc. cannot be chained after a prefix (the RR order is fixed from round 0).
Exhaustive search (`ownscratch/lane1/search.py`; `ownscratch/lane3/s1403/tree2.py 1 -1 a,b,c` prints the
decision tree over the unknown views with a winning order per leaf) agrees with the statement for k <= 6; the proof does not use it.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **The 5-ring tower start, pair robots only toward, one robot on 3** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_moveT_towardOne (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨a, b, hab, ha0, hb0⟩ := hn.2.1
  obtain ⟨c, hc3⟩ := hn.2.2.2
  have hnot : ¬ Models.onTwoAdjacent (w.start alg.robots) := by
    rintro ⟨x, hx⟩
    have hgeom : ∀ n : ℕ, n = 5 → ∀ y : ZMod n,
        (0 = y ∨ 0 = y + 1) → (3 = y ∨ 3 = y + 1) → False := by
      rintro n rfl
      decide
    exact hgeom w.n h5 x (by simpa only [ha0] using hx a)
      (by simpa only [hc3] using hx c)
  by_cases ha : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd
  · by_cases hi : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd
    · exact fiveTower_moveT_towardOneEndsIn axes hm hs ho alg w h5 hn h3 hc ha hi
    · by_cases hd : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd
      · by_cases he : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd
        · exact fiveTower_moveT_towardOneEndsOut axes hm hs ho alg w h5 hn h3 h1 h2 hc hd.1 he
        · have hp : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay := by
            cases h : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0)
            · rfl
            · exact False.elim (hi (Or.inl h))
            · exact False.elim (he (Or.inl h))
          by_cases hm' : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) = .stay
          · exact fiveTower_moveT_towardOneFreeze axes hm hs ho alg w h5 hn h3 hc hm' hp
          · have hq : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay := by
              cases h : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0)
              · rfl
              · exact False.elim (he (Or.inr h))
              · exact False.elim (hi (Or.inr h))
            exact fiveTower_moveT_towardOneShuttle axes hm hs ho alg w h5 hn h3 hc hd.1 hm' hp hq
      · exact fiveTower_moveT_towardOneDistanceEscape axes hm hs ho alg w h5 hnot
          (fun h => hi (Or.inl h)) hd
  · apply fiveTower_moveT_towardOneAdjacentEscape axes hm hs ho alg w h5 _ ha
    intro hg
    exact hnot ⟨0, fun j => Or.inl ((hg j a).trans ha0)⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
