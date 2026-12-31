module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyFreeze
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOut
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyFarToward
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyFarCross

@[expose] public section

/-!
# The 5-ring tower start: the robot on 3 moves, pair robots only toward the partner, a tower on 3

Piece of hub task 1403 (`RingRRUC.fiveTower_moveT`, itself a piece of 1375 `fiveTower_never`, [Navarra2025Oblivious] Theorem III.3, p.5; proof only sketched there for k = 5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1` and on `3`, any team (k >= 4).  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Views (frame `z`, node `p + sign o * z`): `V1 = {0,1,3}` and `V2 = {0,2,4}` are the two views of a robot of the pair `0, 1` (partner at `+1` resp. `-1`; `V1`/`fwd` and `V2`/`bwd` move toward the partner, `V1`/`bwd` and `V2`/`fwd` move away); `V3 = {0,2,3}` is the (symmetric) view of a robot on the isolated node, and here it moves (the adversary picks the side).

Case of this file: the pair robots can only move toward the partner (`move V1 = fwd`, `move V2 = bwd`), and
at least two robots are on `3`.  Activating a robot on `3` gives four occupied nodes, so the adversary depends
on the rule at the four-node views (`{0,1,2,3}`, `{0,2,3,4}`, `{0,1,2,4}`, `{0,1,3,4}`) and possibly the
full view and three-consecutive views.  HARD (unbounded team): split further by those rule values.  The
from-start sibling theorems cannot be chained after a prefix (the RR order is fixed from round 0).
Exhaustive search (`ownscratch/lane1/search.py`; `ownscratch/lane3/s1403/tree2.py 1 -1 a,b,c`) confirms
the statement for k <= 6.
Assembly (hub task 1436, lane 3, 26 Nov 2026): case split on the rule at the four-node views
`M1 = {0,2,3,4}`, `M4 = {0,1,2,3}` (seen by a robot next to the hole) and `M2 = {0,1,3,4}`,
`M3 = {0,1,2,4}` (seen by a robot two steps from the hole), into the subtasks 1538-1542:
`fiveTower_moveT_towardManyFreeze` (a hole-neighbour and a far robot can stay),
`…AdjIn` (hole-neighbours never stay, can step in), `…AdjOut` (hole-neighbours always step out),
`…FarToward` (hole-neighbours can stay, far robots never stay, can step toward),
`…FarCross` (hole-neighbours can stay, far robots always cross).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardMany` | PROVED from the five case lemmas (subtasks 1538-1542, all proved) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **The 5-ring tower start, pair robots only toward, two or more robots on 3** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_moveT_towardMany (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hadj : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay
  · by_cases hfar : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨
        alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay
    · exact fiveTower_moveT_towardManyFreeze axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hfar
    · have hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay :=
        fun h => hfar (Or.inl h)
      have hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay :=
        fun h => hfar (Or.inr h)
      by_cases htow : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨
          alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd
      · exact fiveTower_moveT_towardManyFarToward axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 htow
      · have hb2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd := by
          cases h : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0)
          · exact False.elim (hF2 h)
          · exact False.elim (htow (Or.inl h))
          · rfl
        have hf3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd := by
          cases h : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0)
          · exact False.elim (hF3 h)
          · rfl
          · exact False.elim (htow (Or.inr h))
        exact fiveTower_moveT_towardManyFarCross axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hb2 hf3
  · have hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay :=
      fun h => hadj (Or.inl h)
    have hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay :=
      fun h => hadj (Or.inr h)
    by_cases hin : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨
        alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd
    · exact fiveTower_moveT_towardManyAdjIn axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hin
    · have hb1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd := by
        cases h : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0)
        · exact False.elim (hA1 h)
        · exact False.elim (hin (Or.inl h))
        · rfl
      have hf4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd := by
        cases h : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0)
        · exact False.elim (hA4 h)
        · rfl
        · exact False.elim (hin (Or.inr h))
      exact fiveTower_moveT_towardManyAdjOut axes hm hs ho alg w h5 hn h3 h1 h2 hc hb1 hf4

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
