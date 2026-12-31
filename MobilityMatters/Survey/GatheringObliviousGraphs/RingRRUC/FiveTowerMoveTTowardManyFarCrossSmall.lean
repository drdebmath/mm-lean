module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerFarCrossMultiOneSmallZero
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerFarCrossMultiOneSmallThree
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerFarCrossExactFive
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerFarCrossOneSmallZero
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerFarCrossOneSmallThree

@[expose] public section

/-!
# Small tower cases for five-ring far crossing

| Source | Lean name | Status |
|---|---|---|
| Navarra2025Oblivious, Thm III.3, p. 5 | `fiveTower_moveT_towardManyFarCrossMultiOneSmallZero` | PROVED (via subtasks 2163–2167) |
| Navarra2025Oblivious, Thm III.3, p. 5 | `fiveTower_moveT_towardManyFarCrossMultiOneSmallThree` | PROVED (via subtasks 2163–2167) |
| Navarra2025Oblivious, Thm III.3, p. 5 | `fiveTower_moveT_towardManyFarCrossExactFive` | PROVED (via subtasks 2163–2167) |
| Navarra2025Oblivious, Thm III.3, p. 5 | `fiveTower_moveT_towardManyFarCrossOneSmallZero` | PROVED (via subtasks 2163–2167) |
| Navarra2025Oblivious, Thm III.3, p. 5 | `fiveTower_moveT_towardManyFarCrossOneSmallThree` | PROVED (via subtasks 2163–2167) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **FarCross count branch MultiOneSmallZero**: with exactly two robots on node `0` and at least
  two on node `1`, the adversary has a round-robin execution that never gathers. Common setting:
  the 5-ring under the sequential round-robin scheduler without multiplicity detection; the start
  occupies exactly nodes `0`, `1`, `3`, with at least two robots on `0` and on `3`; the rule's
  answers are fixed on the three-node views of the pair robots (`h1`, `h2`) and on the far-robot
  four-node views (`hF2`, `hF3`), the isolated robot's view moves (`h3`), and one of the two
  adjacent four-node views stays (`hadj`). It restates `farCrossSmall_multiOneSmallZero` under the
  name used by the FarCross case split in `FiveTowerMoveTTowardManyFarCross`. -/
theorem fiveTower_moveT_towardManyFarCrossMultiOneSmallZero (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hadj : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (ha : (count (w.start alg.robots) 0) = 2)
    (hb : 2 ≤ (count (w.start alg.robots) 1)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  exact farCrossSmall_multiOneSmallZero axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 ha hb

/-- **FarCross count branch MultiOneSmallThree**: with at least three robots on node `0`, at least
  two on node `1` and exactly two on node `3`, the adversary has a round-robin execution that
  never gathers. Common setting: the 5-ring under the sequential round-robin scheduler without
  multiplicity detection; the start occupies exactly nodes `0`, `1`, `3`, with at least two robots
  on `0` and on `3`; the rule's answers are fixed on the three-node views of the pair robots
  (`h1`, `h2`) and on the far-robot four-node views (`hF2`, `hF3`), the isolated robot's view
  moves (`h3`), and one of the two adjacent four-node views stays (`hadj`). It restates
  `farCrossSmall_multiOneSmallThree` under the name used by the FarCross case split in
  `FiveTowerMoveTTowardManyFarCross`. -/
theorem fiveTower_moveT_towardManyFarCrossMultiOneSmallThree (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hadj : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (ha : 3 ≤ (count (w.start alg.robots) 0))
    (hb : 2 ≤ (count (w.start alg.robots) 1))
    (hcSmall : (count (w.start alg.robots) 3) = 2) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  exact farCrossSmall_multiOneSmallThree axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 ha hb hcSmall

/-- **FarCross count branch ExactFive**: with the exact counts two, one, two on nodes `0`, `1`,
  `3` (five robots), the adversary has a round-robin execution that never gathers. Common setting:
  the 5-ring under the sequential round-robin scheduler without multiplicity detection; the start
  occupies exactly nodes `0`, `1`, `3`, with at least two robots on `0` and on `3`; the rule's
  answers are fixed on the three-node views of the pair robots (`h1`, `h2`) and on the far-robot
  four-node views (`hF2`, `hF3`), the isolated robot's view moves (`h3`), and one of the two
  adjacent four-node views stays (`hadj`). It restates `farCrossSmall_exactFive` under the name
  used by the FarCross case split in `FiveTowerMoveTTowardManyFarCross`. -/
theorem fiveTower_moveT_towardManyFarCrossExactFive (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hadj : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (ha : (count (w.start alg.robots) 0) = 2)
    (hb : (count (w.start alg.robots) 1) = 1)
    (hcSmall : (count (w.start alg.robots) 3) = 2) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  exact farCrossSmall_exactFive axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 ha hb hcSmall

/-- **FarCross count branch OneSmallZero**: with exactly two robots on node `0`, exactly one on
  node `1` and at least three on node `3`, the adversary has a round-robin execution that never
  gathers. Common setting: the 5-ring under the sequential round-robin scheduler without
  multiplicity detection; the start occupies exactly nodes `0`, `1`, `3`, with at least two robots
  on `0` and on `3`; the rule's answers are fixed on the three-node views of the pair robots
  (`h1`, `h2`) and on the far-robot four-node views (`hF2`, `hF3`), the isolated robot's view
  moves (`h3`), and one of the two adjacent four-node views stays (`hadj`). It restates
  `farCrossSmall_oneSmallZero` under the name used by the FarCross case split in
  `FiveTowerMoveTTowardManyFarCross`. -/
theorem fiveTower_moveT_towardManyFarCrossOneSmallZero (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hadj : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (ha : (count (w.start alg.robots) 0) = 2)
    (hb : (count (w.start alg.robots) 1) = 1)
    (hcLarge : 3 ≤ (count (w.start alg.robots) 3)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  exact farCrossSmall_oneSmallZero axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 ha hb hcLarge

/-- **FarCross count branch OneSmallThree**: with at least three robots on node `0`, exactly one
  on node `1` and exactly two on node `3`, the adversary has a round-robin execution that never
  gathers. Common setting: the 5-ring under the sequential round-robin scheduler without
  multiplicity detection; the start occupies exactly nodes `0`, `1`, `3`, with at least two robots
  on `0` and on `3`; the rule's answers are fixed on the three-node views of the pair robots
  (`h1`, `h2`) and on the far-robot four-node views (`hF2`, `hF3`), the isolated robot's view
  moves (`h3`), and one of the two adjacent four-node views stays (`hadj`). It restates
  `farCrossSmall_oneSmallThree` under the name used by the FarCross case split in
  `FiveTowerMoveTTowardManyFarCross`. -/
theorem fiveTower_moveT_towardManyFarCrossOneSmallThree (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hadj : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (ha : 3 ≤ (count (w.start alg.robots) 0))
    (hb : (count (w.start alg.robots) 1) = 1)
    (hcSmall : (count (w.start alg.robots) 3) = 2) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  exact farCrossSmall_oneSmallThree axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 ha hb hcSmall

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
