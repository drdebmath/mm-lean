module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOutEndInFreeze
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOutEndInShuttle
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOutEndInBounce
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOutEndInMidMove

@[expose] public section

/-!
# The 5-ring tower start, pair robots toward, hole-neighbours step out: case EndIn (ends of three consecutive always step in)

Piece of hub task 1540 (`RingRRUC.fiveTower_moveT_towardManyAdjOut`, via 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Known rule values: `V1 = {0,1,3}` fwd and `V2 = {0,2,4}` bwd (pair robots on `0`, `1` always cross to the partner), `V3 = {0,2,3}` moves (the robot on `3` of `{0,1,3}` steps to `2` or `4`, adversary's choice), `M1 = {0,2,3,4}` bwd and `M4 = {0,1,2,3}` fwd (in a four-node configuration a robot next to the hole always steps OUT, to the far node beside it).  Further views: `M2 = {0,1,3,4}`, `M3 = {0,1,2,4}` (far robot, two steps from the hole: `M2`/fwd and `M3`/bwd step toward the hole); three consecutive nodes: middle view `{0,1,4}`, end views `{0,1,2}` and `{0,3,4}` (`{0,1,2}`/bwd and `{0,3,4}`/fwd step OUT of the block, `{0,1,2}`/fwd and `{0,3,4}`/bwd step IN, onto the middle node).

Case: far robots never step toward the hole and the end robots of three consecutive nodes always step in, onto the middle node (`move {0,1,2} = fwd`, `move {0,3,4} = bwd`).  Exhaustive search (`python3 ownscratch/lane1/t1540/t4.py`, k ≤ 7) finds a run for every rule of this case; it uses the two-adjacent view `{0,1}`/`{0,4}` (mask `1`/`8`) and the order `01033` pattern (the `a-1` first robots on `0`, one on `1`, the last on `0`, the other robots on `1`, then all on `3`) or `010303`/`0103033` when the middle robot moves.  Round 1 ends in three consecutive `{4,0,1}` (`b` on `0`, `a` on `1`, `c` on `4`); the ends then drain into the middle, giving two adjacent nodes.  Split further by the middle view and the two-adjacent views, with an explicit adversary per case.  Trace: `python3 ownscratch/lane1/t1540/tr2.py "{13:0,11:0,9:0,3:1,12:-1,1:0,8:0}" any 2,1,2 3,1,3`.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndIn` | PROVED from the subtasks below |
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndInFreeze` | PROVED in subtask #2819 (its own file) |
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndInShuttle` | PROVED in subtask #2820 (its own file) |
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndInBounce` | PROVED in subtask #2821 (its own file) |
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndInMidMove` | PROVED in subtask #2822 (its own file) |

Proof (hub task 2434).  Split by the middle view `{0,1,4}` and, when it stays, by the
two-node view `{0,1}` (mirror `{0,4}`): stay (Freeze, #2819), fwd onto the other node
(Shuttle, #2820), bwd away from it (Bounce, #2821); a moving middle robot is MidMove (#2822).
Exhaustive search (k ≤ 7, every value of `M2`, `M3`) finds a non-gathering run in each case.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

theorem fiveTower_moveT_towardManyAdjOutEndIn (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hM2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .fwd)
    (hM3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .bwd)
    (hf12 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd)
    (hb34 : alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hmid : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay
  · cases hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0)
    · exact fiveTower_moveT_towardManyAdjOutEndInFreeze axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hM2 hM3 hf12 hb34 hmid hT
    · exact fiveTower_moveT_towardManyAdjOutEndInShuttle axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hM2 hM3 hf12 hb34 hmid hT
    · exact fiveTower_moveT_towardManyAdjOutEndInBounce axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hM2 hM3 hf12 hb34 hmid hT
  · exact fiveTower_moveT_towardManyAdjOutEndInMidMove axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hM2 hM3 hf12 hb34 hmid

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
