module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveOutCore

@[expose] public section

/-!
# Five-ring round-robin adversary: adjacent two-node view admits staying or moving away

| source | Lean name | status |
|---|---|---|
| Navarra2025Oblivious, Thm III.3, case lemma | `fiveTower_moveT_towardOneAdjacentEscape` | PROVED |

Proof: the greedy round-robin adversary `oc_exec` with `Bad` = gathered.  A sequential step
gathers only a lone robot at a node adjacent to the common node of all the others; its view
is `T = {0,1}` or `T' = {0,-1}`, and by `ha` one orientation keeps it off that node
(`oc_core1`, with `5 ≤ n` from `n = 5`).  The team is nonempty since the start is not gathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

theorem fiveTower_moveT_towardOneAdjacentEscape (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hng : ¬ Gathered (w.start alg.robots))
    (ha : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  have hk : 0 < alg.robots := by
    rcases Nat.eq_zero_or_pos alg.robots with h0 | h0
    · exact (hng fun i _ => absurd i.isLt (by omega)).elim
    · exact h0
  exact oc_exec axes hm hs ho alg w hk (fun c => Gathered c) hng
    (fun c a hc => oc_core1 (le_of_eq h5.symm) alg ha c hc a) (fun c hc => hc)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
