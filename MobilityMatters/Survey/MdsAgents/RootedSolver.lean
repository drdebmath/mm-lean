module

public import MobilityMatters.Survey.MdsAgents.Models.NoKnowledge
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.MdsAgents.RootedBridge

@[expose] public section

/-!
# A rooted MDS program over `model_no_knowledge` (subtask of hub task 446)

The row `obligation_Chand2023Cover_no_knowledge_0` ([Chand2023Cover] Theorem 1, PDF p. 11: from a
rooted start, `k = n` agents mark a minimal dominating set, with an agent on every node, in
`O(m)` rounds with `O(log n)` bits) is proved in `Survey/MdsAgents/Rows/NoKnowledge.lean`
directly from `RootedBridge.mds_rooted_bridge`, adding the identifier charge
`⌈log₂ (k + labelBound)⌉ ≤ 2 log₂ n + 3` of `.powTeam 2`. This module only packages that bridge
as an existence statement (`mds_rooted_solver`); it is **not** on the row's import path (the row
file imports `RootedBridge`, and its import closure is already at the budget of 60).

| source | Lean name | status |
|---|---|---|
| [Chand2023Cover] Theorem 1 (rooted, `k = n`; `O(m)` rounds, `O(log n)` bits), as one uniform program of the model | `mds_rooted_solver` | PROVED (from hub subtasks 643 `RootedProgram.MRun.final`/`MRun.ent_valid` and 644 `RootedBridge.mds_rooted_bridge`) |

**The program** (`RootedProgram.mdsProgram`, hub split of 21 Nov 2026): the group DFS of
`Survey/Dispersion/GroupDFS.lean` ([Augustine2018Tradeoffs] §4) in which every new settler first
checks all ports of its node for a black agent (two rounds per port) while the group waits, and
turns black iff it saw none; the black nodes are the greedy maximal independent set in the
settling order, hence a minimal dominating set ([Chand2023Cover] Sec. 3 is not followed literally).
Time `≤ 8 ∑ deg + 4 n + 8 = O(m)` rounds; memory: a role in `Fin 9` and a port of the agent's
node, so `O(log n)` bits, independent of the degree bound `D`.

**Declared deviations of the audits #280 / #127 relied on** (carried by subtask 644): the program
receives the degree bound `D` of the instance (it never stores a value of size `D`); the time is
the stabilisation time (the goal is read in a round); the view shows the co-located agents'
lights (finding E4); one exchange per round (E3).
-/

namespace MobilityMatters.Survey.MdsAgents.RootedSolver

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.MdsAgents.Models

/-- **A rooted MDS program**: one uniform program of `axes_no_knowledge` that, on every
admitted instance with a rooted start and `k = n`, meets the goal of the family (`Solves`:
an agent on every node and the black agents on a minimal dominating set, from some round on;
registers bounded), within `K m + K` rounds (a uniform bound), with at most `K log₂ n + K`
bits before the identifier charge. -/
theorem mds_rooted_solver :
    ∃ alg : parts_no_knowledge.UniformAlgo, ∃ K : ℕ,
      ∀ w : GraphAgentInstance,
        parts_no_knowledge.instanceOk axes_no_knowledge w →
        MobilityMatters.Graphs.Rooted w.start → w.team = w.n →
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).Solves alg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).time alg w ≤
          K * instanceEdges w + K ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).timeBounded alg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).bits alg w ≤
          K * Nat.log2 w.n + K :=
  ⟨RootedBridge.mdsAlg, RootedBridge.mds_rooted_bridge⟩

end MobilityMatters.Survey.MdsAgents.RootedSolver
