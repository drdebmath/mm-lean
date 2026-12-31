module

public import MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingAgentsLower
public import MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingUpper

@[expose] public section

/-!
# Black hole search, `dynamic-ring`: three agents are optimal (hub task 6388)

The row `obligation_optimal_agents_dynamic_ring`, proved at the variant's generated model
`model_dynamic_ring` (engine `Assemble/BlackHoleDynamic.lean`; audits: hub tasks 171 and 340).

| source | Lean name | status |
|---|---|---|
| [DiLuna2025DynamicBHS] Theorem 17 (p. 20), as used here: three agents with one pebble each locate the black hole on every dynamic ring | `three_agents_solve` | PROVED (from `DynamicRingUpper.algo_cost`, hub task 6384) |
| [DiLuna2025DynamicBHS] Theorem 2 (p. 6), as used here: an algorithm that solves every dynamic ring has at least three agents | `three_agents_needed` | PROVED (from `DynamicRingAgentsLower.two_agents_fail`, hub task 6383) |
| [DiLuna2025DynamicBHS] Theorem 18 (p. 20), the part on the number of agents: three agents are optimal | `obligation_optimal_agents_dynamic_ring : Claims.black_hole_search.obligation_optimal_agents_dynamic_ring_at_model` | PROVED |
| Theorem 18, the part on time, `Θ(n^1.5)` | | NOT STATED here (row `obligation_optimal_time_dynamic_ring`) |

**The statement.**  `AgentComplexityIs M 3` asks for an algorithm of at most three agents that
solves every admitted instance (and admits one), and that every algorithm that solves all admitted
instances has at least three agents.  All rings of `n ≥ 3` nodes are admitted.  The lower half
is applied on the ring of four nodes, the smallest one that Theorem 2 (`n > 3`) covers; on the
ring of three nodes two agents suffice (`DynamicRingAgentsLower.class_met`).

**Declared deviations.**  None beyond those of the two files combined here: the model readings
D3-D7 of the audits, and the timer version of the paper's algorithm in `DynamicRingUpper`.

[DiLuna2025DynamicBHS]: https://arxiv.org/abs/2005.07453
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingAgentsOptimal

open MobilityMatters.Assemble.BlackHoleDynamic
open MobilityMatters.Survey.BlackHoleSearch.Models

/-- **Upper half** ([DiLuna2025DynamicBHS] Theorem 17, p. 20): the three-agent algorithm
`DynamicRingUpper.algo` locates the black hole on every dynamic ring. -/
theorem three_agents_solve (w : DRingInst) :
    model_dynamic_ring.Solves DynamicRingUpper.algo w := by
  intro b hb miss hm
  obtain ⟨T, -, h⟩ := DynamicRingUpper.algo_cost w b hb miss hm
  exact ⟨T, h⟩

/-- **Lower half** ([DiLuna2025DynamicBHS] Theorem 2, p. 6): an algorithm that locates the black
hole on every dynamic ring has at least three agents, since two fail on the ring of four nodes. -/
theorem three_agents_needed (alg : SizeAlgo)
    (hall : ∀ w : DRingInst, model_dynamic_ring.admits alg w → model_dynamic_ring.Solves alg w) :
    3 ≤ alg.k := by
  by_contra hk
  exact DynamicRingAgentsLower.two_agents_fail 4 le_rfl 0 .tokens 1 .seeing (alg.P 4 2) alg.k
    (by omega) (hall ⟨4, by norm_num, 0⟩ (ring_footprint_connected 4 (by norm_num)))

/-- **[DiLuna2025DynamicBHS] Theorem 18 (p. 20), number of agents**: three co-located agents are
optimal for black hole search on dynamic rings. -/
theorem obligation_optimal_agents_dynamic_ring :
    Claims.black_hole_search.obligation_optimal_agents_dynamic_ring_at_model :=
  ⟨⟨DynamicRingUpper.algo, le_rfl, ⟨(⟨3, le_rfl, 0⟩ : DRingInst), ring_footprint_connected 3 le_rfl⟩,
    fun w _ => three_agents_solve w⟩, three_agents_needed⟩

end MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingAgentsOptimal
