# Maximal independent set by agents (`mis-agents`): the status of the obligations

Family: "Maximal independent set by agents" (`../MobilityMatters/data/problems/mis-agents.json`),
model `mobile-agents-on-graphs`.  Three variants: `known-n-delta` (the **standard** one),
`no-knowledge` and `rooted`.  The two measures of the family are **time** (rounds until the
agents have settled on the nodes of a maximal independent set) and **memory** (bits per
agent).

**The goals and the measures are formalised**, once, in
`MobilityMatters/Survey/MisAgents/Goal.lean`:

* the goals, one definition per reading, all of them on top of
  `MobilityMatters/Common/Goals.lean` and `MobilityMatters/Common/Round.lean`:
  `SettlesOnMIS` (the agents settle on the nodes of a maximal independent set),
  `Goal` (that, and every agent knows its part of the output) and `TerminatingGoal`
  (that, and the agents stop for good) -- plus the goal of each variant,
  `KnownNDeltaGoal` and `NoKnowledgeGoal`, which are the same goal;
* the spec predicate of the family, `MobilityMatters.Specs.IsMaximalIndependent`
  (the one tagged `-- problem: mis-agents`), is **reused**, not restated:
  `isMaximalIndependent_iff_independence_dominating` reads it as the independence
  together with the domination of `MobilityMatters.Specs.IsDominating`;
* the measures: the **time** (`SettlingTime`, built on
  `MobilityMatters.Goals.FirstTime`) and the **memory** (`MemoryBits`, with
  `memoryBits_le_of_logMemory` and `memoryBits_bigO_log` for the `O(log n)` shape);
* the goal read on an execution of the Look--Compute–Move engine
  (`ExecutionGoal`), with the system's light carrying the agent's **decision**;
* the sanity lemmas: each goal is met on the trivial instance (the one-node graph,
  with the agent on it) and in the toy execution of the system, and each goal fails on
  the two-node graph, where the two agents stand on the two adjacent nodes and never
  move -- so no goal is vacuous; and the inclusions between the goals are proved (the
  terminating goal implies the goal of the family, which implies the goal without the
  knowledge requirement);
* the **defaults**: the axes the family ignores (`count`, `faults`, `node-memory`,
  `node-ids`, `algorithm`) take the standard values of the model
  (`DefaultAssumptions`), and the assumptions the survey records for the two variants
  are exactly those of `Claims.mis_agents`.

**The models.**  Every obligation of the survey is a statement over a `Formalization.Model`
of one variant (`MobilityMatters/Formalization/Framework.lean`).  The variants `no-knowledge`
and `rooted` have generated models (`MobilityMatters/Survey/MisAgents/Models/NoKnowledge.lean`,
`Models/Rooted.lean`, from `scripts/generate_models.py`), which read the per-round goal
`Survey.MisAgents.GoalAt`; their rows are credited only through the bound statements
`Formalization/Bound/MisAgents/{NoKnowledge,Rooted}.lean` (`<row>_at_model`).  The variant
`known-n-delta` has no model: `knowledge = n-delta` is not implemented by `generate_models.py`
(the engine gives the program neither `n` nor `Δ`; planned task 141), so its two rows are
RESULT_NOT_STATED (hub task 281, coordinator ruling of 23 Nov 2026).

| obligation | the Lean name | the paper | the goal it is about | status |
|---|---|---|---|---|
| Maximal independent set by agents who know `n` and `Δ`, in `O(nΔ log n)` rounds with `O(log n)` bits (introductory bound) | `Claims.mis_agents.obligation_Pattanayak2024MIS_known_n_delta_0` | [Pattanayak2024MIS] | — (no model) | NOT STATED (no model; hub task 281, planned task 141) |
| Maximal independent set by agents who know `n` and `Δ`, in `O(n log² n + DΔ log n)` rounds with `O(log n)` bits (best bound) | `Claims.mis_agents.obligation_Kshemkalyani2026Leader_known_n_delta_1` | [Kshemkalyani2026Leader] | — (no model) | NOT STATED (no model; hub task 281, planned task 141) |
| Maximal independent set by agents who know no graph parameter, in `O(nΔ)` rounds with `O(n log n)` bits (introductory bound) | `Claims.mis_agents.obligation_Kshemkalyani2024AgentLE_no_knowledge_0` | [Kshemkalyani2024AgentLE] | `GoalAt` over `model_no_knowledge` | PROVED (`RowsNoKnowledgeRemaining.obligation_Kshemkalyani2024AgentLE_no_knowledge_0`) — hub task 897, accepted 11 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY |
| Maximal independent set by agents who know no graph parameter, in `O(max{n log² n, m})` rounds with `O(log n)` bits (best bound) | `Claims.mis_agents.obligation_Kaur2026MIS_no_knowledge_1` | [Kaur2026MIS] | `GoalAt` over `model_no_knowledge` | STATED ONLY |
| Maximal independent set by agents placed on one node (rooted), in `O(nΔ)` rounds with `O(log n)` bits (Thm 3.1) | `Claims.mis_agents.obligation_Pattanayak2024MIS_rooted_0` | [Pattanayak2024MIS] | `GoalAt` over `model_rooted` | PROVED (`RowsRootedRemaining.obligation_Pattanayak2024MIS_rooted_0`) — hub task 898, accepted 8 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY |

Two further points, for the reader of this file:

* The **optimality** claims of the family are **not** obligations in
  `Claims.mis_agents`: the survey records both the *time* and the *memory* measure of
  both variants as "unknown" ("No lower bound recorded"), and the generator states no
  proposition for them.  They are therefore not rows of the table above; the measures
  themselves are formalised, as `SettlingTime` and `MemoryBits`.  The one lower bound
  the survey's own primer records -- "some agent must walk almost the whole diameter",
  which is the survey's own argument and not a paper's -- is not a claim of the family
  either.
* The two obligations whose **time** bound the generator could not read off
  (`O(n log² n + DΔ log n)` and `O(max{n log² n, m})`) leave that measure
  unconstrained (`Bound.finite`); the survey's own bounds are in the text of
  `Claims.mis_agents` above those obligations.

[Pattanayak2024MIS]: https://doi.org/10.1145/3631461.3631543
[Kaur2026MIS]: https://doi.org/10.1007/s42979-026-04726-x
[Kshemkalyani2024AgentLE]: https://doi.org/10.4230/LIPIcs.DISC.2024.50
[Kshemkalyani2026Leader]: https://doi.org/10.1016/j.tcs.2025.115578

## Generator switch (6 Nov 2026): the team comes from the instance

The models are now `Assemble.GraphAgentsTeam.assembleT` (`scripts/generate_models.py`, `GRAPH_AGENTS_TEAM_FAMILIES`): an algorithm is one index-free program, run by the team of the instance (`model_<variant>_teamAt`), admitted on every well-formed instance. The generated obligations are `∃ alg C, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) …`, i.e. `ClaimT` with the precondition `k = n` as an
instance predicate (`scripts/formalize.py`, `agents_k_eq_n_team_shape`): the survey's statement
of the family, and its sources, place exactly `n` agents on the `n` nodes, so one program must
meet the goal, within the bounds, on every admitted instance with as many agents as nodes. The knowledge `n-delta` of the variant `known-n-delta` is still not given to the program (`knowledge = n-delta` is not implemented by `generate_models.py`; planned task 141). Every row of the family is STATED ONLY before and after the switch; no row changes status.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Kaur2026MIS_no_knowledge_1` | `no-knowledge` | The survey records mis agents [Kaur2026MIS] with $O(\log n)$ memory, $O(\max\{n\log^2 n,m\})$ time. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_Kshemkalyani2024AgentLE_no_knowledge_0` | `no-knowledge` | The survey records mis agents [Kshemkalyani2024AgentLE] with $O(n\log n)$ memory, $O(n\Delta)$ time. | PROVED (`RowsNoKnowledgeRemaining.obligation_Kshemkalyani2024AgentLE_no_knowledge_0`) — hub task 897, accepted 11 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Kshemkalyani2026Leader_known_n_delta_1` | `known-n-delta` | The survey records mis agents [Kshemkalyani2026Leader] with $O(\log n)$ memory, $O(n\log^2 n+D\Delta\log n)$ time. | NOT STATED (no model: RESULT_NOT_STATED, hub task 281, coordinator ruling of 23 Nov 2026; restated by planned task 141). Before: STATED ONLY — no proof found for the generated obligation. Since 6 Nov 2026 the generated time slot carries the source's bound with `D` (`Model.diameter`; `proof/generator-dropped-bounds-2026-11-06.md` §10); it was `Bound.finite`. |
| `obligation_Pattanayak2024MIS_known_n_delta_0` | `known-n-delta` | The survey records mis agents [Pattanayak2024MIS] with $O(\log n)$ memory, $O(n\Delta\log n)$ time. | NOT STATED (no model: RESULT_NOT_STATED, hub task 281, coordinator ruling of 23 Nov 2026; restated by planned task 141). Before: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Pattanayak2024MIS_rooted_0` | `rooted` | The survey records mis agents [Pattanayak2024MIS] with $O(\log n)$ memory, $O(n\Delta)$ time. | PROVED (`RowsRootedRemaining.obligation_Pattanayak2024MIS_rooted_0`) — hub task 898, accepted 8 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |

## Variants with no model (12 Nov 2026, defect queue item 38)

Since 12 Nov 2026 the generator gives no model to a variant whose effective value of an axis is one the engine carries but never reads (`UNIMPLEMENTED_VALUES` in `scripts/generate_models.py`; assumption audit of 12 Nov 2026, item 11).  Every obligation of such a variant is stated only; the theorems that used its model were removed (a `True` placeholder or a congruence between models).  This table overrides the rows above.

| Obligation | Variant | Status |
|---|---|---|
| `obligation_Pattanayak2024MIS_known_n_delta_0` | `known-n-delta` | NOT STATED (no model: RESULT_NOT_STATED, hub task 281, coordinator ruling of 23 Nov 2026; restated by planned task 141). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = n-delta`: the graph-agent engine does not give `n` and `Δ` to the program (the value would be read as `none`). Before: STATED ONLY |
| `obligation_Kshemkalyani2026Leader_known_n_delta_1` | `known-n-delta` | NOT STATED (no model: RESULT_NOT_STATED, hub task 281, coordinator ruling of 23 Nov 2026; restated by planned task 141). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = n-delta`: the graph-agent engine does not give `n` and `Δ` to the program (the value would be read as `none`). Before: STATED ONLY |


## Audit #281 (23-24 Nov 2026)

No-knowledge (Kshemkalyani2024AgentLE Thm 20 p.22, Kaur2026MIS Thm 1 p.28) and rooted (Pattanayak2024MIS Thm 3.1 p.5) rows match their sources in data; credited only through Bound/MisAgents/{NoKnowledge,Rooted}.lean `_at_model` (HEAD re-check 24 Nov: no effect). Declared model deviations (MODEL_NOTES): agents see a degree bound D >= Delta and rows read D; time is stabilisation, not termination; ids in [1,n^2] only; entry port and identifier counted in memory (an Omega(log n) memory bound follows from the identifier charge alone: an engine artefact, not the source's lower bound); co-located write N1 for AgentLE. The known-n-delta rows (Pattanayak2024MIS Thms 3.4/3.5, Kshemkalyani2026Leader Thm 3) are RESULT_NOT_STATED: no model, the engine gives the program neither n nor Delta (planned task 141). Optimality entries: status unknown, none stated. Follow-up: ModelSanity facts (planned #1057).
