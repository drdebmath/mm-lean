# Leader election by agents (`leader-election-agents`): the obligations of the family

Family: "Leader election by agents" (`../MobilityMatters/data/problems/leader-election-agents.json`),
model `mobile-agents-on-graphs`.  Two variants: `no-knowledge` (the standard one) and
`known-n-delta`.  The two measures of the family are **time** (the number of rounds
until the election is settled) and **memory** (the bits of persistent memory per
agent).

**The goals and the measures are formalised**, once, in
`MobilityMatters/Survey/LeaderElectionAgents/Goal.lean`:

* the goal of the family, which is the spec predicate of the family,
  `MobilityMatters.Specs.ElectsLeader` (the one tagged
  `-- problem: leader-election-agents`), reused and not restated: `Goal` (the family
  goal), and one name per variant, `GoalNoKnowledge` and `GoalKnownNDelta`
  (`goalNoKnowledge_iff_spec`, `goalKnownNDelta_iff_spec` say that each of them *is*
  the spec predicate);
* the readings of the goal: `GoalForever` (the election holds for ever, with the same
  leader -- `goal_iff_goalForever` proves that it is the same statement), and
  `TerminatingGoal` (the election is settled and the agents stop for good --
  `terminatingGoal_imp_goal`); and the reading on an execution of the Look--Compute--Move
  engine of `MobilityMatters/Common/Round.lean`, `ExecutionElectsLeader`
  (`executionElectsLeader_of_flag`);
* the measures: the **time**, `ElectionTime` (the first round from which the election
  holds with a fixed leader; `electionTime_spec`, `electionTime_min`,
  `electionTime_le_iff`, `electionTime_unique_leader`), and the **memory**,
  `MemoryBits` (the number of bits of the agent's internal state, `Common.bits`), with
  the shape of an `O(log n)` bound, `Problems.LogMemory` (`memoryBits_le_of_logMemory`),
  and the cost of the **identifier** itself, `IdBits`;
* the **defaults** of the family: the standard values of the axes it records
  (`NoKnowledgeAssumptions`, `KnownNDeltaAssumptions`) and the values of the axes it
  **ignores** (`count`, `faults`, `node-memory`, `node-ids`, `algorithm`: `k ≤ n`
  agents, no faults, no node memory, anonymous nodes, a deterministic algorithm);
  `variant_assumptions` checks the assumptions against the ones the survey records in
  `MobilityMatters/Formalization/Claims.lean`;
* the **sanity** lemmas: the goal is met on the trivial instance -- two agents on one
  node, the one with the smaller identifier the leader (`trivial_electsLeader`), and on
  the rooted execution of the toy system of the family (`rootedExec_electsLeader`) --
  and it is **not** true of every run: the two agents of a dispersed start, each alone
  at its node, both claim the leadership (`dispersed_not_electsLeader`), a run in which
  nobody claims it fails as well (`silent_not_electsLeader`), and the general symmetry
  obstruction is `not_electsLeader_of_agreeing`.

**The models of the variants are missing.**  Every obligation of the survey is a
statement over a `Formalization.Model` of one variant
(`MobilityMatters/Formalization/Framework.lean`), and no such model exists yet: they
are PENDING, one per variant, in
`MobilityMatters/Survey/LeaderElectionAgents/<Variant>.lean`.  The Look--Compute--Move
system of the agents of the model is PENDING too, in
`MobilityMatters/Graphs/AgentsRound.lean`, and the port-labelled graphs in
`MobilityMatters/Graphs/Topology.lean` (both files exist but do not compile yet).  So
every obligation below is **PENDING model**: the goal it is about is stated and
machine-checked, but the model that would make the obligation a proposition about
algorithms is not written yet.

| variant | the obligation of the survey | the Lean name | the goal it is about | status |
|---|---|---|---|---|
| `no-knowledge` | result [Kshemkalyani2024AgentLE] (introductory): the agents elect a leader in `O(m)` rounds with `O(n log n)` bits per agent | `Claims.leader_election_agents.obligation_Kshemkalyani2024AgentLE_no_knowledge_0` | `GoalNoKnowledge`, with the time measure `ElectionTime` and the memory measure `MemoryBits` | PENDING model |
| `no-knowledge` | result [Kshemkalyani2025NearLinear]: the agents elect a leader with `O(log n)` bits per agent, in `O(n log² n)` rounds | `Claims.leader_election_agents.obligation_Kshemkalyani2025NearLinear_no_knowledge_1` | `GoalNoKnowledge` | PENDING model |
| `no-knowledge` | result [Chand2026MDS] (best): the agents elect a leader in `O(n)` rounds with `O(log n)` bits per agent | `Claims.leader_election_agents.obligation_Chand2026MDS_no_knowledge_2` | `GoalNoKnowledge` | PENDING model |
| `known-n-delta` | result [Kshemkalyani2026Leader] (best): with `n` and `Δ` known, the agents elect a leader in `O(n log² n + D Δ log n)` rounds with `O(log n)` bits per agent | `Claims.leader_election_agents.obligation_Kshemkalyani2026Leader_known_n_delta_0` | `GoalKnownNDelta` | PENDING model |

Two further points, for the reader of this file:

* The **optimality claims** of the family (the `time` measure is *unknown*, and the
  `memory` measure is *unknown* -- "`Ω(log n)` for distinct identifiers is folklore, not
  recorded here") are **not** obligations in `Claims.leader_election_agents`: the
  generator states no proposition for them, because the survey records them as
  unknown.  They are therefore not rows of the table above; the two measures they
  speak of are formalised nonetheless, as `ElectionTime` and `MemoryBits`.
* The family has **one** goal in both of its variants: the two variants differ only in
  the `knowledge` axis (`none` and `n-delta`), and the goal of the leader election is
  the same in both.  This is why the file gives the family goal once (`Goal`) and one
  name per variant, each of which is that very predicate.
* The survey's third idea for the family -- the **symmetry obstruction**, "no
  deterministic algorithm elects a leader among identical agents on a ring of 6 nodes,
  no matter how many rounds it uses or how much memory the agents have" -- is not an
  obligation of the family either (the catalogue records no lower bound, and the model
  of the family gives the agents distinct identifiers).  Its content is the lemma
  `not_electsLeader_of_agreeing`: if the agents all agree on who the leader is, the
  goal cannot hold.  This is why the `ids = unique` assumption of both variants is
  essential.

[Kshemkalyani2024AgentLE]: https://arxiv.org/abs/2403.13716
[Kshemkalyani2025NearLinear]: https://doi.org/10.65109/BKZJ3357
[Kshemkalyani2026Leader]: https://doi.org/10.1016/j.tcs.2025.115578
[Chand2026MDS]: https://doi.org/10.1007/978-3-032-16632-6_3

## Generator switch (6 Nov 2026): the team comes from the instance

The models are now `Assemble.GraphAgentsTeam.assembleT` (`scripts/generate_models.py`, `GRAPH_AGENTS_TEAM_FAMILIES`): an algorithm is one index-free program, run by the team of the instance (`model_<variant>_teamAt`), admitted on every well-formed instance. The generated obligations are `∃ alg C, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) …`, i.e. `ClaimT` with the precondition `k = n` as an
instance predicate (`scripts/formalize.py`, `agents_k_eq_n_team_shape`): the survey's statement
of the family, and its sources, place exactly `n` agents on the `n` nodes, so one program must
meet the goal, within the bounds, on every admitted instance with as many agents as nodes. The knowledge `n-delta` of the variant `known-n-delta` is still not given to the program (the old assembler's limitation, `Assemble/GraphAgents.lean`, "the knowledge axis"). Every row of the family is STATED ONLY before and after the switch; no row changes status.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Chand2026MDS_no_knowledge_2` | `no-knowledge` | The survey records leader election agents [Chand2026MDS] with $O(\log n)$ memory, $O(n)$ time. | PROVED (`RowsNoKnowledge.obligation_Chand2026MDS_no_knowledge_2`) — hub task 445, accepted 29 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: stabilisation instead of termination, `D` is told to the program, labels in `[0, n + n^2)`, and the program is our own, not the one of the paper. Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Kshemkalyani2024AgentLE_no_knowledge_0` | `no-knowledge` | The survey records leader election agents [Kshemkalyani2024AgentLE] with $O(n\log n)$ memory, $O(m)$ time. | PROVED (`RowsNoKnowledgeRemaining.obligation_Kshemkalyani2024AgentLE_no_knowledge_0`) — hub task 896, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Kshemkalyani2025NearLinear_no_knowledge_1` | `no-knowledge` | The survey records leader election agents [Kshemkalyani2025NearLinear] with $O(\log n)$ memory, $O(n\log^2 n)$ time. | PROVED (`RowsNoKnowledge.obligation_Kshemkalyani2025NearLinear_no_knowledge_1`) — hub task 445, accepted 29 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: stabilisation instead of termination, `D` is told to the program, labels in `[0, n + n^2)`, and the program is our own, not the one of the paper. Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Kshemkalyani2026Leader_known_n_delta_0` | `known-n-delta` | The survey records leader election agents [Kshemkalyani2026Leader] with $O(\log n)$ memory, $O(n\log^2 n+D\Delta\log n)$ time. | NOT STATED (hub task 271, ruling R6 of 18 Nov 2026; withdrawn, `RESULT_NOT_STATED`): no model (`knowledge = n-delta` not implemented); restated by planned task 141. |

## Variants with no model (12 Nov 2026, defect queue item 38)

Since 12 Nov 2026 the generator gives no model to a variant whose effective value of an axis is one the engine carries but never reads (`UNIMPLEMENTED_VALUES` in `scripts/generate_models.py`; assumption audit of 12 Nov 2026, item 11).  Every obligation of such a variant is stated only; the theorems that used its model were removed (a `True` placeholder or a congruence between models).  This table overrides the rows above.

| Obligation | Variant | Status |
|---|---|---|
| `obligation_Kshemkalyani2026Leader_known_n_delta_0` | `known-n-delta` | NOT STATED (hub task 271, ruling R6 of 18 Nov 2026; withdrawn, `RESULT_NOT_STATED`): no model (`knowledge = n-delta` not implemented); restated by planned task 141. |

## Audit #271 (20 Nov 2026)

- no-knowledge: K24 O(m)/O(n log n), K25 O(n log² n)/O(log n), C26 O(n)/O(log n): STATED ONLY. Bounds
  match the sources (#271); C26's is a remark (Remark 4.5 + Lemma 4.3, p.10), not a theorem. Declared
  deviations: programs receive the degree bound D; time is stabilisation, the sources' is termination.
  Optimality: memory unknown (Ω(log n) only via the identifier, E7; papers cite dispersion bounds); time
  unknown (no agent-model LE lower bound; K25's "optimal up to log² n" rests on a dispersion bound).
  Engine finding E6 (co-located writes) recorded in the model notes.
- known-n-delta: K26 Thm 1 O(n log² n + DΔ log n)/O(log n): NOT STATED (no model: n, Δ not given;
  #129 F0), withdrawn (eb497487). Statement faithful (#271); dominated by the no-knowledge results C26
  and K25.
