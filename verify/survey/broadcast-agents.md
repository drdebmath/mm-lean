# Broadcast by agents in dynamic graphs: the status of the family's obligations

**6 November 2026, latest (the bipartite and grid adversaries).** Rows 14 and 19 are PROVED over
the generated models, as generated (`NeedsAgentsWorst`), so every agent lower bound of the
family is now discharged. Three new files, imported by `Proofs.lean`:

* `Survey/BroadcastAgents/Confine.lean`: the common step. If every edge of the snapshot between
  two regions starts at a hole, no agent changes region in that round (`region_next`); if the
  source agent's region then holds no ignorant agent, nobody is informed (`informed_next_of_sep`);
  an invariant kept by every round leaves broadcast impossible (`never_broadcast`).
* `Survey/BroadcastAgents/BipartiteLower.lean`, **row 14** ([Das2026Broadcast], Lemma 6.3). At size
  `N + 6` the adversary picks `K_{3,N+3}` (`bipG`: the side `{0, 1, 2}` and the side
  `{3, …, N + 5}`) and the start of the lemma (`bipStart`: the source agent on `0`, the ignorant
  agent `a` on `a + 4`). The regions are the source's `X = {0, 3}`, `Y = {1, 4}` and `Z` the rest.
  Each round the snapshot (`cutBip`) keeps the edges inside the regions and the edges between
  *bridge* nodes: `Y`, the hole of `X` and a hole of `Z`. `Z` has `n - 4` nodes and at most
  `n - 5` ignorant agents, so it has a hole (`exists_z`). The snapshot is connected for every
  choice of the two holes (`cutBip_connected`), every edge between two regions joins two holes,
  and so the source agent stays in `X` and every ignorant agent in `Z` (`bip_inv_next`). This
  gives `bip_lower` (every team `k ≤ n - 4`, every algorithm) and then
  `lb_bipartite_worst`. Non-vacuous: `lb_bipartite_worst_nonvacuous` (`holeProgram` solves
  `K_{3,N+3}` with `n - 3` agents at every size of the shape, by `hole_solves`).
* `Survey/BroadcastAgents/GridLower.lean`, **row 19** ([Das2026Broadcast], Lemmas 5.4–5.5). At
  size `(N + 3)²` the adversary picks the `(d + 1) × (d + 1)` grid, `d = N + 2` (`gridG`, an
  `IsGrid` by `finProdFinEquiv`). For a team `k < (√n − 1)² + 1`, that is `k ≤ d²`, the start
  (`gridStart`) puts the source agent on the row `0` and the ignorant agents on the rows
  `1, …, d`, at most `d` on a row, filled from the row `d` up. Each round the snapshot (`comb`)
  keeps every row and one *rung* between consecutive rows. The rung between the rows `0` and `1`
  joins two holes (`holeCol`), so the source agent stays on the row `0` and no ignorant agent
  reaches it. The rung between the rows `j` and `j + 1` hangs below the node of the row `j + 1`
  with the fewest agents (`minCol`). The comb is connected for every choice of rungs
  (`comb_connected`). The invariant (`GInv`) says that the rows `0, …, j` hold at most `j·d`
  agents for `1 ≤ j ≤ d`. Only the `μ` agents below the rung can enter those rows in a round
  (`T_next_le`), and when `μ ≥ 1` the row `j + 1` holds at least `(d + 1)μ` agents
  (`row_count_ge`), so the bound is kept (`ginv_next`). At `j = 1` the bound leaves two holes on
  the row `1`, one of them not below the source agent, which gives the hole-to-hole rung
  (`exists_holeCol`). This is the source's two-part argument (Theorem 5.1 for the two bottom
  rows, Lemma 5.4's induction on the rows of `G1`) written as one inequality per row. Its bound,
  `k < (L − 1)(W − 1)` ignorant agents, is here `k ≤ d²` agents with the source agent. This gives
  `grid_lower` and `lb_grid_worst`. Non-vacuous: `lb_grid_worst_nonvacuous` (`holeProgram`
  solves the same square grid with `n - 3` agents, at least the threshold, at every size of the
  shape).

The adversaries depend on the state only, never on the algorithm, so every program fails, as
`NeedsAgentsWorst` requires. Axioms of the new row theorems and of the non-vacuity theorems:
`propext`, `Classical.choice`, `Quot.sound`.

**6 November 2026, later (generator repairs applied).** `scripts/formalize.py` now states the
four agent lower bounds of [Das2026Broadcast] for the dynamic variants as worst cases over the
graphs of a size (`BROADCAST_WORST_CASE`; the Framework shape `NeedsAgentsWorst` of
`Formalization/TeamFromInstance.lean`): for sizes as large as one likes, every team below the
bound that the variant admits at that size has an admitted instance of that size and team on
which **every** program fails. The instance (graph and start) is the adversary's, as in the
source, so no graph or start class is needed in the model. The per-instance shape is kept only
for row 12 (`BROADCAST_PER_INSTANCE`: `K_n` from every start is the source's claim), and the
generator stops on any other per-instance agent bound of the family. Row 17 is text only
(`BROADCAST_TEXT_ONLY`). New file `Survey/BroadcastAgents/WorstCase.lean` (imported by
`Proofs.lean`):

* row 4 is PROVED: the adversary picks `K_n` (`topInstance`), and the argument of row 12 works in
  every 1-interval variant once the graph is `⊤` (`top_lower`); non-vacuous
  (`lb_dynamic_worst_nonvacuous`: `holeProgram` solves `K_n` with `n - 1` agents at every size of
  the shape);
* row 16 is PROVED: the adversary picks `Q_{N+3}` and a separated start (`cubeInstance`: the
  source on `0…0`, every ignorant agent in the half whose first bit is `1`;
  `cubeInstance_halfStart`), then `hypercube_lower_halfStart`; non-vacuous as before;
* rows 14 and 19 are now faithful and STATED ONLY: Lemma 6.3's adversary on `K_{a,b}` and the grid
  adversary of Lemmas 5.4–5.5 are not formalised;
* row 17 is VACUOUS (`True`): the question asks for the least team as a function of `n`.

Axioms of the new row theorems: `propext`, `Classical.choice`, `Quot.sound`.

**6 November 2026 (the hole program; the hypercube adversary).** Rows 3, 11, 13, 15 and 18 are
PROVED over the generated models, as generated, by **one** uniform program,
`HoleProgram.holeProgram` (`Survey/BroadcastAgents/HoleProgram.lean`): it solves every
well-formed instance with at most one hole (`n - 1` agents, any connected graph) and every
well-formed instance on a bipartite graph with at most three holes (`n - 3` agents), against every
1-interval-connected adversary (`hole_broadcast`). Its rounds: *shift* (two agents share a node:
the agents on a shortest snapshot path to the nearest hole step forward, `shift_injective`),
*meet* (the closest informed–ignorant pair is within two edges, `meet_progress`), *flip* (it is
three or four edges apart: the interior of the path is holes, and one or two agents step into
holes so that all holes get one colour of a proper 2-colouring of `G`, `flip_progress`; then no
snapshot path has two consecutive holes and the next round meets, `closest_le_two`). The flip is
a uniform version of cases (2)–(3) of the source's Lemma 6.2. Hypercubes and grids are bipartite
(`isHypercube_bipartite`, `isGrid_bipartite`). Row 16 is PROVED on the source's own start class
(`HypercubeLower.lean`, Theorem 6.4): when a coordinate separates the source agent from every
ignorant agent, the adversary opens the two halves and one hole–hole edge between them
(`cubeAdv`), so no agent changes half; it is non-vacuous (`hypercube_lower_halfStart_nonvacuous`:
`Q_3` with three agents is in the class and below `n/2`, and `holeProgram` solves `Q_3` with five
agents from a start of the class). The repairs that would make rows 4, 14, 16, 17 and 19
faithful are in the section *Generator repairs* below. Axioms: `propext`, `Classical.choice`,
`Quot.sound`.

**6 November 2026 (input-team migration).** All seven models now use `assembleT`;
`TeamShapes.lean` transfers the fixed-team algorithms and lower bounds, and
`Proofs.lean` discharges the generated rows. Claims for constant teams use exactly
2 or 3; size-dependent upper bounds use the class `team ≥ n - 1` or
`team ≥ n - 3`. These are uniform programs over admitted teams. The generated
per-instance lower bounds still omit their graph and placement classes; this
migration deliberately does not restore them. Row 9's generated `NeedsAgents`
is now uniform team-by-team, and is proved by `ring_below_three`; the source's
stronger per-instance theorem remains restricted to `n ≥ 5`.

The domain admits no teams 0 or 1: row 2's lower half is vacuous under the
non-vacuity rule, so its status is now **PROVED (VACUOUS)**. Row 10 has an
admitted smaller team 2, which meets the goal on the 3-ring and fails on the
5-ring. Row 12 has a solver at the threshold on `K₃`. The fixed-team audit
and all discussion before the table below are historical, not statements about
the migrated models.

**6 November 2026 (the diameter lower bound).** Rows 21 and 22 are proved over the generated
`model_static` (`Survey/BroadcastAgents/DiameterLower.lean`, imported by `Proofs.lean`). Row 21
([Moses2026Broadcasting], `⌈D/2⌉`) holds for every program on the path of `N + 2` nodes with the
two agents on a diametral pair; it is not vacuous, since the new uniform program `walkProgram`
(every agent walks towards the source agent) solves every admitted static instance of every
team. Row 22 (`Θ(D)`) is row 1 and row 21.

**6 November 2026 (dynamic rings).** Rows 8 and 10 are proved over the generated model.
`ringThreeAlg` broadcasts on every admitted dynamic ring from every dispersed start against
every admissible adversary; `ring_upper_run_broadcast` proves the two phases and
`ringThree_admitted` supplies the inhabitation guard. Row 10 combines this upper bound with
`ring_agents_lower_half`; both bounds use three total agents. The lower bound is uniform over
the family, while the separate per-instance row 9 still requires `n ≥ 5`.

**5 November 2026, later (routing applied).** `scripts/generate_models.py` now routes the
family to its assembler (`BROADCAST_AXES`, assembler `broadcast`); the generated
`Survey/BroadcastAgents/Models.lean` has a model for each of the 7 variants, and every
`model_<v>_assumptions` closes by `decide`.  `Survey/BroadcastAgents/Proofs.lean` imports it,
and the proved rows are stated over `Models.model_<v>` with `model_<v>_assumptions` (the
`…_assembled` theorems applied with `rfl`).  Rows 1, 2 and 12 are now plain PROVED.

**5 November 2026 (first tracker; assembler; four rows proved, one partial).** Before today the
family had no model, no tracker row and no Lean work: nothing under `Survey/`, `Variants/`,
`Papers/` or `Theorems/` mentions [Das2026Broadcast], [Moses2025Broadcast] or
[Moses2026Broadcasting], and the graph-agents engine (`Assemble/GraphAgents.lean`) is static
only (`graphAgentSystem`: "the value `static` of the dynamics axis is the one the engine can
express") and has no message status. Nothing transfers.

What was added:

* **Assembler** `MobilityMatters/Assemble/BroadcastAgents.lean` (new, self-contained, this
  family only). Instance: a graph `G` on `Fin n`, the team `k` and the adversary's start;
  well formed (`InstanceOk`) when `G` is connected and of the variant's topology, `k ≥ 2`
  (the survey's statement: a source agent and at least one ignorant agent) and the start is
  dispersed. Algorithm: the team (`agents ≥ 2`) and a centralised step from the underlying
  graph, the current observation (snapshot, positions, statuses: global visibility) and the
  history; a target that is not a neighbour in the snapshot means *stay*. Adversary: a
  function of the whole state of the run to a connected spanning subgraph of `G` (`G` itself
  for `static`). An ignorant agent that ends a round on a node with an informed agent is
  informed; agents crossing an edge do not meet. `Solves` = the instance is well formed, the
  teams agree, and every admissible adversary gives a round in which every agent is informed.
  `time` is the least uniform bound on that round (`timeBounded` says one exists); `bits` and
  `colours` are `0` (the survey records neither for the family). Topologies: `arbitrary`,
  `ring` (`ZMod n`, `n ≥ 3`), `complete` (`⊤`), `bipartite`, `hypercube` (`Q_j`), `grid`
  (`a × b`, `a, b ≥ 1`).
* **Proofs** `MobilityMatters/Survey/BroadcastAgents/Proofs.lean` (new). The arguments are
  stated over `assemble ax broadcastGoal` for every axes value with the variant's `dynamics`
  and `topology` (`…_assembled`); the last section applies them to the generated
  `Models.model_<variant>` with `model_<variant>_assumptions`. Axioms: `propext`,
  `Classical.choice`, `Quot.sound`.
* **Generator routing**: applied (`BROADCAST_AXES`, `ASSEMBLERS["broadcast"]`,
  `LEVEL0["broadcast"]`, a `computed_assumptions` branch, a `FAMILIES` entry);
  `Survey/BroadcastAgents/Models.lean` is generated.

Generated shapes that cannot host the survey's claims (pitfalls; reported, not exploited):

1. **Instance-dependent team bounds under the fixed team** (rows 3, 11, 13, 15, 18).
   `Claim M (Bound.atMost (fun w => M.size w - c)) …` asks for *one* algorithm whose team is
   at most `n_w - c` on **every** world. The team is a measure of the algorithm, and
   `Bound.atMost` quantifies over every world, the empty graph included, so the rows are false
   for the shape alone (`claim_atMost_small_false`, an audit). The survey's measure is "the
   least `k` … in the worst case over the graphs with `n` nodes", a function of `n`. *Fix (in
   the formalizer):* a per-size claim, `∀ n, ∃ alg, agents alg ≤ f n ∧ ∀ w, size w = n →
   admits alg w → Solves alg w`.
2. **Per-instance lower bounds without their graph precondition** (rows 4, 9, 14, 19). The
   generated `∀ alg w, agents < f w → ¬ Solves alg w` holds on every graph of the topology,
   while the survey's bounds hold on `K_n` (row 4), on rings with `n ≥ 5` (row 9), on `K_{a,b}`
   with `a, b ≥ 3` (row 14), on the square grid (row 19). Trees are bipartite and are grids
   (`1 × b`), and on a tree every connected spanning subgraph is the tree itself, so two agents
   broadcast (Observation 2) and rows 4, 14 and 19 are false as generated; row 9 is false on
   the ring of three nodes (`ring_lb_generated_refuted`, an audit). *Fix:* a graph class in the
   generated statement (`QuestionOn`/`Needs` on the class).
3. **The lower half of `AgentComplexityIs M 2`** (row 2) holds by the problem's definition
   (`k ≥ 2`, `BAlgorithm.two_le`), not by a lower-bound argument. The survey says the same
   ("two agents, the least possible").
4. **The time bound `O(D)`** of row 1 was not read off by the generator; the row leaves the
   time unconstrained.
5. **`open_*` rows that are `True`** (rows 5–7, 20): booked `VACUOUS`, they do not count.
   Row 17 is not `True` (`∃ c, AgentComplexityIs M c`), but under the fixed team it is false
   for a shape reason: by Theorem 6.4 no fixed team solves every hypercube (not proved here).

| status | meaning |
|---|---|
| **PROVED** | proved over the generated `Models.model_<v>` |
| **PROVED (SUB-FAMILY: …)** | proved with a condition the generated row drops |
| **PARTIAL** | one half of a two-sided row is proved |
| **STATED ONLY** | not proved |
| **VACUOUS** | the generated `Prop` is `True` |

Counts (22 obligations): **15 PROVED** (rows 1, 3, 4, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21,
22; rows 14 and 19 PROVED — 6 Nov 2026, the bipartite and grid adversaries; rows 4 and 16 PROVED —
6 Nov 2026, as worst cases; row 1 again PROVED — 6 Nov 2026, with its time `O(D)` restored, `D`
being `Model.diameter`; rows 21 and 22 PROVED — 6 Nov 2026; rows 3, 11, 13, 15 and 18 PROVED —
6 Nov 2026), **1 PROVED (VACUOUS)** (row 2), **1 PROVED (SUB-FAMILY)** (row 9), **5 VACUOUS**
(rows 5, 6, 7, 17, 20), **0 STATED ONLY**.

## Hub task 176 audit (18 Nov 2026): dynamic-complete, dynamic-grid, dynamic-hypercube

Contract approved with changes 18 Nov 2026. Models FAITHFUL to [Das2026Broadcast] §2 (PDF
pp. 6-7); the MODEL_NOTES docstrings (Lean 4617dec7) list the paper assumptions and their Lean
reading. Engine finding **BA1** (`broadcast`): the step receives the node names `Fin n` and the
underlying `G` as well as the snapshot (`Assemble/BroadcastAgents.lean:245-248`), while the
source grants `Gr` with global visibility (§2, PDF p. 6); lower bounds are at least as strong
as the source's, and an upper-bound proof may use `G` only for what the snapshot determines. The
proved upper bounds use `holeProgram`, whose `holeStep` reads `colourOf G`
(`HoleProgram.lean:233-243`): harmless, since a connected spanning snapshot of a connected
bipartite `G` has the same bipartition and on `K_n` `G = ⊤` is fixed by `n`; port labels are not
modelled (unread under global visibility).

14 records FAITHFUL: C1 (Obs 3.4 PDF p. 8, Thm 6.1 PDF p. 18), C2 (Thm 6.1 with Lemma 6.1, PDF
p. 18), C3, G1 (Lemma 6.2 PDF p. 19 with Obs 3.3 PDF p. 8; small grids by Obs 3.2 PDF p. 7 and
Thm 6.2 PDF p. 18), G2 (Lemma 5.5 PDF p. 17; Thm 5.1 PDF p. 12), H1 (Lemma 6.2, Thm 6.5 PDF
p. 23; `Q_1`, `Q_2` by Obs 3.2 and Thm 6.2), H2 (Thm 6.4 PDF p. 21): rows 11, 12, 15, 16, 18, 19
PROVED (existing proofs). G3/H3 are delivered by the #49 2b (`Previews/BroadcastAgentsDynamic.lean`
:154, :177). C4, G4, H4: time unknown (no declaration). G5, H5 (rows 17, 20): open rows `True`,
VACUOUS, to become NOT STATED with the generator follow-up (planned hub task 347). The `Q_3`
bound of 5 agents (Lemma 6.4, PDF p. 21) is a note, NOT STATED. Survey-data correction: the
G1/H1 notes should source the small grids and `Q_1`, `Q_2` by Observation 3.2 and Theorem 6.2
with Observation 3.3. Sanity facts (met / not met per model) proved in
`ownscratch/T176/Sanity.lean`. Review remarks (non-blocking): row 19 uses `Nat.sqrt n`, which is
harmless: `NeedsAgentsWorst` asks for arbitrarily large sizes only (`∀ N, ∃ n ≥ N`,
`TeamFromInstance/Complexity.lean:60`), and the proof uses the square sizes `(N + 3)²`; the model docstring admits `a, b ≥ 1` grids while the survey's
precondition reads `a, b ≥ 2` (carried by the worst-case quantifier).

## Hub task 175 audit (18-19 Nov 2026): dynamic, dynamic-bipartite

Contract approved 18 Nov 2026. Models FAITHFUL to [Das2026Broadcast] §2 (PDF pp. 6-7),
[Moses2025Broadcast] (PDF pp. 3-5) and [Moses2026Broadcasting] Definition 1 (PDF pp. 2-3);
engine finding **BA1** cited. The "crossing agents" question is settled: only co-location at a
node informs, with the status before the round (Moses2026 Def. 1, `BState.next`). MODEL_NOTES
for both models (generate_models.py, docstrings only, per variant; coordinator 2b on acceptance).
Of the 14 records, the 7 with a declaration are FAITHFUL: dynamic rows 3 (Obs 3.4) and 4 (Thm 6.1,
worst case over `K_n`), dynamic-bipartite rows 13 (Lemma 6.2, Thm 6.2, Obs 3.3; every connected
bipartite graph, so the survey's "both sides at least three nodes" is not needed by the proof)
and 14 (Lemma 6.3, Thm 6.3, `K_{3,N+3}`), PROVED (existing), and the three dynamic open
questions, `True` rows (VACUOUS, to become NOT STATED with planned hub task 347). The other 7
have no generated declaration: Moses2025 Thm 11 (min degree) and Thm 12/Cor 13 (matching bound),
Moses2026 Lemma 22 (time ≥ ⌈D/2⌉) and the dynamic agent optimality are stated in
`Formalization/Previews/BroadcastAgentsDynamic.lean` (#49), pending its generator wiring; the
dynamic-bipartite agent optimality likewise; both time optimalities unknown (no declaration).
Agent counts: Das and Moses2025 count ignorant agents besides the source, Moses2026 counts every
agent; the rows here count every agent (team). `holeProgram` reads `colourOf G` only at snapshot
distance 3, unreachable with at most one empty node (dynamic), and the bipartition is fixed by
any connected spanning snapshot (dynamic-bipartite): harmless under BA1. Sanity facts (met / not
met per model) in `ownscratch/lane1/T175/Sanity.lean`.

## Hub task 177 audit (18-19 Nov 2026): dynamic-ring, static

Models FAITHFUL to [Das2026Broadcast] §2 (PDF pp. 6-7) and [Moses2026Broadcasting] Def. 1 and
§2.1 (PDF pp. 2-3), engine finding BA1 cited; MODEL_NOTES added to both models (Lean 5dd6379b,
docstrings only). All 8 records FAITHFUL: dynamic-ring result 3 (Thm 4.1, team counted with the
source), lower bound 3 on rings with `n ≥ 5`, agent optimality `AgentComplexityIsT M 3` PROVED
(existing); ring time optimality unknown (no declaration, the source analyses no time). static
result 2 / `O(D)` (Obs 3.1; the model reads `D` as the graph diameter, which bounds Das's
farthest-agent distance, so the row is implied), time lower bound `(D+1)/2` (Moses Lemma 22,
Thm 23, path witness), time optimality PROVED (existing); agent optimality PROVED (VACUOUS LOWER
HALF: the family's `InstanceOk` requires `2 ≤ team`, so the survey's "least possible" carries
no content here). The optimality records have no separate source: they are derived from Das
Thm 4.1 / Obs 3.1 and Moses Lemma 22. Report-only: Moses2026 §2.1 "Adversary wins
BROADCAST(C_m, 2) for all m ≥ 4" is wrong at m = 4 (Das Thm 4.1, Moses Thm 3 m > 4); no row
affected. Sanity facts in `ownscratch/lane1/T177/Sanity.lean`. Follow-up (BA1, review of
19 Nov): the `ringThreeAlg` docstring should also say that the step's node names `Fin n` give no
symmetry breaking beyond the paper's port labels.

## Generator repairs (6 Nov 2026; applied 6 Nov 2026, see the entry at the top)

These rows cannot be discharged as generated because the generated proposition drops a class
the source's bound needs. Nothing is booked as a refutation.

* **Row 4** (`dynamic`, `< n − 1`). The survey's bound is "`n − 1` in the worst case over
  graphs with `n` nodes" (Theorem 6.1 on `K_n`). Faithful shape: the worst-case (existential)
  reading, `∀ N, ∃ w, (∀ u, M.admits u w) ∧ N ≤ M.size w ∧ ∀ u, M.teamAt u w < M.size w − 1 → ¬ M.Solves u w`
  (one admitted instance of every large size, the same for every program), or the per-instance
  shape restricted to `w.G = ⊤`. Either is then row 12 (`complete_lower`, `K_n` from every
  dispersed start), with the solver of row 3 at the threshold.
* **Row 14** (`dynamic-bipartite`, `< n − 3`). Two classes are dropped: the graph class
  `IsCompleteBipartiteLarge` (already defined in `Assemble/BroadcastAgents.lean`: `K_{a,b}`,
  `a, b ≥ 3`) **and** the start class of Lemma 6.3 (a hole on the source agent's side and two
  holes on the other side). Faithful shape: the per-instance bound guarded by both classes, or
  the worst-case existential reading over `K_{a,b}` of every large size. Next target in Lean:
  Lemma 6.3's adversary (`X = {s, v1}`, `Y = {v2, v3}`, `Z` the rest, one `X–Y` and one `Y–Z`
  edge at holes), in the style of `cubeAdv`.
* **Row 16** (`dynamic-hypercube`, `< n/2`). The start class `HypercubeLower.HalfStart` (the
  source agent separated from every ignorant agent by one coordinate) is the source's
  placement; with it the row is proved. Faithful shape: the per-instance bound guarded by the
  start class, or the worst-case existential reading (`Q_j` of every large dimension with a
  separated start), which follows from `hypercube_lower_halfStart` once a separated start of
  every `Q_j` is built.
* **Row 17** (`dynamic-hypercube`, open question). The question asks for the least team on
  `Q_j` as a function of `n` (`n/2`, `n − 3`, or between) for `j ≥ 4`. `∃ c, AgentComplexityIsT M c`
  asks for one constant for all hypercubes and is false by row 16 on `HalfStart` (not booked). Faithful shape: a per-size
  complexity, e.g. `∃ g : ℕ → ℕ, ∀ j ≥ 4, AgentComplexityIsT (M restricted to Q_j) (g (2 ^ j))`
  with the size class as an instance restriction, or text only (`True`, booked VACUOUS).
* **Row 19** (`dynamic-grid`, `< (√n − 1)² + 1`). The graph class `IsSquareGridLarge` (already
  defined: `a × a`, `a ≥ 2`) and the start class of Lemmas 5.4–5.5 are dropped. Faithful shape:
  the per-instance bound guarded by both, or the worst-case existential reading over square
  grids of every large side (the general `a × b` bound `(a − 1)(b − 1) + 1` needs the two sides
  as measures of the model).

| # | variant | obligation | kind | paper | statement in words | status | note |
|---|---|---|---|---|---|---|---|
| 1 | `static` | `obligation_Das2026Broadcast_static_0` | `ClaimT` (exact 2 agents), time `O(D)` | [Das2026Broadcast] | on every static connected graph, two agents (a source and one ignorant agent) broadcast from every dispersed start within `O(D)` rounds, `D` the diameter | PROVED — 6 Nov 2026 | `Proofs.obligation_Das2026Broadcast_static_0` = `TeamShapes.static_two_time`: `meetAlg` meets within the distance of the two agents (`Core.meet_static_time`), so its time is at most the diameter (`Core.meet_time_le_diameter`, `dist_le_graphDiameter`) on every covered instance. The generated row carries `O(D)` again since `Model.diameter` exists (`proof/generator-dropped-bounds-2026-11-06.md`, §10). Before: PROVED (WEAKENED: THE GENERATOR LOST THE TIME BOUND O(D)); the time-free statement is still `TeamShapes.static_two`. |
| 2 | `static` | `obligation_optimal_agents_static` | `AgentComplexityIsT 2` | [Das2026Broadcast] | the least team that solves every static instance is two | PROVED (VACUOUS) | `Proofs.obligation_optimal_agents_static`: the upper half is proved; the lower half excludes teams 0 and 1 only because the model admits no such teams. |
| 3 | `dynamic` | `obligation_Das2026Broadcast_dynamic_0` | `ClaimT` (team ≥ n − 1) | [Das2026Broadcast] | with `n - 1` agents broadcast is solved on every graph (Observation 3.4) | PROVED — 6 Nov 2026 | `Proofs.obligation_Das2026Broadcast_dynamic_0` = `HoleProgram.hole_claim axes_dynamic 1`: one program, `holeProgram`, solves every admitted instance with team `≥ n - 1` (at most one hole, so the closest informed–ignorant pair is always within two edges, `closest_le_two`; after a meeting a shift round restores distinct nodes, `shift_injective`). Inhabitation: `K₃` with two agents. Before: STATED ONLY. |
| 4 | `dynamic` | `obligation_lb_Das2026Broadcast_dynamic_0` | `NeedsAgentsWorst`, `n − 1` | [Das2026Broadcast] | in the worst case over graphs with `n` nodes, fewer than `n - 1` agents fail, for sizes as large as one likes, team by team | PROVED — 6 Nov 2026 | `Proofs.obligation_lb_Das2026Broadcast_dynamic_0` = `WorstCase.lb_dynamic_worst`: at size `N + 4` the adversary picks `K_n` with the team on the nodes `0, …, k - 1` (`topInstance`), and Theorem 6.1's adversary (`completeAdv`, row 12) defeats every program once the graph is `⊤`, whatever the topology axis (`top_lower`). Non-vacuous: `WorstCase.lb_dynamic_worst_nonvacuous` (`holeProgram` solves `K_n` with `n - 1` agents at every size of the shape). The generated statement changed (generator repair): before it was per instance on every graph, false (a path is a static tree, two agents solve it). Before: STATED ONLY (FALSE AS GENERATED). |
| 5 | `dynamic` | `open_dynamic_broadcast_agents_0` | open (text) | [Moses2025Broadcast] | which graph property determines the least team | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` |
| 6 | `dynamic` | `open_dynamic_broadcast_agents_1` | open (text) | [Moses2026Broadcasting] | rounds needed as a function of `n` and `D` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` |
| 7 | `dynamic` | `open_dynamic_broadcast_agents_2` | open (text) | [Das2026Broadcast] | broadcast with weaker visibility | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` |
| 8 | `dynamic-ring` | `obligation_Das2026Broadcast_dynamic_ring_0` | `ClaimT` (exact 3 agents) | [Das2026Broadcast] | three agents broadcast on every admitted ring | PROVED | `Proofs.obligation_Das2026Broadcast_dynamic_ring_0`, transferred from the fixed-team algorithm by `TeamShapes.liftedClaim`. Every admitted three-agent ring start is covered. |
| 9 | `dynamic-ring` | `obligation_lb_Das2026Broadcast_dynamic_ring_0` | `NeedsAgents 3` | [Das2026Broadcast] | on rings, fewer than three agents fail | PROVED (SUB-FAMILY: n ≥ 5) | `Proofs.obligation_lb_Das2026Broadcast_dynamic_ring_0_n_ge_5`: per-instance impossibility on rings of size ≥ 5. The generated uniform team-by-team proposition also follows from `TeamShapes.ring_below_three`; teams 0 and 1 are inadmissible, team 2 has a five-ring counterexample and a solved three-ring. The source per-instance bound still needs the size class. |
| 10 | `dynamic-ring` | `obligation_optimal_agents_dynamic_ring` | `AgentComplexityIsT 3` | [Das2026Broadcast] | the least team that solves every admitted ring is three | PROVED | `Proofs.obligation_optimal_agents_dynamic_ring`: exact-team upper bound and uniform team-by-team lower bound; team 2 is admitted and can solve the three-ring. |
| 11 | `dynamic-complete` | `obligation_Das2026Broadcast_dynamic_complete_0` | `ClaimT` (team ≥ n − 1) | [Das2026Broadcast] | `n - 1` agents broadcast on `K_n` | PROVED — 6 Nov 2026 | `Proofs.obligation_Das2026Broadcast_dynamic_complete_0` = `HoleProgram.hole_claim axes_dynamic_complete 1` (the program of row 3). Inhabitation: `K₃` with two agents. With row 12 the agent complexity on `K_n` is `n - 1` (no generated row states it). Before: STATED ONLY. |
| 12 | `dynamic-complete` | `obligation_lb_Das2026Broadcast_dynamic_complete_0` | per-instance impossibility, `< n − 1` agents | [Das2026Broadcast] | on `K_n`, fewer than `n - 1` agents fail | PROVED | `Proofs.obligation_lb_Das2026Broadcast_dynamic_complete_0` transfers the per-instance lower bound; `dynamic_complete_met` witnesses a solved threshold instance K₃. |
| 12a | `dynamic-complete` | `obligation_optimal_agents_dynamic_complete` | `ClaimT` (team ≥ n − 1) ∧ per-instance impossibility | [Das2026Broadcast] | the agent complexity on `K_n` is exactly `n - 1` | PROVED (`OptimalComplete.obligation_optimal_agents_dynamic_complete`) — hub task 353, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 14 Nov 2026 (hub task 39: new definition, no proof asked) | Rows 11 and 12 conjoined by the generator (Theorem 6.1 with Observation 3.4 and Lemma 6.1). Both conjuncts are PROVED rows, so the row follows by `And.intro`; not booked until that theorem is written and audited. |
| 13 | `dynamic-bipartite` | `obligation_Das2026Broadcast_dynamic_bipartite_0` | `ClaimT` (team ≥ n − 3) | [Das2026Broadcast] | `n - 3` agents broadcast on bipartite graphs | PROVED — 6 Nov 2026 | `Proofs.obligation_Das2026Broadcast_dynamic_bipartite_0` = `HoleProgram.hole_claim axes_dynamic_bipartite 3`: `holeProgram` solves every admitted instance on a connected bipartite graph with team `≥ n - 3` (at most three holes; a flip round makes every hole one colour, `flip_progress`, and the next round meets). This covers every connected bipartite graph, not only `K_{p,q}` with Observation 3.3. Inhabitation: `K₂` with two agents. Before: STATED ONLY. |
| 14 | `dynamic-bipartite` | `obligation_lb_Das2026Broadcast_dynamic_bipartite_0` | `NeedsAgentsWorst`, `n − 3` | [Das2026Broadcast] | in the worst case over bipartite graphs with `n` nodes, fewer than `n - 3` agents fail | PROVED — 6 Nov 2026 | `Proofs.obligation_lb_Das2026Broadcast_dynamic_bipartite_0` = `BipartiteLower.lb_bipartite_worst`: at size `N + 6` the adversary picks `K_{3,N+3}` (`bipG`) and the start of Lemma 6.3 (`bipStart`: the source agent on `0`, the ignorant agent `a` on `a + 4`); Lemma 6.3's adversary (`bipAdv`: regions `X = {0, 3}`, `Y = {1, 4}`, `Z` the rest; the snapshot `cutBip` keeps the edges inside the regions and between the bridge nodes `Y`, the hole of `X` and a hole of `Z`, which exists since `Z` has `n - 4` nodes and at most `n - 5` ignorant agents) keeps the source agent in `X` and every ignorant agent in `Z` (`bip_inv_next`, with `Confine.region_next`), so every program fails for every team `≤ n - 4` (`bip_lower`). Non-vacuous: `BipartiteLower.lb_bipartite_worst_nonvacuous` (`holeProgram` solves `K_{3,N+3}` with `n - 3` agents at every size of the shape). Before: STATED ONLY — 6 Nov 2026 (the adversary was not formalised); before that STATED ONLY (FALSE AS GENERATED, per instance). |
| 15 | `dynamic-hypercube` | `obligation_Das2026Broadcast_dynamic_hypercube_0` | `ClaimT` (team ≥ n − 3) | [Das2026Broadcast] | `n - 3` agents broadcast on hypercubes | PROVED — 6 Nov 2026 | `Proofs.obligation_Das2026Broadcast_dynamic_hypercube_0` = `HoleProgram.hole_claim axes_dynamic_hypercube 3`, with `isHypercube_bipartite` (colour by the parity of the number of ones). Inhabitation: `Q₁ = K₂` with two agents (`k2_hypercube`). Before: STATED ONLY. |
| 16 | `dynamic-hypercube` | `obligation_lb_Das2026Broadcast_dynamic_hypercube_0` | `NeedsAgentsWorst`, `n/2` | [Das2026Broadcast] | in the worst case over the hypercubes with `n` nodes and their starts, fewer than `n/2` agents fail | PROVED — 6 Nov 2026 | `Proofs.obligation_lb_Das2026Broadcast_dynamic_hypercube_0` = `WorstCase.lb_hypercube_worst`: at size `2^(N+3)` the adversary picks `Q_{N+3}` and a separated start (`cubeInstance`: the source agent on `0…0`, every ignorant agent in the half whose first bit is `1`, in `HalfStart` by `cubeInstance_halfStart`), and `HypercubeLower.hypercube_lower_halfStart` (Theorem 6.4: `cubeAdv` opens the two halves and one hole–hole edge between them) defeats every program, for every team below `n/2`. Non-vacuous: `WorstCase.lb_hypercube_worst_nonvacuous` (`holeProgram` solves `Q_3` with five agents from a separated start). The generated statement changed (generator repair): before it was per instance from every start, which is not the source's claim (a start with the source's neighbours occupied forces a meeting in round 1); the per-instance theorem on `HalfStart` remains as `Proofs.obligation_lb_Das2026Broadcast_dynamic_hypercube_0_halfStart`. Before: PROVED (SUB-FAMILY: SEPARATED START). |
| 17 | `dynamic-hypercube` | `open_dynamic_hypercube_broadcast_agents_0` | open (text) | [Das2026Broadcast] | the least team on `Q_j`, `j ≥ 4`: `n/2`, `n - 3`, or between | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 6 Nov 2026 | generated `Prop` is `True` (generator repair, `BROADCAST_TEXT_ONLY`): the question asks for the least team as a **function** of `n`; `∃ c, AgentComplexityIsT M c` asked for one constant team for every hypercube, false for a shape reason (row 16). Before: STATED ONLY. |
| 18 | `dynamic-grid` | `obligation_Das2026Broadcast_dynamic_grid_0` | `ClaimT` (team ≥ n − 3) | [Das2026Broadcast] | `n - 3` agents broadcast on grids | PROVED — 6 Nov 2026 | `Proofs.obligation_Das2026Broadcast_dynamic_grid_0` = `HoleProgram.hole_claim axes_dynamic_grid 3`, with `isGrid_bipartite` (colour by the parity of the sum of the coordinates). Inhabitation: the `1 × 2` grid with two agents (`k2_grid`). Before: STATED ONLY. |
| 19 | `dynamic-grid` | `obligation_lb_Das2026Broadcast_dynamic_grid_0` | `NeedsAgentsWorst`, `(√n − 1)² + 1` | [Das2026Broadcast] | in the worst case over the grids with `n` nodes and their starts, fewer than `(√n − 1)² + 1` agents fail | PROVED — 6 Nov 2026 | `Proofs.obligation_lb_Das2026Broadcast_dynamic_grid_0` = `GridLower.lb_grid_worst`: at size `(N + 3)²` the adversary picks the `(d + 1) × (d + 1)` grid, `d = N + 2` (`gridG`), and for a team `k ≤ d²` the start `gridStart` (the source agent on the row `0`, the ignorant agents on the rows `1, …, d`, at most `d` a row, filled from the row `d` up). The adversary `gridAdv` opens every row and one rung between consecutive rows (`comb`, connected for every choice of rungs): between the rows `0` and `1` at a column with two holes (`holeCol`), below the row `j ≥ 1` at the emptiest node of the row `j + 1` (`minCol`). Invariant `GInv`: the rows `0, …, j` hold at most `j·d` agents (`T_next_le`, `row_count_ge`, `ginv_next`); at `j = 1` it gives the hole-to-hole rung (`exists_holeCol`), so the source agent stays alone on the row `0` (`grid_lower`). This is Lemmas 5.4–5.5 (Theorem 5.1 for the source's two rows, the row-by-row induction of Lemma 5.4) written as one inequality per row. Non-vacuous: `GridLower.lb_grid_worst_nonvacuous` (`holeProgram` solves the same square grid with `n - 3 ≥ (√n − 1)² + 1` agents at every size of the shape). Before: STATED ONLY — 6 Nov 2026 (the adversary was not formalised); before that STATED ONLY (FALSE AS GENERATED, per instance). |
| 20 | `dynamic-grid` | `open_dynamic_grid_broadcast_agents_0` | open (text) | [Das2026Broadcast] | close the gap on the square grid | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` |
| 21 | `static` | `obligation_lb_Moses2026Broadcasting_static_0` | time `⌈D/2⌉` on admitted instances of every large diameter | [Moses2026Broadcasting] | every program that solves the admitted instances takes at least `⌈D/2⌉` rounds on some admitted instance of diameter `D ≥ N`, for every `N` | PROVED — 6 Nov 2026 | `Proofs.obligation_lb_Moses2026Broadcasting_static_0` = `DiameterLower.lb_static`, over the generated `model_static`, as generated. Instance: the path of `N + 2` nodes (`pathGraph`, diameter `≥ N + 1`, `pathGraph_diam_ge`) with the two agents on a diametral pair. Argument (Lemma 22): every agent moves along at most one edge per round (`run_dist_start_le`) and the message travels only with the agents (`informed_near_source`), so an agent informed by round `r` started at most `2r` from the source (`informed_dist_le`); hence the least uniform bound is at least `(D + 1) / 2` (`path_time_ge`), for every program. Non-vacuity: `DiameterLower.lb_static_nonvacuous` — `walkProgram` (every agent walks towards the source agent, [Das2026Broadcast] Obs. 3.1, for **every** team; `uniformOf meetAlg` of row 1 only solves the team two) solves every admitted instance, broadcasting by round `D + 1` (`walk_broadcast`). |
| 22 | `static` | `obligation_optimal_time_static` | `ClaimT … O(D)` ∧ row 21 | [Das2026Broadcast], [Moses2026Broadcasting] | the time is `Θ(D)` | PROVED — 6 Nov 2026 | `Proofs.obligation_optimal_time_static` = `⟨static_two_time, DiameterLower.lb_static⟩`: the upper half is row 1, the lower half row 21 (non-vacuous as there). Before: PARTIAL. |

## Historical prioritisation (before input-team migration)

1. ~~**Routing**~~: done (rows 1, 2 and 12 are PROVED over the generated models).
2. ~~**Rows 8 and 10**~~: proved by `ringThreeAlg` and `ring_agents_lower_half`.
3. ~~**Row 1's time**~~: done — 6 Nov 2026 (`meet_time_le_diameter`; the generator keeps `O(D)`).
4. ~~**Row 14**~~: done — 6 Nov 2026 (`BipartiteLower.lean`, Lemma 6.3's adversary on `K_{3,q}`).
5. ~~**Pitfall 1**~~: rows 3, 11, 13, 15 and 18 are PROVED — 6 Nov 2026 (`holeProgram`).
   ~~**Pitfall 2**~~ (formalizer): applied — 6 Nov 2026 (rows 4, 14, 16, 19 as worst cases,
   `NeedsAgentsWorst`; row 17 text only; rows 4 and 16 PROVED).
6. ~~**Row 19**~~: done — 6 Nov 2026 (`GridLower.lean`, the comb adversary of Lemmas 5.4–5.5).
   Row 16's hypercube adversary is done on its start class — 6 Nov 2026.

## The dynamic-ring lower bound with its class — 11 Nov 2026 (fix queue, defect queue item 14)

| obligation | status | Lean theorem | note |
|---|---|---|---|
| `obligation_lb_Das2026Broadcast_dynamic_ring_0` | PROVED — 11 Nov 2026: exactly as generated, now with the source's class of rings of at least five nodes (`INSTANCE_CLASS`, `5 ≤ M.size w`; [Das2026Broadcast] Theorem 4.1): two agents fail on the five-ring; three agents solve every ring (`ring_three`, a solver of the class); teams `0` and `1` are outside the family (as for every team bound of the family). Before: PROVED (SUB-FAMILY: n ≥ 5) | `Proofs.obligation_lb_Das2026Broadcast_dynamic_ring_0` (`TeamShapes.ring_below_three_ge_five`) | — |

