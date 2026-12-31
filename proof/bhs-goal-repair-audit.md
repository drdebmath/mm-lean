# Audit: the goal of the black-hole-search models, and how to repair it

Scope: the goal `Solved` of `MobilityMatters/Papers/BlackHoleModel.lean` (and `SSolved` of
`Papers/BlackHoleSyncModel.lean`, `ESolves` of `Papers/BlackHoleEmerging.lean`), as assembled by
`MobilityMatters/Assemble/BlackHole.lean` for the family `black-hole-search`. The trigger is
`proof/bhs-ignorance-repair.md` (Theorem U, §1.4): when the agents have no map and are asynchronous,
no protocol can meet `Solved`. This is an audit: no Lean file, generator or tracker was edited.

## 0. Status in one place

| question | answer |
|---|---|
| Recommended goal | **(c1)**: keep `Solved` (a port path to the black hole) everywhere except for asynchronous agents that know only `n`, on arbitrary graphs (`async-whiteboards`, `tokens`), where every survivor must stop with a **covering walk**: a walk from its node that never enters `b` and passes through every other node (§3.1, §3.3) |
| Why there | Theorem U makes the old goal unattainable exactly in that setting, and the post-2006 sources say so themselves (Dobrev2013Tokens §1.1, §2; Balamohan2016Tokens §2.2 Lemma 2(3)); elsewhere every proved row shows the old goal is attainable (§1, Findings 1–2) |
| Proved rows to re-prove | **1** of 21 settled (`lb_Dobrev2006Searching_async_whiteboards_0`, mechanical, plus its triangle witness) |
| Proved rows at risk | **0**. Every lower bound reads the output only through unique decoding (§2.2), which the covering walk has |
| Estimate | a bridge of about 450–650 lines (steps 1–8 of §4.1, one to two days), then Ignorance-R (2 200–2 700 lines) for the row `Dobrev2006Searching_async_whiteboards_0` |
| Rejected | (a) for every asynchronous variant (16 rows to re-prove, nothing gained); (c2) the "no map" split (10 rows); the node as output (not a goal about knowledge without a naming); the disjunction "path or walk" (degenerate: `one_agent_fails` becomes false) |
| Not unlocked by any goal repair | the `tokens` rows (need a token protocol); the `Ω` time rows and the lower half of `optimal_time_async_whiteboards` (vacuous by the team shape) |

## 1. What the sources say "locating the black hole" means

Each quotation was checked against the local PDF (`pdftotext -layout`). For each one I give the
section and the output it requires at termination.

### 1.1 Asynchronous agents

| source (local file) | section | the exact definition | what a survivor must know or output |
|---|---|---|---|
| Dobrev, Flocchini, Prencipe, Santoro 2006, *Distrib. Comput.* 19 (`Dobrev2006Searching.pdf`, journal version; **the conference version is not local**) | §1.1 | "The task is to unambiguously determine and report the location of the black hole … the task is successfully completed if, within finite time, at least one agent survives and knows the location of the black hole." | the location |
| same | §2.1 | "The Black Hole Search (shortly Bhs) problem is to find the location of the black hole. More precisely, Bhs is solved if at least one agent survives, and all surviving agents know, for each edge, whether it leads to the Bh¹." Footnote 1: "In the particular case of n − 4 < ∆ < n, as explained later, we will use a relaxed definition." | **every link of the black hole, exactly** (for every edge: does it lead to the Bh). This is stronger than `Solved`. It applies to the three knowledge levels of the paper (ignorance, sense of direction, complete knowledge: §2.1, "we always assume they all know n") |
| same | §2.2.2, Lemma 2.1 and its proof | "If there are two or more unexplored nodes, the Bhs problem is not solved. … no protocol terminating with both u and v unexplored can correctly report the location of the Bh." | a *necessary* condition: at termination at most one node is unexplored |
| same | §3.2, proof of Thm 3.7 | "the only possible terminal state of the system is with no agents moving … cn = ca(v) = 0, i.e. all nodes have been expanded." | what *Ignorance* actually establishes: every safe node is expanded. It never says how the survivor learns the links of the black hole, and by Theorem U it cannot |
| same | §4, proof of Thm 4.1 (sense of direction) | "at least one agent survives; it eventually explores n−1 nodes and terminates, correctly identifying the only remaining node (danger) as the black hole." | the black hole as "the only remaining node", named by the sense of direction |
| same | §5 (complete knowledge) | "If Guex contains a single node, that node is the black hole." | the node of the map |
| same | Appendix A (`n − 4 < ∆ ≤ n − 1`) | "when the algorithm terminates n−1 nodes are explored … There might be however an ambiguity about three unexplored ports: two correspond to the same link, connecting two safe nodes, while the other leads to the black hole; in other words, two ports might be incorrectly suspected. … by correct termination we mean termination with this level of ambiguity." | the relaxed goal: all `n − 1` safe nodes explored; a set of suspected ports that contains the links of the black hole, with at most two wrong ones |
| Dobrev, Flocchini, Prencipe, Santoro 2007, *Algorithmica* 48 (`Dobrev2007Ring.pdf`) | §1 | "The problem is solved if at least one agent survives, and all surviving agents know the location of the black hole." | the location |
| same | §2.1 | "BHS is solved if at least one agent survives and if all surviving agents know the location of the black hole within finite time (explicit termination). Our lower bounds are actually established requiring only that at least one surviving agent knows the location of the black hole (the difference is only O(n) moves/time)." | the location (on a ring of known size: the one unexplored node, whose two links are then known) |
| same | §2.2, proof of Lemma 2 | "it will incorrectly report that the links incident to the black hole are those from u and v." | the report is read as "the links incident to the black hole" |
| Dobrev, Flocchini, Královič, Santoro 2013, *TCS* 472 (`Dobrev2013Tokens.pdf`) | §1.1 | "at least one agent must survive, and any surviving agent must have constructed a map of the network indicating the edges leading to Bh. … In the case of asynchronous agents in an unknown network, termination with an exact complete map in finite time is actually impossible; in fact, regardless of the protocol, a surviving agent upon termination can be wrong on ∆ − deg(Bh) links … [18]. Hence, in the case of asynchronous agents, Bhs requires termination by the surviving agents within finite time and creation of a map with just that level of (in)accuracy." | **a map of the safe part, with the links of the black hole among the suspected ones, wrong on at most `∆ − deg(Bh)` links** |
| same | §2 | "The goal of a black hole search algorithm P is to identify the location of Bh; that is, within finite time, at least one agent must terminate, and all the surviving agents must construct a map of the entire graph where the homebase, the current position of the agent, and the location of the black hole, are indicated. Note that termination with an exact map in finite time is actually impossible. … if an agent has a local map that contains N − 1 vertices and at most ∆ unexplored edges, it cannot distinguish between the case when all unexplored ports lead to the black hole, and the case when some of them are connected to each other; this ambiguity cannot be resolved in finite time … the agents need to be wrong only on at most ∆ − d(Bh) links." | the same; and it is **Theorem U in words**, attributed to [18] = Dobrev2006Searching |
| same | §4, Theorem 1 | "At most ∆ agents die. The remaining ones terminate with a correct map." | "correct" in the sense of §2 |
| Balamohan, Dobrev, Flocchini, Santoro 2016, *TCS* 610 (`Balamohan2016Tokens.pdf`) | §2.1 | "at least one agent survives and all the surviving agents within finite time know the edges leading to the black hole. Knowledge of the location of the black hole is exact if all and only the links leading to the black hole have been determined; it is partial if all the links leading to the black hole have been determined (i.e., some links might be incorrectly suspected to lead to the black hole). Termination … is explicit if within finite time all surviving agents enter a terminal state and have the same information on the location of the black hole in the graph. We are interested in protocols that explicitly terminate with exact information." | exact knowledge of the links |
| same | §2.2, Lemmas 2 and 3 | "Lemma 2 (See [17].) In absence of any other topological knowledge, explicit termination is not possible (1) if only n is known; (2) if only m is known; (3) if only n and an upper bound ∆̂ ≥ ∆ are known. … Lemma 3. If n and m are known, explicit termination with exact knowledge is possible. … As a consequence, to ensure explicit termination, we assume that m is also known." | **Theorem U is Lemma 2(3) here** ([17] = Dobrev2006Searching); with `m` known the old goal is attainable (Lemma 3: the degree of the black hole is `2m − Σ` of the safe degrees) |
| same | §3.2, Thm 1 | "Bhs is unsolvable by ∆ + 1 agents without a map, even if the number of nodes and edges is known." The proof ends with the agents having to "finish the exploration of the graph". | the lower bound reads the goal only through exploration (as Lemma 2.1) |
| same | §4, proof of Thm 4 | "eventually all links not leading to the black hole will be explored. As both n and m are known, at that moment the leader identifies the location of the black hole and Bhs is solved." | exact links, using `m` |
| Flocchini, Ilcinkas, Santoro 2012, *Algorithmica* 62 (`Flocchini2012PingPong.pdf`) | §1.1 and §2 | "the problem is solved if at least one agent survives, and all surviving agents know the location of the black hole." The agents have "a map of (G, λ) with the indication of the homebase" (§2). | the location, i.e. a node of the map |

### 1.2 Synchronous agents

| source | section | the exact definition | output |
|---|---|---|---|
| Czyzowicz, Kowalski, Markou, Pelc 2006, *Fund. Inform.* (`Czyzowicz2006Complexity.pdf`) | §1.1 | "at least one surviving agent must find the location of the black hole if it exists, or answer that there is no black hole … in asynchronous networks it is impossible to distinguish a black hole from a 'slow' link incident to it. Hence the only way to locate a black hole is to visit all other nodes and learn that they are safe." | the location (with a map), or "none" |
| same | §2 | "Upon completion of the scheme there is at least one surviving agent … and this agent either knows the location of the black hole or knows that there is no black hole in the graph. The surviving agents must return to s." | the location; the survivors return to the starting node |
| Klasing, Markou, Radzik, Sarracco 2007, *TCS* 384 (`Klasing2007Hardness.pdf`) | §1 | "at least one agent must report back to s with information where exactly the black hole is or that there is none." | the location, reported at `s` |
| Bonnet, Bramas, Lamani 2026 (`Bonnet2026Searching.pdf`, emerging black hole, rings) | §2 | "each agent a has a variable bh_a, which contains either ⊥ or the relative location of a node. It represents the node where the agent thinks a black hole is located, encoded as a distance and direction relative to its own position. … We say an algorithm solves the EBHS problem with explicit termination if … eventually there exists an agent that identifies correctly the location of the black hole and terminates." Asynchronous agents: implicit termination only (Thm 6) | a relative position on an oriented ring, i.e. a port path to the black hole: the old goal |
| Kaur et al. 2026 (`Kaur2026Dynamic.pdf`, dynamic graphs) | §1 | "At least one agent needs to survive and terminate after knowing at least one edge associated with the black hole." The survey's statement of the variant: "an agent terminates at a safe node next to it and outputs the port that leads to it." | **one link** of the black hole: the old goal `Solved` exactly |
| Di Luna et al. 2025 (`DiLuna2025Byzantine.pdf`) | §I | "the problem is solved iff at least one non-faulty agent within finite time knows the location of all links incident to the BH." | every link (synchronous) |
| Di Luna et al. 2025 (`DiLuna2025DynamicBHS.pdf`) | Definition 1 | "A solves the Bhs if at least one agent survives and terminates. Each agent that terminates has to know the location of the Bh." | the location (ring) |
| Kaur et al. 2026 (`Kaur2026Black.pdf`, emerging, arbitrary graphs) | abstract, §1 | "at least one agent survives and terminates after locating the black hole." | the location |

### 1.3 The goal of each variant's source

| variant | source of its rows | goal stated by the source | attainable in the model's knowledge? |
|---|---|---|---|
| `async-whiteboards` | Dobrev2006Searching §2.1 (§3) | every link, exactly (relaxed in App. A) | **no** (Theorem U; Dobrev2013Tokens §2; Balamohan Lemma 2(3)) |
| `async-ring` | Dobrev2007Ring §2.1 | the location | yes: on a ring the location gives the two links |
| `async-sod` | Dobrev2006Searching §2.1, §4 | every link; the proof names "the only remaining node" | yes (the coding names the nodes; Theorem U's three graphs do not share a coding) |
| `async-map`, `tokens-map` | Dobrev2006Searching §5; Flocchini2012PingPong §2 | the location (a node of the map) | yes |
| `tokens` | Dobrev2013Tokens §2 (map with ambiguity ≤ `∆ − deg(Bh)`); Balamohan2016Tokens §2.1 (exact, with `n` **and `m`** known) | two different goals | the exact one only if `m` is known (Balamohan Lemma 3) |
| `sync-map` | Czyzowicz2006Complexity §2; Klasing2007Hardness §1 | the location, reported at `s` | yes (time-outs) |
| `emerging-ring-sync`, `emerging-sync` | Bonnet2026Searching §2; Kaur2026Black | a relative position / the location | yes |
| `emerging-ring-async` | Bonnet2026Searching, Thm 6 | implicit termination only | not assembled |
| `dynamic-ring`, `dynamic-whiteboards`, `byzantine`, `byzantine-whiteboards` | DiLuna2025DynamicBHS, Kaur2026Dynamic, DiLuna2025Byzantine | location / one link / all links | not assembled |

**Finding 1.** The impossibility the repair report calls Theorem U was already known to the authors:
Dobrev2013Tokens §1.1 and §2 state it in words and attribute it to Dobrev2006Searching; Balamohan2016Tokens
§2.2, Lemma 2(3), states it ("if only n and an upper bound ∆̂ ≥ ∆ are known") and cites the same paper. The
repair report's §6 calls the weak form of D3 "the authors' own remark of 2006"; the sharp, formal form
(the wheel and its two chord variants) is still not in any source I read. The goal that the
asynchronous, map-free sources adopt *after* 2006 is not the 2006 one: it is "a map of the `n − 1` safe
nodes in which every link of the black hole is suspected, with at most `∆ − deg(Bh)` wrong suspicions"
(Dobrev2013Tokens), or the exact one with `m` known (Balamohan2016Tokens).

**Finding 2 (a tension in the sources, not resolved).** Balamohan2016Tokens Lemma 2 says that, with
only `n` (and an upper bound on `∆`) known, "explicit termination (even with just partial knowledge)
may be impossible", without proof. Dobrev2013Tokens (agents that know `N` and `∆`, §2) terminates with
a partial map (Thm 1), and Dobrev2006Searching Thm 3.7 terminates with `n` known. Balamohan's own model
differs (§2.1: anonymous agents that "enter the network … not necessarily at the same time", and `m`
known), which is the likely reason; I did not find a proof of their Lemma 2. It does not touch the
candidate goals below: none of them asks for any knowledge of links, and termination after all
`n − 1` safe nodes are visited is what Ignorance (Thm 3.7) and Ignorance-R (repair report, §4) do.

## 2. Every use of the goal

### 2.1 The definitions (checked with `#print`, §5)

| file | declaration | what it is |
|---|---|---|
| `Papers/BlackHoleModel.lean` | `Solved N b c` | `(∃ i, Alive c i) ∧ ∀ i, Alive c i → ∃ out, c.status i = .done out ∧ follow N (c.pos i) out = some b` |
| same | `Solves G h b P k`, `Fails` | `0 < k ∧ ∀ σ, Fair σ → ∃ T, Solved (net G) b (run (net G) b h P σ T)`; its negation form |
| `Papers/BlackHoleSyncModel.lean` | `SSolved`, `SSolves`, `SFails` | the same goal over synchronous rounds (`srun`) |
| `Papers/BlackHoleEmerging.lean` | `ESolves`, `ESolvesSafe` | `SSolved` with the black hole `u` appearing at `t₀` (`erun`) |
| `Assemble/BlackHole.lean` | `SolvesWith tm` | `.async ↦ Solves`, `.sync ↦ SSolves` |
| same | `EventualSolves tm` | `.sync ↦ ESolves`, `.async ↦ ∀ b ≠ h, Solves` (not assembled) |
| same | `SolvesAt axes` | `∀ b ≠ home, SolvesWith …` (initial) or `EventualSolves` |
| same | `CostBoundWith tm` | `.async ↦ ∀ b ≠ h, ∀ σ fair, ∃ T, Solved … ∧ movesBefore … ≤ m`; `.sync ↦ ∃ T ≤ m, SSolved …` |
| same | `EventualCostBound`, `CostBound`, `cost` | the cost, through `CostBoundWith` |
| same | `assemble axes _goal` | `goal = Solves = SolvesAt axes`, `timeBounded = ∃ m, CostBound`, `time = cost`. **The argument `_goal : BlackHoleGoal` is ignored**: `BlackHoleGoal` is a one-field structure that "only names" the goal; the semantics is fixed by `SolvesWith`/`CostBoundWith`, which dispatch on the timing only |
| `Survey/BlackHoleSearch/Models.lean` (generated) | `familyGoal := blackHoleGoal`, `model_<variant> := assemble axes_<variant> familyGoal` | the goal is the same for every variant; the docstrings (from the generator's `goal_text`, `scripts/generate_models.py` l. 1113–1119) say "reporting a path to the black hole" |
| `Survey/BlackHoleSearch/Goal.lean` | `Goal`, `Locates`, … | the legacy goal of the graph-agents engine; **not imported** by the assembler or by any `Generated*.lean` file (only named in docstrings) |

### 2.2 The lemmas that read the output

Every lower bound of the family reads the output of a survivor in one way only: *an output that is
correct for the black hole at `u` is wrong for the black hole at `v ≠ u`, at the same node* (or at a
node related by a simulation map). I call this **unique decoding**. It holds for `Solved`
(`follow … = some u ≠ some v`) and for every candidate below except (e).

| lemma | file | how it reads the output |
|---|---|---|
| `not_solved_of_wrong_done` | `BlackHoleModel` | a done agent whose output is wrong spoils every instant; the definition of "wrong" is the only goal-dependent part |
| `lemma2_1` | same | the survivor's output leads to `u`; in the second run (black hole at `v`, same positions) it does not lead to `v`: unique decoding |
| `transfer` | same | the hypothesis `hwrong` (the output is wrong in `N₂`) is stated in terms of `follow` |
| `one_agent_fails` | same | case "never moves": unique decoding (`simpa using huv`); case "moves": the agent dies, no output read |
| `rings_size_unknown` | same | picks `b₂ ∈ {1, 2}` with `follow N₂ … ≠ some b₂`: at most one of two candidates can be correct, which is unique decoding in `N₂` |
| `triangle_solves` | same | an upper bound: the survivor outputs `[flip e]` (a path to `b`) |
| `theorem3_4`, `theorem3_4_team` | `Papers/Dobrev2006Searching.lean` | only through `lemma2_1` (l. 1777–1790) |
| `frz_contra`, the crossing lemma, `lower_bound` | `Papers/BlackHoleRingLower.lean` (l. 643–665, 1195–1215) | through `not_solved_of_wrong_done` with unique decoding (`rw [hf]; simpa using hbb'`) |
| `sync_one_agent_fails`, `not_solved_of_dead` | `BlackHoleSyncModel` | synchronous; the same two cases |
| `two_agents_fail_emerging` | `BlackHoleEmerging` | synchronous, eventual; reads `SSolved` |
| `follow_relabel`, `solved_relabel`, `solves_relabel_iff` | `Survey/…/GeneratedWhiteboards.lean` | transports `Solved` along a renaming of the nodes |
| `run_encode`, `solves_encode`, `encProtocol` | `Survey/…/Proofs.lean` | runs are goal-free; `solves_encode` is the corollary for `Solves` |
| `solves_tokenize_zero` | `Survey/…/GeneratedTokens.lean` | `Solves` of a token protocol with no tokens |
| `exists_failing`, `no_solver_*`, `not_claim_*_shape`, `lb_*_time_vacuous` | `Survey/…/GeneratedShape.lean` | through `theorem3_4` |
| `solves_of_cost`, `result_of_degree_class_cost` | `Survey/…/GeneratedIgnorance.lean` | through `CostBound` |

The protocol files (`BlackHoleRingTwoAgents`, `BlackHoleRingDivide`, `BlackHoleSodTwoAgents`,
`BlackHoleMapTwoAgents`, `BlackHoleMapLogMoves`, `BlackHoleTokensMapTwoAgents`, the `syncMapProtocol` of
`BlackHoleSyncModel`, `BlackHoleEmergingThree`, `triProtocol` of `BlackHoleEmerging`) prove `Solved`/
`SSolved` for their own outputs; each output is a port path to the black hole (`stop s.nxt`,
`stop [port …]`, `stop (path S i c)`, `stop (outp …)`, `stop [0]`). `BlackHoleIgnoranceRun.lean`,
`BlackHoleIgnoranceSafety.lean`, `BlackHoleStNumbering*.lean` do not mention the goal.

### 2.3 The rows, with their tracker status

Classes are those of `site/build_progress.py` (`family_rows`), recomputed: **19 proved, 2 restricted,
5 vacuous, 24 stated**, as on the dashboard.

**Settled rows (21).** The column "under (c1)" is the recommended repair (§3.3); "under (a)" applies
the covering walk to *every* asynchronous variant.

| # | row | variant | kind | proof | reads the output | proof establishes every safe node visited? | under (c1) | under (a), all async |
|---|---|---|---|---|---|---|---|---|
| 1 | `Dobrev2007Ring_async_ring_0` | async-ring | upper | DIVIDE (`BlackHoleRingDivide`) | yes (`stop [port s en true]`) | yes in substance: the invariant `Glob` makes the effective quotas partition the unexplored nodes and the stop happens at `u ≤ 1`; the stopping agent has walked the explored arc, but its state keeps coordinates, not port labels | unchanged | re-prove: record the trail (or have the partner write its side's labels into the final message) and output the arc; medium–large (file of 1 816 lines) |
| 2 | `optimal_agents_async_ring` | async-ring | upper + lower | `two_agents_solve_ringL_coded` + `one_agent_fails` | yes | yes: stop when `n − 2 ≤ s.c + get w (oth s.id)`; the stopper does not know the labels of the other's arc | unchanged | re-prove the upper half (the other agent must write its labels at home); the lower half survives by unique decoding |
| 3 | `optimal_time_async_ring` | async-ring | upper + lower | DIVIDE cost + `lb_async_ring_time` | yes | as 1 | unchanged | as 1 and 16 |
| 4 | `Dobrev2006Searching_async_sod_0` | async-sod | upper | `two_agents_solve_sod_moves` | yes (`stop (frontier …).headD []`) | yes: stop when `n − 2 ≤ (board h).1.length`; the home whiteboard holds the explored list, one entry per node with its path from home | unchanged | re-prove: output the concatenation of the paths and their reverses (the return ports are pushed on the stack); medium |
| 5 | `optimal_agents_async_sod` | async-sod | upper + lower | the same + `sod_needs_two` | yes | as 4 | unchanged | as 4; lower half survives |
| 6 | `optimal_time_async_sod` (restricted) | async-sod | upper only | the same | yes | as 4 | unchanged | as 4 |
| 7 | `Dobrev2006Searching_async_map_0` | async-map | upper | `two_agents_solve_log_moves` (CompleteKnowledge) | yes (`stop (outp …)`) | yes: stop when `U.card ≤ 1` | unchanged | re-prove; with a map a **generic wrapper** suffices (track the node on the map, replace `stop out` by a walk of `G − b` computed from the map; moves unchanged) |
| 8 | `optimal_agents_async_map` | async-map | upper + lower | `two_agents_solve_st_coded` + `one_agent_fails` | yes | yes (st-numbering, the two orders meet at `b`) | unchanged | the wrapper; lower half survives |
| 9 | `optimal_time_async_map` (restricted) | async-map | upper only | as 7 | yes | as 7 | unchanged | the wrapper |
| 10 | `optimal_agents_tokens_map` | tokens-map | upper + lower | `tokensMapAlgo_solves` + `tokens_map_needs_two` | yes | yes | unchanged | the wrapper (after `tokenize`; the wrapper's state is the agent's, the board unchanged) |
| 11 | `optimal_agents_sync_map` | sync-map | upper + lower | `two_agents_solve_sync_map_coded` + `sync_one_agent_fails` | `SSolved` | **no**: the prober/waiter pair stops as soon as the prober fails to return; the other nodes are never visited | unchanged | unchanged (synchronous: the goal must stay) |
| 12 | `Bonnet2026Searching_emerging_ring_sync_0` | emerging-ring-sync | upper | A3 (`three_agents_solve_emerging_time`) | `SSolved` (`stop [0]`) | **no**: stops at detection | unchanged | unchanged |
| 13 | `optimal_agents_emerging_ring_sync` | emerging-ring-sync | upper + lower | A3 + `two_agents_fail_emerging` | `SSolved` | no | unchanged | unchanged |
| 14 | `lb_Dobrev2006Searching_async_whiteboards_0` | async-whiteboards | lower (`Δ + 1`) | `theorem3_4` (via `lemma2_1`) + `solves_relabel_iff`; non-vacuity `async_whiteboards_nonvacuous` (triangle) | only through `lemma2_1` | — | **re-prove** (mechanical: generic `lemma2_1`, a cover version of `theorem3_4` and of the relabelling); the non-vacuity witness must be re-proved too (the triangle protocol outputs `[flip e]`, a path; output `[e]` instead) | the same |
| 15 | `lb_Dobrev2007Ring_async_ring_0` | async-ring | lower (2) | `one_agent_fails`; witness: the ring protocol | unique decoding | — | unchanged | re-prove (mechanical) + witness re-proved (row 2's protocol) |
| 16 | `lb_Dobrev2007Ring_async_ring_1` | async-ring | lower (`Ω(n log n)`) | `BlackHoleRingLower.lower_bound`; witness DIVIDE | unique decoding (`frz_contra`, crossing) | — | unchanged | re-prove (mechanical, ~3 call sites) + witness (row 1) |
| 17 | `lb_Dobrev2006Searching_async_sod_0` | async-sod | lower (2) | `one_agent_fails`; witness: oriented triangle | unique decoding | — | unchanged | re-prove + witness |
| 18 | `lb_Dobrev2006Searching_async_map_0` | async-map | lower (2) | `one_agent_fails`; witness: triangle | unique decoding | — | unchanged | re-prove + witness |
| 19 | `lb_Dobrev2006Searching_tokens_map_0` | tokens-map | lower (2) | `one_agent_fails`; witness: triangle with no tokens | unique decoding | — | unchanged | re-prove + witness |
| 20 | `lb_Bonnet2026Searching_emerging_ring_sync_0` | emerging-ring-sync | lower (3) | `two_agents_fail_emerging` | `SSolved` | — | unchanged | unchanged |
| 21 | `lb_Bonnet2026Searching_emerging_sync_0` | emerging-sync | lower (3) | the same | `SSolved` | — | unchanged | unchanged |

No lower bound is at risk under any uniquely decoding goal: a weaker goal admits more protocols, but
every argument above defeats a protocol only through two runs that the agents cannot tell apart and
in which a fixed output would have to decode to two different black holes. No upper bound is at risk
of becoming false under (a): by `lemma2_1`, every asynchronous protocol that solves every position of
the black hole has visited all safe nodes at the solved instant; but the *output* must change, and
the survivor must know the port labels of the walk, which several protocols never record (rows 1–6).

**Unsettled rows (29)**, with what a goal repair changes:

| rows | status | effect of the repair |
|---|---|---|
| `Dobrev2006Searching_async_whiteboards_0` | stated (false in the model: Theorem U) | becomes provable with Ignorance-R (§4) |
| `optimal_time_async_whiteboards` | stated | upper half = the row above; **lower half stays vacuous**: `NeedsOmegaTime (onPrograms TeamAtMostDegreeSucc)` quantifies over algorithms that solve every admitted instance, and `no_solver_async_whiteboards` (Theorem 3.4: one team `k` fails at degree `max k 3`) survives the repair. So at best PROVED with a vacuous lower half (restricted/vacuous by the rule), unless the generator restates the lower half per degree class |
| `lb_Dobrev2006Searching_async_whiteboards_1`, `lb_Balamohan2016Tokens_tokens_1` | stated; their proofs `lb_*_time_vacuous` are vacuous by the team shape | unchanged: vacuous for the same reason after the repair |
| `Dobrev2013Tokens_tokens_0` | stated (false in the model: Theorem U, a token protocol is a whiteboard protocol) | no longer refuted, but **not unlocked**: Ignorance-R needs unbounded whiteboards; `tokenize` gives a node only a token count, with a per-agent number of tokens fixed per algorithm (per degree class, independent of `n`); and the source's "enhanced tokens" (placed on ports, Dobrev2013Tokens §2) are not in `tokenize` at all. Needs a token protocol |
| `Balamohan2016Tokens_tokens_1` | stated | the same; Balamohan's goal is exact with `m` known (their Lemma 3), which the model's agents do not know; under the covering walk `m` is not needed. Needs a port of their 3-token protocol |
| `lb_Balamohan2016Tokens_tokens_0` (`Δ + 2`) | stated | its source's proof (Thm 1) reads the goal only through "finish the exploration", so it survives a covering goal; it needs a token solver for non-vacuity |
| `Flocchini2012PingPong_tokens_map_0`, `optimal_time_tokens_map` | stated | map variant: unaffected by any of the repairs; need a cost bound |
| `Czyzowicz2006Complexity_sync_map_0`, `Klasing2007Hardness_sync_map_1` | stated (degenerate proofs not booked) | synchronous: unaffected |
| `Kaur2026Black_emerging_sync_0`, `open_emerging_sync_…_0` | stated | synchronous: unaffected |
| `open_emerging_ring_sync_black_hole_search_0` | vacuous placeholder | synchronous: unaffected |
| the 15 rows of `dynamic-ring`, `dynamic-whiteboards`, `byzantine`, `byzantine-whiteboards`, `emerging-ring-async` (11 stated, 4 vacuous placeholders) | no model | unaffected |

## 3. Candidate repairs

None of the definitions below was compiled: the brief allows only `#check`/`#print` scratch files. They
use only names that exist (`Net`, `follow`, `Config`, `Alive`, `Status`, `run`, `Fair`, `net`,
`PortGraph`), checked in §5.

### 3.0 A common refactor (useful for every candidate)

Every lower bound needs only unique decoding (§2.2), so the lemma layer can be stated once for any
report predicate. The old names stay and become instances, so no existing proof has to change.

```lean
/-- `Ok b x out`: the output `out` of an agent stopped at `x` locates the black hole `b`. -/
def SolvedBy (Ok : V → V → List (Fin D) → Prop) (b : V) (c : Config V S W D k) : Prop :=
  (∃ i, Alive c i) ∧ ∀ i, Alive c i → ∃ out, c.status i = .done out ∧ Ok b (c.pos i) out

/-- **Unique decoding**: one output cannot locate two different black holes from the same node. -/
def Decodes (Ok : V → V → List (Fin D) → Prop) : Prop :=
  ∀ u v x out, Ok u x out → Ok v x out → u = v

def Reaches (N : Net V D) (b x : V) (out : List (Fin D)) : Prop := follow N x out = some b
-- Solved N b c ↔ SolvedBy (Reaches N) b c            (Iff.rfl)
-- reaches_decodes : Decodes (Reaches N)               (Option.some.inj)
-- not_solvedBy_of_wrong_done, lemma2_1_by (hOk : Decodes Ok), transfer_by:
--   the proofs of `not_solved_of_wrong_done`, `lemma2_1`, `transfer` with `follow … = some b`
--   replaced by `Ok b …`; `lemma2_1_by` ends with `hOk` where `lemma2_1` ends with `simpa using huv`
```

### 3.1 (a) The covering walk (the repair report's recommendation, §1.5)

```lean
/-- The nodes passed by the walk that follows the ports `ps` from `x` (`x` first), or `none`
if some port of the sequence does not exist. -/
def trace (N : Net V D) : V → List (Fin D) → Option (List V)
  | x, [] => some [x]
  | x, p :: ps => if p.val < N.degree x then (trace N (N.nbr x p) ps).map (List.cons x) else none

/-- The output `out` of an agent at `x` **covers the safe nodes**: the walk exists, never enters
the black hole `b`, and passes through every other node. -/
def Covers (N : Net V D) (b x : V) (out : List (Fin D)) : Prop :=
  ∃ w, trace N x out = some w ∧ b ∉ w ∧ ∀ y, y ≠ b → y ∈ w

-- covers_decodes : Decodes (Covers N)
--   (if u ≠ v: Covers u gives v ∈ w, Covers v gives v ∉ w for the same w)
def SolvedCover (N : Net V D) (b : V) (c : Config V S W D k) : Prop := SolvedBy (Covers N) b c
def SolvesCover (G : PortGraph V D) (h b : V) (P : Protocol S W D) (k : ℕ) : Prop :=
  0 < k ∧ ∀ σ : ℕ → Fin k × Bool, Fair σ → ∃ T, SolvedCover (net G) b (run (net G) b h P σ T)
```

* **Faithful to:** the necessary condition of every asynchronous source (Dobrev2006Searching Lemma 2.1;
  Czyzowicz2006Complexity §1.1: "the only way to locate a black hole is to visit all other nodes and
  learn that they are safe"); the relaxed definition of Dobrev2006Searching App. A ("n−1 nodes are
  explored"); the proofs of Thm 4.1 ("explores n−1 nodes … the only remaining node") and Thm 3.7 ("all
  nodes have been expanded"); the node part of the map of Dobrev2013Tokens §2 ("a local map that
  contains N − 1 vertices"). It is **weaker** than the 2006 §2.1 goal (all links) and than the 2013 goal
  (a map with the links of the black hole suspected), so an upper bound proved for it is a weaker
  claim than the papers', and a lower bound is a stronger one.
* **It determines the black hole**: `b` is the one node not on the walk (`covers_decodes`). It does
  not give a port into `b`, and the old goal does not give the safe nodes; neither goal implies the
  other.
* **Theorem U does not apply**: Ignorance-R meets it (repair report §3.1, §4.5). No analogue of
  Theorem U can exist for a protocol that explores: Lemma 2.1 is the only obstruction, and it is
  removed by exploring.
* **If applied to every asynchronous variant:** 16 settled rows must be re-proved (rows 1–10 and
  14–19 of §2.3: 14 proved, 2 restricted). None becomes false, but the upper bounds need new outputs:
  generic for the map variants (rows 7–10: a wrapper that tracks the agent's node on the map and
  outputs a walk of `G − b`), protocol-specific for the ring and the sense of direction (rows 1–6:
  the stopper does not know the port labels of the partner's arc; in the SoD protocol the home
  whiteboard holds a path per explored node, so the walk is the concatenation of the paths and their
  reverses). A generic wrapper for every asynchronous protocol also exists on paper (every agent
  writes its whole history on each whiteboard it touches; by the argument of Lemma 2.1, every first
  visit of a safe node is in the causal past of every stop, so the stopper can assemble the walk),
  but formalising the causal past in this engine is a large job (my guess: 1 500–3 000 lines;
  not attempted).
* **It must not be applied to the synchronous variants** (rows 11–13, 20–21): the synchronous
  protocols stop as soon as the black hole is detected (the prober does not come back; A3 stops at a
  detection) without visiting the other nodes, and the time measure of Czyzowicz2006Complexity §2
  assumes exactly that ("the worst case … occurs when … the black hole is the last unvisited node").
* **Generator:** the family's `goal_text` (`scripts/generate_models.py` l. 1116–1119) and the
  docstrings of `Models.lean`; `familyGoal` itself is unchanged (the assembler ignores it).

### 3.2 (b) "A survivor outputs the black hole's node"

Not expressible as a goal about what the agents know, except where the agents share a naming of the
nodes:

* **Without a map** the nodes are anonymous: the protocol is one object for every graph of `n` nodes
  (`KnownAlgo.P n D`), and a node of `Fin n` is the adversary's private name. An `Action.stop` that
  returned a `Fin n` (or a code) could only be compared with the name the adversary chose; the goal
  would then not be invariant under renaming the nodes, and `solves_relabel_iff`, which the proved
  row 14 uses, would fail. A protocol can only *describe* a node, by a port path from where it stands
  (the old goal), by a walk (a), or as "the node not on this walk" (a again).
* **With a map** (`MapAlgo.P w` knows `w : GraphInst`, its nodes `Fin n` and `h`) the name is
  meaningful, and it is equivalent to the old goal: the agent can track its own node on the map, and
  from the name of `b` compute a path to it, and conversely. It would cost a change of `Action`
  (`stop` carries a `List (Fin D)` in every protocol file) for no gain.
* **With a sense of direction** the coding names the nodes (`WeakSoD`), and a code is a name; again
  equivalent to a path, by `WeakSoD`.

So (b) adds nothing; the port path, or the covering walk, *is* the anonymous form of "the node".

### 3.3 (c) A goal that depends on the variant

Two forms. In both, `SolvesWith` and `CostBoundWith` get a flag, and the flag is a function of the
axes, so the generator's `familyGoal` stays as it is.

```lean
/-- The goal reads a **covering walk** exactly where the agents are asynchronous, know only `n`,
and the graph is arbitrary: there no protocol can certify a link of the black hole (Theorem U,
`proof/bhs-ignorance-repair.md` §1.4; [Dobrev2013Tokens] §2; [Balamohan2016Tokens] Lemma 2). -/
def coverGoal (axes : BlackHoleAxes) : Bool :=
  match axes.timing, axes.knowledge, axes.topology with
  | .async, .none, .arbitrary => true
  | _, _, _ => false

def SolvesWith : (tm : Timing) → Bool → {V : Type} → [DecidableEq V] → {D : ℕ} →
    PortGraph V D → V → V → ProtoT tm D → ℕ → Prop
  | .async, false, _, _, _, G, h, b, P, k => Solves G h b P k
  | .async, true, _, _, _, G, h, b, P, k => SolvesCover G h b P k
  | .sync, _, _, _, _, G, h, b, P, k => Papers.BlackHoleSyncModel.SSolves G h b P k
-- CostBoundWith: the same split, with `SolvedCover` in the asynchronous `true` case;
-- SolvesAt / CostBound pass `coverGoal axes`.
```

**(c1), recommended: the flag is `coverGoal` above** (asynchronous, knowledge `none`, arbitrary graphs;
this is the variants `async-whiteboards` and `tokens`; `emerging-sync` is synchronous).

* **Faithful to:** each variant's source as far as the source's goal is attainable (§1.3): the old
  goal (one link) is kept where the sources' "location" is attainable and every proved row shows it is;
  the covering walk is used exactly where Dobrev2013Tokens §1.1 says the exact goal is impossible ("in
  the case of asynchronous agents in an unknown network").
* **Theorem U:** does not apply to either part. Where the old goal stays, Theorem U's three graphs
  are not one instance class for one protocol: on a ring `deg b = 2`; with a map the protocol is chosen
  per instance; with a sense of direction no coding is a weak sense of direction of both `W` and
  `W₀₂` (in `W₀₂` the path `[2]` from `0` ends at `2`, in `W` at `4`, while a rim path from `0` to `2`
  ends at `2` in both, so `WeakSoD` forces opposite answers to `c [2] = c q`); synchronous agents
  time out.
* **Rows to re-prove: one** (row 14, `lb_Dobrev2006Searching_async_whiteboards_0`, and its
  non-vacuity witness). **Rows lost: none.** The other 20 settled rows are definitionally unchanged.
* **Generator:** the family's `goal_text` only (it is one string per family: "… reporting a path to
  the black hole, or, for asynchronous agents with no map on arbitrary graphs, a walk through every
  safe node"); regenerate `Models.lean` (docstrings). No change to `formalize.py` or `Claims.lean`.

**(c2), the brief's form: the flag is "no map"** (`knowledge ≠ map`, asynchronous).

* It also switches `async-ring` and `async-sod`, where Theorem U does not apply and the old goal is
  proved attainable. Rows to re-prove: 10 (rows 1–6 and 14–17 of §2.3: 9 proved, 1 restricted), among
  them the hardest re-proofs of (a) (DIVIDE, the SoD protocol). Nothing is gained over (c1).

### 3.4 (d) Better goals found in the sources

* **(d1) The map of Dobrev2013Tokens §2:** the covering walk **and** a list of suspected ports that
  contains every link of the black hole, with a bound on its length. In Lean:

  ```lean
  def CoversSuspecting (N : Net V D) (B : ℕ) (b x : V)
      (out : List (Fin D) × List (List (Fin D) × Fin D)) : Prop :=
    Covers N b x out.1 ∧
    (∀ y (p : Fin D), p.val < N.degree y → N.nbr y p = b →
      ∃ q ∈ out.2, follow N x q.1 = some y ∧ q.2 = p) ∧
    out.2.length ≤ B
  ```

  This is the most faithful goal for `async-whiteboards` (App. A of the 2006 paper, the 2013 paper,
  and Balamohan's "partial knowledge"). Without the bound `B` the second clause is trivial (suspect
  every port), so its content is the bound. Two costs: `Action.stop` must carry a pair, which touches
  every protocol file (every `stop` of §2.2); and the bound to use is not settled. The papers' "wrong
  on at most `∆ − deg(Bh)` links" means at most `∆` suspected ports, with a team of exactly `∆ + 1`;
  in the generated row the team is `d + 1` for the class `maxDegree ≤ d`, so the natural bound is `d`
  (at most one agent per dangerous port, at least one survivor), not the instance's `∆`. Ignorance-R
  would need one more invariant (a dangerous port holds a distinct agent that has not returned). A
  possible later strengthening of (c1), not the first step.
* **(d2) Let the agents know `m` (Balamohan2016Tokens Lemma 3).** With `n` and `m` known, the exact
  goal (every link) is attainable, and Theorem U fails (`W` has 8 edges, `W₀₂` 7). But this changes
  the *knowledge* of the variant, not the goal: the survey's level 0 is "`n` known", and
  Dobrev2006Searching's agents do not know `m`. Faithful for the Balamohan row only; the generator has
  no per-row knowledge. Rejected for the family.
* **(d3) An exploration goal that reads the run, not the output** ("every survivor has stopped, and
  every safe node was visited before `T`"). It does not fit the shape `Solved N b c` (it needs the
  history), and it does not test what the survivor knows. Rejected.

### 3.5 (e) Rejected: "a path to `b`, or a covering walk"

The disjunction `Reaches N b x out ∨ Covers N b x out` would keep every proved upper bound
unchanged, but it is **degenerate**: it is not uniquely decoding. On the triangle `{h, u, v}`, one agent
that never moves and stops at `h` with `[p]`, where port `p` of `h` leads to `u`, is correct for
`b = u` (a path to `u`) and for `b = v` (the walk `h, u` avoids `v` and covers `h` and `u`). So
`one_agent_fails`, and with it rows 15, 17, 18 and 19 (and the two-agent halves of rows 2, 5, 8 and 10),
would become false.

### 3.6 Summary

| candidate | faithful to | Theorem U | settled rows to re-prove | rows lost | generator |
|---|---|---|---|---|---|
| (a) covering walk, all async | Lemma 2.1, App. A, 2013 (node part), Czyzowicz §1.1 | no | 16 (14 proved + 2 restricted) | 0 | goal text |
| (b) the node | — | — | not a goal about knowledge without a naming; with a map it equals the old goal | — | — |
| **(c1) covering walk only for async + no knowledge + arbitrary** | each variant's source where attainable; Dobrev2013Tokens §1.1 for the switch | no | **1** (row 14) | **0** | goal text |
| (c2) covering walk for every async variant without a map | as (a) | no | 10 (9 + 1) | 0 | goal text |
| (d1) walk + suspected ports | 2006 App. A, 2013 §2, Balamohan "partial" | no | as (c1), plus every `stop` | 0 | goal text |
| (d2) agents know `m` | Balamohan only | no | 0 | 0 | knowledge axis |
| (e) path or walk | — | no | 0 | 4 + 4 halves false | — |

## 4. Recommendation

**Adopt (c1)**: the old goal `Solved` everywhere, except that for asynchronous agents with knowledge
`none` on arbitrary graphs (the variants `async-whiteboards` and `tokens`) a survivor must stop with a
**covering walk**, `Covers N b x out` of §3.1. Keep (d1) as a possible strengthening later. Port
Theorem U as the reason for the switch (against the old goal: it stays a true theorem about the
papers' 2006 definition), not as a booked refutation.

### 4.1 Work, in order

| step | file | change | lines (estimate) |
|---|---|---|---|
| 1 | `Papers/BlackHoleModel.lean` | `trace`, `Covers`, `covers_decodes`; `SolvedBy`, `Decodes`, `Reaches`, `reaches_decodes`; `SolvedCover`, `SolvesCover`, `FailsCover`, `not_solvesCover_of_fails`; the generic `not_solvedBy_of_wrong_done`, `lemma2_1_by`, `transfer_by` (the old lemmas untouched, or re-derived in one line each) | 150–200 |
| 2 | same | the triangle with the covering output: the survivor at `nbr h i` stops with `[e]` (back to `h`) instead of `[flip e]`; `triangleCover_solves` (the phase lemma `triangle_phase` is stated for `triangleProtocol`, so either a copy or a lemma that the two runs agree except for the outputs) | 100–150 |
| 3 | `Papers/Dobrev2006Searching.lean` | `theorem3_4_by Ok (hOk : ∀ N, Decodes (Ok N))`: the proof of `theorem3_4` with the last `by_cases` over `SolvedBy`; `theorem3_4` and `theorem3_4_cover` as instances | 40–60 changed |
| 4 | `Assemble/BlackHole.lean` | `coverGoal`; the flag in `SolvesWith`, `CostBoundWith` (and `EventualSolves .async`, not assembled); the module docstring ("the goal") | 40–60 |
| 5 | `Survey/BlackHoleSearch/Proofs.lean` | `solvesCover_encode` (from `run_encode`, which is goal-free) | 20–30 |
| 6 | `Survey/BlackHoleSearch/GeneratedWhiteboards.lean` | `trace_relabel`, `covers_relabel`, `solvesCover_relabel_iff`; `lb_async_whiteboards` from `theorem3_4_cover`; `async_whiteboards_nonvacuous` from step 2 | 80–120 |
| 7 | `GeneratedShape.lean`, `GeneratedIgnorance.lean` | `exists_failing`, `no_solver_*`, `lb_*_time_vacuous`, `solves_of_cost` over the cover goal (mechanical) | 20–40 changed |
| 8 | `scripts/generate_models.py`, `Models.lean` (regenerated), `verify/survey/black-hole-search.md` | the goal text; the rows of `async-whiteboards` and `tokens` | text |
| 9 (optional) | `Papers/BlackHoleEdgeUnknowable.lean` (new) | Theorem U against `Solves`, as in repair report §5.1 | ~350 |
| 10 | `Papers/BlackHoleIgnorance.lean` (new) | Ignorance-R (repair report §5.2), with the survivor's output read from the home directory (each entry's `fwd ++ bwd`), and the proof that it covers | 2 200–2 700 |

Steps 1–8 must land together (step 4 breaks row 14 until step 6). They are a bridge of about 450–650
lines, one to two days of work, after which the dashboard reads the same 19 proved rows, with row 14
re-proved and non-vacuous. Check that the `change`/`show` goals in `Generated*.lean` still elaborate:
for the variants other than `async-whiteboards` and `tokens`, `coverGoal axes` reduces to `false` by
unfolding the concrete axes, so `SolvesWith … = Solves …` by `rfl`. Step 10 is the large one, as the
repair report estimates.

### 4.2 Rows that become provable afterwards

| row | after the bridge | after Ignorance-R |
|---|---|---|
| `Dobrev2006Searching_async_whiteboards_0` | no longer refuted | **PROVED**: `result_of_degree_class_cost` with `k = d + 1` and `CostBound … (8 n² + 8)` (Ignorance-R: at most `8 n²` moves) |
| `optimal_time_async_whiteboards` | — | upper half proved; the lower half stays vacuous (no single team solves every degree, `no_solver_async_whiteboards`, which survives the repair): booked as vacuous/restricted by the rule, unless the generator states the lower half per degree class |
| `lb_Dobrev2006Searching_async_whiteboards_0` | re-proved | non-vacuous on every class `d ≥ 3` (a real solver of each class, not only the triangle) |
| `Dobrev2013Tokens_tokens_0` | no longer refuted | **still not provable from Ignorance-R**: the whiteboard of a token model is a token count, with a per-agent number of tokens fixed by the algorithm; the source's port tokens are not in `tokenize` |
| `Balamohan2016Tokens_tokens_1`, `lb_Balamohan2016Tokens_tokens_0` | no longer refuted / no longer vacuous for `d ≥ 4` in principle | need a port of the 3-token protocol |
| `lb_Dobrev2006Searching_async_whiteboards_1`, `lb_Balamohan2016Tokens_tokens_1` | unchanged (vacuous by the team shape) | unchanged |

## 5. Computer checks

Scratch file `(temporary folder)`,
`#check`/`#print` only, run with `lake env lean` from the repository root (no errors, 4 s):

* `#print` of `Solved`, `Solves`, `SSolved`, `ESolves`, `Assemble.BlackHole.SolvesWith`,
  `CostBoundWith`, `SolvesAt`, `assemble` (confirms: `_goal` is ignored; the dispatch is on the timing
  only; `CostBoundWith .async` contains `Solved`), `Models.axes_tokens` (knowledge `none`, async,
  arbitrary), `Models.axes_emerging_sync` (knowledge `none`, **sync**), and the obligations
  `obligation_Dobrev2013Tokens_tokens_0` (per degree class, `agents ≤ d + 1`) and
  `obligation_optimal_time_async_whiteboards` (its lower half is
  `NeedsOmegaTime (M.onPrograms (TeamAtMostDegreeSucc M)) (n²)`).
* `#check` of `lemma2_1`, `transfer`, `not_solved_of_wrong_done`, `one_agent_fails`,
  `rings_size_unknown`, `Dobrev2006Searching.theorem3_4`, `sync_one_agent_fails`,
  `two_agents_fail_emerging`, `BlackHoleRingLower.lower_bound`: the signatures quoted in §2.2.
* The row classes of §2.3 were recomputed with `site/build_progress.py` (`family_rows`,
  `family_counts`): 19 / 2 / 5 / 24, as on the dashboard.

## 6. Caveats

* The quotations of §1 are from local PDFs. The conference version of Dobrev2006Searching is not
  local; I read the journal version only. Dobrev2013Tokens attributes the `∆ − deg(Bh)` ambiguity to
  Dobrev2006Searching (its reference [18]); in the 2006 paper I found only the remark of App. A.
* What the protocol proofs establish (column "every safe node visited", rows 1–10) is read from the
  module docstrings and the stopping conditions (`grep`), not from the invariants line by line. That
  every asynchronous solver has explored all safe nodes at the solved instant is a consequence of
  `lemma2_1` (one more line of proof), so the column is safe; the cost estimates of the re-proofs
  under (a) are rough.
* The candidate definitions of §3 were not compiled (the brief allows only `#check`/`#print`).
* The generic history-gossip wrapper of §3.1 is an argument on paper, not checked.
* Finding 2 (Balamohan Lemma 2 versus Dobrev2013Tokens Thm 1) is not resolved; it does not affect the
  covering goal.
* Theorem U and Ignorance-R are taken from `proof/bhs-ignorance-repair.md` as given (paper proofs,
  simulator-checked there); this audit did not re-check them beyond the scope claims of §3.3.

## 7. What remains open

1. The coordinator's decision between (c1) and the alternatives (this audit recommends (c1)).
2. The bridge (steps 1–8, about 500 lines) and Ignorance-R (step 10, the large one).
3. Whether to strengthen (c1) to (d1) (suspected ports with a bound) later, and with which bound.
4. The lower half of `optimal_time_async_whiteboards` and the two `Ω` time rows of `async-whiteboards`
   and `tokens`: vacuous by the team shape whatever the goal; a generator question.
5. A token protocol for the `tokens` rows (Ignorance-R does not transfer to `tokenize`), and whether
   `tokenize` should allow tokens on ports (Dobrev2013Tokens §2).
