module

@[expose] public section

/-!
# Statement preview index: the lower bounds of collaborative exploration on trees and with large teams (task #53, step 2a, 16 Nov 2026)

NOT GENERATED. Index only: no imports, no declarations. Per the coordinator's FOLLOW-UP #53
(16 Nov 2026) the preview is split per variant so that each file stays within the import budget
(this single file's closure was 71). The definitions, their `*_at_model` pins and the `Iff.rfl`
lemmas are in `Formalization/Previews/CollaborativeExploration/TreeLower/<Variant>.lean`, namespace
`Previews.collaborative_exploration`; the statements are unchanged from the approved 2a delivery.
They are the definitions `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/CollaborativeExploration/<Variant>.lean`. The shapes are in
`Formalization/CollaborativeLower.lean`; the tree class and `measuresAt` are in
`Assemble/CollaborativeExplorationTree.lean`. The coordinator removes or keeps this index in 2b.

The large-team rows read [Dereniowski2015Fast] Thm 4.1's `f` as a real, strictly increasing
function tending to infinity (the proof's "1/D = o(1)", p.48), with `D = Θ(f)` eventual
(`LargeTeamDepthLower`; FOLLOW-UP #53, 16 Nov 2026); `largeTeamDepthLower_hyp_satisfiable` shows
these hypotheses can be met.

| entry | source | Lean | status | file (`TreeLower/…`) |
|---|---|---|---|---|
| tree-global, lower bound 0 | [Disser2020General] Thm 2.1, p.4 (proof pp.9-10) | `Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_global_0` (emitted in hub task 183 2b), pinned `_at_model` in `TreeLower/TreeGlobal` | STATED ONLY | `TreeGlobal.lean` |
| tree-async-global, lower bound 0 | [Cosson2025Asynchronous] Thm 3.2, p.7-8 | `obligation_lb_Cosson2025Asynchronous_tree_async_global_0` | STATED ONLY | `TreeAsyncGlobal.lean` |
| tree-n-agents, lower bound 0 | [Disser2020General] Thm 2.5, p.5 (proof p.10) | `Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_n_agents_0` (emitted in hub task 184 2b), pinned `_at_model` in `TreeLower/TreeNAgents` | STATED ONLY | `TreeNAgents.lean` |
| large-global, lower bound 0 (`c ≥ 1`) | [Dereniowski2015Fast] Thm 4.1 (i), p.47 | `Claims.collaborative_exploration.obligation_lb_Dereniowski2015Fast_large_global_0` (emitted in hub task 181 2b), pinned `_at_model` in `TreeLower/LargeGlobal` | STATED ONLY | `LargeGlobal.lean` |
| large-local, lower bound 0 (`c ≥ 1`) | [Dereniowski2015Fast] Thm 4.1 (ii), p.47 | `Claims.collaborative_exploration.obligation_lb_Dereniowski2015Fast_large_local_0` (emitted in hub task 181 2b), pinned `_at_model` in `TreeLower/LargeLocal` | STATED ONLY | `LargeLocal.lean` |
| large-global, optimality `time` `Θ(D)` | [Dereniowski2015Fast] Thm 3.4, p.46 (upper); distance bound (lower) | `Claims.collaborative_exploration.obligation_optimal_time_large_global` (emitted in hub task 181 2b), pinned `_at_model` in `TreeLower/LargeGlobal` | STATED ONLY | `LargeGlobal.lean` |
| large-local, optimality `time` `Θ(D)` | [Dereniowski2015Fast] Thm 3.4, p.46 (upper); distance bound (lower) | `Claims.collaborative_exploration.obligation_optimal_time_large_local` (emitted in hub task 181 2b), pinned `_at_model` in `TreeLower/LargeLocal` | STATED ONLY | `LargeLocal.lean` |
| large-global / large-local, Thm 4.1 for `0 < c < 1` | [Dereniowski2015Fast] Thm 4.1, p.47 | none | NOT FORMALISED: teams `D n^c < n` are not admitted under `team = large` (`n ≤ k`) | `LargeGlobal.lean`, `LargeLocal.lean` |
| tree-global note: ratio `2 - 1/k` | [Fraigniaud2006Collective] Thm 3.2, p.173; [Dynia2007Maps] Thm 1, p.47 | none | NOT STATED (note text of the row) | `TreeGlobal.lean` |
-/
