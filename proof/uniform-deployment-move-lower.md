# Uniform deployment: the Ω(kn) move lower bounds (rows 5, 7, 16, 18) — progress log

**11 Nov 2026, inventory.**
* Generated rows (`Formalization/Claims.lean`, namespace `uniform_deployment_graphs`):
  row 5 `obligation_lb_Shibata2018Uniform_static_ring_0 := NeedsOmegaTimeT M.onMoves (k·n)`;
  row 7 `obligation_optimal_moves_static_ring := ThetaBoundTimeT M.onMoves finite finite
  (O(k log₂ n)) (O(kn)) (k·n)`; rows 16 / 18 the same over `assumptions_dynamic_ring_almost`.
  The measure is the move measure (`Model.onMoves`, `movesBy` = node changes of all agents).
* Shape weakness: `NeedsOmegaTimeT` lets the prover choose the instance, and the growth clause
  is only `N ≤ k·n`; a `k = 3` family with `n → ∞` meets it with Ω(n) moves. So a faithful
  theorem (every team `k` in a range growing with `n`) is proved separately and the rows are
  derived from it.
* Upper halves available: static — `MovesRows.static_moves_claimT` (`solver`,
  `model_static_ring`); dynamic almost — `MovesRows.dynN_moves_claimT` (knows-`n` model) and
  `MoveCertificate.dyn_moves_bound` (`dyn`, knows-both model; `cf` is `run dyn .undirected`).

Plan: `Survey/UniformDeploymentGraphs/MovesLower.lean`: start on `k` consecutive nodes;
each agent's displacement ≤ its own traversals; points of a uniform set within distance
`n/8` of the start arc fall in distinct buckets of width `⌊n/k⌋`; hence for `8 ≤ k`,
`8k ≤ n`, every solving algorithm makes `≥ kn/112` traversals in the synchronous run with no
missing edge.

**11 Nov 2026, lane 2 (resumed after the rate limit).** Inventory: no Lean file existed.
Parameters fixed: `16 ≤ k`, `16k ≤ n`, `D = ⌊n/8⌋`, `q = ⌊n/k⌋`; arc start `i ↦ i`; agents
with displacement `≤ D` that are not `i₀` have offsets `a_i = i + z_i + D ≤ k - 1 + 2D < n`,
and `i ↦ a_i / q` is injective on them (`UniformSet.far`), so at most `m + 1` of them,
`m = (k-1+2D)/q`, `3m ≤ k`; hence `kn ≤ 16 Σ |z_i| ≤ 16 · moves`. Dynamic upper half:
`MoveCertificate.dyn_moves_bound` (`≤ 10nk + k`, `dyn`, knows-both = the variant's own model).
Writing `Survey/UniformDeploymentGraphs/MovesLower.lean`.

**11 Nov 2026, done.** `Survey/UniformDeploymentGraphs/MovesLower.lean` (833 lines, imports
`…UniformDeploymentGraphs.Proofs`). `LEAN_NUM_THREADS=2 lake build
MobilityMatters.Survey.UniformDeploymentGraphs.MovesLower` exit 0; `#print axioms` on all 21
new theorems: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`.
* Core: `spread_lower` (`16 ≤ k`, `16k ≤ n`: `kn ≤ 16 Σ|z|`) and `spread_lower_general` (every
  team: `k(n-k)² ≤ 16 n Σ|z| + 40 n²`, using `UniformSet.hit`: every arc of `⌈n/k⌉` nodes holds a
  node of a uniform set); `arc_moveBound_lower(_general, _ratio, _ratio')` for every variant.
* Rows as generated: 5 `obligation_lb_Shibata2018Uniform_static_ring_0`, 7
  `obligation_optimal_moves_static_ring`, 16 `obligation_lb_Shibata2022Almost_dynamic_ring_almost_0`
  (variant's own model; also `lb_dynamic_ring_almost_0_knows_n`), 18
  `obligation_optimal_moves_dynamic_ring_almost` (knows-`n` model, with row 13; also
  `optimal_moves_dynamic_ring_almost_knowing_both` with `dyn_moves_claimT`).
* Faithful shape `NeedsOmegaTimeEveryTeam` (every size, every team `80r² ≤ k ≤ (1-1/r)n`):
  `static_ring_moves_lower_everyTeam`, `dynamic_ring_almost_moves_lower_everyTeam`,
  `dynamic_ring_almost_knows_n_moves_lower_everyTeam`. The precondition `k ≤ pn` is needed: at
  `k = n` every start is uniform.
* Tracker rows 5, 7, 16, 18 booked PROVED (WEAKENED: shape lets the prover pick the team;
  faithful form proved separately), generator fix written in row 5.
* Needed from the coordinator: `import MobilityMatters.Survey.UniformDeploymentGraphs.MovesLower`
  in `MobilityMatters.lean`; the family's count lines in the tracker (not touched).
