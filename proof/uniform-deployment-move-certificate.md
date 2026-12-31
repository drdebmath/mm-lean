# Deployment move certificate

## Model and measure

The certificate uses `DynamicSolver.dyn` and `DynamicSolverN.dynN`, on well-formed undirected synchronous rings with the existing one-missing-edge adversary. `traversed` counts one when an agent's actual position changes in a round, and zero for a blocked attempt or a stay. Each change is a single edge traversal. `routeMoves` and `routeMovesN` sum these indicators; a bound on every finite prefix bounds all traversals over the whole infinite run.

## Method and result

`settled_forever` and `subphase_moves_le` charge at most `n` to each agent active at a subphase start. Injective destinations embed those agents into the solver's candidate set. `phase_moves_le` applies `phases` to show the charge in subphase `j` is at most `n * csz k j`. `csz_sum_potential` proves

`sum (j < m) (csz k j) + 2 * csz k m ≤ 2*k + m`;

`csz_sum_le` uses `nSub k ≤ k` to bound the sum by `3*k`. Thus `phase_moves_sum_le` bounds all splitting charges by `3*n*k`.

`dyn_moves_bound` proves, for every well-formed instance, synchronous schedule, adversary, and prefix length `t`,

`routeMoves w sch adv 0 t ≤ 10*n*k + k`.

This includes `k = 1`, where `dyn` is initially halted. The proof bounds the first `6*n+1` rounds by `(6*n+1)*k`, the splitting intervals by `3*n*k`, and the final round by `k`. It uses `final` and `frozen` to cover every later prefix. In particular it counts actual position changes rather than attempted moves or rounds.

`routeMovesN_eq` transfers the exact count through `DynamicSolverN.sim`. `dynN_moves_bound` states, for every well-formed instance with `2 ≤ k`, synchronous schedule, adversary and prefix length `t`,

`routeMovesN w sch advN 0 t ≤ 11*k*n + 11`.

This is the requested `C*k*n + C` shape, with `C = 11`, on the existing `model_dynamic_ring_almost_knows_n` domain. The latter explicitly excludes teams of fewer than two agents. The bound is for every finite prefix and therefore for the whole run; `sim` and the `dyn` halt proof also show no changes after the common final time.

## Generated rows and remaining work

The intended upgrade is `uniform-deployment-graphs.obligation_Shibata2022Almost_dynamic_ring_almost_0_moves` (tracker 13), on `model_dynamic_ring_almost_knows_n`, still restricted to `k ≥ 2`. Its generated move reading must quantify one uniform algorithm over admitted instances, synchronous schedules and all adversaries, and bound the sum of actual traversed edges over every finite prefix (or an equivalent total count after proving eventual freezing) by `C * (k*n) + C`. It must retain the existing correctness and `O(k log n)` used-memory obligations. The present generated row reads rounds as time, not actual moves; it has not been changed or upgraded here.

The separate `obligation_Shibata2018Uniform_static_ring_0_moves` (tracker 2) concerns a static, asynchronous, unidirectional, exact-deployment solver. The synchronous dynamic algorithm and its `phases` invariant do not establish that row. A separate actual-move bound for its static solver, its asynchronous schedule semantics, and a faithful move reading are required. Moreover, its survey description says Θ(kn), whereas the existing `ClaimT` row expresses an O(kn) upper bound; an actual Θ claim also needs an appropriate lower bound. Other dependent rows are unchanged.

The simulation theorem assumes `2 ≤ k`. Extending this `dynN` certificate to a one-agent instance remains open here: `dynN` starts with team bound `n`, so the immediate-halt argument for `dyn` does not apply and `sim` cannot simply be invoked. This does not affect the current restricted generated model, but a future unrestricted row requires a separate proof or a different uniform algorithm. No literature novelty is claimed.

## Checks and limitations

The targeted command `LEAN_NUM_THREADS=1 lake build MobilityMatters.Survey.UniformDeploymentGraphs.MoveCertificate` completed with exit 0 after fixes. Intermediate targeted builds exited 1 on proof-script errors, which were corrected; the final targeted build was rerun successfully. `LEAN_NUM_THREADS=1 lake env lean /tmp/w4-axioms.lean` exited 0: all eleven new theorems use only `propext`, `Classical.choice`, and `Quot.sound`. No full library build was run, no generated reading was routed, and no commit was made.
