# Ignorance: implementation status and plan

## Status

The requested upper bound has **not** been proved. There is no Ignorance
`Protocol`, no invariant for its executions, and no verified quadratic constant.
The paper's asymptotic analysis is not itself a Lean certificate. The only new
Lean results are the conditional bridge and counting lemma listed below. No
survey row has been changed.

## Model and source

The engine (`Papers/BlackHoleModel.lean`) uses atomic read/write/action at a
node, separate delayed arrival, and schedules fair for each agent. Each agent
starts at the home base, knows its identifier and receives only local degree,
whiteboard and entry port. The generated whiteboard algorithm family is indexed
by `n` and a *port type bound* `D` (`KnownAlgo.P n D`); the team is fixed per
algorithm. The graph instance is simple and 2-connected, and the home is safe.
The paper assumes `n` known, and topological ignorance means no graph map, not
ignorance of `n`. The engine asks that at least one agent survive and **all**
survivors eventually stop with an actual valid port path to the black hole;
the paper requires all survivors to know which edges lead to it. This needs an
explicit dissemination and output argument.

Source: Dobrev et al., *Searching for a Black Hole in Arbitrary Networks* (2006),
§§2.1–2.2 and 3.2, Algorithm 1 and Theorem 3.7, local
`Dobrev2006Searching.pdf`. Theorem 3.7 claims `Δ + 1` agents and `O(n²)` moves;
its proof counts edge explorations, tree traversals for discovered nodes, and
at most two assignments per non-home node. Its theorem is not formalised by the
new lemmas below. Algorithm 1 prints `Δ ≤ n - 4` although Theorem 3.7 is stated
without that restriction; a formal proof for all degree classes must justify its
behaviour when this fails, and handle the home node's initially `deg(h)` requests
separately. The paper's Theorem 3.6 is for size-optimal `Δ + 1` agents in the
specified degree class and does not give a lower bound for arbitrary team sizes.

## Proved Lean lemmas

* `Papers.BlackHoleIgnoranceSafety.survivor_of_injective_dead_charge`: for a
  configuration of `k` agents and `d < k`, if destroyed agents inject into
  `Fin d`, some agent is alive. The protocol-specific charge, including its
  injectivity, is **not** established.
* `Survey.BlackHoleSearch.GeneratedIgnorance.solves_of_cost`: a positive team
  and `CostBound` imply the model's `Solves` on the instance.
* `Survey.BlackHoleSearch.GeneratedIgnorance.result_of_degree_class_cost`:
  if one constant `C` and, for every `d`, a `KnownAlgo` with `k = d + 1`
  satisfy the engine cost bound `C * n² + C` for all graphs of degree at most
  `d`, the exact generated upper-bound obligation follows. This is a conditional
  reduction, **not** an implementation or an upper-bound proof.
* `Survey.BlackHoleSearch.GeneratedIgnorance.degree_class_claim_does_not_supply_global_solver`:
  even assuming the upper-bound obligation, every fixed-team model algorithm
  fails somewhere. This reuses `GeneratedShape.no_solver_async_whiteboards`.
* `Survey.BlackHoleSearch.GeneratedIgnorance.optimal_iff_upper_shape`: the
  generated optimality proposition is equivalent to the upper-bound obligation,
  because its lower half is vacuous. This is a shape diagnostic, not a proof
  of either the upper bound or a substantive optimality result.

## Protocol and proof still required

1. Define typed agent and per-node whiteboard records and their encodings into
   `ℕ`. A record needs visited/parent/tree-child links, local per-port states,
   assignment counters, and an unambiguous identifier for each explored node;
   the home board also needs counters, termination information and a way for
   every survivor to obtain an output path. Give explicit atomic transitions for
   waiting, searching, expansion, cautious out/return, registration trips, and
   final notification. The protocol family may depend on `n`, `D`, and `d`,
   but not on the graph, home, black-hole location, or schedule.
2. Prove local consistency under interleavings: a node is first marked visited
   exactly once, parent links form a growing rooted spanning tree, and every
   claim of a port is atomic. Nodes reached simultaneously are serialized by
   the whiteboard operation, but the proof must still prevent duplicate parents
   and account for both agents' return phases. Explain the counter adjustments
   when an expansion is completed while another agent is assigned to it; the
   paper's pseudocode is too terse to serve as an executable specification.
3. Prove that a black-hole arrival is permanently charged to its incident edge
   and different dead agents have different such edges. Apply the survivor lemma
   with `d = degree(b)` and `degree(b) ≤ d_class`. For safe nodes, prove every
   outstanding cautious walk eventually returns under fairness.
4. Establish the paper's relation between home requests, searching agents,
   registration trips and outstanding local requests, with exact treatment of
   in-flight changes and cancelled requests. Prove searches terminate even while
   the finite tree grows, and that fairness eventually expands every reachable
   safe node. Use 2-connectivity of the graph with the black hole removed.
5. Show `ce = n - 1` implies that the remaining unvisited node is the black
   hole, construct a valid output path, and ensure each living agent learns the
   result and stops. A solitary survivor cannot wait on a destroyed agent.
6. Prove an explicit cost using the engine's `movesBefore`: count at most one
   discovery per safe node, bounded assignments (including the home exception),
   and bounded port probes. Bound every tree search and registration trip by a
   concrete multiple of `n`, and sum with the number of edges `≤ n(n-1)/2`.
   Account for all moves made until **all** survivors stop. Derive a single
   numerical `C` independent of `d`, including cases `d > n` with extra idle
   agents. Invoke `result_of_degree_class_cost` and audit the axioms.

## Time lower bound and optimality

`GeneratedShape.no_solver_async_whiteboards` already proves that no single
fixed-team algorithm solves **every** admitted graph of arbitrary degree. Thus
the current `NeedsOmegaTime` lower-bound row and the lower half of the current
optimality row remain vacuous even if the per-degree-class upper bound is proved:
the upper bound supplies a different algorithm for each degree class. The
existing `GeneratedShape.lb_async_whiteboards_time_vacuous` cannot be booked as
a substantive lower bound under the project rules. Moreover,
`Papers/Dobrev2006Searching.lean` explicitly records Theorem 3.6 as unformalised.
A substantive repair requires a degree-class statement including the paper's
size-optimal team restriction and an engine-level formalisation of that lower
bound (and a class solver for non-vacuity), in the generator/assembler files
outside this task's permitted edit scope.

## Verification and caveats

The two new modules include `#print axioms` for every theorem. The targeted
module build succeeded; a separate namespace audit found zero nonstandard
axioms among eight helper theorems. `lake --log-level=error build MobilityMatters`
exited 0, and `lake env lean scripts/audit_axioms.lean` exited 0 after checking
36,521 theorems, with zero nonstandard axioms. These modules are not imported
by `MobilityMatters.lean`, so the root audit does not include them; the
coordinator must add the requested import to include them. No novelty is
claimed: this is a formalisation plan for the cited result, not an independent
literature survey.
