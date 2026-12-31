# Grid dispersion: counted-identifier Ω(log k) memory

## Status

**One additional source MEMORY row is proved**, with an explicit counted-state
stronger-observation relaxation and separate source identifier accounting.
This is not an endpoint over generated `model_grid`, which still permits
uncounted private identifier access. The local algorithm upper bound and
memory-optimality rows remain open.

## The relaxation and its obstruction

Library modules: `Survey/Dispersion/GridMemoryCore.lean`, `GridMemoryLower.lean`,
`GridMemorySolver.lean`, `GridMemoryBridge.lean`.
Namespace: `MobilityMatters.Survey.Dispersion.GridMemory`.

Worlds include all positive square sides, feasible positive teams, arbitrary
initial positions, arbitrary valid local ports and identifier permutations.
Algorithms may know the side/team and access the entire common world, indexed
configuration and clock. The caller's **own index is not an input**. Identifiers
enter its counted finite initial state; no separate private identifier oracle
is available afterward. Entry registers start uniformly at `none`; granting them
free arbitrary updates and granting a free clock only strengthens the lower bound.

Even a rule reading the entire indexed world cannot distinguish two callers
with the same position, counted state and entry: both receive identical
arguments. Rooted robots with the same initial counted state therefore remain
twins. If they ever disperse, initialization must be injective, so

```
k ≤ states(side,k)
Nat.clog 2 k ≤ Common.bits (Fin (states(side,k)))
```

Neither legal movement nor success on other worlds is needed for this pointwise
obstruction. Legality remains part of the task, not a filter used to remove
failed algorithms.

`admitted_unbounded_team_memory` supplies admitted hard worlds with unbounded
team **and** node count. The exact Claims endpoint is
`obligation_lb_Kshemkalyani2020Grids_grid_1_sourceMemory`, with constant one.
It derives the survey's floor-logarithm `NeedsOmega` from the stronger exact
ceiling-logarithm inequality, without one-robot/log-zero witnesses.

## Nonvacuity, not a baked-in bound

No injective initialization or positive memory is required of candidate
algorithms. A legal one-state idle algorithm is admitted on every world and has
zero bits; it fails on rooted nontrivial teams instead of failing admission.
It succeeds at already dispersed starts.

One explicit global solver works on **every** world: retain the label in exactly
`k` states, use its stored value and the common label permutation to recover its
initial index, and follow the existing coordinate route to distinct row-major
targets. All moves are legal; by `2*side` its entire configuration is permanently
dispersed and stationary. Recovering an index from the stored label does not
provide a free private index to compressed-state twins.

The solver's enormous free common information is deliberate. It proves
feasibility in the stronger class, **not** a source-local upper bound or a
verification of the published grid algorithm.

## Source coverage: two distinct bridges

Inspected `Kshemkalyani2020Grids.pdf`, arXiv 1812.05352v3, §2 p. 5 and grid
memory accounting. The source gives unique `ceil(log k)`-bit IDs and defines
memory as bits stored at each robot. Co-located robots may read and modify one
another's memory. The WALCOM proceedings version was not independently checked.
Survey record: nested `data/problems/exploration/dispersion.json`, variant `grid`,
`lower_bounds[1]`, explicitly counting the identifier.

1. **Exact operational bridge for the existing Lean paper engine.**
   `PaperFamily.run_eq` preserves whole configurations, entries and round indices;
   `bits_eq` preserves counted state cardinality. `solves_iff` preserves reaching
   dispersion on each identical start/port/label world. The family permits
   knowledge of side and team, hence known `n` and `k`.
2. **Initialization-only source memory accounting.**
   `bits_of_recoverable_identifiers` proves the bound whenever the initial
   identifier can be decoded from counted memory. This is exactly the source's
   counted-ID convention and is independent of movement, later communication,
   cross-writes or success. It is an accounting component, not another result.

The Lean paper engine does **not** formalize arbitrary cross-write operational
semantics. Its run equality is not advertised as a complete source CCM
simulation. The memory-only source claim does not need that missing simulation:
recoverable counted IDs already force the bound at initialization. The dynamic
relaxation additionally establishes a nonvacuous obstruction with compressed-ID
candidates retained in the algorithm space.

A statement about workspace excluding an independently readable identifier
would be different and is not proved here. Allowing initially different free
entries or an uncounted private index would invalidate the twins argument;
neither is allowed by this model.

## Verification

- Targeted one-worker Lean checks passed for all four modules.
- Printed pointwise, accounting, source-engine, solver, unbounded-team and exact
  obligation endpoints use only `propext`, `Classical.choice`, `Quot.sound`,
  without `sorryAx`.
- Two independent read-only Sol referees approved the initialized-information
  argument, universal relaxed solver, exact paper-engine bridge, separate
  counted-ID source accounting and one-row promotion. They did not run Lean.
- `Survey/Dispersion/Proofs.lean` imports the bridge. Cached module/root checks
  do not establish a clean transitive build or refresh source certificates.

## Counting and limits

The original row is `obligation_lb_Kshemkalyani2020Grids_grid_1`; the oriented
corollary now shares its canonical owner in `GridOrientedLowerExports.lean`
(`verify/grid-oriented-lower-exports.md`). Two obligation rows do not represent
two independent memory proofs. No fault variant, local source algorithm, memory
optimality, generated-model, randomized, or workspace-only result is inferred. Static identifier accounting and the solver
are components of this one source-memory discharge, not separate claim counts.
