# Oriented-grid dispersion: lower-bound exports

## Status and counting

The oriented square-grid TIME `Ω(√k)` and counted-identifier MEMORY `Ω(log k)`
rows are proved as **two corollary exports of the existing canonical bounds**.
No new independent geometric, counting or adversary proof is added.

Library: `MobilityMatters/Survey/Dispersion/GridOrientedLowerExports.lean`.
Namespace: `MobilityMatters.Survey.Dispersion.GridOrientedExport`.
Endpoints: `orientedtime`, `orientedmemory`.

These endpoints use the explicit stronger-capability models, not generated
`Models.model_grid_oriented`. No local upper bound, optimality, full compass
interface equivalence or fault-tolerant result is certified.

## Why oriented robots are covered

The source variant has consistent N/E/S/W directions and recognises missing
boundary directions. It permits arbitrary starts, synchronous edge movement,
unique IDs and a common memory bound counting identifiers. See current nested
`data/problems/exploration/dispersion.json`, variant `grid-oriented`.

It would be invalid to argue simply that an impossibility for unoriented robots
implies an impossibility for robots with a compass. That is **not** this proof:

- **Time:** the canonical pointwise theorem already quantifies over all legal
  coordinate trajectories, with no information restriction. Every oriented
  execution starting at the hard corner has such a trajectory. Shared compass,
  maps or arbitrary communication cannot change its one-edge-per-round speed.
  The proved bound is `Nat.sqrt k ≤ 2*T` for `k ≥ 4`. This suffices for the source
  asymptotic row; the sharper arbitrary-centre diamond formula is not claimed.
- **Memory:** the relaxation already grants coordinates, side length, common
  indexed world/configuration and clock. Coordinates determine compass
  neighbours and missing boundary directions. Identical co-located callers
  still have identical inputs because no private caller index is supplied.
  In addition, `bits_of_recoverable_identifiers` directly proves source total-ID
  memory accounting at initialization, independent of subsequent compass use,
  local communication or cross-writes.

The ordinary-port paper engine has only `Fin (degree v)` ports and no persistent
compass-labelled missing-port interface. Its existing run simulation is **not**
a proof of full oriented operational equivalence. The pointwise movement and
initialization bridges are what justify these two memory/time exports.

## Exact wrappers and nonvacuity

The generic library hard-witness theorems already accept any assumption labels:

- `GridTime.admitted_unbounded_team_lower_bound`;
- `GridMemory.admitted_unbounded_team_memory`.

The oriented exports instantiate them with
`Claims.dispersion.assumptions_grid_oriented`, constants two and one respectively.
Both supply admitted hard worlds growing in **team and node count**. Assumption
list equality is bookkeeping, not the semantic proof of class inclusion.

The same explicit global solvers solve every world. Legal zero-time and zero-bit
candidates remain available, rather than being removed by admission. The idle
trajectory's default-zero time on nonsolving starts is not interpreted as a
successful deadline; the original bound uses `time_spec` only after `Solves`.

## Verification

- Targeted one-worker Lean compilation of the export module passed.
- Its endpoint, nonvacuity and hard-witness axiom audits use only `propext`,
  `Classical.choice`, `Quot.sound`, without `sorryAx`.
- Independent read-only Sol audits approved the source direction, initialized-ID
  convention and compass-interface limitation. They did not run Lean.
- `Survey/Dispersion/Proofs.lean` imports the exports. Cached import checks do
  not constitute a clean transitive rebuild or refresh source certificates.

## Remaining boundaries

These wrappers do not assert that the global coordinate-route solver is a local
source algorithm. They supply no upper/optimality result from that solver.
The generated free-private-ID accounting and absolute resource interfaces remain
separate. Crash/Byzantine rows require an explicit additional fault reduction,
not a mechanical replacement of the assumption list, and are unchanged.
Canonical ownership stays with the original time and counted-memory results.
