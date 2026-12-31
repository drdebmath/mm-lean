# Grid dispersion: Ω(√k) synchronous rounds

## Status

**One source TIME lower-bound row is proved**, via a stronger-capability movement
relaxation, with a clock-preserving projection of local port-labelled paper
executions. This report does **not** itself discharge the row over generated
`Models.model_grid`; that discharge is a separate theorem proved later in
`MobilityMatters/Survey/Dispersion/GridTimeLower.lean`
(`GridTimeLower.obligation_lb_Kshemkalyani2020Grids_grid_0_generated`), which builds
the `GraphAgentInstance` directly on a square grid, proves `InstanceOk` for the axes
of the variant, and derives `Nat.sqrt k ≤ 2 · time + 2` from the locality of the
synchronous engine. The memory, algorithmic upper bound, and optimality rows remain
unchanged.

## Exact result

For every square side `s`, every trajectory of `k ≥ 4` robots starting at the
corner, and every round `T` at which positions are pairwise distinct:

```
Nat.sqrt k ≤ 2 * T
```

A legal round is a stay or one edge of `Graphs.gridGraph s s`. The theorem
allows arbitrary memory, coordinates, global communication and knowledge.
Consequently its impossibility applies also to the more restrictive local robots.
It is a worst-case-start bound, not a bound on already dispersed starts.

## Source

Inspected local `Kshemkalyani2020Grids.pdf`, arXiv **1812.05352v3** (27 April
2019), Table 2, Theorem 1.2, §2 and §5. Table 2 records Ω(√k) rounds; the model
allows arbitrary placements, synchronous CCM, unique identifiers, independently
numbered ports and at most one edge per round. The WALCOM proceedings version
was not independently checked. Source JSON:
`../MobilityMatters/data/problems/exploration/dispersion.json`,
variant `grid`, time lower bound (`lower_bounds[0]`). No novelty is claimed.
The paper's grid-algorithm orientation caveat does not affect this movement bound.

## Proof artifacts

All names below have prefix `MobilityMatters`.

| Requirement | Evidence |
|---|---|
| Coordinates grow at most one per round | `Theorems/GridDispersionTime.lean`: `GridDispersionTime.coordinates_le_time` |
| Count available positions | `card_le_square_time`: injects robots into `Fin (T+1) × Fin (T+1)` |
| Explicit constant and small-team condition | `sqrt_le_two_mul_time`, `k ≥ 4` |
| All feasible teams and arbitrary starts admitted | `Survey/Dispersion/GridTimeModel.lean`: `GridTime.GridInst`, `trajectoryModel`, default admission `True` |
| A single solver for every admitted world | `coordinateTrajectory_solves`: row-major targets, horizontal then vertical routing; stops by `2*s` |
| Lower values not excluded | legal `idleTrajectory`, `idleTrajectory_time`; `target_start_zero_time` supplies genuine zero-round successful starts, not just a nonsolver's default-zero measure |
| Actual completion time | `Trajectory.time_spec` uses a nonempty set supplied by `Solves`; no failed execution is treated as having completed |
| Admitted growing hard worlds | `GridTimeBridge.lean`: `admitted_unbounded_team_lower_bound`, team = size = `(max N 2)^2` |
| Exact Claims endpoint | `GridTime.obligation_lb_Kshemkalyani2020Grids_grid_0_sourceMovement` |
| Paper execution projection | `paper_run_grid_step`: arbitrary state/label types, algorithm, local port numbering; same round index |
| Deadline preservation | `paper_grid_deadline_lower_bound`: any actual dispersed round `t ≤ T` implies `Nat.sqrt k ≤ 2*T` |
| Included through survey proof module | `Survey/Dispersion/Proofs.lean` imports `GridTimeBridge` |

The relaxation's non-time measures are unused interface placeholders. Its solver
is not a local robot algorithm. Hard worlds are legal source inputs, but the
geometric proof is not limited to full teams: it proves the pointwise bound for
any feasible `k ≥ 4`. Only the asymptotic witness construction chooses `k=s²`.

## Verification

- Targeted one-core Lean checks passed for all three new library files.
- `Survey/Dispersion/Proofs.lean` checked successfully after importing the bridge.
- Printed endpoint, admitted-witness, nonvacuity and deadline theorems depend only
  on `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`.
- Two independent read-only **Sol** referees approved the mathematical scope and
  exact row classification. They checked the phase boundary, cardinality map,
  arbitrary-start solver, admission, growing teams, default-zero issue, and
  reduction direction. They did not themselves run Lean.
- These are targeted cached-dependency checks, **not** a clean full-library build.

## Counting and caveats

The original row is `obligation_lb_Kshemkalyani2020Grids_grid_0`. Its oriented
corollary is now exported in `GridOrientedLowerExports.lean`; see
`verify/grid-oriented-lower-exports.md`. These are two named obligation rows
sharing one canonical time result. Geometry, solver and projection are components,
not separately counted claims. The source TIME result is proved via relaxation; the generated model
still has a fixed-team/asymptotic-shape problem and is not certified by this work.
No probabilistic expectation, memory lower bound, local upper bound, rectangular
characterization, sharp constant or adjacent fault variant is claimed. The oriented
export reuses the unrestricted trajectory argument, not a compass-engine equivalence.

## Update: the generated-model discharge

`Survey/Dispersion/GridTimeLower.lean` now proves
`obligation_lb_Kshemkalyani2020Grids_grid_0_generated` over `Models.model_grid`
itself. The instance `gridInst s k` is the square grid of side `s = N + k` with all
`k` agents of the algorithm on the corner; `gridInst_ok` shows it is admitted for the
axes of the variant (count `k-le-n`, unique labels, no faults, arbitrary start, grid
topology, any team). Locality of `graphAgentRound` (`round_pos`) gives the corner
coordinate bound `t` after `t` rounds (`run_pos_near`), so at most `(r + 1)^2` nodes
are occupied and dispersion at round `r` forces `k ≤ (r + 1)^2`
(`card_le_of_dispersed`, using `GridDispersionTime.card_le_square_time`). The
synchronous execution is the only one the axes admit, hence `Nat.sqrt k ≤ 2 · time + 2`
and the `NeedsOmega` shape holds with constant `2`. `nonvacuous` supplies the
one-agent solver of every admitted instance. The printed endpoint depends only on
`propext`, `Classical.choice`, `Quot.sound`.
