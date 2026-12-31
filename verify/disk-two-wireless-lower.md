# Two wireless robots: disk lower bound 1 + 2π/3 + √3 and optimality

## Status and counting

**Two survey rows are proved** over the unchanged generated model
`Models.model_disk_two_wireless`:

| row | obligation | theorem |
|---|---|---|
| 2 | `obligation_lb_Czyzowicz2014Evacuating_disk_two_wireless_0` (`RNeeds (1 + 2π/3 + √3)`) | `WirelessLower.Assembled.source_lower` |
| 3 | `obligation_optimal_time_disk_two_wireless` (exact upper ∧ lower) | `WirelessLower.Assembled.source_optimal` |

Row 3 reuses the existing A2 upper bound (`TwoWireless.Assembled.upper_real_exact`);
it is a derived exactness, not a second independent result. One new owner
`disk-two-wireless-theorem4-lower` (27 owners, 13 non-certifying joins).

## Source

`Czyzowicz2014Evacuating.pdf`, Theorem 4 (p. 5), proved in Appendix B
(Lemma 5, Lemma 6 with `k = 2`, `x = 2π/3`). Two unit-speed robots start at the centre
of the unit disk; one exit at an unknown boundary point; wireless communication.

## The proof (library directory `MobilityMatters/Survey/EvacuationDiskWirelessLower/`)

The source's Lemma 5 uses the Lebesgue measure of the explored boundary. It is replaced
by a finite argument; nothing else in the source argument changes.

* `Hits.lean`: `hit_spec` (the infimum of the hit times of a unit-speed trajectory is a
  hit time), `team_hit_spec` (first hit of a team, attained by one robot),
  `one_le_of_hit`, `agree_at_limit` (two runs agreeing before `F > 0` agree at `F`).
* `Grid.lean`: `gridPt M l` at angle `2πl/M`; `gridPt_sep` (distinct points are
  `≥ 2 sin(π/M)` apart); `gridPt_triangle` (indices of `range 3N` with equal residue
  mod `N` are distinct vertices of an inscribed equilateral triangle, distance `√3`).
* `Abstract.lean`: `RunFamily` (start at centre, unit speed, agreement while neither exit
  is reached, evacuation by `T`); `key`: for `N ≥ 2`, `0 ≤ x < (N-1)·2 sin(π/3N)`,
  `1 + x + √3 < T` — the run of the last-found grid exit visits every point with first
  hit `≤ 1+x` by time `1+x` (agreement), so `counting_bound` gives fewer than `2N` of them,
  some triangle has two vertices with first hit `> 1+x` (pigeonhole on residues), and the
  robot at the earlier one must walk `√3` to the other; `exists_grid`
  (`(N-1)·2 sin(π/3N) → 2π/3`, using `sin a > a - a³/6`); `lower_bound` (`T ≥ 1+2π/3+√3`
  for any team of 1 or 2 robots).
* `Assembled.lean`: native instances `exitInstance p` (the `ofDisk` instance at `p`),
  well-formed and of the same shape; the generated causality condition `CommOk .wireless`
  gives `RunFamily.agree`; `deadline_ge`, `lower_attained` (the cost is the expectation of
  the constant `T`, so the bound holds in every world), `source_lower`, `source_optimal`,
  `nonvacuous` (A2 solves every world).

## Checks (1 November 2026)

- `lake build MobilityMatters.Survey.EvacuationDiskWirelessLower.Assembled`: success.
- `lake env lean verify/disk-two-wireless-lower.lean`: both obligations typecheck; the
  endpoints depend only on `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `axiom` or `native_decide` in the directory.
- Ownership/presentation/drift/generator unit tests pass (pins updated 11→13 joins,
  6→7 owners with joins, 26→27 owners).

## What remains

The three-robot wireless lower bound `≈ 4.159` (Theorem 7) is Lemma 6 with `k = 3`; it
needs the general form of Lemma 5 (two unexplored points at arc distance `≥ u`), whose
finite version is not yet proved. The face-to-face lower bounds are different arguments.
