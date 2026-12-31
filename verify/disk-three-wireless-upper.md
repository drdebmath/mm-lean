# Three wireless robots: disk upper bound below 4.22

## Status and counting

**One source upper-bound row is proved**, with exports over both the hand-written
physical disk model **and the unchanged generated model**, covering every native
well-formed instance. These are two backend exports of one protocol, not two
additional survey rows or independent proofs.

Canonical protocol: `MobilityMatters.Survey.EvacuationDisk.ThreeWireless`.
Library directory: `MobilityMatters/Survey/EvacuationDiskThreeWireless/`.
Endpoints: `source_upper` and `Assembled.source_upper`; the strict form is
`bound_lt_422_div_100` (`cost_lt_422`, `Assembled.solver_cost_lt`).
The lower bound `≈ 4.159` and the survey's open question (the optimal time) remain open.

## Source

The local `Czyzowicz2014Evacuating.pdf`, §3.2, Algorithm A3 / Theorem 6, printed
p. 7, and Appendix C, pp. 15–16. Three labeled robots start at the centre of a unit
disk, move at speed at most one, one exit lies at an unknown boundary point, and
communication is instantaneous wireless. The generated row reads `time < 4.22`
(`Claims.lean`, `obligation_Czyzowicz2014Evacuating_disk_three_wireless_0`, stated as
`≤ 422/100`); the strict bound is proved as well. Older prose that quotes 4.216 is
not what this proves.

## Concrete protocol and bound

Parameters (all exact reals, no floating point):

```
y        = 4π/9 + 2√3/3 − 401/300          (≈ 1.2143)
searchEnd = π − y/2,  qAngle = π + y/2,  α = searchEnd − y − 1 ≤ 1/3
B        = 3 + y + 1/200                   (≈ 4.2193 < 4.22)
```

Robot 0 goes radially to angle `y` and scans counter-clockwise; robot 1 goes to
angle 0 and scans clockwise; robot 2 goes to angle 0, scans counter-clockwise to
`y`, returns to the centre in one unit, then moves radially toward `qAngle`, the
last unsearched point. The finder of an exit at representative angle `θ` is robot 2
for `θ < y` (offset `θ`), robot 0 for `y ≤ θ ≤ qAngle` (offset `θ − y`), robot 1
otherwise (offset `2π − θ`); discovery is at `D = 1 + offset`, an actual trajectory
witness. After discovery each robot follows a clamped unit-speed chord (the A2
`travel` component) and stays.

Budget `D + chord ≤ B` for every exit and every robot (`Costs.budget`), by cases:
- `offset ≤ y`: every robot is in the disk, chord ≤ 2, total ≤ 3 + y;
- the two scanners afterwards: chord `2 sin(s + y/2)`, bounded via the A2
  supporting-tangent lemma at the shifted argument;
- robot 2 returning: triangle through the centre, total ≤ 3 + y;
- robot 2 outward at radius `r ∈ [0, α]`: chord² = `(1−r)² + 2r(1−cos β)`, with
  `cos β ≥ 1 − β²/2` and the certificate
  `4/729 − r(1/3 − r)² = (r − 1/9)²(4/9 − r) ≥ 0`, giving chord ≤ `1 + 1/200 − r`.

`B < 4.22` uses `π < 3.1416` and `1.732 < √3 < 1.7321`.

## Artifact/evidence map

| File / theorem | Evidence |
|---|---|
| `Plan.lean` | Parameters, three baselines, finder, offset, clamped chord path |
| `Bounds.lean: bound_lt_422_div_100`, `alpha_le_third`, `shifted_searcher_cost`, `outward_budget` | Exact rational bounds; polynomial certificate |
| `Geometry.lean: path_discovery`, `offset_fronts_of_y_lt` | Actual discovery at D; exit on a scan front after the short arc |
| `Motion.lean: baseline_speedBounded`, `path_speedBounded`, `path_mem_unitDisk`, `path_eq_exit_of_arrival_le` | Unit speed, disk containment, arrival |
| `Costs.lean: budget` | `D + chord ≤ B` for all exits and robots, all phase boundaries |
| `Bridge.lean: path_causal`, `path_physical`, `path_wireless` | Exit-independent histories until actual discovery |
| `path_all_at_bound`, `path_permanent`, `source_upper`, `cost_lt_422` | Hand-written model's source upper row |
| `Assembled.lean: native_commOk`, `native_admissible` | Native wireless condition and every admissibility clause, from the concrete paths |
| `solver_solves`, `solver_goal`, `solver_cost`, `Assembled.source_upper`, `nonvacuous` | Every well-formed generated instance; exact generated-model row; admitted example world |

## Checks run (30 October 2026)

- `lake build MobilityMatters.Survey.EvacuationDiskThreeWireless.Assembled`: success.
- `lake env lean verify/disk-three-wireless-upper.lean`: both obligations typecheck;
  every audited endpoint depends only on `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `axiom` or `native_decide` in the directory.
- Full `lake build` of the library with the new import: see the commit's checks.

## Provenance

The analytical lane (`Plan`, `Bounds`, `Geometry`, `Motion`, `Costs`) was drafted on
29 October in `scratch/lane-disk-three-wireless/`; on 30 October it was moved into the
library, two compile errors fixed (a partially applied `baseline i` that `simp` did not
unfold; `unitDisk` namespace and `add_le_add_left` argument order), and `Bridge.lean`
and `Assembled.lean` written, modelled on the two-wireless and three-sector exports.
`SearchStrategy.ofDisk` is two-robot specific, so the native strategy is a separate
three-robot `SearchStrategy`; the generic assembler is unchanged.
