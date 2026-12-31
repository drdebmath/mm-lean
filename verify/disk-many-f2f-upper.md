# Every positive team: face-to-face disk evacuation by 3 + 2π/k

## Status and source

The **many-robot source upper row** is proved numerically for **every integer
k ≥ 1**, over the original generated model, not just as finite-time feasibility.
This changes the obligation-row total **54 → 55**, with no new independent
algorithm or canonical owner. The asymptotic lower bound and near-optimality are
not proved.

Source: local `Czyzowicz2014Evacuating.pdf`, §1.2 and §4.1, printed pp. 2 and 8,
Algorithm A4/Theorem 8. The A4 box mistakenly says “wireless”; the section,
actual rendezvous and theorem explicitly specify local communication. There is
no large-k restriction in Theorem 8; the construction also works at k=1. Robots
are labeled, have prescribed roles and common timing, start at the centre of
a known unit disk, move at speed at most one, detect a boundary exit on contact,
and exchange information instantaneously only at co-location. This is not an
adversarial robot activation scheduler or an anonymous/frame-free model.

Current source JSON: `data/problems/search-evacuation/evacuation.json`, variant
`disk-many-f2f`, `results[0]`, upper `3+2π/k`. Its separate `lower_bounds[0]`
record is not discharged. The omitted communication axis uses the family's
face-to-face default, reflected explicitly in generated axes.

## Exact numerical contract

Under `MobilityMatters.Survey.EvacuationDisk.Sector.Assembled`:

```
all_teams_upper (k : Nat) (hk : 0 < k) :
  RClaim Models.model_disk_many_f2f
    (Bound.exact k) Bound.finite Bound.finite
    (RBound.atMost (3 + 2 * Real.pi / (k : Real)))
```

For each externally fixed k, one algorithm of exactly that team is chosen before
quantifying over native worlds. Admission remains `world.k = k`. Cost is the
same real constant on **all** worlds, including non-admitted teams; it is not a
bound using `world.k`. Actual completion by that deadline is separately proved.
The native natural-number time field's ceiling is not used as the real bound.

The generated obligation initially contained only a four-finite `Claim`, because
the formula was unparsed. The tracker correctly kept that weak endpoint out of
the proved total, even after the full numerical theorem was present. Rather than
override the tracker, `scripts/formalize.py` now emits this exact positive-team
real family under the existing obligation identifier. A reviewed source-specific
migration checks SHA-256 of the complete result and assumptions payload and fails
closed on drift; it does not reinterpret arbitrary unparsed k-formulae.
`Claims.lean` contains precisely the targeted emitted record, and `source_upper`
now directly discharges its **entire quantified numerical statement** with
`all_teams_upper`, not a k=3 finite-only corollary. No assembler/model definition
or asymptotic lower claim was changed. Six focused generator regressions pass,
including equality with the checked-in declaration and current read-only nested
source JSON. Whole-generator regeneration is not claimed: unrelated historical
flat-path/migration issues remain.

## Method and artifacts

Library: `MobilityMatters/Survey/EvacuationDiskSector/`.

- `Plan.lean`: sector length L=2π/k, scan end S=1+L, rendezvous M=2+L,
  deadline B=3+L; same radial/arc/radial/radial A4 paths as the three-robot case.
- `Geometry.lean`: floor(θ/L) selects a robot when θ<2π; the last robot handles
  θ=2π at its closed sector endpoint. The proof handles θ=0, internal endpoints,
  θ=2π and k=1. Actual discovery occurs during [1,S]. All robots meet at the
  centre at M, reach the exit at B and remain there.
- `Motion.lean`: unit speed and disk containment, including cross-phase times.
  Generic metric/norm/concatenation components are reused from the existing
  motion module, not independently owned again.
- `Assembled.lean`: all eight native admissibility clauses, actual hidden-point
  and singleton-exit projection, actual first-world finder and first-world
  co-location, full native timed task, real cost, uniformity and a successful
  admitted native-world witness for every positive team.

Native well-formed worlds are unchanged and may have any positive team and
permitted auxiliary fields. The algorithm ignores irrelevant fields.
Admissibility is proved on all those worlds; no same-team hypothesis is inserted
there. `solver_solves` proves the timed task even on mismatched teams, as a
stronger mathematical statement about the algorithm's paths. The separate
`solver_goal` uses admission to establish the untimed goal's team equality.
`nonvacuous` explicitly supplies a legal admitted world of each positive team.

The native communication predicate always uses the first world's trajectories.
The proof therefore supplies **actual first-world** discovery and centre meeting;
it does not transfer a second-world witness from the weaker source disjunction.
Exit-dependent motion begins only after this meeting. Reliable detection reports
are proved separately. This is not generic equivalence to an operational
local-history/message machine or a bounded-memory implementation.

## Canonical reuse

`path_three_eq` is proved by `rfl`: the new k=3 program is literally the old
three-robot program. The old three-robot coverage theorem now delegates to the
general floor-based proof rather than retaining an independent three-case proof.
The existing A4 ownership entry keeps its stable historical key, but its
canonical theorem is promoted to `Sector.Assembled.all_teams_upper`; the earlier
three-robot endpoints and new many-robot endpoint are exports of that owner.
The contract is versioned to reflect the positive-team generalization. It is
one algorithmic result family, not a newly independent proof for each k.

## Verification and limits

Targeted sequential one-worker Lean checks pass for all four general modules,
the refactored three-robot dependency/endpoint closure, both source contracts,
program equality and focused axiom audits. They use only standard axioms
`propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx` or warnings.
Two independent final read-only Sol referees approved the integrated mathematics,
source scope, native quantifiers, communication, cost and ownership reuse, in
addition to the initial independent source/model audit. They did not run Lean.
The repaired `Claims.lean` module was compiled, followed by the native endpoint
and focused source/export regressions. A further independent read-only Sol review
approved the generator's source guard, quantifier repair and absence of a tracker
override. Root/import checks reuse cached dependencies, not a clean transitive build.
No historical source certificate is promoted.

There is no lower bound, near-optimality, wireless asymptotic bound, fault-tolerant,
anonymous, zero-memory, changing-frame or unknown-radius result here. Exact
**declared** cost is not exact realized worst-case time for each exit. Full source
and clean-build certification gates remain open.
