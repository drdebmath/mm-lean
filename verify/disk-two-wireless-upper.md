# Two wireless robots: disk upper bound 1 + 2π/3 + √3

## Status and counting

**One source upper-bound row is proved**, with exports over both the hand-written
physical disk model **and the unchanged generated model**, covering every native
well-formed instance. These are two backend exports of one protocol, not two
additional survey rows or independent proofs.

Canonical protocol: `MobilityMatters.Survey.EvacuationDisk.TwoWireless`.
Library directory: `MobilityMatters/Survey/EvacuationDiskTwoWireless/`.
Endpoints: `source_upper` and `Assembled.source_upper`.
The lower bound and optimality row remain open.

## Source

The local `Czyzowicz2014Evacuating.pdf`, §2.2, printed pp. 4–5, gives Algorithm
A2 and Theorem 3. The bibliography identifies the DISC 2014 paper, DOI
10.1007/978-3-662-45174-8_9. Publisher-version theorem numbering was not
independently checked. The source model has two labeled robots, common centre
start in a unit disk, maximum speed one, one unknown boundary exit, interior
travel, and instantaneous wireless communication. No unknown-radius or
boundary-only movement variant is asserted.

## Concrete protocol and bound

Both robots first reach the same boundary point in one unit. They then search
opposite boundary directions. For a chosen exit angle `α∈[0,2π]`, set
`θ=min(α,2π−α)` and `D=1+θ`. An actual robot discovers the exit at `D`; a formal
first-hit theorem excludes every earlier encounter. At discovery, the other
robot's distance is the chord `2*sin θ`, including the whole interval `[0,π]`.
It moves along the chord at unit speed, clamped at the exit. The finder stays.

Sine concavity and its supporting tangent at `2π/3` prove

```
θ + 2*sin θ ≤ 2π/3 + sqrt 3
```

without assuming an optimization result. Thus both robots arrive by
`1+2π/3+sqrt 3` and remain there. Coincident endpoints, zero-length chords,
angle representatives 0 and 2π, and the simultaneous discovery at θ=π are
handled explicitly.

## Artifact/evidence map

| File / theorem | Evidence |
|---|---|
| `Plan.lean` | Actual radial/arc baseline and clamped chord travel |
| `Geometry.lean: angle_spec` | Bounds and endpoint equation of the same chosen angle |
| `path_discovery`, `path_not_found_before` | Actual discovery at D and no earlier actual-path hit |
| `dist_circlePoint_neg`, `dist_baseline_discovery_le` | Exact chord formula and both robots' distance bounds |
| `CostBound.lean: angle_cost_le` | Proved exact real maximum estimate, with endpoints and tangent equality |
| `Motion.lean: travel_dist_le`, `travel_mem_unitDisk` | Unit-speed clamped travel and convex disk containment, including zero-length travel |
| `path_speedBounded`, `path_mem_unitDisk` | Full concrete motion; generic concatenation proof reused from the prior motion component |
| `Bridge.lean: path_causal`, `path_wireless` | Exit-independent histories until actual discovery; instantaneous wireless semantics |
| `path_all_at_bound`, `path_permanent` | Simultaneous permanent completion by the exact real deadline |
| `source_upper` | Hand-written model's exact source upper row |
| `Assembled.lean: native_taskWithin`, `solver_solves` | Every well-formed generated instance, not only embedded disk instances |
| `solver_cost`, `Assembled.source_upper` | Constant-expectation real cost and exact generated-model source upper row |

The scalar maximum is the cost analysis of this construction, not a lower bound
against arbitrary algorithms. Exact declared cost does not assert that every
exit realizes that evacuation time. Actual successful arrival is established
independently of the cost declaration.

## Full generated-model bridge

`Assembled.lean` uses existing `SearchStrategy.ofDisk` and `ofDisk_admissible`.
It does not modify the assembler, generated worlds, goal, admission or measures.
For **any** well-formed native instance:

- `wellFormed_disk_facts` identifies the real boundary hidden point and singleton
  exit set, eliminating `OneExit.ofSearch`'s invalid-input fallback;
- the same concrete paths arrive at that actual hidden point by the same absolute
  deadline, for every robot and every coin choice;
- `native_taskWithin` supplies actual exit-set membership and arrival witnesses;
- all native worlds have team two and are admitted by the constructed algorithm;
- the existing adapter establishes unit speed, containment, determinism, wireless
  legality and reliable no-fault reports over all legal instances;
- `oneWay` adds no restriction on the disk (its restriction is for `.circle`);
- `SearchDistribution.expect_const` preserves the **real** constant exactly,
  without using a natural-number ceiling.

The older `assemble_disk_two_wireless_agrees` for embedded worlds is not used to
pretend those worlds exhaust the native instance type. `exampleWorld` additionally
witnesses inhabitedness but is not the scope of correctness.

No general equivalence of all algorithms in the two models is claimed: this is
a full-world correctness bridge for the concrete protocol.

## Verification

- Targeted one-worker Lean checks passed for all six library modules.
- Physicality, first-hit, communication, permanent completion, native task/cost,
  both source endpoints and nonvacuity have standard-only axiom audits:
  `propext`, `Classical.choice`, `Quot.sound`, no `sorryAx`.
- Independent read-only Sol referees approved the concrete protocol, exact
  optimization, source A2 correspondence and full-world native bridge. They did
  not rerun Lean. The first-hit theorem additionally closes the earlier limited
  formal protocol-correspondence caveat.
- The root imports the assembled export. An initial combined check exceeded its
  wall-time cap after printing the module/export audits; separate export/axiom
  and cached root/import checks subsequently exited zero. Checks use cached
  dependencies, not a clean transitive rebuild. No historical source certificate
  is promoted.

## Limits

No lower bound, optimality, average/expected-time, anonymity, zero-memory,
face-to-face, additional robot, multiple-exit or fault-tolerant result follows.
The source disk radius and speed are normalized to one; this is not a pure
competitive guarantee for a disk whose radius is unknown to the robots.
