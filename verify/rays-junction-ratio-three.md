# Junction-start rays evacuation: exact competitive bound three

## Status and counting

The upper, lower, and derived optimality rows are proved for the hand-written
intrinsic-star model, **exactly `m` robots on `m ≥ 2` rays**. This adds three
obligation rows, not three independent proofs: the upper trajectory is newly
verified, the obstruction reuses the shared opposite-exit argument, and
optimality is derived.

No generated-assembler equivalence, permanent stopping, zero-radius success,
randomized expectation or arbitrary-team upper-three theorem is asserted.

## Model and source

Source: Brandt et al., §2 and Observations 1–2 in the local
`Brandt2020Rays.pdf` / `Brandt2020Rays.author.pdf`. Those files are byte-identical
copies of the conference manuscript, not independently checked journal versions.
The survey identifies the journal publication but records its conference-version
check. Survey data is under
`data/problems/search-evacuation/evacuation.json`, variant `rays-junction`.

- Observation 1: `k=m>1`, start at the junction, upper ratio three.
- Observation 2: `2≤k≤m`, junction start, lower ratio three.
- The model endpoint instantiates the lower at the variant's `k=m` case.
  `PairLower.rays_pair_ratio_ge_three` also proves the pointwise obstruction
  for arbitrary positive teams, but no separate varying-team model/nonvacuity
  endpoint for the entire `2≤k≤m` class is claimed.

Robots have common start time, maximum speed one, instantaneous wireless
communication and unknown exit ray/radius. The normalized legal domain is radius
at least one. Distance is intrinsic travel along rays through the junction,
not Euclidean chord distance.

`StarPoint m` keeps separate ray-labelled representatives at radius zero.
They have distance zero, but are not propositionally equal. All speed proofs
use the star **pseudo**-metric; none equates points merely from distance zero.
Physicality and causality include zero-radius exits and negative history times;
the success goal does not include zero-radius exits. `m≥2` is explicit, not
inferred from assumption strings or empty-world reasoning.

## Proof artifacts

All namespaces below are under `MobilityMatters.Survey.EvacuationLine`.

| File / theorem | Evidence |
|---|---|
| `EvacuationRaysUpper.lean: RaysUpper.rays_speed` | Unit speed, including intervals crossing the junction at `2*d` |
| `rays_initial`, `rays_discovery`, `rays_causal` | Before discovery every robot follows its own ray; `max t 0` handles negative history times; zero-radius exit discovered at time zero |
| `rays_all_at_three` | Every robot is simultaneously at a legal exit at `3*d` |
| `upper3_real_exact` | One physical strategy solves every legal exit, with declared real cost three |
| `EvacuationTwoRunLower.lean: TwoRunLower.ratio_ge_three`, through `PairLower.pair_ratio_ge_three` | One infimum argument for two actual runs, arbitrary pseudo-metric geometry and per-robot starting representatives; the old pair API is a thin wrapper |
| `rays_pair_ratio_ge_three` | Two distinct-ray exits are each distance `d` from every junction representative and distance `2*d` apart |
| `EvacuationRaysBridge.lean: RaysBridge.brandt_upper` | Exact upper source row, `k=m≥2` |
| `brandt_lower` | Exact lower row for the variant's `k=m≥2` |
| `rays_optimal` | Real exactness, combining feasibility and obstruction |
| `rays_nonvacuous` | Uniform solver plus admitted stationary zero-cost algorithm on an inhabited legal world |

The upper uses the existing `raysPos` formula. A robot assigned to the exit ray
waits at the exit; the others return to the junction and then reach it. Returning
robots continue beyond it after time `3*d`: no absorbing-exit theorem is proved.
The simultaneous arrival event satisfies the source reach-time objective.

The cost is a **claimed uniform real deadline multiplier**, not a defined
per-instance realized ratio. Actual success is proved independently of declaring
that multiplier. Natural ceilings are not used for the real lower bound.

## Canonical extraction and line compatibility

The old line-specific infimum proof was replaced by a thin specialization of
`PairLower.pair_ratio_ge_three`, now a wrapper over the canonical
`TwoRunLower.ratio_ge_three`. The old infimum body was moved, not duplicated.
Public line theorem signatures, distant
counterexamples and eventual-additive consequences are preserved. There is now
one library adversary proof for both geometries, not copied line/rays arguments.
The shared argument uses actual hit times and approximates their infimum; it
requires neither attainment nor a supplied exit-free execution.

## Verification

- Targeted one-worker Lean checks passed for shared pair proof, rays upper and
  bridge, and the refactored line lower module.
- Standard-only axiom audits passed on physicality, simultaneous arrival,
  source rows, optimality and nonvacuity; no `sorryAx`.
- Two independent read-only Sol referees approved pseudo-metric geometry,
  negative-time causality, zero-radius handling, nonvacuity, source specialization,
  and shared-proof accounting. They did not run Lean.
- The root imports the rays bridge. Checks use cached dependencies, not a clean
  full-library rebuild. No source certificates are promoted by ownership hashes.

## Concrete limits

For exit `(ray 0, radius 0)`, another robot at its own junction representative
is not literally equal to that exit at time zero; an all-zero-radius goal would
therefore be false. At radius one a returning robot is beyond the exit at time
four. For `m<2` there are no legal worlds, so the stated inhabited-world `RNeeds`
conclusion must not be generalized by dropping the team restriction.
The separate generated model lacks the `k=m` tie and uses an absolute deadline;
it is not certified by this work.
