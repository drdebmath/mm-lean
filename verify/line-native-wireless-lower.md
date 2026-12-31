# Native wireless line evacuation: ratio-three lower and derived optimality

## Status and counting

The repaired generated `Survey.Evacuation.Models.model_line_wireless` now has
both source lower endpoints and derived optimality, in addition to its existing
native uppers. **55 rows remain 55**. These are three backend exports of already
counted rows and one reused obstruction, not new independent results or owners.

New files:
- `MobilityMatters/Survey/EvacuationTwoRunLower.lean`: the single canonical
  opposite-exit infimum argument, with a two-actual-run interface;
- `MobilityMatters/Survey/EvacuationLineNative/WirelessLower.lean`: the native
  projection, source exports, optimality and explicit nonvacuity.

`EvacuationPairLower.lean` retains its public signature as a thin wrapper. Its
previous infimum proof is removed, not copied. Existing hand-written line/rays
results still delegate through this wrapper. The existing ownership key moves
its canonical theorem to `TwoRunLower.ratio_ge_three`, contract v3.

## Actual native worlds and information flow

Fix any admissible algorithm A. Native admissibility implies its team κ is
positive. Construct two legal worlds with **that same team** and hidden exits
(2,0) and (-2,0), each its sole exit. Every other field is unchanged: common
origin, line domain, empty faults, ray, radius, fence, speed parameter, active
robot, queen, weight and other auxiliary data. In particular radius is **1** in
both worlds, not a target/sign oracle. Both worlds satisfy original admission
world.k=A.k and original well-formedness; no alternative submodel is substituted.

Apply native `CommOk` using A's actual coins. If the two positions differed at t,
there would be a native `Found` in one of the actual worlds by u≤t. Its internal
hit witness v satisfies 0≤v≤u≤t, contradicting non-discovery in that world by t.
Thus the actual runs agree before either actual exit is reached. The learning
witness can be discarded here; no invalid transfer between first- and
second-world trajectories is required.

Only these two actual runs are supplied to the canonical lower theorem. No
extension to globally causal trajectories on invalid target instances is
assumed. Speed and origin come from native admissibility on these legal worlds.
The two distances from the origin are 2, and separation is 4. Native success on
each admitted world supplies every robot's actual singleton-exit arrival by
2*T, using the original paths and coins—not merely legality of the hidden point
or declaration of a deadline.

## Canonical argument and resource preservation

`TwoRunLower.ratio_ge_three` takes two paths, origins, unit speeds, agreement
while neither target has been reached, and actual arrivals by T*d. It forms the
union of their actual nonnegative hit sets and approximates its infimum from
above. The triangle inequality through a shared pre-discovery position yields
T≥3. Neither first-hit attainment, an artificial exit-free run, nor simultaneous
arrival is assumed. The old generic pair API specializes this same theorem;
there is one infimum proof in the library.

Native `cost A w` is expectation of the constant **original T** on every world,
not 2*T, a natural ceiling, actual first-hit time or an expected runtime over
random robot behavior. The native source model is deterministic. The lower
therefore proves `RNeeds M 3`; its witness is additionally **admitted**, although
the Framework's attained reading does not itself demand admission.

## Endpoints

All native names below are under `Survey.EvacuationLine.Native.WirelessLower`.

| Theorem | Role |
|---|---|
| `solver_ratio_ge_three` | Any algorithm meeting every admitted deadline has T≥3 |
| `native_lower_attained_admitted` | An actual admitted native world attains cost≥3 |
| `native_real_lower` | Full native `RNeeds M 3` |
| `sourceCzyzowicz2021GroupEvacuation_line_wireless_0` | Original generated first lower row |
| `sourceBampas2019Speeds_line_wireless_1` | Original generated second lower row, same obstruction |
| `nativeModelLineWirelessOptimal3 k hk` | For every k≥2: exact-k upper/cost-three witness plus all-algorithm native lower |
| `sourceOptimal_time_line_wireless` | Original generated optimality row, derived using the existing two-robot upper |
| `smaller_admissible`, `smaller_same_trajectory`, `smaller_cost_admitted` | Same upper program with T=2 remains physically admissible and actually admitted |
| `smaller_not_uniformly_solves` | Its failure is behavioral, not exclusion by type/admission |
| `native_nonvacuous` | For each k≥2, a genuine uniform cost-three solver and an admitted cost-two algorithm coexist in the same native model |

The cost-two construction changes only the declared scalar ratio; trajectories,
reports, coins and distribution remain those of the proved upper. No success at
two is asserted. The cost-three solver succeeds even on non-admitted native
worlds; its original untimed goal is established when admission supplies team
equality. This meets the nonvacuity requirements for a genuine lower bound.

## Source boundaries

Use the source/model audits and source table in
`verify/line-wireless-ratio-three.md`. Czyzowicz et al. use at least two robots
and strict |x|>1; ±2 respects that domain. Bampas's source is exactly two robots
at v=1. The native proof works for every positive team, so that source case is
included; this strengthening is not attributed to Bampas as a published
arbitrary-team theorem.

The pair obstruction already holds with known distance and unknown sign.
Unknown distance is not essential to this argument. Global coordinates and
preassigned roles are allowed; no anonymity/no-chirality implementation theorem
is asserted. The fixed-radius native proof does not establish an asymptotic
actual-runtime lower bound with additive slack, random expected-time lower bound,
distinct-speed result, fault result, or general equivalence of the hand-written
and native algorithm classes. Earlier hand-written arbitrarily-far/additive
results remain valid through the preserved wrapper but are not automatically
native exports. Optimality is for the proved real claimed-ratio/visit contract;
permanent stopping and a computed per-exit first-hit makespan are not claimed.

## Verification

Targeted sequential one-worker Lean checks pass for the new core, preserved pair
wrapper, native lower/optimality/nonvacuity module and exact source/export/axiom
audit. The hand-written line lower/bridge, rays bridge, native uppers and cached
root/import check also pass after the refactor. Printed axioms are standard only:
`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` or new-module warnings.
Two independent final read-only Sol referees approved the integrated proof,
source scope and native semantics, after the initial independent model audit.
They did not run Lean. A small additional cost-two behavioral-failure corollary
was independently kernel-checked with the final module.

These are cached-dependency targeted checks, not a clean transitive build or
historical source-certificate refresh. Broader canonical, artifact-universe,
source-fidelity and clean-build gates remain open.
