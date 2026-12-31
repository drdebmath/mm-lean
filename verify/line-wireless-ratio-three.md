# Wireless line evacuation: real competitive lower bound three

## Status and counting

**One additional canonical lower-bound result is formalized.** It discharges two
cited source rows (Czyzowicz and the two-robot Bampas specialization). Combining
it with the existing opposite-direction upper witness gives the exactness row.
Thus **three obligation rows**, but **one new independent mathematical result**.
This is a formalization of a known bound, not a research novelty claim.

The original endpoints here use `Survey.EvacuationLine.model_line_wireless k`.
The same obstruction now also gives genuine lower and derived-optimality exports
in the repaired generated `Survey.Evacuation.Models.model_line_wireless`, using
two legal admitted worlds and no invalid-target causal extension. See
`verify/line-native-wireless-lower.md`; native upper construction is documented
in `verify/line-native-upper-bridges.md`. These are backend exports of the same
result, not new independently counted lower bounds.

## Source and model

Read the local papers with `pdftotext`:

- Czyzowicz et al., ISAAC 2021, §1.1 and §4, p. 57:13. Unit-speed robots start
  together; the displayed domain is strictly `|x| > 1`; the first-discovery
  remark gives lower bound three. The group has at least two robots.
- Bampas et al., Algorithmica 2019, §2 and Theorem 4.8 at `v=1`. Exactly two
  robots; exits have `|x| ≥ 1`. The paper also studies asymptotic ratios.
- The existing wireless upper witness is attributable to Baeza-Yates–Schott
  (1995), §2.2, and Bampas §4.1/Corollary 4.3. It should not be attributed to
  the contact-only main model of Chrobak et al. (2015).

Physical trajectories have common origin, speed at most one on nonnegative
intervals, and pre-discovery causality between exit instances. All formal
physicality predicates are defined for real exits; the lower proof uses only
its two chosen opposite exits. `WirelessComm` repeats causality rather than
formalizing a separate message protocol. Indexed global trajectories do not
certify anonymous, oblivious or memoryless implementation.

The real measure is a strategy's **claimed uniform deadline multiplier** `T`,
not each exit's computed realized ratio. The lower bound proves every successful
certificate has `T ≥ 3`. Natural-number ceilings are not used: a rounded lower
bound would fail to exclude successful claims such as 2.5.

## Canonical argument

The infimum argument now lives only in
`MobilityMatters/Survey/EvacuationTwoRunLower.lean:TwoRunLower.ratio_ge_three`,
whose interface needs just two actual runs. The original exit-indexed
`EvacuationPairLower.lean:PairLower.pair_ratio_ge_three` delegates to it.
The public `WirelessLower.pair_ratio_ge_three` in
`EvacuationLineWirelessLower.lean` is now a thin line specialization, with the
same signature. The rays extension reuses this shared argument rather than
copying it. The line specialization proves for any positive finite team, any
radius `d > 0`, and successful evacuation of both `+d` and `-d` by time `T*d`:

```
3 ≤ T
```

Let `a` be the infimum of nonnegative own-exit hit times in the two actual
instances. A successful visit supplies nonemptiness; unit speed supplies the
lower bound `a ≥ d`. Assuming `T < 3`, set `ε = d*(3-T)/4`. At `a-ε ≥ 0`
neither instance has discovered its exit, so causality equates positions.
An actual hit before `a+ε` and that same robot's visit in the opposite instance
force travel between opposite endpoints. The speed bounds give
`3*d < T*d + 3*ε`, a contradiction. No attainment of the infimum, external
exit-free execution, or simultaneous-arrival premise is assumed.

Consequences include:

- a common absolute deadline `B` requires `3*d ≤ B`;
- counterexamples exist beyond every distance threshold, with `|x| > 1`;
- even an eventual uniform deadline `T*d+C` requires `T ≥ 3`.

No separate limsup of realized evacuation times is defined or computed.

## Upper witness, feasibility and source exports

`EvacuationLineWirelessUpper.lean` reuses `oppositePos`: rank zero follows its
first robot and all other ranks follow its second. For `k ≥ 2` the rank map is
surjective, which preserves both no-discovery premises in the causality proof.
The construction is one strategy per team, uniform over every legal exit.
Every robot is simultaneously at the exit at `3*|x|`; permanence is **not**
proved (the returning trajectory would subsequently overshoot).

One strategy solves all admitted worlds, while identical physical trajectories
claiming cost two remain admitted in the same type. Consequently the lower bound
is neither vacuous nor imposed by excluding below-bound algorithms.

`EvacuationLineWirelessBridge.lean` exports:

| Endpoint | Scope and role |
|---|---|
| `WirelessBridge.wireless_real_lower` | every positive team; real `RNeeds` |
| `WirelessBridge.czyzowicz_lower` | every team `k ≥ 2`; source export |
| `WirelessBridge.bampas_lower_two` | exactly two robots; export of the same result |
| `WirelessBridge.wireless_optimal` | every team `k ≥ 2`; derived exactness |
| `WirelessBridge.wireless_nonvacuous` | universal solver and admitted smaller costs |

The zero-robot case is excluded. The lower lemma also applies to one robot,
but no ratio-three upper bound or optimality is asserted there.

## Verification

- Targeted one-worker Lean checks passed for all three new library files.
- Printed lower, source-export, exactness and nonvacuity endpoints use only
  `propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`.
- Independent read-only Sol referees approved the unit/radius infimum proofs,
  strict-domain transfer, arbitrary-team cloning, simultaneous evacuation,
  real-cost semantics, source preconditions and one-result accounting.
- `MobilityMatters.lean` imports the new bridge. Its targeted source/import check
  passed using cached dependencies, after rebuilding the changed dispersion
  proof module's cached artifact. This is not a clean transitive build;
  no clean full-library verification is claimed.

## Remaining limitations

No generated-assembler equivalence, randomized expected bound, face-to-face
lower bound, sender/receiver lower bound, crash result or two-speed result
outside the unit-speed specialization follows. The existing history-based
face-to-face factorization is not a certified operational communication model.
Only the wireless causal physical contract is used for the new result.
