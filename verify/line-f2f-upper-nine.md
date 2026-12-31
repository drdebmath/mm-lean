# Face-to-face line evacuation: upper bound nine

## Status and counting

Two source upper-bound rows are discharged using **one task adapter** for the
existing doubling proof. No new doubling analysis, research algorithm, lower
bound, or optimality result is claimed.

Library file: `MobilityMatters/Survey/EvacuationLineF2FUpper.lean`.
Namespace: `MobilityMatters.Survey.EvacuationLine.DoublingAdapter`.
The original endpoints use the hand-written `Survey.EvacuationLine.model_line_f2f k`.
There are now additional full-world exports over the generated
`Survey.Evacuation.Models.model_line_f2f`, for every fixed k ≥ 2, after repairing
its competitive deadline units. See `verify/line-native-upper-bridges.md`.
These are the same upper rows and algorithm, not new independent results.

## Contract and implementation

For each fixed permitted team, one exit-independent trajectory family is chosen
before the exit. All robots start together at zero, share the initial direction
and clock, and follow `Survey.LinearSearch.doublingPos`. They need no messages,
identifiers, or knowledge of team size. The proof reuses `doublingPos_zero`,
`doublingPos_speed` and `doubling_reaches`; it does not reprove their analysis.

For every real exit `x` satisfying `1 ≤ |x|`:

```
∃ t, 0 ≤ t ∧ t ≤ 9 * |x| ∧ ∀ i, position x i t = x
```

Thus all robots simultaneously occupy the exit at one witness time, stronger
than the model's separate-visit goal. The trajectories continue afterward:
permanent stopping and a first-hit-clamped implementation are not formalized.
The source task's simultaneous-occupancy event is nevertheless proved.

`FaceToFaceComm` is satisfied by an explicit function that ignores both supplied
histories. Although that predicate is not a certified operational communication
model for arbitrary algorithms, this witness genuinely needs no communication
and does not exploit its history-factorisation weakness.

The real cost is the declared uniform multiplier `T=9`. Successful arrivals
are proved separately, not inferred from this declaration. Exact declared cost
does not establish a lower bound or optimality. Non-time model measures certify
no bounded-memory, anonymity, or oblivious-robot implementation.

## Source reading

Inspected with `pdftotext`:

- `Chrobak2015GroupSearch.pdf`, §§1.1–2.2, pp. 166–168: common origin,
  contact-only communication, simultaneous occupancy, minimum distance `d ≥ 1`,
  and independent doubling as a nine-bound construction. Its positive integer
  distance premise is covered by the proved real-distance extension `d ≥ 1`.
- `BaezaYates1995Parallel.pdf`, §2.2, pp. 144–146: two robots achieve the numerical
  conclusion `9D/V` by a different slowdown-and-fetch protocol. The new witness
  proves the existential numerical conclusion on the normalized `|x| ≥ 1`
  variant; it does **not** transcribe that protocol or its distance analysis.
  BY's stronger scale-free statement for every `D>0` is not formalized here.
- Survey JSON:
  `../MobilityMatters/data/problems/search-evacuation/evacuation.json`,
  `/variants/19/results/0` and `/variants/19/results/1`.

The survey/paper wording “wait half the time (equivalently speed 1/3)” is not
an equivalence and is not encoded by this construction. The sources permit
pre-agreed directions and synchronized motion; no asynchronous activation or
self-inconsistent changing-frame theorem is claimed.

The lower distance scale is essential to this fixed first excursion. It is not
valid to delete it: for small negative exits the initial wrong-way excursion
prevents a pure ratio-nine guarantee. This file does not formalize the source's
orientation-independent stop-and-wait variant either.

## Endpoints

| Theorem | Scope and role |
|---|---|
| `synchronizedPos_reaches` | shared simultaneous-arrival witness time |
| `line_f2f_exact_nine` | positive teams; exact **declared** real cost and success |
| `line_f2f_atMost_nine` | positive teams; real upper-bound contract |
| `obligation_BaezaYates1995Parallel_line_f2f_0` | exactly two robots; numerical source export |
| `obligation_Chrobak2015GroupSearch_line_f2f_1` | every fixed `k ≥ 2`; source export |
| `synchronized_uniform_solver` | one solver for every admitted exit, for each source team |

The two source rows have identical upper-bound shapes but different recorded
team scopes. They share one adapter contract. Their lower-bound and exact
optimality rows remain unchanged.

## Verification

- Targeted one-worker Lean checks passed; printed endpoint axioms are
  `propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`.
- Two independent read-only Sol referees approved the integrated numerical
  conclusions, team scopes, simultaneous arrival, minimum-distance qualification,
  communication independence, and proof-reuse accounting. They did not run Lean.
- The root imports this adapter. Cached import checking is distinct from a clean
  transitive build; no clean full-library verification is claimed.

The former absolute-deadline blocker is now repaired for equal-speed all-robot
line evacuation, with task-local distance scaling and unchanged algorithm/cost.
`EvacuationLineNative/F2F.lean` proves both native source exports and the full
exact-k upper family. No native lower bound, generic communication equivalence,
permanent stopping or all-D>0 extension is inferred.
