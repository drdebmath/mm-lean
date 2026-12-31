# Segment search — formalisation status

Family `segment-search`: five variants, ten obligations, all **STATED ONLY** (the fifth
variant, `two-disk-evacuation`, since the survey batch of 18 Nov 2026).
Generated from the exact survey record copied to
`ownscratch/pinned/data/problems/search-evacuation/segment-search.json`.
Reproduce only this family's files with `python3 scripts/formalize.py --family segment-search`.
The record is fingerprinted: changes require a source review.

**Since 4 Dec 2026 (hub task 88, Lean cd3f1fe3d, and its generator step):** the eight search
rows of the four variants `two-unknown`, `two-known`, `any-unknown`, `any-known` are stated on the
concrete models of `MobilityMatters/Assemble/SegmentSearch/Model.lean` (`modelUnknown`,
`modelKnown`, `modelE`): labelled robots on 1-Lipschitz trajectories from the origin, detection on
the closed segment of two linked robots, cost the attained first detection time over the distance,
a miss failing `Solves`. Upper bounds are `RClaim`s; lower bounds require the team to solve every
target. The two-unknown lower bound is stated on the three circles of Theorem 3.2
(`model_two_unknown_three_circles`), and `two_unknown_lower_of_three_circles` (proved) transfers
it to the unrestricted model. Known-distance models fix `d` before the team is chosen. The two
rows of `two-disk-evacuation` remain abstract obligations over `Model` (hub task 351). No row is
proved: all ten stay STATED ONLY.

## Missing engine semantics before hub task 88 (historical; supplied by `Assemble/SegmentSearch/Model.lean`)

- Domain / plane: SearchDomain has no unbounded plane target domain. Source:
  “robots of unit speed start together at the origin O of the plane”. Its `segment`
  value is the fixed fence `[0, ℓ]` used by patrolling, not segment visibility.
- Goal / segment discovery: SearchGoalKind has no pair-segment detection goal.
  Source: “the target is found at the first time t at which x lies on the closed
  segment joining the positions of two robots at time t; robots learn nothing
  about the target before”. The existing `search` goal requires robot contact.
- Axis distance / unknown (`two-unknown`, `any-unknown`): absent from SEARCH_AXES
  and Compose.Parts. Source: “The trajectories do not depend on d; the ratio is
  the supremum over all targets x ≠ O of T(x)/‖x‖.” In particular d may tend to zero;
  the existing line/ray distance-at-least-one model cannot replace this.
- Axis distance / known (`two-known`, `any-known`): absent from SEARCH_AXES and
  Compose.Parts. Source: “The robots know d (not the direction of the target);
  the trajectories may depend on d, and the ratio is the supremum over targets
  with ‖x‖ = d of T(x)/d.”

Done by hub task 88 with a dedicated real-time module instead of the search engine's axes: the
family is not registered in `generate_models.py`'s FAMILIES (no Goal.lean or Models.lean); the
claims files import `Assemble/SegmentSearch/Model.lean` directly. No proof is claimed.

## Source second pass

Read Kranakis2026Segment.pdf: Theorem 2.1 (p. 3), Theorem 3.1 (spiral formula
and the positive minimizer equation), Theorem 3.2 (three-circle lower bound),
Theorem 4.1 and Lemma 4.5 (k ≥ 3, including known distance).
Read Dobrev2020Shoreline.pdf: Theorem 1 (three robots, ratio 2) and Theorem 3
(two robots, ratio 1 + √3 + π/6). This is a statement cross-check, not independent
acceptance of a concrete model. No statement has been weakened to a decimal.
The spiral result assumes exact origin-start spirals with infinitely many turns
near zero. The two open questions remain prose in the pinned record; tightness
summaries duplicate the upper/lower rows, so add no separate obligations here.

| Obligation | Status | Source |
|---|---|---|
| `obligation_Kranakis2026Segment_any_known_0` | PROVED (`segment_search.obligation_Kranakis2026Segment_any_known_0_discharged`) — hub task 6820, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Kranakis2026Segment |
| `obligation_lb_Kranakis2026Segment_any_known_0` | PROVED (`segment_search.obligation_lb_Kranakis2026Segment_any_known_0_discharged`) — hub task 6821, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY; proof submitted 23 Dec 2026 (hub task 6821: `segment_search.obligation_lb_Kranakis2026Segment_any_known_0_discharged`, MobilityMatters/Survey/SegmentSearch/Rows/AnyLower.lean; independent automated review ok; coordinator acceptance pending) | Kranakis2026Segment |
| `obligation_Kranakis2026Segment_any_unknown_0` | PROVED (`segment_search.obligation_Kranakis2026Segment_any_unknown_0_discharged`) — hub task 6820, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Kranakis2026Segment |
| `obligation_lb_Kranakis2026Segment_any_unknown_0` | PROVED (`segment_search.obligation_lb_Kranakis2026Segment_any_unknown_0_discharged`) — hub task 6821, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY; proof submitted 23 Dec 2026 (hub task 6821: `segment_search.obligation_lb_Kranakis2026Segment_any_unknown_0_discharged`, MobilityMatters/Survey/SegmentSearch/Rows/AnyLower.lean; independent automated review ok; coordinator acceptance pending) | Kranakis2026Segment |
| `obligation_Kranakis2026Segment_two_known_0` | PROVED (`segment_search.obligation_Kranakis2026Segment_two_known_0_discharged`) — hub task 6822, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY; proof submitted 23 Dec 2026 (hub task 6822: `segment_search.obligation_Kranakis2026Segment_two_known_0_discharged`, MobilityMatters/Survey/SegmentSearch/Rows/TwoKnownUpper.lean; independent automated review ok; coordinator acceptance pending) | Kranakis2026Segment |
| `obligation_lb_Kranakis2026Segment_two_known_0` | PROVED (`segment_search.obligation_lb_Kranakis2026Segment_two_known_0_discharged`) — hub task 6838, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY; proof submitted 24 Dec 2026 (hub task 6838: `segment_search.obligation_lb_Kranakis2026Segment_two_known_0_discharged`, MobilityMatters/Survey/SegmentSearch/Rows/TwoLowerUnconditional.lean; independent automated review ok; coordinator acceptance pending) | Kranakis2026Segment |
| `obligation_Kranakis2026Segment_two_unknown_0` | PROVED (`segment_search.obligation_Kranakis2026Segment_two_unknown_0_discharged`) — hub task 6823, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Kranakis2026Segment |
| `obligation_lb_Kranakis2026Segment_two_unknown_0` | PROVED (`segment_search.obligation_lb_Kranakis2026Segment_two_unknown_0_discharged`) — hub task 6838, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY; proof submitted 24 Dec 2026 (hub task 6838: `segment_search.obligation_lb_Kranakis2026Segment_two_unknown_0_discharged`, MobilityMatters/Survey/SegmentSearch/Rows/TwoLowerUnconditional.lean; independent automated review ok; coordinator acceptance pending) | Kranakis2026Segment |
| `obligation_Kranakis2026Disk_two_disk_evacuation_0` | PROVED (`segment_search.obligation_Kranakis2026Disk_two_disk_evacuation_0_discharged`) — hub tasks 2976 and 2992, accepted 7 Dec 2026, booked 22 Dec 2026; the upper bound only, that the worst case is exact is not formalised. Earlier: STATED ONLY (bound to `modelEvac`, `_at_model`, hub task 351) | Kranakis2026Disk |
| `obligation_lb_Kranakis2026Segment_two_disk_evacuation_0` | PROVED (`segment_search.obligation_lb_Kranakis2026Segment_two_disk_evacuation_0_discharged`) — hub task 7360, accepted 27 Dec 2026 (user session, 27 Dec 2026: finish more tasks on pipeline). Earlier: STATED ONLY (bound to `modelEvac`; `evac_lb_row_of_known_needs` proves it CONDITIONAL on the known-distance row at d = 1, hub task 88 row 6) | Kranakis2026Segment (the survey's observation) |

## Generated statements

- `obligation_Kranakis2026Segment_any_known_0`: `∀ k : ℕ, 3 ≤ k → RClaim M (Bound.exact k) Bound.finite Bound.finite (RBound.atMost (1 / Real.cos (Real.pi / (k : ℝ))))`
- `obligation_lb_Kranakis2026Segment_any_known_0`: `∀ alg : M.Algo, 3 ≤ M.agents alg → (∀ w, M.admits alg w → M.Solves alg w) → ∀ ε : ℝ, 0 < ε → ∃ w, M.admits alg w ∧ 1 / Real.cos (Real.pi / (M.agents alg : ℝ)) - ε ≤ M.cost alg w`
- `obligation_Kranakis2026Segment_any_unknown_0`: `∀ k : ℕ, 3 ≤ k → RClaim M (Bound.exact k) Bound.finite Bound.finite (RBound.atMost (1 / Real.cos (Real.pi / (k : ℝ))))`
- `obligation_lb_Kranakis2026Segment_any_unknown_0`: `∀ alg : M.Algo, 3 ≤ M.agents alg → (∀ w, M.admits alg w → M.Solves alg w) → ∀ ε : ℝ, 0 < ε → ∃ w, M.admits alg w ∧ 1 / Real.cos (Real.pi / (M.agents alg : ℝ)) - ε ≤ M.cost alg w`
- `obligation_Kranakis2026Segment_two_known_0`: `RClaim M (Bound.exact 2) Bound.finite Bound.finite (RBound.atMost (1 + Real.sqrt 3 + Real.pi / 6))`
- `obligation_lb_Kranakis2026Segment_two_known_0`: `∀ alg : M.Algo, M.agents alg = 2 → (∀ w, M.admits alg w → M.Solves alg w) → ∀ ε : ℝ, 0 < ε → ∃ w, M.admits alg w ∧ 1 + Real.sqrt 3 + Real.pi / 6 - ε ≤ M.cost alg w`
- `obligation_Kranakis2026Segment_two_unknown_0`: `∃ l : ℝ, 0 < l ∧ Real.pi * l * (1 + l ^ 2) = 1 ∧ RClaim M (Bound.exact 2) Bound.finite Bound.finite (RBound.atMost (Real.exp (Real.pi * l) * Real.sqrt (1 + l ^ 2) / l))`
- `obligation_lb_Kranakis2026Segment_two_unknown_0`: `∀ alg : M.Algo, M.agents alg = 2 → (∀ w, M.admits alg w → M.Solves alg w) → ∀ ε : ℝ, 0 < ε → ∃ w, M.admits alg w ∧ Real.sqrt 3 + Real.pi / 6 + Real.sqrt 17 / 4 - ε ≤ M.cost alg w`
- `obligation_Kranakis2026Disk_two_disk_evacuation_0`: `RClaim M (Bound.exact 2) Bound.finite Bound.finite (RBound.atMost (2 * Real.sqrt 3 + Real.pi / 3))`
- `obligation_lb_Kranakis2026Segment_two_disk_evacuation_0`: `∀ alg : M.Algo, M.agents alg = 2 → (∀ w, M.admits alg w → M.Solves alg w) → ∀ ε : ℝ, 0 < ε → ∃ w, M.admits alg w ∧ 1 + Real.sqrt 3 + Real.pi / 6 - ε ≤ M.cost alg w`

## Review note (14 Nov 2026, independent review, hub task 24)

- The two known-distance lower bounds (`obligation_lb_Kranakis2026Segment_two_known_0`,
  `obligation_lb_Kranakis2026Segment_any_known_0`) are generated existential in the distance
  (some admitted witness); the paper proves them for every distance `d`. When a model exists,
  regenerate them per distance.
- The lower-bound rows are written inline (for every ε > 0 an admitted witness of cost at least
  the bound minus ε); this shape differs from `RNeeds`, used by the sibling search families.

## Survey batch of 18 Nov 2026: disk evacuation (coordinator step 2b)

The survey adds the axis `task` (`evacuation`, level 0; `search`, level 1; the four earlier
variants record `search`) and the variant `two-disk-evacuation` ([Kranakis2026Disk], arXiv v1):
two robots, exit on the unit circle, both must reach it.  Reviewed rows in `emit_segment_problem`
(fingerprint re-pinned): the upper bound `RClaim M (exact 2) … (atMost (2√3 + π/3))` (Theorem 2.2,
exact worst case of Algorithm 1) and the lower bound `1 + √3 + π/6` for every two-robot
algorithm, the survey's observation that an evacuation algorithm has seen the exit before both
robots reach it, so the known-distance search bound of [Kranakis2026Segment] at `d = 1` applies.
Theorem 3.4 of [Kranakis2026Disk] (optimality among descending horizontal full-slice sweeps) is a
bound for a class of algorithms and is not stated; the two open questions stay prose.  No model
(as for the other four variants); the engine gaps listed above now include the evacuation task
under segment visibility.

## Audit of hub task 313 (23 Nov 2026; contract approved 23 Nov 2026)

Four search variants (any-known, any-unknown, two-known, two-unknown): eight abstract numerical
statements (result and lower bound per variant), all STATED ONLY over the abstract Model; no
generated model exists, so no proof task. Concrete detection/cost semantics, segment visibility
(cyclic for the polygon uppers, all pairs for the lowers) and distance knowledge await planned task
#88. Both known lower bounds need every specified radius d over the d-circle with explicit miss
semantics; the two-unknown lower states only the unrestricted corollary of the three-circle theorem
([Kranakis2026Segment] Thm 3.2 on E = S_1/8 ∪ S_1/4 ∪ S_1 with E-informed paths); the restatements
are deferred to #88 (coordinator note there). Three tight summaries (any-known, any-unknown,
two-known: sec(π/k), sec(π/k), 1+√3+π/6), one gap (two-unknown: ≈3.2864 vs ≈8.9285) and two open
questions remain prose, judged FAITHFUL to [Kranakis2026Segment]. The content hashes and `time`
keys are record identifiers; their source is [Kranakis2026Segment]. Sanity facts (some schedule
detects a target on an admitted instance, not every schedule does) are argued only, with no model to
check them in. The variant assumption tags alone imply neither sanity fact (a constant-True or
constant-False goal on a singleton model with the same tags).
