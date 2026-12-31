# Patrolling rows

Session date: 11 Nov 2026. Family `patrolling`. Generated statements:
`MobilityMatters/Formalization/Claims.lean`, namespace `patrolling`.
Model: `MobilityMatters/Survey/Patrolling/Models.lean` (`assemble` in
`MobilityMatters/Assemble/Search.lean`, read only).

## Model

`model_circle` is the closed fence, one-way, distinct positive speeds, no faults.
A world is a well-formed `SearchInstance`. An algorithm is an admissible
`SearchStrategy`. `Solves` is one-way motion plus `Idle` at the strategy's
`fenceBound(len, team, speeds)`. `cost` is that same bound (the expectation of a
constant). `RNeedsAt` is therefore an inequality on `fenceBound` for every solver,
read with `RNeedsAt.of_attained` on the same world: the parameter tuple is
`(len, team, speeds)`, and the cost depends only on that tuple.

`Claim … Bound.finite` asks only for one admissible algorithm that admits some
world and patrols every world it admits. The survey's ratios are not in those
statements. Discharging one is `PROVED (WEAKENED)`.

## What is being proved

1. `obligation_lb_Czyzowicz2011Patrolling_circle_0` on `model_circle`, exactly
   `L / Σ_{i < k} v_i` (Czyzowicz–Gąsieniec–Kosowski–Martin, Proposition 2, scaled
   from the unit circle). In a window of length `T` each one-way robot of speed
   `v_i` covers an arc of length at most `v_i T`.
2. A solver in the same model: one robot circles at speed `v_0`, idle time
   `L / v_0`. This is what makes the lower bound non-vacuous, and it discharges
   the circle `Claim … Bound.finite` rows (and the two-way circle rows, since
   staying on the circle is two-way motion).
3. Exact matching uppers are **not generated**. No `RClaimAt` states idle time
   `L / Σ v_i` (equal speeds, equally spaced, one direction) or `2L / Σ v_i`
   (segment partition). No optimality proposition is generated.

## Defective statements

* `obligation_Czyzowicz2017Patrolmen_graph_faulty_0`. The generated `Claim` is
  about `model_graph_faulty`: equal unit speed, and `fenceBound` depends only on
  `(len, team, speeds)`. `DomainOk .graph` is any point set. For any claimed
  idle time the adversary picks two points farther apart than that time allows,
  so the finite claim is false for a model-shape reason. Not booked as a
  refutation. Generator fix: connected metric graphs with edge lengths, and an
  idle-time bound that sees the domain. (`CPT(G)` and `|E|` are already
  unstated for this reason.)
* Exact circle and segment uppers. Generator fix: `RClaimAt` with
  `f w = L / Σ_{i<k} v_i` for the one-way circle at equal speeds (robots equally
  spaced, same direction), and `f w = 2L / Σ_{i<k} v_i` for the segment
  partition (robot `i` zigzags on a piece of length proportional to `v_i`).

## Files

* `MobilityMatters/Survey/Patrolling/Circle.lean` — geometry, cyclic solver,
  weakened circle and two-way claims. Builds (`lake build
  MobilityMatters.Survey.Patrolling.Circle`, exit 0).
* `MobilityMatters/Survey/Patrolling/CircleLower.lean` — the exact lower bound.
  **Done (11 Nov 2026, Claude lane)**: `obligation_lb_Czyzowicz2011Patrolling_circle_0`
  proved exactly as generated (axioms propext, Classical.choice, Quot.sound). Proof by
  counting, not arc length: `N` equally spaced points are pairwise `2ρ sin(π/N)` apart; a
  robot of speed `v` visits at most `1 + vT/c` of them in a window of length `T`
  (`visits_card`); so `N c ≤ k c + T Σv` (`grid_count`), and `N c → L`
  (`circle_counting`, `idle_lower`). Also: `cyclic_cost_eq` (the one-robot cyclic
  solver attains the bound exactly, so the row is not vacuous and tight at `k = 1`),
  `lb_circle_two_way` (same bound on `model_circle_two_way`, not a generated row).
* `MobilityMatters/Survey/Patrolling/CircleCyclic.lean` — `k` equally spaced robots
  (idle `L/(kv)`, both halves on trajectories) and the common-start diagnostic.
* `MobilityMatters/Survey/Patrolling/SegmentSweep.lean` — one-robot sweep solver for
  `model_segment` and the five segment `Claim … Bound.finite` rows.

## Build

`Circle.lean` builds (olean 11 Nov 12:24). `LEAN_NUM_THREADS=2 lake build
MobilityMatters.Survey.Patrolling.CircleLower` exit 0 (11 Nov 2026).

## Model finding (11 Nov 2026): the common start

`Admissible` asks `γ w r i 0 = w.start` for every robot. In
[Czyzowicz2011Patrolling, Def. 1–2] a traversal algorithm is any tuple of trajectories,
starting positions included, and the idle time quantifies every window `[K, K+T]`,
`K ≥ 0`. With a common start, `k ≥ 4` robots of equal speed `v` cannot reach the
antipode of the start in `[0, L/(kv)]` (chord `L/π > L/k`), so the cyclic idle time
`L/(kv)` and the partition idle time are not attainable in the generated models.
Proved: `CircleCyclic.startup_lower`, `CircleCyclic.startup_gap_equal_speeds`. The lower
bound is unaffected (its proof never reads the start).

## State at the end of the 11 Nov 2026 Claude lane

Proved (all builds exit 0; axioms propext, Classical.choice, Quot.sound; no sorry):

| file | theorems |
|---|---|
| `Circle.lean` (Grok lane) | `obligation_Czyzowicz2011Patrolling_circle_0`, `obligation_Dumitrescu2014Fence_circle_1`, `obligation_Kawamura2020Simple_circle_2`, `obligation_Haeupler2019Optimal_circle_3`, `obligation_Czyzowicz2011Patrolling_circle_two_way_0`, `obligation_Dumitrescu2014Fence_circle_two_way_1` (all `Claim … Bound.finite`, WEAKENED) |
| `CircleLower.lean` | `obligation_lb_Czyzowicz2011Patrolling_circle_0` (**exact**), `cyclic_cost_eq` (tight at `k = 1`), `lb_circle_two_way` (not a row), core lemmas `card_mul_le_of_separated`, `visits_card`, `grid_count`, `gridPoint_sep`, `circle_counting`, `idle_lower` |
| `CircleCyclic.lean` | `cyclicK_idle` (k equally spaced robots, idle `L/(kv)`), `cyclic_equal_speeds_optimal` (both halves, on trajectories), `startup_lower`, `startup_gap_equal_speeds` (diagnostic for the common start) |
| `SegmentSweep.lean` | one-robot tent-wave sweep of `[0, L]`, idle `2L/v₀`; `obligation_Czyzowicz2011Patrolling_segment_0`, `obligation_Kawamura2015Fence_segment_1`, `obligation_Dumitrescu2014Fence_segment_2`, `obligation_Kawamura2020Simple_segment_3`, `obligation_Haeupler2019Optimal_segment_4` (WEAKENED) |

Booked in `verify/survey/patrolling.md` (section *Rows booked 11 Nov 2026*): 1 PROVED,
11 PROVED (WEAKENED); `graph_faulty_0` stays STATED ONLY (model shape). Generator fixes
G-P1 (start positions), G-P2 (emit the `RClaimAt` uppers and optimality), G-P3 (metric
graphs) are written there.

Import lines to add to `MobilityMatters.lean` (not edited here):

```lean
import MobilityMatters.Survey.Patrolling.Circle
import MobilityMatters.Survey.Patrolling.CircleLower
import MobilityMatters.Survey.Patrolling.CircleCyclic
import MobilityMatters.Survey.Patrolling.SegmentSweep
```

Next steps, if the generator lands G-P1/G-P2: the circle equal-speed `RClaimAt` is
`cyclicK_idle` plus the admissibility boilerplate of `Circle.lean`; the segment partition
`RClaimAt` needs `k` pieces proportional to `v_i` (the hand-written `partitionTraj` of
`Survey/Patrolling.lean` is the motion; it has to be embedded in `segmentPlane`).

## Fix queue, 11 Nov 2026 (G-P1, G-P2; G-P3 left open)

**G-P1.** `Assemble/Search.lean` gains `PatrolAdmissible` (as `Admissible`, but the start conjunct
is `alg.γ w r i 0 ∈ w.fence`), `Admissible.patrol`, `start_mem_fence_of_fenceDomain` and
`assemblePatrol` (as `assemble`, with `PatrolAdmissible` algorithms). `Admissible` and `assemble`
are byte-for-byte unchanged, so no other search family is touched; a match-based encoding inside
`Admissible` was tried in isolation and breaks `rfl`/`simp`/`rw` on the non-patrolling form, so it
was not used. `generate_models.py`: the patrolling family has `"model": "assemblePatrol"`.

**G-P2.** `formalize.py`, reviewed table `REAL_PARAM_VARIANTS`:
* circle, result 0 ([Czyzowicz2011Patrolling, Thm 2], every `k ≥ 1`): override to `L/S` on the
  domain of equal speeds (`domain_lean`), the team quantified (`team_always`, `1 ≤ k`);
* segment (new entry, fingerprint `9cea966316af6075`): result 0 ([Czyzowicz2011Patrolling,
  Prop. 1], every `k ≥ 1`): `2L/S`; lower 1 ([Haeupler2019Optimal, Thm 2.1]): `L/H`,
  `H = Σ v_i/(1+v_i/v_max)`; results 1–4 and lower 0 in `not_stated` with reasons; the optimality
  record (`tight`) yields its lower half only.
* new reviewed-entry options in `real_param_bound`: `team_always`, `domain_lean`.
* the survey's data has drifted (new family `segment-search`, edits elsewhere); the generators were
  run against the data repository's HEAD (`git archive HEAD data`, a scratch copy) through a
  wrapper that sets `formalize.ATLAS` / `generate_models.DATA`. Against that copy the committed
  `Claims.lean` and models regenerate byte-for-byte before the change; after it, only the
  patrolling rows of `Claims.lean` and the four model lines change.

**Rows.** `CircleCyclic.obligation_Czyzowicz2011Patrolling_circle_0` (k robots equally spaced at the
team's slowest speed, `cyclicKStrategy`) and `SegmentPartition.obligation_Czyzowicz2011Patrolling_segment_0`
(the partition, via the hand-written `partitionTraj` on a rescaled `SegmentWorld`) prove the
restated rows exactly. New rows `lb_Haeupler2019Optimal_segment_1` and `optimal_time_segment` are
STATED ONLY. `startup_lower` / `startup_gap_equal_speeds` are now stated for common-start strategies.

New file: `MobilityMatters/Survey/Patrolling/SegmentPartition.lean` (import line to add:
`import MobilityMatters.Survey.Patrolling.SegmentPartition`).

**G-P3** is not small (metric graph domain, `CPT` and `|E|` as real parameters in the Framework,
the `f + 1` crash semantics); the precise scope is in the tracker.

**Same fix-queue session, other families (11 Nov 2026).** Evacuation rows 29 and 98 are emitted one
weight at a time (reviewed `per_value` of `REAL_PARAM_VARIANTS`) and proved
(`WeightedLower.Georgiou2023WeightedLine_line_weighted_wireless_0`,
`WeightedLower.optimal_time_line_weighted_wireless`; the negations now concern `legacy_…`
statements). Row 75 (`line-crash` upper) is restated as `∀ k, k = 3 → RClaim … (Bound.exact k)
(atMost 7.438)` (`SECTOR_TEAM_UPPER_TABLE`; the earlier `4 + 2√2` was the asymptotic ratio picked up
from the note). Linear-search `lb_Kupavskii2018Lower_line_byzantine_0` is restated per team
(`LOWER_TEAM_TABLE`, `RNeedsAt … (team = 3) (522/100)`). Not fixed: evacuation row 76
(`lb_Kupavskii2018Lower_line_crash_0`, `RNeeds 5.232` over every team) needs the same
`LOWER_TEAM_TABLE` entry.
