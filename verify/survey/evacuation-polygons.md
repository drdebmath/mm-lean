# Evacuation: the square, the equilateral triangle, and an arbitrary bounded convex
domain

**5 November 2026 (read this first):** the obligations are now stated over the
**generated** models `Survey/Evacuation/Models.lean` (assembler `Assemble/Search.lean`),
not over the hand-written models of this file. The survey now has 9 polygon variants;
the rows of the five not listed below (`triangle-centroid-two-wireless`,
`triangle-many-wireless`, `triangle-boundary-many-wireless`, `square-many-wireless`,
`square-boundary-two-wireless`) are in `verify/survey/evacuation-tracker.md`. Proved there over the generated models: the lower bounds `1 + √3/3`
(any number of wireless robots, triangle) and `3√2/2` (square), and weakened discharges by
the polygon tours. Defects found: the start of `triangle`/`square` is not pinned to the
centroid, the triangle-boundary domain admits triangles of every size, and the ℕ bounds
of `triangle-many-wireless` and `square-many-wireless` are false. The rows below keep
their status (STATED ONLY).

Lean file: `MobilityMatters/Survey/EvacuationPolygons.lean`
(namespace `MobilityMatters.Survey.EvacuationPolygons`).

The survey's family `evacuation` has 28 variants; this file covers the four whose
**domain** axis has the value `square` or `triangle`, plus the general value `any` of
that axis (an unspecified bounded convex domain), of which the two polygons are
instances.  The variants of the other domains (disk, line, rays) are elsewhere: the
disk in `Survey/EvacuationDisk.lean`, the line in `Survey/EvacuationLine.lean`.

## The models

| variant | model | assumptions | notes |
|---|---|---|---|
| `triangle-two-f2f` | `model_triangle_two_f2f` | `Claims.evacuation.assumptions_triangle_two_f2f` | the robots start at the centroid of the unit equilateral triangle and meet to talk |
| `square-two-f2f` | `model_square_two_f2f` | `Claims.evacuation.assumptions_square_two_f2f` | the robots start at the centre of the unit square and meet to talk |
| `triangle-two-wireless` | `model_triangle_two_wireless` | `Claims.evacuation.assumptions_triangle_two_wireless` | the robots start at a point of the boundary that **the algorithm chooses** |
| `triangle-many-f2f` | `model_triangle_many_f2f (k : ℕ)` | `Claims.evacuation.assumptions_triangle_many_f2f` | the axis value `robots = any` is the family over `k ≥ 1`; the team of an instance is `k` |
| (no survey variant) | `model_any_domain D s k` | `[("domain","any"), ("faults","none"), ("speeds","equal")]` | the general domain of the axis: a bounded convex domain, an interior start, an exit on the frontier |

The models use the domain layer of the survey (`MobilityMatters.Search`):
`unitSquare`, `unitTriangle`, `SquareExit`, `TriangleExit`, `AnyDomainExit`,
`SpeedBounded` (with `speeds = equal`, i.e. every robot moves at unit speed), and the
causal reading of a strategy (`MobilityMatters.Specs.Causal`) for the face-to-face and
the wireless communication models.

The **time** measure of a model is the ceiling of the worst-case time the strategy
claims (`Nat.ceil alg.T`), the **agents** measure is `k`, the **colours** measure is
`0` (the robots of these variants are not coloured) and the **memory** measure is `0`
(the survey records no memory bound for these variants).  The models also set the
**real** measure `cost` of the Framework to the evacuation time the strategy claims
(`cost alg _ := alg.T`): the evacuation time of the survey is a real number and not a
number of rounds, so the obligations of this family are stated on it
(`RClaim`, `RNeeds`).

## The obligations of the survey

### How a status is decided

Every status below is re-derived from the **current** Lean files
(`MobilityMatters/Survey/EvacuationPolygons.lean` and the generated
`MobilityMatters/Formalization/Claims.lean`):

* **PROVED** — a theorem of `EvacuationPolygons.lean` has the type
  `Claims.evacuation.obligation_<…> (model_<variant> …) rfl`, and the generated
  statement **carries** the survey's bound.
* **PROVED (WEAKENED)** — as above, but the generated statement leaves the measure
  **unconstrained** ("could not be read off automatically, so this obligation leaves
  that measure unconstrained"); the theorem then discharges a statement that says less
  than the survey's bound.
* **STATED ONLY** — the obligation is not discharged; the survey's claim is written down
  in the Lean file as a `stmt_…` proposition (or as a characterisation `…_iff` that
  says the generated obligation is *equivalent* to the survey's statement), with the
  reason it is not discharged in the docstring.
* **PENDING model** — the obligation is in `Claims.lean`, but the Lean file has neither
  a theorem for it nor a `stmt_…` proposition: it has still to be brought into the model
  of its variant.

The third column is the **generated statement**, as it stands in `Claims.lean`.

| # | obligation in `Claims.evacuation` | variant | survey's bound | the generated statement | status | Lean name |
|---|---|---|---|---|---|---|
| 1 | `obligation_Chuangpishit2020Triangles_triangle_two_f2f_0` | `triangle-two-f2f` | `T ≤ 2.3367` | `RClaim … (RBound.atMost 2.3367)` | **PROVED (`RowsTriangleTwoF2f.obligation_Chuangpishit2020Triangles_triangle_two_f2f_0`) — hub task 439, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** | `stmt_triangle_two_f2f_upper`; the characterisation `obligation_Chuangpishit2020Triangles_triangle_two_f2f_0_iff` |
| 2 | `obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0` | `triangle-two-f2f` | `T ≥ 1 + 2/√3` | `RNeeds (1 + 2/√3)` | **PROVED — 10 Nov 2026** | `TriangleTwoLower.Chuangpishit2020Triangles_triangle_two_f2f_lower` (`Survey/EvacuationRows/TriangleTheorem32.lean`), from `triangle_boundary_lower` (Theorem 3.2 of [Chuangpishit2020Triangles], exact bound) over the generated `model_triangle_two_f2f`, with the communication condition of 10 Nov (channel and discovery in the same run). The source's Lemmas 3.2–3.6 needed repairs (`proof/triangle-lemma33-repair.md`, `proof/triangle-theorem32-design.md` §4.12). Non-vacuity: `triangle_two_tour`, `triangle_two_smaller_cost`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: `stmt_triangle_two_f2f_lower`; the characterisation `obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0_iff` |
| 3 | `obligation_Chuangpishit2020Triangles_square_two_f2f_0` | `square-two-f2f` | `T ≤ 3.4645` | `RClaim … (RBound.atMost 3.4645)` | **PROVED (`RowsSquareTwoF2f.obligation_Chuangpishit2020Triangles_square_two_f2f_0`) — hub task 438, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY** — proof submitted 21 Nov 2026 (hub task 438: `RowsSquareTwoF2f.obligation_Chuangpishit2020Triangles_square_two_f2f_0`, `MobilityMatters/Survey/Evacuation/Rows/SquareTwoF2f.lean`; independent automated review ok; coordinator acceptance pending) | `stmt_square_two_f2f_upper`; the characterisation `obligation_Chuangpishit2020Triangles_square_two_f2f_0_iff` |
| 4 | `obligation_lb_Chuangpishit2020Triangles_square_two_f2f_0` | `square-two-f2f` | `T ≥ 3.118` | `RNeeds 3.118` | **PROVED** — 6 Nov 2026 | `EvacuationRows.FaceToFaceLower.Chuangpishit2020Triangles_square_two_f2f_lower`; solver `square_f2f_tour`, smaller cost `f2f_smaller_cost_admitted`. |
| 5 | `obligation_Czyzowicz2015Wireless_triangle_two_wireless_0` | `triangle-two-wireless` | `T ≤ 3/2 + y` | `RClaimAt … (a = b = c = 1) (3/2 + y)` | PROVED — hub task 389: over the non-obtuse triangles, at the sides `1, 1, 1`. Before: PROVED on the unit-triangle domain, 11 Nov 2026 | `EvacuationRows.TriangleBoundarySplit.obligation_Czyzowicz2015Wireless_triangle_two_wireless_0` |
| 6 | `obligation_Georgiou2026Triangle_triangle_two_wireless_1` | `triangle-two-wireless` | `T ≤ (a+b+c)/2` | `RClaimAt … (startSplitOffset = 0) ((a+b+c)/2)` | PROVED (`TriangleGeneralUpper.obligation_Georgiou2026Triangle_triangle_two_wireless_1_at_model`) — hub task 7977, accepted 30 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — hub task 389: every non-obtuse triangle; the equilateral special case (`a = b = c = 1`) is PROVED. Before: PROVED on the unit triangle only; proof submitted 30 Dec 2026 (hub task 7977: `EvacuationRows.TriangleGeneralUpper.obligation_Georgiou2026Triangle_triangle_two_wireless_1_at_model`, MobilityMatters/Survey/EvacuationRows/TriangleGeneralUpper.lean; independent automated review ok; coordinator acceptance pending) | special case: `EvacuationRows.TriangleEquilateral.obligation_Georgiou2026Triangle_triangle_two_wireless_1_equilateral` |
| 7 | `open_triangle_two_wireless_evacuation_0` | `triangle-two-wireless` | face-to-face evacuation of general triangles; wireless evacuation of obtuse triangles | `True` (the question does not name a measure the model can state) | **PENDING model** | — |
| 8 | `obligation_Chuangpishit2020Triangles_triangle_many_f2f_0` | `triangle-many-f2f` | `T ≤ √3 + 3/k` | `∀ k ≥ 2, RClaim … (RBound.atMost (√3 + 3/k))` | **PROVED** — 6 Nov 2026 | `EvacuationRows.Split.Chuangpishit2020Triangles_triangle_many_f2f_0`, all `k ≥ 2`. |
| 9 | `obligation_lb_Chuangpishit2020Triangles_triangle_many_f2f_0` | `triangle-many-f2f` | `T ≥ √3` | `RNeeds √3` | **PROVED** — 6 Nov 2026 | `EvacuationRows.FaceToFaceLower.Chuangpishit2020Triangles_triangle_many_f2f_lower`; solver `triangle_f2f_tour`, smaller cost `f2f_smaller_cost_admitted`. |
| 10 | `obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0` (since 11 Nov 2026; before, not an obligation of `Claims.evacuation`) | `triangle-two-wireless` | `T ≥ (a+b+c)/2` | `RNeedsAt` per `(a, b, c, startSplitOffset)`: `(a+b+c)/2` (per offset, not per start point) | PROVED (`TriangleGeneralLower.obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0_at_model`) — hub task 7978, accepted 30 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — hub task 389: every non-obtuse triangle; the equilateral special case (`a = b = c = 1`) is PROVED. Before: PROVED on the unit triangle only | special case: `EvacuationRows.TriangleEquilateral.obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0_equilateral` |

**Counts.**  Before this revision: ten rows — eight obligations (one of them discharged,
seven stated) and two survey bounds that the generator did not turn into obligations.
Now: nine obligations, **none** of them discharged — **8 STATED ONLY** (rows 1–6, 8, 9)
and **1 PENDING model** (row 7) — plus the one survey bound that is still not an
obligation (row 10).  What changed: the lower bound of `triangle-many-f2f` was discharged
in the *rounded natural* measure (where `Nat.sqrt 3 = 1`); the generated obligation now
reads `RNeeds √3` on the real measure, so the file states it and does not discharge it.
One obligation is **new**: the lower bound of `square-two-f2f` (`RNeeds 3.118`), which
the generator reads off because the bound is a plain number; the lower bound of
`triangle-two-f2f` was already an obligation, and now carries the sharp real bound
`RNeeds (1 + 2/√3)` instead of the ceiling `3` of the natural measure.

### Why the sharp bounds are not proved

Every upper bound of the survey is the *algorithm* of the corresponding paper: writing
it down means writing the trajectories (the search of the boundary, the meeting that
carries the news of the exit, the detour through the interior).  This file provides
the framework in which such an algorithm would be stated — the goal of a model is the
survey's goal, the model's `RClaim` is the survey's obligation (the bridging theorems
above) — but not the algorithms themselves.

Every sharp lower bound is an adversary argument of the corresponding paper (the exit
is placed where the robots have not been, and the robots that must search the boundary
before they can inform each other pay for the search).  What *is* proved here is the
trivial lower bound that any evacuation of a polygon needs at least the distance from
the starting point to the exit (`reaches_exit_ge_dist`, `goal_ge_dist`), and, for the
triangle with any number of robots, the same trivial bound on the **real** measure
(`triangle_many_f2f_time_ge_dist`: the evacuation time of every strategy that
evacuates the triangle is at least the distance from the centroid to a vertex).

### A remark on the generated bounds

The generator renders a real bound in the natural numbers, and it loses the fractional
part; the real measure `cost` was added for the values it can read off exactly:

* The lower bound `√3` of `triangle-many-f2f` used to become `Nat.sqrt 3 = 1`, and the
  obligation asked for a time of at least `1`, which the file discharged.  The
  obligation now reads `RNeeds (Real.sqrt 3)`, the survey's sharp bound, and the file
  states it (`stmt_obligation_lb_Chuangpishit2020Triangles_triangle_many_f2f_0`)
  without discharging it; the trivial bound it does prove is
  `triangle_many_f2f_time_ge_dist`.
* The lower bound `1 + 2/√3` of `triangle-two-f2f` now reads `RNeeds (1 + 2/√3)`: the
  characterisation `obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0_iff`
  says that this is equivalent to "every face-to-face strategy that evacuates the unit
  equilateral triangle from its centroid has evacuation time at least `1 + 2/√3`".  The
  characterisation is a theorem; the bound is not discharged, because it needs the
  adversary argument of the paper.
* The upper bound `√3 + 3/k` of `triangle-many-f2f` is still on the natural measure: it
  becomes `Nat.sqrt 3 + 3 / k = 1 + 3 / k` with the *integer* division `3 / k`.  For
  `k ≥ 4` this is `1`, i.e. the generated obligation asks for an evacuation time of at
  most `1`, which the survey's own lower bound `√3` rules out: **the generated
  obligation is false for `k ≥ 4`**.  The faithful statement is
  `stmt_triangle_many_f2f_upper`.
* The bounds of `triangle-two-wireless` (`3/2 + y` and `(a+b+c)/2`) mention the sides of
  the triangle, so the generator cannot read them off and leaves the measure
  unconstrained; the characterisation `…_iff` then says that the generated obligation
  is "some wireless strategy that starts on the boundary evacuates the triangle".

## What else is proved

| statement | Lean name | comment |
|---|---|---|
| the models carry the survey's assumptions | `model_triangle_two_f2f_assumptions`, `model_square_two_f2f_assumptions`, `model_triangle_two_wireless_assumptions`, `model_triangle_many_f2f_assumptions` | |
| the models are not vacuous | `model_triangle_two_f2f_nonvacuous`, `model_square_two_f2f_nonvacuous`, `model_triangle_many_f2f_nonvacuous` | the strategy that waits at the starting point is a strategy of the model |
| face-to-face ⇒ wireless (the inclusion between the values of the communication axis) | `FaceToFaceComm.wireless`, `PolyPhysical.wirelessComm` | |
| face-to-face ⇒ causality | `FaceToFaceComm.causal` | a robot that moves differently in two instances has met a robot that had found the exit |
| no robot reaches the exit before the distance from the starting point | `reaches_exit_ge_dist`, `goal_ge_dist` | the trivial lower bound: the robots have to cross the domain |
| the square is convex, bounded, the centre is interior, and its exits are on the frontier | `convex_unitSquare`, `isBounded_unitSquare`, `squareCentroid_mem_interior`, `squareExit_mem_frontier` | |
| the square is an instance of the general domain | `square_anyDomainExit` | `AnyDomainExit unitSquare squareCentroid e` |
| the triangle is convex and bounded, its centroid is in it, its vertices are on the frontier | `convex_unitTriangle`, `isBounded_unitTriangle`, `triangleCentroid_mem_unitTriangle`, `triangleVertex_mem_frontier` | |
| a point in the three half-planes of the triangle is in the triangle (the barycentric coordinates) | `mem_unitTriangle_of_halfplanes` | |
| the centroid of the triangle is an interior point of it | `triangleCentroid_mem_interior` | the ball of radius `1/12` around the centroid is inside the triangle |
| the triangle is an instance of the general domain | `triangle_anyDomainExit` | `AnyDomainExit unitTriangle triangleCentroid e` |
| the centroid of the triangle is at a positive distance from the vertices | `dist_triangleCentroid_vertexA` | used in the trivial lower bound that is discharged |
| the trivial lower bound of `triangle-many-f2f` on the real measure | `triangle_many_f2f_time_ge_dist` | the evacuation time of every strategy that evacuates the triangle is at least the distance from the centroid to a vertex |

## What is not proved, and why

| statement | reason |
|---|---|
| the survey's upper bounds (the algorithms) | The generated many-robot face-to-face upper is now proved by `EvacuationRows.Split`; the two-robot numerical bounds remain open. |
| the survey's sharp lower bounds | The many-robot triangle and two-robot square generated lower bounds are now proved in `EvacuationRows.FaceToFaceLower`; the two-robot triangle bound remains open. |
| `obligation_Chuangpishit2020Triangles_triangle_many_f2f_0` | **PROVED** — 6 Nov 2026: `EvacuationRows.Split.Chuangpishit2020Triangles_triangle_many_f2f_0` after generator repair. |
| `obligation_lb_Chuangpishit2020Triangles_triangle_many_f2f_0` | **PROVED** — 6 Nov 2026: `EvacuationRows.FaceToFaceLower.Chuangpishit2020Triangles_triangle_many_f2f_lower`. |
| `obligation_lb_Chuangpishit2020Triangles_square_two_f2f_0` | **PROVED** — 6 Nov 2026: `EvacuationRows.FaceToFaceLower.Chuangpishit2020Triangles_square_two_f2f_lower`. |
| `open_triangle_two_wireless_evacuation_0` | the survey's open question is recorded as `True` in `Claims.lean`; the Lean file does not echo it |

## Checks

* `lake env lean MobilityMatters/Survey/EvacuationPolygons.lean` exits 0, with no
  error and no warning.
* `lake build MobilityMatters.Survey.EvacuationPolygons` succeeds
  ("Build completed successfully").
* `#print axioms` on the theorems of this file gives only `propext`,
  `Classical.choice` and `Quot.sound`.
