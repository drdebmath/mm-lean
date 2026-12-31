# Delivery by energy-constrained agents: the status of the family's obligations

**6 November 2026 (first tracker; assembler; four degenerate rows).** Before this the family
had no model, no tracker row and no Lean work.

What was added:

* **Assembler** `MobilityMatters/Assemble/EnergyDelivery.lean` (new, this family only).
  Instance: a connected graph on `Fin n` with positive edge weights, `k ≥ 1` agents with start
  nodes and positive budgets (equal for `budgets = uniform`), a source and a target. The graph
  class is `arbitrary`, `planar` (a straight-line drawing without crossings, i.e. planar by
  Fáry's theorem) or `path`. Points of the graph are nodes or points inside edges. Their
  distance is the shortest route along the graph. A **schedule** is a list of legs (agent,
  pick-up point, drop point) that chains from the source to the target. It is **feasible within
  `γ`** when every agent's itinerary (start node, then its pick-ups and drops in order) has
  length `≤ γ B_i`. Algorithm: a **planner** with a budget factor `γ ≥ 1`. It solves an instance
  when it answers `none` only if nothing is feasible within the budgets, and every schedule it
  returns is feasible within `γ` times the budgets. Measures: `cost` is the factor `γ`. The
  **running time is not modelled** (no model of computation): `time = 0`, `timeBounded =
  False`, so no time upper bound can be proved by a junk value (`Proofs.no_time_claim`).
  `team = k` from the instance.
* **Generator routing** (`scripts/generate_models.py`): `ENERGY_AXES`, `ASSEMBLERS["energy"]`,
  `LEVEL0["energy"]`, a `computed_assumptions` branch, a `FAMILIES` entry; five models, every
  `model_<v>_assumptions` closes by `decide`; `--check` passes.
* **Proofs** `MobilityMatters/Survey/EnergyDelivery/Proofs.lean`. Axioms: `propext`,
  `Classical.choice`, `Quot.sound`.

Generated shapes that cannot host the survey's claims (pitfalls; reported, not exploited):

1. **The `Claim` rows with every bound `finite` are degenerate** (rows 1, 2, 4, 7). They say
   only that *some* planner is correct on every instance. The brute-force exact planner
   (`exactPlanner`, a feasible schedule chosen when one exists) is one, so they hold for no
   reason connected to the survey. The survey's content is lost: polynomial time, the factor
   `min{3, 1 + max B_i/B_j}`, the factor 2 for equal budgets, and the quasi-pseudo-polynomial
   time on a path. The generator could not read `poly(n, m)` or the factors, and it states no
   budget-factor bound (`RClaim` on `cost`). The rows are proved and marked `DEGENERATE`.
2. **The planner's running time is a measure of computation**, which the library has no model
   of. Rows 10–11 (`O(k)` time on a path with equal budgets) cannot be stated faithfully. A
   planner model with a cost (for example, a RAM program, or a count of steps of a restricted
   greedy form) would be needed.
3. **Lower bounds of the survey** (NP-hardness, inapproximability `3 - ε` unless P = NP) are
   not generated: the generator records them as text only.
4. **Rows that are `True`** (`open_*`) are booked `VACUOUS`.

| status | meaning |
|---|---|
| **PROVED (DEGENERATE: …)** | proved over the generated model, by a witness that makes the row trivial |
| **STATED ONLY** | not proved |
| **VACUOUS** | the generated `Prop` is `True` |

Counts (12 obligations): **3 PROVED (DEGENERATE)** (rows 1, 4, 7), **6 VACUOUS**, **3 STATED
ONLY** (rows 2, 10, 11; row 2 since 6 Nov 2026: the generator now reads its time `poly(n, m)`).

| # | variant | obligation | kind | paper | statement in words | status | note |
|---|---|---|---|---|---|---|---|
| 1 | `general` | `obligation_Chalopin2013Data_general_0` | `Claim` (all `finite`) | [Chalopin2013Data] | a planner with factor `min{3, 1+max B_i/B_j}` | PROVED (DEGENERATE: BRUTE-FORCE PLANNER, FACTOR AND TIME LOST) | `Proofs.obligation_Chalopin2013Data_general_0` (`exactPlanner`, factor 1). Pitfall 1. |
| 2 | `general` | `obligation_Bartschi2020Collaborative_general_1` | `Claim` (all `finite`) | [Bartschi2020Collaborative] | a factor-3 planner in time `poly(n, m)` | STATED ONLY — FALSE AT MODEL (`GeneralRemaining.not_obligation_Bartschi2020Collaborative_general_1_at_model`), hub task 902: time is not modelled and the generated scope is wider than Corollary 1; the source is not contradicted. Earlier: STATED ONLY — 6 Nov 2026 | The planner's computation is not modelled (`Proofs.no_time_claim`); the free-planner proof remains recorded as `Proofs.obligation_Bartschi2020Collaborative_general_1_weakened` and is not booked. By user decision, modelling the computational claim is deferred. |
| 3 | `general` | `open_general_energy_delivery_0` | open (text) | [Bartschi2020Collaborative] | delivering several messages at once | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` |
| 4 | `uniform` | `obligation_Chalopin2013Data_uniform_0` | `Claim` (all `finite`) | [Chalopin2013Data] | a 2-approximation of the smallest equal budget | PROVED (DEGENERATE: BRUTE-FORCE PLANNER, FACTOR AND TIME LOST) | `Proofs.obligation_Chalopin2013Data_uniform_0`. Pitfall 1. |
| 5 | `uniform` | `open_uniform_energy_delivery_0` | open (text) | [Chalopin2021Collaborative] | an inapproximability constant for equal budgets | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` |
| 6 | `planar-uniform` | `open_planar_uniform_energy_delivery_0` | open (text) | [Chalopin2021Collaborative] | the same on planar graphs | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` |
| 7 | `path` | `obligation_Chalopin2014Line_path_0` | `Claim` (all `finite`) | [Chalopin2014Line] | a quasi-pseudo-polynomial exact planner on a path | PROVED (DEGENERATE: BRUTE-FORCE PLANNER, TIME LOST) | `Proofs.obligation_Chalopin2014Line_path_0`. Pitfall 1. |
| 8 | `path` | `open_path_energy_delivery_0` | open (text) | [Chalopin2014Line] | a pseudo-polynomial algorithm on a path | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` |
| 9 | `path` | `open_path_energy_delivery_1` | open (text) | [Chalopin2014Line] | resource-augmented planners on a path | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` |
| 10 | `path-uniform` | `obligation_Anaya2014Convergecast_path_uniform_0` | `Claim` (time `O(k)`) | [Anaya2014Convergecast] | the greedy planner decides delivery in `O(k)` | STATED ONLY (TIME NOT MODELLED) | Pitfall 2; `Proofs.no_time_claim` shows that no time bound is provable in this model. The correctness half, that the greedy schedule is feasible whenever any schedule is ([Anaya2014Convergecast], Lemma 1), is a meaningful theorem over this model and is not yet proved. FALSE AT MODEL, not a statement about the paper: `PathUniformRemaining.not_obligation_Anaya2014Convergecast_path_uniform_0_at_model` proves the negation of the generated statement, because the model has no planner time; not booked. |
| 11 | `path-uniform` | `obligation_optimal_time_path_uniform_upper` | `Claim` (time `O(k)`) | [Anaya2014Convergecast] | linear in the number of agents | STATED ONLY (TIME NOT MODELLED) | As row 10. FALSE AT MODEL, not a statement about the paper: `PathUniformRemaining.not_obligation_optimal_time_path_uniform_upper_at_model` proves the negation of the generated statement, because the model has no planner time; not booked. |
| 12 | `path-uniform` | `open_path_uniform_energy_delivery_0` | open (text) | [Anaya2014Convergecast] | delivery with equal budgets on trees: NP-hard or polynomial? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` |

## The open rows, by value per effort

1. **Lemma 1 of [Anaya2014Convergecast]** (medium): over this model, the greedy schedule on a
   path with equal budgets is feasible whenever any schedule is (an exchange argument on the
   order of the carriers). It is the meaningful content of rows 10–11, short of the time.
2. **A budget-factor row** (formalizer): `RClaim` on `cost` for the factor 3 of
   [Bartschi2020Collaborative] (with a time model), or at least the factor-3 schedule
   existence of [Chalopin2013Data], Theorem 3, as a statement about schedules.
3. **A model of the planner's running time** (formalizer; large): needed for every time row.

## Generator switch — 6 Nov 2026: the team comes from the instance

The assembler (`Assemble/EnergyDelivery.lean`) already took the team from the instance
(`teamAt _ w := w.k`, `agents _ := 0`): one planner serves every team of agents with budgets.
The models are unchanged, and the generated `model_<variant>_teamAt` checks it
(`scripts/generate_models.py`, `NATIVE_TEAM_FAMILIES`). The generated obligations are now
`ClaimT` (`scripts/formalize.py`, `native_team_shape`); the sources ([Chalopin2013Data],
[Bartschi2020Collaborative], [Chalopin2014Line], [Anaya2014Convergecast]) are stated for every
team `k ≥ 1`, so the team class of every row is every admitted team (`Bound.finite`).

Every booked row keeps its status and its qualifier: the four rows proved with the exact
planner (`obligation_Chalopin2013Data_general_0`, `obligation_Bartschi2020Collaborative_general_1`,
`obligation_Chalopin2013Data_uniform_0`, `obligation_Chalopin2014Line_path_0`) keep their names
in `Survey/EnergyDelivery/Proofs.lean` and are rebound through `Claim.claimT_finite`. The
`O(k)` time rows stay unproved (`no_time_claim`: the planner's time is not modelled).
