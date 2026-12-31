# `hybrid-shape-formation` — the goal layer, and the status of the family's obligations

**Family:** `hybrid-shape-formation` — 2 variants, 5 obligations
(`data/problems/hybrid-shape-formation.json`; the obligations are the
`Claims.hybrid_shape_formation.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `hybrid_shape_formation`).
The survey records one further claim — the optimality of the measure `time` of the
three-dimensional variant, which it records as *unknown* — which the generator
states as *text only*; it is listed after the table.
**Goal layer:** `MobilityMatters/Survey/HybridShapeFormation/Goal.lean`
(module `MobilityMatters.Survey.HybridShapeFormation.Goal`).

**Status of this file:** the *goal* of the family and its *measures* are now fixed in
Lean, once, with one definition per goal variant; the *models* of the variants, and
therefore every obligation, are still missing.

---

## 1. What the goal layer gives

The survey's family `hybrid-shape-formation` is the **hybrid** model of programmable
matter: a finite set of `n` **passive tiles** on the nodes of a **lattice** forms a
**connected** **structure**, and a single **active agent** — a deterministic finite
automaton — rearranges the tiles into a **target shape** (a **line**, a **triangle**,
or an intermediate **block** or **tree**).  The two variants differ in the **space**
the tiles live in: the **planar** one (the triangular lattice, the **standard**
variant) and the **three-dimensional** one (the face-centred cubic lattice).

| Lean declaration | signature | what it is |
|---|---|---|
| `Goal` | `{V : Type*} → [Add V] → (ℕ → Set V) → Set V → Prop` | the goal of the family: the tiles form the target shape **up to a translation** of the lattice and **keep** it |
| `GoalPlanar` | `(ℕ → Set Matter.Node) → Set Matter.Node → Prop` | the goal of the variant `planar`; it **is** the spec predicate `Specs.FormsShape` (`MobilityMatters/Specs/Matter.lean`, tagged `-- problem: hybrid-shape-formation`), reused and not restated |
| `GoalSpace` | `(ℕ → Set FCC) → Set FCC → Prop` | the goal of the variant `space`: the same goal, read on the face-centred cubic lattice |
| `FCC` | `ℤ × ℤ × ℤ` | a node of the face-centred cubic lattice |
| `FCCNodes` | `Set FCC` | the **lattice nodes**: the points of even coordinate sum (`Problems.FCCNode`) |
| `coordSum` | `FCC → ℤ` | the sum of the coordinates of a node |
| `Instance` | `structure Instance (n : ℕ)` | an instance: the initial **structure** (connected, `n` nodes), the **target shape** (`n` nodes) |
| `Instance.goal` | `Instance n → (ℕ → Set Matter.Node) → Prop` | the goal of an instance: the run starts at the structure of the instance and forms the target shape |
| `ShapeFormationTime` | `{V} → [Add V] → (ℕ → Set V) → Set V → (∃ t, ∃ v, S t = (· + v) '' F) → ℕ` | the survey's measure `time`, in **rounds**: the first round at which the tiles form the target shape |
| `diameter` | `Finset Matter.Node → ℕ` | the **diameter** `D` of the initial structure, the parameter in which the `O(nD)` bounds are written |
| `Variant` | `inductive Variant` | the two variants of the family: `planar` (the standard one) and `space` |
| `Variant.assumptions` | `Variant → Formalization.Assumptions` | the assumptions the survey records for a variant, read off the generated `Claims` |
| `Variant.goal` | `Variant → Prop` | the goal **of a variant**: the goal of the family, read in the space of the variant |
| `defaults` | `Formalization.Assumptions` | the **defaults** of the family: the value of each of the six ignored axes, at its level-0 value |
| `standardAssumptions` | `Formalization.Assumptions` | the **standard values**: the assumptions of the standard variant `planar`, together with the defaults |
| `ignoredAxes` | `List String` | the **axes the family ignores**: `orientation`, `scheduler`, `memory`, `algorithm`, `shape`, `connectivity` |
| `ExecGoal` | `{ι} → {sys : Common.System ι} → … → Execution sys alg → Set Matter.Node → (sys.Pos = Matter.Node) → Prop` | the goal, read on an **execution** of the Look–Compute–Move engine whose entities are the tiles |
| `executionStructure` | `Execution sys alg → ℕ → Set sys.Pos` | the **structure** of an execution: the nodes the tiles occupy, round by round |

### What is proved there

* `goalPlanar_iff_goal` — the goal of the **planar** variant **is** the specification
  of the family, `Specs.FormsShape`, and it is the goal of the family read in the
  triangular lattice;
* `goal_iff_eventuallyForever` — the goal of the family is the temporal goal of
  `Common/Goals.lean`: from some round on the configuration of the tiles is
  **frozen** and it is a translate of the target shape;
* `goalSpace_triToFCC` — the two variants' goals are the **same** goal in the two
  spaces: a planar structure, embedded in the face-centred cubic lattice, forms the
  embedded target shape exactly when it forms the target shape in the plane.  This
  is the sense in which the survey's `space` axis records the three-dimensional
  lattice as an **extension** of the planar one ("planar structures are a special
  case").  With `triToFCC_injective` (the embedding is injective), `triToFCC_add`
  (it preserves the addition) and `triToFCC_image_add` (translating the embedded
  shape is the embedding of the translated shape);
* `translate_vector_on_lattice` — a translate of a shape of the face-centred cubic
  lattice is translated by a **vector of the lattice** (an even coordinate sum): the
  goal of the three-dimensional variant, which allows any vector, is faithful;
* `shapeFormationTime_spec`, `shapeFormationTime_le` — the measure `time` is the
  first success, and the least one; `le_diameter` — the **diameter** bounds every
  distance between two tiles;
* `standardAssumptions_eq`, `standardVariant_assumptions`,
  `spaceVariant_assumptions` — the **standard values** of the family are the ones
  the survey records for the standard variant `planar`, together with the defaults
  of the six ignored axes; `defaults_are_ignored` — the defaults mention only
  ignored axes; `space_not_ignored` — the family reads the axis `space`;
* `connected_single`, `trivialInstance` — a single node is a connected structure,
  and the **trivial instance** of the family is a single tile at the origin with
  that node as the target shape;
* **non-vacuity**: `goalPlanar_satisfiable` — the goal of the **planar** variant is
  met by the trivial instance (a single tile, already the target shape);
  `instanceGoalPlanar_satisfiable` — the same, as the goal of the instance;
  `goalSpace_satisfiable` — the goal of the **three-dimensional** variant is met by
  the same instance on the face-centred cubic lattice;
* **non-triviality**: `goalPlanar_not_trivial` — two tiles that never move do not
  form a target shape of a single node (a translate of a single node is a single
  node); `goalSpace_not_trivial` — the same in three dimensions.

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms`, checked).

### What the goal layer does **not** give

* the **Look–Compute–Move system of the hybrid model** — the `System` of
  `Common/Round.lean` in which the entity is the *agent* and the action is a
  **lift**, a **place** or a **move** — is **PENDING**
  (`MobilityMatters/Matter/LCM.lean`).  It does not fit the generic engine as it
  stands: the engine's configuration holds the *entities'* positions and lights,
  and the passive tiles and the structure they form are not entities of it.  The
  goal layer therefore states the goal over a **run of structures**
  (`Goal`, `GoalPlanar`, `GoalSpace`) and gives the generic bridge `ExecGoal`; the
  model layer reads the structure of an execution off its own system;
* the **assembler** of the model *programmable matter*, `assemble : <axis values> →
  Formalization.Model` in `MobilityMatters/Assemble/Matter.lean`, is **PENDING**
  (the only assembler that exists is `MobilityMatters/Assemble/Search.lean`);
* the **diameter** `D` as a *parameter of the model*: the model of
  `MobilityMatters/Formalization/Framework.lean` knows the **size** of an instance
  (the number of tiles) but not its diameter, and the `O(nD)` bounds of
  [Gmyr2020Tile] are written in terms of `D`.  The goal layer computes the
  diameter of a finite set of tiles (`diameter`); the model layer has to say how
  `D` enters the parameters of the model.

---

## 2. The obligations, one row each

`PENDING model` means: the goal and the measures of the obligation are fixed and
proved at the goal layer, but the obligation cannot be *stated* over the variant's
model, because **no model of the family exists yet**: the model of a variant — the
`Formalization.Model` that says which executions count, what the algorithms are,
and what the instances are — does not.

**Audit 16-22 Nov 2026 (hub task 133).** The generated `planar` and `space` models are amoebot models: every tile runs the program, the particles are oblivious, the scheduler is the weak one, there is no agent, and the target is unconstrained; `space` admits no instance. All six generated rows (`Gmyr2020Tile_planar_0`, `Friemel2026Tile_planar_1`, `lb_Gmyr2020Tile_planar_0`, `lb_Gmyr2020Tile_planar_1`, `optimal_time_planar`, `Hinnenthal2024Shape3D_space_0`) are NOT STATED since then (`RESULT_NOT_STATED`), pending the hybrid engine (hub task 146). The table below predates the row `Friemel2026Tile_planar_1` and does not list it. `Goal.lean` now has the sources' goals `FormsShapeIn`, `IsNSLine`, `FormsExact`, `ReconfInstance` and `ReconfInstance.supply`. The sanity refutations cited by the claim comments (`planar_claimT_false`, `space_claimT_false`) are in `ownscratch/t133/Sanity.lean`, a scratch file outside the library.

| # | variant | obligation (`Claims.hybrid_shape_formation.…`) | kind | what the survey records | goal (Lean) | measure (Lean) | status |
|---|---|---|---|---|---|---|---|
| 1 | `planar` | `obligation_Gmyr2020Tile_planar_0` | `Claim` | result (introductory and current best) [Gmyr2020Tile]: one agent builds a **line** in `O(n²)` rounds (their Theorem 3), a **block** of diameter `O(D)` in `O(nD)` rounds (Theorem 4), a **tree** inside the initial convex hull in `O(n²)` rounds (Theorem 5), and a **triangle** in `O(nD)` rounds (Theorem 6) | `GoalPlanar` | `ShapeFormationTime` (rounds) | NOT STATED (hub task 133, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the generated model is an amoebot model, not the hybrid model; pending the hybrid engine, hub task 146). Earlier: PENDING model |
| 2 | `planar` | `obligation_lb_Gmyr2020Tile_planar_0` | `NeedsOmega` | lower bound on `time`: at least `Ω(n²)`; bottleneck *one active agent* ("not hard to see", after their Theorem 3); a similar argument gives `Ω(nD)` for a block | `GoalPlanar` | `ShapeFormationTime` (rounds) | NOT STATED (hub task 133, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the generated model is an amoebot model, not the hybrid model; pending the hybrid engine, hub task 146). Earlier: PENDING model |
| 3 | `planar` | `obligation_lb_Gmyr2020Tile_planar_1` | `Question` | lower bound on `time`: **impossible**; bottleneck *memory*: their Theorem 1 — no deterministic finite automaton finds a **safely removable** tile in general (with one pebble it takes `O(n²)` rounds, their Theorem 2).  This rules out the *naive approach*, not shape formation | `GoalPlanar` | `ShapeFormationTime` (rounds) | NOT STATED (hub task 133, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the generated model is an amoebot model, not the hybrid model; pending the hybrid engine, hub task 146). Earlier: PENDING model |
| 4 | `planar` | `obligation_optimal_time_planar` | `ThetaBound` | optimality of `time`: **tight** — `Θ(n²)` for the line and `Θ(nD)` for the block in the worst case; the lower bounds are sketched | `GoalPlanar` | `ShapeFormationTime` (rounds) | NOT STATED (hub task 133, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the generated model is an amoebot model, not the hybrid model; pending the hybrid engine, hub task 146). Earlier: PENDING model |
| 5 | `space` | `obligation_Hinnenthal2024Shape3D_space_0` | `Claim` | result (introductory and current best) [Hinnenthal2024Shape3D]: one agent turns any connected tile structure into a low-diameter **icicle** in `O(n³)` rounds (their Theorem 14) | `GoalSpace` | `ShapeFormationTime` (rounds) | NOT STATED (hub task 133, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the generated model is an amoebot model, not the hybrid model; pending the hybrid engine, hub task 146). Earlier: PENDING model |

### The claim the generator records as text only

The survey records, for the variant `space`, the **optimality of `time`** as
*unknown* ("No lower bound recorded"), so there is nothing to state; the survey's
own words are in the docstring of the generated file, and the row is absent from
the table above.

---

## 3. What each model still needs

The model of a variant is a `Formalization.Model` whose `assumptions` are the
variant's own (`Claims.hybrid_shape_formation.assumptions_planar`,
`…assumptions_space`), whose `goal` and `Solves` are the goal of `Goal.lean`
(`GoalPlanar` and `GoalSpace`, read on an execution through `ExecGoal`), and whose
`time` is the measure of `Goal.lean` (`ShapeFormationTime`).  What is missing, per
variant, is:

| variant | the missing component | it will come from |
|---|---|---|
| `planar` | the **model** of the variant; the **Look–Compute–Move system of the hybrid model** (the agent that lifts, carries and places the tiles, the structure staying connected); the **diameter** `D` as a parameter of the model | the model: `MobilityMatters/Survey/HybridShapeFormation/Planar.lean` (PENDING); the system: `MobilityMatters/Matter/LCM.lean` (PENDING); the assembler: `MobilityMatters/Assemble/Matter.lean` (PENDING) |
| `space` | the same, on the **face-centred cubic lattice**: the model, the Look–Compute–Move system on the fcc lattice (twelve neighbours, rhombic dodecahedral tiles), and the diameter of the initial structure | as above, with the model in `MobilityMatters/Survey/HybridShapeFormation/Space.lean` (PENDING) |

The **next step for every row** is the same: write the model of the variant, and
then state the obligation there as `stmt_…`, or prove it.

---

## 4. The preconditions the papers assume and the survey does not

These are **preconditions** of the results, not part of the model; the model layer
records them as hypotheses of the corresponding obligation.

* [Gmyr2020Tile] (their §1.1): the initial position of the robot is **occupied by
  a tile**; the tiles form a **connected** configuration; the robot **terminates**
  (it performs no further state transition once it is in a final state); the robot
  **carries at most one tile**; and the structure stays connected — "if the robot
  does not carry a tile, we require the subgraph of `G` induced by `T` to be
  connected; otherwise the subgraph induced by `T ∪ {p}` must be connected" (the
  carried tile keeps the structure together).  The agent needs **no compass**: "it
  is enough for the robot to be able to maintain its orientation with respect to
  its initial orientation" (their §1.1).  The `orientation` axis of the model has
  no such value, so the model layer has to say how the agent keeps its orientation.
* [Gmyr2020Tile], the `Ω(n²)` lower bound: the initial configuration has diameter
  `O(√n)`, and a constant fraction of the tiles must move a distance linear in `n`
  (the single agent carries one tile at a time).
* [Gmyr2020Tile], their Theorem 1: the agent must **stop on a safely removable
  tile** (one whose removal keeps the structure connected) **without lifting any
  tile**, and there is **no pebble**; the instances are **hollow hexagons** and a
  **spiral of long segments**.
* [Hinnenthal2024Shape3D] (their §1.3): the agent has a **consistent compass**
  ("its initial rotation and chirality can be arbitrary, but we assume that it
  remains consistent throughout the execution"); it **initially carries a tile**;
  and it **may pass through tiles** while carrying one.

The goal layer records the *instance* conditions that the survey's statement puts
on the family — the **connected** initial structure, the `n` tiles and the `n` nodes
of the target shape — in `Instance`; the rest are hypotheses of the obligations.

---

## 5. Notes for the main session

* **Count.**  `Claims.hybrid_shape_formation` contains **5** obligations (2 results,
  2 lower bounds and 1 optimality claim) and no open question; the optimality of
  `time` for the variant `space` is recorded as text only (see above).  The row of
  `verify/survey/STATUS.md` for this family says "2 variants, 5 obligations", and
  the table above agrees with it and with the generated file (`Claims.lean`), which
  is the one the obligations are taken from.
* **The module is not imported by `MobilityMatters.lean`** (that file is not this
  worker's to edit), so the progress page will show the goal file as *written* but
  not yet *in the library*.  It does compile on its own:
  `lake build MobilityMatters.Survey.HybridShapeFormation.Goal`.
* **The goal layer does not depend on `MobilityMatters/Matter/LCM.lean`** (the
  amoebot Look–Compute–Move system), so that it stays the goal layer alone; the
  hybrid system's own `System` is PENDING there, and the model layer instantiates
  `ExecGoal` with it.
* **The goal layer does not depend on `MobilityMatters/Formalization/Claims.lean`**
  for anything but the assumptions of the variants (`Variant.assumptions`); the
  claims themselves are the obligations of the model layer.

---

## References

* [Gmyr2020Tile] Forming tile shapes with simple robots. Natural Computing
  19:375–390 (2020); a preliminary version appeared at EuroCG 2017.
  doi:10.1007/s11047-019-09774-2
* [Hinnenthal2024Shape3D] Hinnenthal, Liedtke and Scheideler: Efficient Shape
  Formation by 3D Hybrid Programmable Matter: An Algorithm for Low Diameter
  Intermediate Structures. SAND 2024, LIPIcs 292, 15:1–15:15.
  doi:10.4230/LIPIcs.SAND.2024.15; arXiv:2401.17734

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Friemel2026Tile_planar_1` | `planar` | The survey records hybrid shape formation [Friemel2026Tile] with $O(mn)$ time. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_Gmyr2020Tile_planar_0` | `planar` | The survey records hybrid shape formation [Gmyr2020Tile] with $O(n^2)$ time. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_Hinnenthal2024Shape3D_space_0` | `space` | The survey records hybrid shape formation [Hinnenthal2024Shape3D] with $O(n^3)$ time. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_lb_Gmyr2020Tile_planar_0` | `planar` | Survey lower bound [Gmyr2020Tile] on the measure `time`: at least \Omega(n^2). | STATED ONLY — no proof found for the generated obligation. |
| `obligation_lb_Gmyr2020Tile_planar_1` | `planar` | Survey lower bound [Gmyr2020Tile] on the measure `time`: at least \text{impossible}. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_time_planar` | `planar` | the measure `time` of the variant "Planar" is tight. $\Theta(n^2)$ for the line and $\Theta(nD)$ for the block in the worst case; the lower bounds are sketched. | STATED ONLY — no proof found for the generated obligation. |

## Generator switch — 6 Nov 2026: the team comes from the instance

The models are now `Assemble.MatterTeam.assembleT` (`scripts/generate_models.py`, `MATTER_TEAM_FAMILIES`): an algorithm is one rule for every positive team, and the instance supplies the team (`model_<variant>_teamAt`); the number of particles is the team. The generated obligations are `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`, `amoebot_team_shape`). The sources of the family ([Gmyr2020Tile], [Friemel2026Tile], [Hinnenthal2024Shape3D]) are stated for every connected configuration of `n` particles, so the team class of every row is every admitted team (`Bound.finite`). No row of the family was booked before the switch, so no proof is rebound and no row changes status; the lower bounds stay unproved (a lower bound needs a uniform solver in the same model, and none exists for this family yet). The table below is the current status of every generated row; it supersedes the `PENDING model` cells above (the generated models of every variant exist, `Models.lean`).

| obligation | generated shape | team class | status |
|---|---|---|---|
| `obligation_Gmyr2020Tile_planar_0` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_Friemel2026Tile_planar_1` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_lb_Gmyr2020Tile_planar_0` | `NeedsOmegaTimeT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_lb_Gmyr2020Tile_planar_1` | `QuestionT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_optimal_time_planar` | `ThetaBoundTimeT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_Hinnenthal2024Shape3D_space_0` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY |

## Implementation audit — 6 November 2026

Examined, still **STATED ONLY**: `obligation_Friemel2026Tile_planar_1`, `obligation_Gmyr2020Tile_planar_0`, `obligation_Hinnenthal2024Shape3D_space_0`, `obligation_lb_Gmyr2020Tile_planar_0`, `obligation_lb_Gmyr2020Tile_planar_1`, `obligation_optimal_time_planar`.

Admission does not constrain target shape or size, and both models use stationary movement. The planar and space engines share the two-dimensional MatterInstance/amoebaSystem despite the 3D axis; they do not represent a tile-carrying agent. Friemel’s m is generated as M.edges, but amoebaModel sets edges to zero. The QuestionT about safely removable tiles instead negates shape formation, so a model-based refutation would not establish the stated lower bound. Lower and tight bounds also need a nonvacuous solver.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

Three-dimensional instances are excluded from admission because the engine is planar. The planar engine permits amoebot movement but does not represent a tile-carrying agent or the source target restrictions; neither variant is a faithful hybrid model. No result is newly booked. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.
