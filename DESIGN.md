# Formalising the survey: the hierarchy

Every variant of the survey is a **combination of assumptions** (its axis values in
`data/problems/*.json`).  Each assumption is defined **once**, at the most general level it
makes sense at, and every model that uses it imports that one definition.  A variant's model
is assembled from the components its axis values name.

## Layer 0 — `MobilityMatters/Common/` (no geometry, no graph)

| file | defines | used by |
|---|---|---|
| `Schedule.lean` (exists) | `RoundSchedule`, `IsFSync`, `IsSSync`, `IsSequential`, `AsyncSchedule` | plane, graph robots, matter |
| `Round.lean` | the generic Look–Compute–Move engine: `System`, `Algorithm`, `step`, `Execution` under a scheduler predicate | plane, graph robots, graph agents, matter |
| `Memory.lean` | memory axis: oblivious, finite states, lights (FSTA / FCOM / LUMI) as constraints on `Algorithm`; `bits`, `colours` | all |
| `Multiplicity.lean` | multiplicity detection none / weak / strong, as maps from a multiset of positions to what is seen | plane, graph robots |
| `Frames.lean` | disorientation as a group acting on snapshots; axis values = subgroups (none, chirality, one-axis, compass); self-consistent vs. inconsistent frames | plane, graph robots (ring chirality), matter (orientation) |
| `Faults.lean` | crash and Byzantine faults over `Execution` | all |
| `Goals.lean` | temporal goals over executions: eventually-forever, perpetual (infinitely often), terminating (all stop forever), time of first success | all |

### `Common/Round.lean` interface (fixed; other files rely on it)

```lean
namespace MobilityMatters.Common
/-- A Look–Compute–Move system over entities `ι`. -/
structure System (ι : Type*) where
  Pos   : Type*   -- where an entity is (a point, a node, an amoebot's head/tail)
  Light : Type*   -- the part of an entity's memory others can see (`Unit` if none)
  Snap  : Type*   -- what an entity takes in Look
  Act   : Type*   -- what Compute outputs (a destination, a port, an expansion, stay/stop)
  Adv   : Type*   -- the adversary's per-round choices (frames, non-rigid stops, ...)
  look  : Adv → (ι → Pos × Light) → ι → Snap
  move  : Adv → (ι → Pos × Light) → ι → Act → Pos
/-- An algorithm with internal state `S`: the same for every entity (anonymous). -/
structure Algorithm (sys : System ι) (S : Type*) where
  init    : S
  initLight : sys.Light
  compute : S → sys.Snap → S × sys.Light × sys.Act
```
A configuration is `ι → (sys.Pos × sys.Light) × S`.  `Common.step sys alg active adv c`
updates the active entities and leaves the others unchanged; an `Execution` is a sequence of
configurations, a `RoundSchedule`, and an adversary sequence, with `c (t+1) = step ...`.
`ExecUnder sched` restricts the schedule by a predicate (`IsFSync`, `IsSSync`, ...).

## Layer 1 — domains (instances of layer 0)

| dir | contents |
|---|---|
| `Graphs/Topology.lean` | port-labelled graphs; rings (oriented/unoriented), paths, grids, tori, trees, hypercubes; distances |
| `Graphs/Robots.lean` | `System` for robots on graphs (luminous robots, φ-hop views, exclusivity/towers) |
| `Graphs/AgentsRound.lean` | `System` for mobile agents (co-located communication, ports, whiteboards, tokens) |
| `Plane/LCM.lean` | `System` for robots in ℝ² (local frames, rigid / non-rigid moves, visibility radius) |
| `Matter/LCM.lean` | `System` for amoebots (expansion/contraction on the triangular lattice) |
| `Search/` | continuous trajectories (no rounds): linear search, evacuation, patrolling |

## Layer 2 — `MobilityMatters/Survey/<Family>/`: variants are generated, not written

A variant **is** a combination of assumption values plus its family's goal and measures.
So nobody writes a variant's model by hand:

* each assumption value is a **modifier** of the engine of its layer (what a robot sees, what
  it may remember, how it moves, which executions count), written once and tagged
  `-- atlas: scope/axis/value`; modifiers of different axes compose;
* each layer has one **assembler** `<axis values> → Formalization.Model`, in
  `MobilityMatters/Assemble/`: the composed engines `GraphAgents/Compose.lean`,
  `Plane/Compose.lean` and `Search/Compose.lean` (each builds the model from one value file per
  assumption, `Assemble/<Engine>/Assumptions/`, over the engine's `Core.lean`), and
  `GraphRobots.lean` and `Matter.lean`; each axis an assembler handles is marked
  `-- assembles: <axis>` (the progress page counts them; for the three composed engines it
  keeps the marks of the retired files, `site/build_progress.py`);
* the **legacy engines** `Assemble/GraphAgents.lean`, `Plane.lean`, `Search.lean` and their side
  engines (`GraphAgentsTeam`, `GraphAgentsDelay`, `GraphAgentsDynCap`,
  `GraphAgentsArbitraryLabels`, `GraphAgentsDynamic`, `PlaneArbitraryLights`, `PlaneAsync`) were
  the assemblers of these three layers until the split by assumption (13 Nov 2026).  After the
  migration of every proof to the composed engines (hub tasks 89 and 90) they served only as the
  reference of the equality checks "composed model = legacy model"; on 17 Nov 2026 (hub task
  139) they and those checks were **retired** to `archive/legacy-engines-2026-11-17/`, which is
  outside the library and is not built.  The library has no legacy reference engine any more:
  the composed model is the only model of a variant;
* each family has `Survey/<Family>/Goal.lean`: its goal(s) and measures (rounds, epochs,
  moves, competitive ratio), and its defaults (the survey's `standard` values and the axes it
  ignores);
* `scripts/formalize.py` **generates** `model_<variant> := assemble (axes ∪ defaults) goal`,
  with `assumptions := Claims.<ns>.assumptions_<variant>`.

What is left by hand is the proofs.  A result's **preconditions** (`n ≥ 10`, "`n` known",
sides `≥ kφ + 1`, a designated start) are hypotheses of that result's obligation, not part of
the model.  Hidden assumptions that only the paper states are found by reading the paper,
and recorded as preconditions.

* `Survey/<Family>/Proofs.lean`: the obligations proved, refuted, or stated (`stmt_…`) with
  partial results.
* `verify/survey/<family>.md`: one row per obligation (status, Lean name, paper).

`Survey/Axes.lean` maps each `(axis, value)` of the survey's data to its Lean component, so that
every assumption is accounted for exactly once.

## Rules

No `sorry`, `axiom`, `native_decide`, `opaque`, `implemented_by`, `unsafe`; theorems use only
`propext`, `Classical.choice`, `Quot.sound`.  Docstrings in the survey's terminology, citing
the paper and section.  `Claims.lean` is generated (`scripts/formalize.py`): never edit it.

## Task 15 review corrections (14 Nov 2026)

Per-assumption value files are maintained by hand. The historical scratch writer
`ownscratch/assumption-split-agents/write_assumptions.py` is not authoritative:
it omits communication.hHop and the Dynamics readings. Model generation remains
authoritative for generated variant models.

L1: composeDelay, composeDelayAnon, composeArbitrary, composeDirected, composeCap
and PlaneArbitraryLights.Compose.composeT have closed per-variant equalities only,
not general equality theorems for every parts record and goal.
L2: directed variants record sixteen meanings but read only communication.hHop;
the remaining model conditions are fixed in DirectedCore.
L3: dynamic capabilities come from generator literals (DYN_CAPS), not communication
assumption files, and faults are fixed to NoFaults.

Audit correction: 49 theorems and 2 definitions were restated in place. The definitions
are KnownMemoryBridge.asStopAlgorithm and KnownGraphWitness.knownAlgorithm; include
Survey/Exploration/KnownGraphWitness.lean in the inventory. Changed definition bodies
also include Dispersion/TeamShapes.modelT_ring and StopImpossibleParts.idleSolver.
D5 is cosmetic and remains unchanged. No new theorem or general side-builder equality
is claimed by these documentation corrections.

## Dependency rules (17 Dec 2026)

Imports go downward only, through these layers (lowest first):

1. **Foundation**: `Basic`, `Common/`, `Graphs/`, `Plane/`, `Matter/`, `Search/`, `Problems`,
   `Specs`, `Results`. No import from any layer below in this list.
2. **Engines and framework**: `Assemble/`, `Formalization/Framework/`.
3. **Shared mathematics**: `Theorems/`, `Papers/`, `Techniques/`. A theorem here is stated without
   reference to a survey row and may be used by any family. It does not import a family.
4. **Families**: `Survey/<Family>/`: the goal, the generated models, and the proofs of the rows.
   A family does not import another family. What two families share moves to layer 3 (or to the
   engine), in a directory named after the mathematics, not after a family.
5. **Generated statements**: `Formalization/Claims/`, `Formalization/Bound/` and
   `Survey/<Family>/Models/` are written by the generators and are never edited by hand.

`scripts/check_layers.py` checks rules 1, 3 and 4 from the `import` lines. The violations that
existed on 17 Dec 2026 are listed in `scripts/layer_baseline.json` (2 foundation imports upward,
4 theorems importing a family, 303 imports between families, 7 pairs of families importing each
other). The script fails on any import that breaks a rule and is not in that list, so the count
only goes down; hub tasks 4642 to 4648 remove the first of them.

## How a row is proved

A survey row is a generated statement over the variant's model. Its proof file should be short:
it names the technique, supplies the row's data (the program, the hard instance, the constants),
and applies the technique's theorem.

* The techniques are catalogued in the hub (`techniques/catalog.json`, 133 entries): each has the
  statement shapes it applies to, a recipe, and the lemmas that carry it.
* A lemma that carries a technique is stated once. If it serves one family it lives in that
  family's lemma files; if it serves several it lives in layer 3.
* A helper proved again under another name in a second file is a defect. On 17 Dec 2026 the
  catalogue counted 886 helper statements with 4,003 copies (3,117 redundant, 1,275 of them in
  `UniformCircleFormation` and 1,091 in `GatheringObliviousGraphs`). Hub tasks 4621 to 4641 remove
  the first 999.

## Checkpoints

A checkpoint is a tag `checkpoint-<date>` on a commit for which, in a clean checkout: every
committed module builds, no file has `sorry`, `scripts/audit_axioms.lean` reports no axiom beyond
`propext`, `Classical.choice`, `Quot.sound`, `scripts/generate_models.py --check` and
`scripts/check_reachable.py` pass. The hub keeps the database snapshot and a manifest of the same
date in `builds/checkpoints/`. First checkpoint: `checkpoint-2026-12-17`.
