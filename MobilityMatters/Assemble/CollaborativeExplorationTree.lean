module

public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Formalization.CollaborativeLower

@[expose] public section

/-!
# Collaborative exploration: the tree class and the measures for either reading of time (task #53, 16 Nov 2026)

New, additive module (APPROVAL #53, notes of 16 Nov 2026). **Composed engine (task 90, round 3,
16 Nov 2026):** the worlds and measures are over the composed builders `composeT`, `composeU` at the
parts of the axes (`Compose.partsOf axes collaborativeExplorationGoal`), like the family's
`measures`, not over the legacy `assembleT`, `assembleUniform`; names and arguments are unchanged.
The legacy forms are kept verbatim in `Assemble/GraphAgents/RestateCheck.lean` (section
`r3_collab`, namespace `OldCETree`), with the checks `uniformMeasuresAt_fields` (every axes record
and `epochs`) and `*_eq` by `rfl` at the family's variants.

| Lean | content | status |
|---|---|---|
| `isTree`, `treeWorld` | the instance's graph is a tree (`SimpleGraph.IsTree`), on the worlds of `composeT` outside `bound-n` | definition |
| `treeMeasures` | `measures` with the tree class (`MeasuresTree`), for `large_global` and `large_local` | definition |
| `treeMeasures_toMeasures` | its measures are `measures` | PROVED (`rfl`) |
| `uniformMeasuresAt`, `measuresAt` | `measures` for `epochs = true` as well (the model of `tree_async_global`) | definition |
| `measuresAt_false` | `measuresAt axes h false = measures axes h` | PROVED (`rfl`) |
-/

namespace MobilityMatters.Assemble.CollaborativeExploration

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Formalization.CollaborativeBounds

/-- The instance's graph is a tree (the reading of the topology `tree`,
`Assumptions/Model/Topology/Tree.lean`, `Graphs.IsTreeTopology`, which is `SimpleGraph.IsTree`). -/
def isTree (w : GraphAgentInstance) : Prop := w.H.IsTree

/-- The tree predicate on the worlds of the composed team model. Outside the knowledge `bound-n`
the worlds are the instances themselves (`composeT_eq_composeU_of_ne_boundN`). -/
def treeWorld (axes : GraphAgentAxes) (h : axes.knowledge ≠ .boundN) :
    (composeT axes collaborativeExplorationGoal false
      (partsOf axes collaborativeExplorationGoal)).World → Prop := by
  rw [composeT_eq_composeU_of_ne_boundN axes h false]
  exact isTree

/-- The family's measures for the input-team assembler with either reading of time (`epochs`).
The measures do not read time, so they are the fields of `uniformMeasures` for both values; the
variant `tree_async_global` is assembled with `epochs = true`, which the family's `measures`
(`epochs = false`) does not cover. -/
noncomputable def uniformMeasuresAt (axes : GraphAgentAxes) (epochs : Bool) :
    Measures (composeU axes collaborativeExplorationGoal epochs
      (partsOf axes collaborativeExplorationGoal)) where
  depth := depth
  maxDegree := maxDegree
  movesAtMost := fun u w b =>
    moveBound axes (u.1.runAlgorithm w.team) w (Nat.max_eq_right w.hteam) b
  offlineTime := offlineTime

/-- `measures`, for either reading of time (`epochs`). Its fields (depth, maximum degree, move
bounds, offline time) do not read time, so they are the same for both values; `epochs` changes only
the model's `time` and `timeBounded` (DEVIATION 1 of task #53, accepted in FOLLOW-UP #53). -/
noncomputable def measuresAt (axes : GraphAgentAxes) (h : axes.knowledge ≠ .boundN)
    (epochs : Bool) : Measures (composeT axes collaborativeExplorationGoal epochs
      (partsOf axes collaborativeExplorationGoal)) := by
  rw [composeT_eq_composeU_of_ne_boundN axes h epochs]
  exact uniformMeasuresAt axes epochs

/-- With `epochs = false`, `measuresAt` is the family's `measures`. -/
theorem measuresAt_false (axes : GraphAgentAxes) (h : axes.knowledge ≠ .boundN) :
    measuresAt axes h false = measures axes h := rfl

/-- The family's measures (`measures`) with the class of tree instances. -/
noncomputable def treeMeasures (axes : GraphAgentAxes) (h : axes.knowledge ≠ .boundN) :
    MeasuresTree (composeT axes collaborativeExplorationGoal false
      (partsOf axes collaborativeExplorationGoal)) :=
  { measures axes h with tree := treeWorld axes h }

/-- The measures underneath `treeMeasures` are the family's `measures`, unchanged. -/
theorem treeMeasures_toMeasures (axes : GraphAgentAxes) (h : axes.knowledge ≠ .boundN) :
    (treeMeasures axes h).toMeasures = measures axes h := rfl

end MobilityMatters.Assemble.CollaborativeExploration
