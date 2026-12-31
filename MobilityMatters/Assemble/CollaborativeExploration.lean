module

public import MobilityMatters.Assemble.CollaborativeExplorationCore
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Formalization.CollaborativeBounds

@[expose] public section

/-! Measures for collaborative exploration and their uniform-program interpretation.

The legacy-free definitions (`depth`, `maxDegree`, `moves`, `sequential`, `OfflinePlan`,
`OfflineBound`, `offlineTime`, `offlineTime_spec`, `offlineTime_min`) are in
`Assemble/CollaborativeExplorationCore.lean` (task 90, 16 Nov 2026), same namespace and names.

**Composed engine (task 90, round 3, 16 Nov 2026).** The readings below are over the parts of the
axes (`Compose.partsOf axes collaborativeExplorationGoal`) and the composed builders `composeU`,
`composeT` (`Assemble/GraphAgents/Compose.lean`), not over the legacy team assembler
(`assembleUniform`, `assembleT` of `GraphAgentsTeam`); the names and arguments are unchanged.
The checks are in `Assemble/GraphAgents/RestateCheck.lean` (section `r3_collab`): `moveBound_eq`
(equal to the legacy `moveBound`, for every axes record), `uniformMeasures_fields` (the fields agree
with the legacy `uniformMeasures`, for every axes record), and `measures_*_eq` (equal to the legacy
`measures` by `rfl` at every variant of the family outside `bound-n`). -/

namespace MobilityMatters.Assemble.CollaborativeExploration

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

/-- Uniform bound on the moves granted (activations) until exploration, independent of
idle rounds, for sequential schedules admitted by the timing and execution predicates
(the meanings of the axes, `partsOf axes collaborativeExplorationGoal`). -/
def moveBound (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team) (b : ℕ) : Prop :=
  ∀ e : GraphAgentExecution a w,
    (partsOf axes collaborativeExplorationGoal).timing.predicate e.sched →
    sequential e →
    e.conf 0 = (partsOf axes collaborativeExplorationGoal).initialConf w a.program h →
    (partsOf axes collaborativeExplorationGoal).execOk axes w h e →
    ∃ T, Specs.TeamExploresBy (agentPosition e) T ∧ moves e T ≤ b

/-- The family's measures for the input-team model (`composeU`). Sequential fair
executions model the adversary that chooses one agent at a time. -/
noncomputable def uniformMeasures (axes : GraphAgentAxes) :
    MobilityMatters.Formalization.CollaborativeBounds.Measures
      (composeU axes collaborativeExplorationGoal false
        (partsOf axes collaborativeExplorationGoal)) where
  depth := depth
  maxDegree := maxDegree
  movesAtMost := fun u w b =>
    moveBound axes (u.1.runAlgorithm w.team) w
      (Nat.max_eq_right w.hteam) b
  offlineTime := offlineTime

/-- Without a known bound on the size, the composed team model is the composed uniform one, for
either reading of time (`epochs`). -/
theorem composeT_eq_composeU_of_ne_boundN (axes : GraphAgentAxes)
    (h : axes.knowledge ≠ .boundN) (epochs : Bool) :
    composeT axes collaborativeExplorationGoal epochs
        (partsOf axes collaborativeExplorationGoal) =
      composeU axes collaborativeExplorationGoal epochs
        (partsOf axes collaborativeExplorationGoal) := by
  have hkb : (partsOf axes collaborativeExplorationGoal).knowledge.knowsBound = false := by
    rw [partsOf_knowledge]
    cases hk : axes.knowledge
    case boundN => exact absurd hk h
    all_goals rfl
  unfold composeT
  rw [hkb]
  rfl

noncomputable def measures (axes : GraphAgentAxes) (h : axes.knowledge ≠ .boundN) :
    MobilityMatters.Formalization.CollaborativeBounds.Measures
      (composeT axes collaborativeExplorationGoal false
        (partsOf axes collaborativeExplorationGoal)) := by
  rw [composeT_eq_composeU_of_ne_boundN axes h false]
  exact uniformMeasures axes

end MobilityMatters.Assemble.CollaborativeExploration
