module

public import MobilityMatters.Survey.CollaborativeExploration.TreeClaims

@[expose] public section

/-! One CHOOSE-NEXT program explores every admitted tree for every positive team.
These qualitative lemmas do not establish the generated time bounds. -/
namespace MobilityMatters.Survey.CollaborativeExploration.TeamShapes

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.TreeClaims
open MobilityMatters.Survey.Exploration.ChooseNext

noncomputable def cnUniform : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D _ snap =>
    if h : cnPort snap.entry snap.degree < snap.degree ∧ cnPort snap.entry snap.degree < D then
      (0, ⟨⟨some (snap.arrival ⟨_, h.2⟩), 0⟩, snap.own.label, ()⟩, .leave ⟨_, h.2⟩)
    else (0, snap.own, .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The index-free CHOOSE-NEXT rule is silent (`GraphUniformProgram.Silent`): its `compute` step never
depends on the number of other robots at the node, so it is admissible when the axes allow no
communication. -/
theorem cnUniform_admissible (axes : GraphAgentAxes) :
    axes.communication = .none → cnUniform.Silent := by
  intro _ D s v
  rfl

noncomputable def cnU (axes : GraphAgentAxes) :
    (partsOf axes collaborativeExplorationGoal).UniformAlgo :=
  ⟨cnUniform, fun _ _ _ _ => rfl⟩

/-- Running the uniform program `cnU` with a team of `k ≥ 1` robots gives exactly the team algorithm
`cnTeamAlgo axes k hk`. This lets the team-size-specific correctness proofs transfer to `cnU`;
it is used in `cnU_claim` and in the TreeSilentCompetitive and TreeSilentPrecondition files. -/
theorem cnU_run (axes : GraphAgentAxes) (k : ℕ) (hk : 1 ≤ k) :
    (partsOf axes collaborativeExplorationGoal).uniformRun (axes := axes)
      (goal := collaborativeExplorationGoal) (epochs := false) (cnU axes) () k =
      cnTeamAlgo axes k hk := by
  cases k with
  | zero => omega
  | succ k =>
    apply Subtype.ext
    rfl

/-- The same index-free rule explores every admitted tree instance, across all teams. -/
theorem cnU_claim (axes : GraphAgentAxes) (htopo : axes.topology = .tree)
    (hfaults : axes.faults = .none) (hknowledge : axes.knowledge ≠ .boundN)
    (w₀ : GraphAgentInstance)
    (hw₀ : (partsOf axes collaborativeExplorationGoal).instanceOk axes w₀) :
    ClaimT (composeT axes collaborativeExplorationGoal false
        (partsOf axes collaborativeExplorationGoal))
      (.atLeast (fun _ => 1)) .finite .finite .finite := by
  have hkb : (partsOf axes collaborativeExplorationGoal).knowledge.knowsBound = false := by
    rw [partsOf_knowledge]
    cases hk : axes.knowledge
    case boundN => exact absurd hk hknowledge
    all_goals rfl
  unfold composeT
  rw [hkb]
  refine ⟨cnU axes, 0, ⟨w₀, (composeU_admits _ _ _ _ _ _).2 hw₀, w₀.hteam⟩,
    trivial, trivial, trivial, ?_⟩
  intro w hw
  change (compose axes collaborativeExplorationGoal false
      (partsOf axes collaborativeExplorationGoal)).Solves
    ((partsOf axes collaborativeExplorationGoal).uniformRun (cnU axes) () w.team) w
  rw [cnU_run _ _ w.hteam]
  exact cnTeam_solves axes htopo hfaults w.team w.hteam w
    ⟨rfl, (composeU_admits _ _ _ _ _ _).1 hw.1⟩

theorem row_tree_global :
    ClaimT model_tree_global (.atLeast (fun _ => 1)) .finite .finite .finite :=
  cnU_claim axes_tree_global rfl rfl (by decide) (twoPathTeam 1 le_rfl)
    (twoPathTeam_ok axes_tree_global rfl rfl rfl rfl rfl rfl 1 le_rfl)

theorem row_tree_async_global :
    ClaimT model_tree_async_global (.atLeast (fun _ => 1)) .finite .finite .finite :=
  cnU_claim axes_tree_async_global rfl rfl (by decide) (twoPathTeam 1 le_rfl)
    (twoPathTeam_ok axes_tree_async_global rfl rfl rfl rfl rfl rfl 1 le_rfl)

theorem row_tree_n_agents :
    ClaimT model_tree_n_agents (.atLeast (fun _ => 1)) .finite .finite .finite :=
  cnU_claim axes_tree_n_agents rfl rfl (by decide) (twoPathTeam 2 (by decide))
    cnTeam_admits_twoPath_n_agents.1.2

#print axioms cnU_claim
end MobilityMatters.Survey.CollaborativeExploration.TeamShapes
