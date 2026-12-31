module

public import MobilityMatters.Survey.CollaborativeExploration.TeamShapes
public import MobilityMatters.Assemble.CollaborativeExplorationCore
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeSilent

@[expose] public section

/-!
# Silent agents on trees: the precondition the lower bound needs (6 Nov 2026)

The survey records, on the variant `tree-silent` of `collaborative-exploration`, the lower
bound of [Fraigniaud2006Collective] (Theorem 5.1, time `Ω(k)·optimal`) under the
precondition **"each agent knows only what it explored itself"**.  In the source's
scenario without communication, "all robots are oblivious of each other and do not
communicate at all. This means that at each step, every robot knows only the route it
traversed until this point (which is the sequence of exit and entry port numbers), and
degrees of all nodes it visited" (§1.1).

The generated obligation `obligation_lb_Fraigniaud2006Collective_tree_silent_0` is
`CompetitiveLower` over **every** admitted algorithm: the precondition is only a comment.
The model's `communication = none` is the atlas's level 0 ("silent agents; only see how
many agents are co-located", `Graphs.silentView`): `GraphUniformProgram.Silent` hides the
memories of the co-located agents and keeps their **number** (`GraphUniformView.extra`).
So the generated statement quantifies over agents the source's theorem does not cover.

This file states the source's precondition as a predicate on uniform programs
(`CountBlind`: the program reads neither the co-located memories nor their number) and
records the two facts that fix the status of the row:

* `cnUniform_countBlind` — the solver of row 7 (CHOOSE-NEXT) is count-blind, so a lower
  bound restricted to count-blind programs would be non-vacuous;
* `countReader_admissible`, `countReader_not_countBlind` — the model admits, on
  `tree-silent`, a silent program whose action depends on the number of co-located agents:
  the generated `CompetitiveLower` also ranges over such programs, which the source's
  argument does not handle.

**The restricted statement (6 Nov 2026).**  The generator now states the row over a class of
programs (`PROGRAM_CLASS` of `scripts/formalize.py`, `Model.onPrograms`): the obligation takes
the class as a parameter `programs`, and the binding is `countBlindClass` (the count-blind
programs of the generated model), with the solver of row 7 in the class
(`countBlindClass_met`), so the restricted row is not vacuous.  `row8_statement` and
`row9_statement` are the two rows, bound.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.TeamShapes
open MobilityMatters.Survey.CollaborativeExploration.TreeClaims

/-! ## The family's measures over the composed models (task 90)

The measures of `Assemble/CollaborativeExploration.lean` (`moveBound`, `uniformMeasures`,
`measures`) over the parts of the axes (`Compose.partsOf`) and the composed builders `composeU`,
`composeT`. This file imports only `Assemble/CollaborativeExplorationCore.lean` (the import budget
of the `TreeSilent*` files), so it states them here; they are the family's definitions by `rfl`
(`RestateCheck.partsMoveBound_eq_moveBound`, `partsUniformMeasures_eq_uniformMeasures`,
`partsMeasures_eq_measures`, task 90 round 3). -/

/-- The uniform bound on the moves granted until exploration (the family's `moveBound`, over
the parts of the axes). -/
def partsMoveBound (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team) (b : ℕ) : Prop :=
  ∀ e : GraphAgentExecution a w,
    (partsOf axes collaborativeExplorationGoal).timing.predicate e.sched →
    sequential e →
    e.conf 0 = (partsOf axes collaborativeExplorationGoal).initialConf w a.program h →
    (partsOf axes collaborativeExplorationGoal).execOk axes w h e →
    ∃ T, Specs.TeamExploresBy (agentPosition e) T ∧ moves e T ≤ b

/-- The family's measures for the composed uniform model (the family's `uniformMeasures`, over
the parts of the axes). -/
noncomputable def partsUniformMeasures (axes : GraphAgentAxes) :
    MobilityMatters.Formalization.CollaborativeBounds.Measures
      (composeU axes collaborativeExplorationGoal false
        (partsOf axes collaborativeExplorationGoal)) where
  depth := depth
  maxDegree := maxDegree
  movesAtMost := fun u w b =>
    partsMoveBound axes (u.1.runAlgorithm w.team) w (Nat.max_eq_right w.hteam) b
  offlineTime := offlineTime

/-- Without a known bound on the size, the composed team model is the composed uniform one. -/
theorem composeT_eq_composeU (axes : GraphAgentAxes) (h : axes.knowledge ≠ .boundN) :
    composeT axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal) =
      composeU axes collaborativeExplorationGoal false
        (partsOf axes collaborativeExplorationGoal) := by
  have hkb : (partsOf axes collaborativeExplorationGoal).knowledge.knowsBound = false := by
    rw [partsOf_knowledge]
    cases hk : axes.knowledge
    case boundN => exact absurd hk h
    all_goals rfl
  unfold composeT
  rw [hkb]
  rfl

/-- The family's measures for the composed team model (the family's `measures`, over the parts
of the axes). -/
noncomputable def partsMeasures (axes : GraphAgentAxes) (h : axes.knowledge ≠ .boundN) :
    MobilityMatters.Formalization.CollaborativeBounds.Measures
      (composeT axes collaborativeExplorationGoal false
        (partsOf axes collaborativeExplorationGoal)) := by
  rw [composeT_eq_composeU axes h]
  exact partsUniformMeasures axes

/-- **The source's precondition** ("each agent knows only what it explored itself"), on a
uniform program: its Compute reads neither the memories of the co-located agents nor how
many of them there are. -/
def CountBlind (u : GraphUniformProgram) : Prop :=
  ∀ D s v, u.compute D s v = u.compute D s {v with others := 0, extra := 0}

/-- A count-blind program is silent. -/
theorem CountBlind.silent {u : GraphUniformProgram} (h : CountBlind u) : u.Silent := by
  intro D s v
  rw [h D s v, h D s {v with others := 0}]

/-- **The solver of row 7 is count-blind**: CHOOSE-NEXT reads only the entry port, the
degree, the arrival ports and its own memory. -/
theorem cnUniform_countBlind : CountBlind cnUniform := by
  intro D s v
  rfl

/-- A silent program that reads the number of co-located agents: it stays while it is
alone and stops for good when it is not. -/
def countReader : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ _ v => (0, v.own, if v.extra ≤ 1 then .stay else .terminate)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- **The model admits it on `tree-silent`**: it ignores the co-located memories, so it is
silent, which is all `communication = none` asks. -/
theorem countReader_admissible :
    axes_tree_silent.communication = .none → countReader.Silent := by
  intro _ D s v
  rfl

/-- **It is not count-blind**: with two agents at its node it stops, with none it stays. -/
theorem countReader_not_countBlind : ¬ CountBlind countReader := by
  intro h
  let v : GraphUniformView (GraphAgentMem 1 1) (Fin 1) ℕ ℕ :=
    { entry := none, degree := 0, arrival := id, own := ⟨⟨none, 0⟩, none, ()⟩, others := 0,
      board := 0, extra := 2 }
  have := congrArg (fun x => x.2.2) (h 1 (⟨0, Nat.one_pos⟩ : Fin 1) v)
  simp [countReader, v] at this

/-- **The gap, in one statement**: on the model of `tree-silent`, some admissible uniform
program is not count-blind, while the solver of row 7 is. -/
theorem tree_silent_admits_count_readers :
    (∃ u : (partsOf axes_tree_silent collaborativeExplorationGoal).UniformAlgo,
        ¬ CountBlind u.1) ∧
      CountBlind (cnU axes_tree_silent).1 :=
  ⟨⟨⟨countReader, countReader_admissible⟩, countReader_not_countBlind⟩,
    cnUniform_countBlind⟩

/-! ## The class on the generated model, and its solver -/

/-- **The source's precondition on the generated model** of `tree-silent`: the count-blind
uniform programs.  The binding of the parameter `programs` of rows 8 and 9. -/
def countBlindClass (u : model_tree_silent.Algo) : Prop :=
  CountBlind (show (partsOf axes_tree_silent collaborativeExplorationGoal).UniformAlgo from u).1

/-- **The class has a solver: row 7's.**  CHOOSE-NEXT, run by every agent (`cnU`), is
count-blind (`cnUniform_countBlind`), is admitted on the rooted path of two nodes, and explores
every admitted instance (`TreeClaims.cnTeam_solves`).  So the row restricted to the class is
not vacuous. -/
theorem countBlindClass_met : model_tree_silent.ProgramsMet countBlindClass := by
  refine ⟨(cnU axes_tree_silent : (partsOf axes_tree_silent collaborativeExplorationGoal).UniformAlgo),
    cnUniform_countBlind,
    ⟨twoPathTeam 1 le_rfl, (composeU_admits axes_tree_silent collaborativeExplorationGoal false _ _ _).2
      (twoPathTeam_ok axes_tree_silent rfl rfl rfl rfl rfl rfl 1 le_rfl)⟩, fun w hw => ?_⟩
  have hleg : (compose axes_tree_silent collaborativeExplorationGoal false
      (partsOf axes_tree_silent collaborativeExplorationGoal)).admits
      (cnTeamAlgo axes_tree_silent w.team w.hteam) w := by
    have := ((composeU_run_transfer axes_tree_silent collaborativeExplorationGoal _
      (cnU axes_tree_silent) w).1).1 hw
    rwa [cnU_run _ _ w.hteam] at this
  change (compose axes_tree_silent collaborativeExplorationGoal false
      (partsOf axes_tree_silent collaborativeExplorationGoal)).Solves
    ((partsOf axes_tree_silent collaborativeExplorationGoal).uniformRun (cnU axes_tree_silent) ()
      w.team) w
  rw [cnU_run _ _ w.hteam]
  exact cnTeam_solves axes_tree_silent rfl rfl w.team w.hteam w hleg

/-- **Row 8, bound**: the generated lower bound over the generated model, the family's
measures and the count-blind programs.  STATED ONLY. -/
def row8_statement : Prop :=
  Claims.collaborative_exploration.obligation_lb_Fraigniaud2006Collective_tree_silent_0
    model_tree_silent model_tree_silent_assumptions
    (partsMeasures axes_tree_silent (by decide))
    countBlindClass

/-- **Row 9, bound**: the tightness, whose lower half is row 8.  STATED ONLY. -/
def row9_statement : Prop :=
  Claims.collaborative_exploration.obligation_optimal_time_tree_silent
    model_tree_silent model_tree_silent_assumptions
    (partsMeasures axes_tree_silent (by decide))
    countBlindClass

end MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition

#print axioms MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition.tree_silent_admits_count_readers
#print axioms MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition.countBlindClass_met
