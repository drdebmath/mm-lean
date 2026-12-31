module

public import MobilityMatters.Survey.MisAgents.Models.NoKnowledge
public import MobilityMatters.Survey.MisAgents.Models.Rooted
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# Sanity of the models of mis-agents: `model_no_knowledge` and `model_rooted` (hub task 1057)

The two sanity facts of the Step-1 contract of hub task 281 (part 2/3, condition 3 of the
ruling), for each of the two generated models
(`Survey/MisAgents/Models/NoKnowledge.lean`, `Survey/MisAgents/Models/Rooted.lean`):

* (a) **some algorithm solves an admitted instance.**  The instance `oneInst` has one node, no
  port (degree bound `D = 0`), the graph `⊥`, a team of one agent with the label `0`
  (`labelBound = 0`, so the label is below `1 + 1^2` and the label space `.powTeam 2` admits it),
  and it is rooted (a single agent).  The program `constFlagProg true` never moves and always
  says that its node is in the set; in every admitted run, from round `0` on, the set
  `{v0} = univ` is a maximal independent set of the graph, its node carries the agent, the flag
  says so, and the agent stands still (`Survey.MisAgents.GoalAt`).
* (b) **not every algorithm solves** -- in the strong form `∃ alg, ∀ w, admits → ¬ Solves`.
  The program `constFlagProg false` never says that its node is in the set.  On every admitted
  instance there is an admitted run (`constExec`: fully synchronous, fault-free, empty
  whiteboards, from the initial configuration); the graph is nonempty (it carries the agents),
  so a maximal independent set is nonempty, one of its nodes carries an agent (`S ⊆ Occupied`),
  and that agent's flag would have to be `true` (`no_goal_of_never`).

| source (hub task 281 contract, part 2/3) | Lean name | status |
|---|---|---|
| (a) `model_no_knowledge`: some algorithm solves an admitted instance | `no_knowledge_some_solves` | PROVED |
| (b) `model_no_knowledge`: one algorithm solves no admitted instance | `no_knowledge_not_all_solve` | PROVED |
| (a) `model_rooted`: some algorithm solves an admitted instance | `rooted_some_solves` | PROVED |
| (b) `model_rooted`: one algorithm solves no admitted instance | `rooted_not_all_solve` | PROVED |

Not a survey row: nothing is booked.
-/

namespace MobilityMatters.Survey.MisAgents.ModelSanity

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.MisAgents.Models
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound

/-! ## The programs, the instance, the run -/

/-- The program that never moves, never changes its memory, and always answers `b`. -/
def constFlagProg (b : Bool) : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ _ v => (0, v.own, .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, some b, none⟩⟩

/-- The port graph with one node and no port. -/
def onePG : PortGraph (Fin 1) 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ p => p.elim0
  rev := fun _ p => p
  rev_valid := fun _ p => p.elim0
  rev_spec := fun _ p => p.elim0

/-- The instance with one node and one agent, labelled `0`. -/
def oneInst : GraphAgentInstance where
  n := 1
  D := 0
  G := onePG
  H := ⊥
  hAdj := inferInstance
  compat := by
    intro v w
    simp only [SimpleGraph.bot_adj, false_iff, not_exists]
    exact fun p => p.elim0
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

theorem oneInst_connected : (oneInst.H).Connected := by
  have : Nonempty (Fin oneInst.n) := ⟨(0 : Fin 1)⟩
  exact ⟨fun u v => by rw [Subsingleton.elim (α := Fin 1) u v]⟩

/-- The one-node instance is admitted by `model_no_knowledge`. -/
theorem oneInst_ok_no_knowledge : parts_no_knowledge.instanceOk axes_no_knowledge oneInst := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [parts_no_knowledge, Assumptions.Model.Count.KLeN.meaning, oneInst, Graphs.AtMostNodes]
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show (0 : ℕ) < 1 + _; omega
  · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
  · trivial
  · exact oneInst_connected
  · exact fun _ => oneInst_connected
  · exact fun _ u v h => h.symm
  · show 1 ≤ 1; exact le_rfl
  · exact ComposeFacts.countable_ok oneInst
  · rfl
  · exact LabelSpaceOk.of_zero _ _ rfl

/-- The one-node instance is admitted by `model_rooted` (a single agent is rooted). -/
theorem oneInst_ok_rooted : parts_rooted.instanceOk axes_rooted oneInst := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [parts_rooted, Assumptions.Model.Count.KLeN.meaning, oneInst, Graphs.AtMostNodes]
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show (0 : ℕ) < 1 + _; omega
  · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
  · exact fun _ _ => rfl
  · exact oneInst_connected
  · exact fun _ => oneInst_connected
  · exact fun _ u v h => h.symm
  · show 1 ≤ 1; exact le_rfl
  · exact ComposeFacts.countable_ok oneInst
  · rfl
  · exact LabelSpaceOk.of_zero _ _ rfl

open MobilityMatters.Common in
/-- The **run** of `constFlagProg b` on any instance, from the initial configuration of the
parts: fully synchronous, the agents never move, the whiteboards are empty. -/
noncomputable def constExec (X : Parts) (b : Bool) (w : GraphAgentInstance) :
    Common.Execution (graphAgentSystem w ((constFlagProg b).runProgram w.team))
      (((constFlagProg b).runProgram w.team).toAlgorithm w) :=
  let p := (constFlagProg b).runProgram w.team
  let c : Common.Configuration (graphAgentSystem w p) p.stateType :=
    X.initialConf w p (Nat.max_eq_right w.hteam)
  { conf := fun _ => c
    sched := fun _ => Set.univ
    adv := fun _ => ⟨fun _ => 0, ()⟩
    step_eq := by
      intro t
      funext i
      have hi : i ∈ (Set.univ : Set (Fin p.agents)) := Set.mem_univ i
      have hcomp : (p.toAlgorithm w).compute (c i).2
          ((graphAgentSystem w p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i) =
          ((0 : Fin 1), (c i).1.2, (AgentAct.stay : AgentAct (Fin w.D))) := by
        simp only [GraphAgentProgram.toAlgorithm]
        rfl
      have hpos : (Common.step (graphAgentSystem w p) (p.toAlgorithm w) (Set.univ)
          ⟨fun _ => 0, ()⟩ c i).1.1 = (c i).1.1 := by
        refine (Common.step_active_position _ _ _ _ _ hi).trans ?_
        rw [hcomp]
        simp [graphAgentSystem, labelledAgentSystem]
      have hlight : (Common.step (graphAgentSystem w p) (p.toAlgorithm w) (Set.univ)
          ⟨fun _ => 0, ()⟩ c i).1.2 = (c i).1.2 := by
        refine (Common.step_active_light _ _ _ _ _ hi).trans ?_
        rw [hcomp]
      have hstate : (Common.step (graphAgentSystem w p) (p.toAlgorithm w) (Set.univ)
          ⟨fun _ => 0, ()⟩ c i).2 = (c i).2 := by
        refine (Common.step_active _ _ _ _ _ hi).trans ?_
        rw [hcomp]
        rfl
      have h : Common.step (graphAgentSystem w p) (p.toAlgorithm w) (Set.univ)
          ⟨fun _ => 0, ()⟩ c i = c i := by
        apply Prod.ext
        · apply Prod.ext
          · exact hpos
          · exact hlight
        · exact hstate
      exact h.symm }

/-- The run `constExec` has no faults. -/
theorem constExec_noFaults (X : Parts) (b : Bool) (w : GraphAgentInstance) :
    MobilityMatters.Common.NoFaults (constExec X b w).toRelaxed := by
  intro t i
  exact congrFun ((constExec X b w).step_eq t) i

/-! ## The goal: met by the agent that says yes on one node, missed by agents that never say yes -/

/-- If no agent ever says that it is in the set, the goal fails in every round on a nonempty
graph (as `Survey.MisAgents.not_goalAt_of_no_decision`, for any never-true decision). -/
theorem no_goal_of_never {V : Type*} {k : ℕ} {G : SimpleGraph V} [Nonempty V]
    (pos : Survey.MisAgents.AgentRun k V) (dec : ℕ → Fin k → Prop) (hdec : ∀ t a, ¬ dec t a)
    (t : ℕ) : ¬ Survey.MisAgents.GoalAt G pos dec t := by
  rintro ⟨S, hMIS, hS⟩
  obtain ⟨s, hs⟩ : S.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    by_cases hv : v ∈ S
    · exact ⟨v, hv⟩
    · obtain ⟨u, hu, -⟩ := hMIS.2 v hv
      exact ⟨u, hu⟩
  obtain ⟨-, hocc, hd⟩ := hS t le_rfl
  obtain ⟨a, ha⟩ := hocc hs
  exact hdec t a ((hd a).mpr (by rw [ha]; exact hs))

/-- Every run of `constFlagProg true` on the one-node instance meets the goal from round `0`. -/
theorem oneInst_goal (e : GraphAgentExecution ((constFlagProg true).runAlgorithm oneInst.team)
    oneInst) : misAgentsHoldsAt e 0 := by
  refine ⟨Set.univ, Survey.MisAgents.trivial_isMaximalIndependent, fun t' _ => ⟨?_, ?_, ?_⟩⟩
  · funext a
    exact Subsingleton.elim (α := Fin 1) _ _
  · intro v _
    exact ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)⟩,
      Subsingleton.elim (α := Fin 1) _ _⟩
  · exact fun _ => ⟨fun _ => Set.mem_univ _, fun _ => rfl⟩

/-! ## `model_no_knowledge` -/

/-- **(a)** Some algorithm solves an admitted instance of `model_no_knowledge`. -/
theorem no_knowledge_some_solves :
    ∃ alg w, model_no_knowledge.admits alg w ∧ model_no_knowledge.Solves alg w := by
  refine ⟨(⟨constFlagProg true, fun h => absurd h (by decide)⟩ : parts_no_knowledge.UniformAlgo),
    oneInst, ⟨rfl, oneInst_ok_no_knowledge⟩, ?_⟩
  change parts_no_knowledge.graphTask axes_no_knowledge
    ((constFlagProg true).runAlgorithm oneInst.team) oneInst
    (fun e => misAgentsRead (a := (constFlagProg true).runAlgorithm oneInst.team) (w := oneInst) e)
  refine ⟨rfl, ⟨?_, Parts.regBoundedOn_of_not_usesReg _ _ _ _ rfl⟩, ?_, ?_, ?_⟩
  · intro hn
    exact (Assumptions.Model.Communication.Local.isNone_iff.mp hn).elim
  · intro he
    change GraphAgentFamily.misAgents = .exploration at he
    cases he
  · intro he
    change GraphAgentFamily.misAgents = .rendezvous at he
    cases he
  · intro _ e _ _ _
    exact ⟨0, oneInst_goal e⟩

/-- **(b)** One algorithm (the flag always `false`) solves no admitted instance of
`model_no_knowledge`: the strong form. -/
theorem no_knowledge_not_all_solve :
    ∃ alg, ∀ w, model_no_knowledge.admits alg w → ¬ model_no_knowledge.Solves alg w := by
  refine ⟨(⟨constFlagProg false, fun h => absurd h (by decide)⟩ : parts_no_knowledge.UniformAlgo),
    fun w _ hs => ?_⟩
  obtain ⟨-, -, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  have hr : misAgentsRead (a := (constFlagProg false).runAlgorithm w.team) (w := w)
      (constExec parts_no_knowledge false w).toRelaxed :=
    hread (Nat.max_eq_right w.hteam) (constExec parts_no_knowledge false w).toRelaxed
      (fun _ => rfl) rfl
      ⟨constExec_noFaults _ _ _, fun _ _ _ => rfl, fun _ => rfl,
        fun h => absurd (h : GraphAgentFamily.misAgents = .blackHoleSearch) (by decide)⟩
  obtain ⟨t, hg⟩ := hr
  have : Nonempty (Fin w.n) := ⟨w.start ⟨0, w.hteam⟩⟩
  unfold misAgentsHoldsAt at hg
  refine no_goal_of_never _ _ ?_ t hg
  intro t a h
  exact Bool.false_ne_true h

/-! ## `model_rooted` -/

/-- **(a)** Some algorithm solves an admitted instance of `model_rooted`. -/
theorem rooted_some_solves :
    ∃ alg w, model_rooted.admits alg w ∧ model_rooted.Solves alg w := by
  refine ⟨(⟨constFlagProg true, fun h => absurd h (by decide)⟩ : parts_rooted.UniformAlgo),
    oneInst, ⟨rfl, oneInst_ok_rooted⟩, ?_⟩
  change parts_rooted.graphTask axes_rooted
    ((constFlagProg true).runAlgorithm oneInst.team) oneInst
    (fun e => misAgentsRead (a := (constFlagProg true).runAlgorithm oneInst.team) (w := oneInst) e)
  refine ⟨rfl, ⟨?_, Parts.regBoundedOn_of_not_usesReg _ _ _ _ rfl⟩, ?_, ?_, ?_⟩
  · intro hn
    exact (Assumptions.Model.Communication.Local.isNone_iff.mp hn).elim
  · intro he
    change GraphAgentFamily.misAgents = .exploration at he
    cases he
  · intro he
    change GraphAgentFamily.misAgents = .rendezvous at he
    cases he
  · intro _ e _ _ _
    exact ⟨0, oneInst_goal e⟩

/-- **(b)** One algorithm (the flag always `false`) solves no admitted instance of
`model_rooted`: the strong form. -/
theorem rooted_not_all_solve :
    ∃ alg, ∀ w, model_rooted.admits alg w → ¬ model_rooted.Solves alg w := by
  refine ⟨(⟨constFlagProg false, fun h => absurd h (by decide)⟩ : parts_rooted.UniformAlgo),
    fun w _ hs => ?_⟩
  obtain ⟨-, -, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  have hr : misAgentsRead (a := (constFlagProg false).runAlgorithm w.team) (w := w)
      (constExec parts_rooted false w).toRelaxed :=
    hread (Nat.max_eq_right w.hteam) (constExec parts_rooted false w).toRelaxed
      (fun _ => rfl) rfl
      ⟨constExec_noFaults _ _ _, fun _ _ _ => rfl, fun _ => rfl,
        fun h => absurd (h : GraphAgentFamily.misAgents = .blackHoleSearch) (by decide)⟩
  obtain ⟨t, hg⟩ := hr
  have : Nonempty (Fin w.n) := ⟨w.start ⟨0, w.hteam⟩⟩
  unfold misAgentsHoldsAt at hg
  refine no_goal_of_never _ _ ?_ t hg
  intro t a h
  exact Bool.false_ne_true h

end MobilityMatters.Survey.MisAgents.ModelSanity
