module

public import MobilityMatters.Assemble.GraphAgents.WritableBoard
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# Two-node witnesses for writable whiteboards

| Source | Lean name | Status |
| --- | --- | --- |
| Cosson2025Asynchronous §3.1 pp. 7–8 and App. A p. 18 | `origin_reads_write`, `origin_goal_witness`, `origin_goal_failure` | PROVED (two-node model checks) |
| Fraigniaud2006Collective §1.1 p. 167 | `arrival_coarrival_reads_batch`, `arrival_goal_witness`, `arrival_goal_failure` | PROVED (two-node model checks) |
| generated models (non-vacuity) | `modelTreeAsyncWhiteboards_solves`, `modelTreeWhiteboards_solves` | PROVED (one robot, two-node path, all admitted runs) |
| Cosson2025Asynchronous Thm. 3.1 and Fraigniaud2006Collective Thm. 4.1 p. 175 | survey bounds | NOT STATED here |

The origin schedule activates robot 0 once and robot 1 in every subsequent round; both
robots walk, so every grant is a traversal. The arrival schedule activates the whole team
in every round. The model-level facts quantify over every admitted run of the generated
models: under the sequential reading these are all singleton schedules.
-/

namespace MobilityMatters.Assemble.GraphAgents.WritableBoard

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphAgents.Compose

noncomputable section

/-! ## The generated variants

The axes and parts below are those that `generate_models.py` emits for
`collaborative-exploration/tree-async-whiteboards` and `tree-whiteboards` once the
#365 Step 2b routes them to `composeWhiteboardU` (preview of the patched generator), field
for field. The generated `model_tree_async_whiteboards` and `model_tree_whiteboards` are
`modelTreeAsyncWhiteboards` and `modelTreeWhiteboards` by `rfl` (`familyGoal` is
`collaborativeExplorationGoal`). -/

/-- The axes of `tree-async-whiteboards`, as generated. -/
def axesTreeAsyncWhiteboards : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .async
  nodeMemory := .whiteboard
  nodeIds := .labelled
  topology := .tree
  initial := .rooted
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide
  labelSpace := .any

/-- The parts of `tree-async-whiteboards`, as generated. -/
noncomputable def partsTreeAsyncWhiteboards : Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.Whiteboard.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning

/-- The axes of `tree-whiteboards`, as generated. -/
def axesTreeWhiteboards : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .sync
  nodeMemory := .whiteboard
  nodeIds := .labelled
  topology := .tree
  initial := .rooted
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide
  labelSpace := .any

/-- The parts of `tree-whiteboards`, as generated. -/
noncomputable def partsTreeWhiteboards : Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.Whiteboard.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning

/-- The sequential model of `tree-async-whiteboards` (Cosson2025Asynchronous). -/
noncomputable def modelTreeAsyncWhiteboards : Model :=
  composeWhiteboardU .origin true axesTreeAsyncWhiteboards collaborativeExplorationGoal false
    partsTreeAsyncWhiteboards

/-- The synchronous model of `tree-whiteboards` (Fraigniaud2006Collective). -/
noncomputable def modelTreeWhiteboards : Model :=
  composeWhiteboardU .arrival false axesTreeWhiteboards collaborativeExplorationGoal false
    partsTreeWhiteboards

def axes (serial : Bool) : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := if serial then .async else .sync
  nodeMemory := .whiteboard
  nodeIds := .labelled
  topology := .tree
  initial := .rooted
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  crashes := 0
  faultsConsistent := fun _ => rfl
  labelSpace := .any

def parts (serial : Bool) : Parts :=
  partsOf (axes serial) collaborativeExplorationGoal

abbrev robot0 : Fin 2 := 0
abbrev robot1 : Fin 2 := 1
abbrev root : Fin 2 := 0
abbrev leaf : Fin 2 := 1

abbrev world : GraphAgentInstance :=
  { ComposeFacts.twoPathInstance with start := fun _ => root, labelsVisible := true }

abbrev probe (walk : Bool) : WUniformProgram where
  toUniform := {
    states := 1
    hstates := by decide
    dataStates := 1
    hdata := by decide
    init := 0
    initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
    compute := fun D s v =>
      (s, v.own, if hp : walk = true ∧ 0 < D ∧ 0 < v.degree then
        .leave ⟨0, hp.2.1⟩ else .stay)
    output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩ }
  write := fun _ _ v => if walk && (v.own.label == some 0) then some 7 else none

abbrev program (walk : Bool) : WProgram where
  toProgram := {
    (probe walk).toUniform.runProgram 2 with
    agents := 2
    hagents := by decide
    compute := fun D s v => (probe walk).toUniform.compute D s (collapseView v) }
  write := fun D s v => (probe walk).write D s (collapseView v)

def model (pl : WritePlace) (serial : Bool) : Model :=
  composeWhiteboardU pl serial (axes serial) collaborativeExplorationGoal false (parts serial)

def algorithm (pl : WritePlace) (serial walk : Bool) : (model pl serial).Algo :=
  ⟨probe walk, fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

private theorem model_admits (pl : WritePlace) (serial walk : Bool) :
    (model pl serial).admits (algorithm pl serial walk) world := by
  change world.team = (program walk).toProgram.agents ∧
    (parts serial).instanceOk (axes serial) world
  have tree : world.H.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨ComposeFacts.twoPath_connected, ?_⟩
    change Nat.card ((⊤ : SimpleGraph (Fin 2)).edgeSet) + 1 = Nat.card (Fin 2)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
  refine ⟨rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, tree, fun _ => ComposeFacts.twoPath_connected, ?_,
    ?_, ?_, rfl, ?_⟩
  · exact (by decide : 1 ≤ 2)
  · intro i j heq
    exact Fin.ext heq
  · intro i
    exact i.isLt
  · exact ⟨by decide, by decide, fun _ => rfl⟩
  · exact fun _ _ => rfl
  · exact fun _ _ _ h => h.symm
  · exact (by decide : 1 ≤ 2)
  · exact (inferInstance : Countable (Fin 2))
  · exact (trivial : True)

def sched (serial : Bool) (t : ℕ) : Set (Fin 2) :=
  if serial then {if t = 0 then 0 else 1} else Set.univ

def trace (pl : WritePlace) (serial walk : Bool) :
    ℕ → WConfiguration (program walk) world × AgentEnv (Fin world.n) ℕ Unit
  | 0 => ((parts serial).initialConf world (program walk).toProgram rfl, ⟨0, ()⟩)
  | t + 1 =>
    let (c, env) := trace pl serial walk t
    (step _ ((program walk).toProgram.toAlgorithm world) (sched serial t) env c,
      ⟨boardStep pl false (sched serial t) env c, ()⟩)

def execution (pl : WritePlace) (serial walk : Bool) : WExecution (program walk) world where
  conf t := (trace pl serial walk t).1
  sched := sched serial
  adv t := (trace pl serial walk t).2

private theorem admitted (pl : WritePlace) (serial walk : Bool) :
    AdmittedRun pl serial (axes serial) (parts serial) (A := program walk) rfl
      (execution pl serial walk) := by
  refine ⟨?_, rfl, ⟨⟨?_, False.elim, ?_, ?_⟩, rfl, fun _ => rfl⟩⟩
  · cases serial
    · exact fun _ => rfl
    · intro t
      refine ⟨if t = 0 then 0 else 1, rfl, ?_⟩
      cases walk
      · refine Or.inr fun j ⟨p, hp, _⟩ => ?_
        change AgentAct.stay = AgentAct.leave p at hp
        cases hp
      · exact Or.inl ⟨⟨0, Nat.one_pos⟩, rfl, Nat.one_pos⟩
  · exact fun _ _ => rfl
  · exact fun h => nomatch h
  · exact fun h => nomatch h

private theorem first_move (pl : WritePlace) (serial : Bool) :
    agentPosition (execution pl serial true) 1 robot0 = leaf := by
  have h : (0 : Fin 2) ∈ sched serial 0 := by cases serial <;> simp [sched]
  change (step _ _ (sched serial 0) _ _ (0 : Fin 2)).1.1 = _
  erw [step_active_position _ _ _ _ _ h]
  rfl

private theorem arrival_reader_position :
    agentPosition (execution .arrival false true) 1 robot1 = leaf := by
  change (step _ _ (sched false 0) _ _ (1 : Fin 2)).1.1 = _
  erw [step_active_position _ _ _ _ _ (Set.mem_univ _)]
  rfl

private theorem origin_reader_position :
    agentPosition (execution .origin true true) 1 robot1 = root := by
  change (step _ _ (sched true 0) _ _ (1 : Fin 2)).1.1 = _
  erw [step_inactive _ _ _ _ _ (by simp [sched])]
  rfl

private theorem arrival_records :
    roundRecords .arrival false (sched false 0) (execution .arrival false true |>.adv 0)
        (execution .arrival false true |>.conf 0) leaf = {Nat.pair 0 7} := by
  classical
  have writer : writeAt .arrival false (sched false 0) (execution .arrival false true |>.adv 0)
      (execution .arrival false true |>.conf 0) robot0 = some (leaf, Nat.pair 0 7) := by
    simp only [writeAt, sched, Bool.false_eq_true, Set.mem_univ, ↓reduceIte]
    rfl
  have other : writeAt .arrival false (sched false 0) (execution .arrival false true |>.adv 0)
      (execution .arrival false true |>.conf 0) robot1 = none := by
    simp only [writeAt, sched, Bool.false_eq_true, Set.mem_univ, ↓reduceIte]
    rfl
  unfold roundRecords
  erw [Finset.sum_eq_single robot0]
  · rw [writer]
    change (if (1 : Fin 2) = 1 then _ else _) = _
    rw [ite_eq_left rfl]
  · intro i _ hi
    have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hi' : i.val < 2 := i.isLt
    have : i = robot1 := Fin.ext (show i.val = 1 by omega)
    erw [this, other]
  · simp

/-- A second robot reads the first robot's origin write in the next round. -/
theorem origin_reads_write :
    (model .origin true).admits (algorithm .origin true true) world ∧
    ∃ e : WExecution (program true) world,
      AdmittedRun .origin true (axes true) (parts true) (A := program true) rfl e ∧
      e.sched 0 = {robot0} ∧ e.sched 1 = {robot1} ∧
      decodeBoard (writeView false (e.adv 1) (e.conf 1) robot1).board =
        some (0, ({7} : Multiset ℕ)) := by
  refine ⟨model_admits .origin true true, execution .origin true true,
    admitted .origin true true, rfl, rfl, ?_⟩
  have records : roundRecords .origin false ({0} : Set (Fin 2))
      (execution .origin true true |>.adv 0) (execution .origin true true |>.conf 0) root =
        {7} := by
    apply roundRecords_origin_single (A := program true) (w := world)
    · intro heq
      change AgentAct.leave (0 : Fin 1) = AgentAct.terminate at heq
      cases heq
    · rfl
  change decodeBoard (boardStep .origin false ({0} : Set (Fin 2))
    (execution .origin true true |>.adv 0) (execution .origin true true |>.conf 0)
    (agentPosition (execution .origin true true) 1 robot1)) = _
  rw [origin_reader_position]
  have nonempty := fun h : _ = 0 => Multiset.singleton_ne_zero 7 (records.symm.trans h)
  rw [boardStep_decode nonempty, records]
  rfl

/-- Robots 0 and 1 both arrive at the leaf in round 0. Robot 0's arrival record is
published on the leaf's board, and robot 1 reads it in its Look of round 1. The reader
arrives in the same round as the writer, not later. -/
theorem arrival_coarrival_reads_batch :
    (model .arrival false).admits (algorithm .arrival false true) world ∧
    ∃ e : WExecution (program true) world,
      AdmittedRun .arrival false (axes false) (parts false) (A := program true) rfl e ∧
      e.sched 0 = Set.univ ∧ e.sched 1 = Set.univ ∧
      decodeBoard (writeView false (e.adv 1) (e.conf 1) robot1).board =
        some (0, ({Nat.pair 0 7} : Multiset ℕ)) := by
  refine ⟨model_admits .arrival false true, execution .arrival false true,
    admitted .arrival false true, rfl, rfl, ?_⟩
  change decodeBoard (boardStep .arrival false (sched false 0)
    (execution .arrival false true |>.adv 0) (execution .arrival false true |>.conf 0)
    (agentPosition (execution .arrival false true) 1 robot1)) = _
  rw [arrival_reader_position]
  have nonempty := fun h : _ = 0 =>
    Multiset.singleton_ne_zero (Nat.pair 0 7) (arrival_records.symm.trans h)
  rw [boardStep_decode nonempty, arrival_records]
  rfl

private theorem goal_witness (pl : WritePlace) (serial : Bool) :
    (model pl serial).admits (algorithm pl serial true) world ∧
    ∃ e : WExecution (program true) world,
      AdmittedRun pl serial (axes serial) (parts serial) (A := program true) rfl e ∧
        (parts serial).holdsAt (a := ((probe true).run 2).toAlgorithm) e 1 := by
  refine ⟨model_admits pl serial true, execution pl serial true, admitted pl serial true, ?_⟩
  change Specs.TeamExploresBy (agentPosition (execution pl serial true)) 1
  intro v
  fin_cases v
  · exact ⟨0, by decide, robot0, rfl⟩
  · exact ⟨1, by decide, robot0, first_move pl serial⟩

private theorem stay_at_root (pl : WritePlace) (serial : Bool) (i : Fin 2) (t : ℕ) :
    agentPosition (execution pl serial false) t i = root := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (step _ _ (sched serial t) (execution pl serial false |>.adv t)
      (execution pl serial false |>.conf t) i).1.1 = _
    classical
    by_cases h : i ∈ sched serial t
    · rw [step_active_position _ _ _ _ _ h]
      exact ih
    · rw [step_inactive _ _ _ _ _ h]
      exact ih

private theorem goal_failure (pl : WritePlace) (serial : Bool) :
    (model pl serial).admits (algorithm pl serial false) world ∧
    ∃ e : WExecution (program false) world,
      AdmittedRun pl serial (axes serial) (parts serial) (A := program false) rfl e ∧
        ∀ t, ¬ (parts serial).holdsAt (a := ((probe false).run 2).toAlgorithm) e t := by
  refine ⟨model_admits pl serial false, execution pl serial false, admitted pl serial false, ?_⟩
  intro t covered
  change Specs.TeamExploresBy (agentPosition (execution pl serial false)) t at covered
  obtain ⟨r, _, i, hi⟩ := covered leaf
  rw [stay_at_root pl serial i r] at hi
  exact (by decide : (0 : Fin 2) ≠ 1) hi

/-- Coverage in one move in an admitted singleton-schedule run. -/
theorem origin_goal_witness :
    (model .origin true).admits (algorithm .origin true true) world ∧
    ∃ e : WExecution (program true) world,
      AdmittedRun .origin true (axes true) (parts true) (A := program true) rfl e ∧
      (parts true).holdsAt (a := ((probe true).run 2).toAlgorithm) e 1 := goal_witness .origin true

/-- The always-stay program has a singleton-schedule run that misses the leaf. -/
theorem origin_goal_failure :
    (model .origin true).admits (algorithm .origin true false) world ∧
    ∃ e : WExecution (program false) world,
      AdmittedRun .origin true (axes true) (parts true) (A := program false) rfl e ∧
      ∀ t, ¬ (parts true).holdsAt (a := ((probe false).run 2).toAlgorithm) e t := goal_failure .origin true

/-- Coverage in one round in an admitted synchronous run. -/
theorem arrival_goal_witness :
    (model .arrival false).admits (algorithm .arrival false true) world ∧
    ∃ e : WExecution (program true) world,
      AdmittedRun .arrival false (axes false) (parts false) (A := program true) rfl e ∧
      (parts false).holdsAt (a := ((probe true).run 2).toAlgorithm) e 1 := goal_witness .arrival false

/-- The always-stay program has a synchronous run that misses the leaf. -/
theorem arrival_goal_failure :
    (model .arrival false).admits (algorithm .arrival false false) world ∧
    ∃ e : WExecution (program false) world,
      AdmittedRun .arrival false (axes false) (parts false) (A := program false) rfl e ∧
      ∀ t, ¬ (parts false).holdsAt (a := ((probe false).run 2).toAlgorithm) e t := goal_failure .arrival false


/-! ## Non-vacuity of the generated models -/

private theorem axes_true : axes true = axesTreeAsyncWhiteboards := rfl
private theorem axes_false : axes false = axesTreeWhiteboards := rfl
private theorem parts_true : parts true = partsTreeAsyncWhiteboards := rfl
private theorem parts_false : parts false = partsTreeWhiteboards := rfl

/-- The two-node path with a team of one robot, which starts at the root. -/
abbrev world1 : GraphAgentInstance :=
  { ComposeFacts.twoPathInstance with
    team := 1, hteam := le_rfl, start := fun _ => root, labels := fun i => i.val,
    goodCount := 1, hgoodCount := le_rfl, labelsVisible := true }

private theorem model_admits1 (pl : WritePlace) (serial : Bool) :
    (model pl serial).admits (algorithm pl serial true) world1 := by
  change world1.team = ((probe true).run 1).program.toProgram.agents ∧
    (parts serial).instanceOk (axes serial) world1
  have tree : world1.H.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨ComposeFacts.twoPath_connected, ?_⟩
    change Nat.card ((⊤ : SimpleGraph (Fin 2)).edgeSet) + 1 = Nat.card (Fin 2)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
  refine ⟨rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, tree, fun _ => ComposeFacts.twoPath_connected, ?_,
    ?_, ?_, rfl, ?_⟩
  · exact (le_rfl : 1 ≤ 1)
  · intro i j heq
    exact Fin.ext heq
  · intro i
    exact i.isLt
  · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
  · exact fun _ _ => rfl
  · exact fun _ _ _ h => h.symm
  · exact (le_rfl : 1 ≤ 1)
  · exact (inferInstance : Countable (Fin 2))
  · exact (trivial : True)

/-- The walker solves the one-robot two-node path in every admitted run: the robot is
granted in round 0 (the only singleton, or the synchronous schedule) and walks to the leaf. -/
private theorem solves1 (pl : WritePlace) (serial : Bool) :
    (model pl serial).Solves (algorithm pl serial true) world1 := by
  change Task pl serial (axes serial) (parts serial) ((probe true).run 1) world1
  refine ⟨rfl, ⟨fun _ => WUniformProgram.run_silent ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ 1,
    ?_⟩, fun _ => rfl, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨r, -, rfl⟩
    exact (GraphAgentProgram.regBits_of_not_usesReg _ rfl r).le
  · intro h
    cases h
  · rintro h e ⟨hsched, h0, hexec, -⟩
    have hnf : Common.NoFaults e := hexec.1
    let r0 : Fin ((probe true).run 1).program.toProgram.agents := ⟨0, by decide⟩
    have hact : r0 ∈ e.sched 0 := by
      cases serial
      · have hs : ∀ t, e.sched t = Set.univ := hsched
        rw [hs 0]
        exact Set.mem_univ _
      · have hs : ∀ t, ∃ i, e.sched t = {i} ∧ _ := hsched
        obtain ⟨i, hi, -⟩ := hs 0
        have hi0 : i = r0 := Fin.ext (by
          have := i.isLt
          change i.val < max 1 1 at this
          show i.val = 0
          omega)
        rw [hi, hi0]
        exact Set.mem_singleton _
    refine ⟨1, fun v => ?_⟩
    fin_cases v
    · refine ⟨0, Nat.zero_le _, r0, ?_⟩
      change (e.conf 0 r0).1.1 = _
      rw [h0]
      rfl
    · refine ⟨1, le_rfl, r0, ?_⟩
      change (e.conf 1 r0).1.1 = _
      rw [hnf 0 r0, h0]
      erw [step_active_position _ _ _ _ _ hact]
      rfl

/-- **Non-vacuity of the sequential model** (Cosson2025Asynchronous): an algorithm of the
generated `tree-async-whiteboards` model solves an admitted instance (one robot on the
two-node path), over every admitted singleton schedule. -/
theorem modelTreeAsyncWhiteboards_solves :
    ∃ (u : modelTreeAsyncWhiteboards.Algo) (w : modelTreeAsyncWhiteboards.World),
      modelTreeAsyncWhiteboards.team w = 1 ∧
        modelTreeAsyncWhiteboards.admits u w ∧ modelTreeAsyncWhiteboards.Solves u w := by
  unfold modelTreeAsyncWhiteboards
  rw [← axes_true, ← parts_true]
  exact ⟨algorithm .origin true true, world1, rfl, model_admits1 .origin true,
    solves1 .origin true⟩

/-- **Non-vacuity of the synchronous model** (Fraigniaud2006Collective): an algorithm of the
generated `tree-whiteboards` model solves an admitted instance (one robot on the two-node
path), over every admitted synchronous run. -/
theorem modelTreeWhiteboards_solves :
    ∃ (u : modelTreeWhiteboards.Algo) (w : modelTreeWhiteboards.World),
      modelTreeWhiteboards.team w = 1 ∧
        modelTreeWhiteboards.admits u w ∧ modelTreeWhiteboards.Solves u w := by
  unfold modelTreeWhiteboards
  rw [← axes_false, ← parts_false]
  exact ⟨algorithm .arrival false true, world1, rfl, model_admits1 .arrival false,
    solves1 .arrival false⟩

end

end MobilityMatters.Assemble.GraphAgents.WritableBoard
