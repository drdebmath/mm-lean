module

public import MobilityMatters.Survey.TreasureHunt.BallEdgesModel
public import MobilityMatters.Assemble.GraphAgents.Advice
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Formalization.Claims.TreasureHunt.Advice

@[expose] public section


/-!
# Treasure hunt with advice: the model of `treasure-hunt/advice` (hub task #834)

Hand-written, additive (coordinator ruling of 4 Dec 2026: the treasure-specific layer over the
generic advice core `Assemble/GraphAgents/Advice.lean`, the pattern of `BallEdgesModel.lean`).

**Source** ([Miller2015Tradeoffs], §1 pp.1-2): one deterministic agent on a simple, connected,
finite undirected graph whose nodes have distinct identities; on entering a node it learns the
entry port, the node's label and its degree.  An oracle that knows the graph, the start and the
treasure gives the agent a binary string before it departs; its length is the size of the advice.
The **cost** is the number of edge traversals until the treasure is found.  Thm 3.1 (p.11): for
`3 ≤ D ≤ C ≤ e` (`D` the distance to the treasure, `e` the number of edges), advice of
`O(D log(D·e/C) + log log e)` bits suffices for cost at most `C`; Thm 4.1 (p.14): on trees,
`O(D log(e/C) + log log e)`; Thms 3.2 (p.12) and 4.2 (p.15): on a tree with `Θ(e)` edges,
`Ω(D log(e/C))` bits are needed for cost `C`.

**Reading.**
* The base is the labelled first-hit model `model_labelled_firstHit` (node labels visible, degree
  and entry port in the view; one hunter; the engine admits finite connected graphs).
* An instance is a pair `(w, C)`: the engine instance and the **cost budget** `C`
  (`Model.withBudget`).  The oracle sees the pair, as in the source (the oracle knows the
  instance; the algorithm is told to achieve cost `C`).
* **Solving** is the source's "treasure hunt at cost at most `C`": the run of the labelled model
  solves the instance, and in every admitted execution the hunter reaches the treasure after at
  most `C` edge traversals (`CostBound`, read with `MoveCost`; `foundWithin_iff_huntCost`: the
  traversals until the *first* discovery, `HuntCost`).  The bound is `C` itself, with no constant:
  any slack goes into the advice constant (ruling condition 1).  Rounds are not used.
* The algorithms are the advised algorithms (`AdvisedAlgo`: one decoder `prog : List Bool → Algo`
  fixed before the instance, and an oracle); the **memory** the survey row reads is the size of
  the advice, `bits a w = (a.oracle w).length` (ruling condition 2).  The time measure is the cost
  of the hunt (`huntCostOf`, the least cost bound).

**Declared deviations.**
* The survey records `direction = undirected, dynamics = static, graph-size = finite,
  help = advice` and omits the node identities and the range of `C`; the model's assumptions are
  the survey's (`model_advice_cost_assumptions`), and the model reads labelled nodes as the
  source does.  Survey-data correction: node-ids = labelled, `3 ≤ D ≤ C ≤ e` (coordinator batch).
* The labelled model's graph-size meaning is locally finite; the engine's instances are finite,
  so this is the source's class.

| Source | Lean | Status |
|---|---|---|
| cost = edge traversals until the first discovery (p.1) | `CostBound`, `foundWithin_iff_huntCost`, `huntCostOf` | DEFINED / PROVED |
| the model with advice and budget | `model_advice_hunt`, `model_advice_cost` | DEFINED |
| assumptions = the survey's record | `model_advice_cost_assumptions`, `model_advice_graph_assumptions`, `model_advice_tree_assumptions` | PROVED |
| Thm 3.1 p.11 (R1, arbitrary graphs) | `millerGraphUpper` over `model_advice_graph`, class `MillerRange` | STATED here; PROVED as `miller_graph_upper` in `Rows/AdviceUpper.lean` (#2977) |
| Thm 4.1 p.14 (R2, trees), bound `D (log(e/C) + 1) + log log e` (ruling of 6 Dec 2026, #2977) | `millerTreeUpper` over `model_advice_tree`, class `MillerTreeRange` | STATED (proof: research item #3180; the source's proof has a gap, coordinator ruling 9 Dec 2026) |
| Thms 3.2 p.12, 4.2 p.15 (LB1, hard tree family) | `millerTreeLower` | STATED here; PROVED as `miller_tree_lower` in `Rows/AdviceLower.lean` (#2978) |
| an admitted world of the class, a solver and a failing algorithm | `witness_distinguishes` (path of 4 nodes, `D = C = e = 3`) | PROVED |

**Quantifiers of LB1** (`millerTreeLower`): the source's "there exists a tree such that treasure
hunt at cost `C` requires `Ω(D log(e/C))` bits" is proved by pigeonhole over a family of trees
(p.15): for every advised algorithm there is a tree of the family, with `Θ(e)` edges and the
treasure at distance `D`, on which it fails at cost `C` or uses that much advice.  A single fixed
instance would need no advice (the oracle knows it), so the row quantifies the algorithm first.
-/
namespace MobilityMatters.Survey.TreasureHunt.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

/-! ### The traversal cost of the hunter -/

/-- The walk of the hunter (agent `0`) in an execution of the engine. -/
noncomputable def hunterWalk {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : AgentWalk (Fin w.n) :=
  fun r => agentPosition e r ⟨0, a.program.hagents⟩

/-- The admitted executions of the labelled model (the hypotheses of its task). -/
def AdmittedRun (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) (e : GraphAgentExecution a w) : Prop :=
  parts_labelled_firstHit.timing.predicate e.sched ∧
    e.conf 0 = parts_labelled_firstHit.initialConf w a.program h ∧
    parts_labelled_firstHit.execOk axes_labelled w h e

/-- The hunter finds the treasure after at most `c` edge traversals. -/
def FoundWithin {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (c : ℕ) : Prop :=
  ∃ r, hunterWalk e r = w.treasure ∧ MoveCost (hunterWalk e) r ≤ c

/-- `FoundWithin` is the survey's cost: the treasure is reached, and the edge traversals until
its **first** discovery (`HuntCost`) are at most `c`. -/
theorem foundWithin_iff_huntCost {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (c : ℕ) :
    FoundWithin e c ↔ ∃ h : MobilityMatters.Specs.FindsTreasure (hunterWalk e) w.treasure,
      HuntCost (hunterWalk e) w.treasure h ≤ c := by
  constructor
  · rintro ⟨r, hr, hc⟩
    have hf : MobilityMatters.Specs.FindsTreasure (hunterWalk e) w.treasure := ⟨r, hr⟩
    exact ⟨hf, (moveCost_mono (treasureTime_min (h := hf) hr)).trans hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨TreasureTime (hunterWalk e) w.treasure h, treasureTime_spec, hc⟩

/-- **The cost bound** `c`: in every admitted execution the hunter finds the treasure after at
most `c` edge traversals. -/
def CostBound (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) (c : ℕ) : Prop :=
  ∀ e : GraphAgentExecution a w, AdmittedRun a w h e → FoundWithin e c

/-- A cost bound holds for every larger budget. -/
theorem CostBound.mono {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {h : a.program.agents = w.team} {c c' : ℕ} (hc : CostBound a w h c) (hle : c ≤ c') :
    CostBound a w h c' := by
  intro e he
  obtain ⟨r, hr, hcost⟩ := hc e he
  exact ⟨r, hr, hcost.trans hle⟩

/-- **The cost of the hunt** of the algorithm on the instance: the least cost bound (`0` when
there is none, or when the team does not fit). -/
noncomputable def huntCostOf (a : GraphAgentAlgorithm) (w : GraphAgentInstance) : ℕ :=
  leastTime (a := a) (w := w) (fun h c => CostBound a w h c)

/-- The cost of the hunt is at most every cost bound. -/
theorem huntCostOf_le {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (h : a.program.agents = w.team) {c : ℕ} (hc : CostBound a w h c) : huntCostOf a w ≤ c := by
  classical
  unfold huntCostOf leastTime
  split
  · split
    · exact Nat.find_min' _ hc
    · rename_i hn; exact absurd ⟨c, hc⟩ hn
  · rename_i hn; exact absurd h hn

/-- The cost of the hunt is a cost bound, when there is one. -/
theorem costBound_huntCostOf {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (h : a.program.agents = w.team) {c : ℕ} (hc : CostBound a w h c) :
    CostBound a w h (huntCostOf a w) := by
  classical
  unfold huntCostOf leastTime
  split
  · split
    · exact Nat.find_spec (⟨c, hc⟩ : ∃ t, CostBound a w h t)
    · rename_i hn; exact absurd ⟨c, hc⟩ hn
  · rename_i hn; exact absurd h hn

/-! ### The cost budget in the instance -/

/-- **The model with a budget**: an instance is an instance of `M` and a natural number, the
budget `C`; every field reads the instance of `M`. -/
def Model.withBudget (M : Model) : Model where
  assumptions := M.assumptions
  World := M.World × ℕ
  Algo := M.Algo
  goal a w := M.goal a w.1
  Solves a w := M.Solves a w.1
  team w := M.team w.1
  size w := M.size w.1
  edges w := M.edges w.1
  degree w := M.degree w.1
  agents a := M.agents a
  colours a := M.colours a
  bits a w := M.bits a w.1
  time a w := M.time a w.1
  cost a w := M.cost a w.1
  admits a w := M.admits a w.1
  timeBounded a w := M.timeBounded a w.1
  teamAt a w := M.teamAt a w.1
  coloursAt a w := M.coloursAt a w.1
  diameter w := M.diameter w.1
  minLabel w := M.minLabel w.1
  labelSpace w := M.labelSpace w.1
  startDistance w := M.startDistance w.1
  knownBound w := M.knownBound w.1
  realParam p w := M.realParam p w.1
  moves a w := M.moves a w.1
  movesBounded a w := M.movesBounded a w.1

/-- The axes the survey records for `treasure-hunt/advice` (node identities omitted; the model
reads labelled nodes, a declared deviation). -/
def axes_advice_recorded : GraphAgentAxes :=
  { axes_labelled with nodeIds := .anonymous, graphSize := .finite, help := .advice }

/-- They are the survey's assumptions of the variant. -/
theorem axes_advice_recorded_assumptions :
    axesToAssumptions axes_advice_recorded familyGoal = Claims.treasure_hunt.assumptions_advice := by
  decide

/-- **The hunt at cost at most `C`**, before advice: the labelled first-hit model with the budget in
the instance; solving adds the cost bound `C`, the time is the cost of the hunt, and the
assumptions are the survey's record of the variant. -/
noncomputable def model_advice_hunt : Model :=
  { Model.withBudget model_labelled_firstHit with
    assumptions := axesToAssumptions axes_advice_recorded familyGoal
    goal := fun a w => model_labelled_firstHit.goal a w.1 ∧
      ∃ h : a.1.program.agents = w.1.team, CostBound a.1 w.1 h w.2
    Solves := fun a w => model_labelled_firstHit.Solves a w.1 ∧
      ∃ h : a.1.program.agents = w.1.team, CostBound a.1 w.1 h w.2
    time := fun a w => huntCostOf a.1 w.1
    timeBounded := fun a w => ∃ h : a.1.program.agents = w.1.team, ∃ c, CostBound a.1 w.1 h c }

/-- **The model of `treasure-hunt/advice`**: the advised algorithms of `model_advice_hunt`; the
memory is the size of the advice. -/
noncomputable def model_advice_cost : Model :=
  { Model.withAdvice model_advice_hunt with
    bits := fun a w => a.adviceSize w }

/-- The assumptions of the model are the survey's. -/
theorem model_advice_cost_assumptions :
    model_advice_cost.assumptions = Claims.treasure_hunt.assumptions_advice :=
  axes_advice_recorded_assumptions

/-- The memory measure is the size of the advice. -/
theorem model_advice_cost_bits (a : AdvisedAlgo model_advice_hunt) (w : GraphAgentInstance × ℕ) :
    model_advice_cost.bits a w = (a.oracle w).length := rfl

/-- Solving: the run solves the labelled instance, at cost at most the budget. -/
theorem model_advice_cost_solves_iff (a : AdvisedAlgo model_advice_hunt)
    (w : GraphAgentInstance × ℕ) :
    model_advice_cost.Solves a w ↔ model_labelled_firstHit.Solves (a.run w) w.1 ∧
      ∃ h : (a.run w).1.program.agents = w.1.team, CostBound (a.run w).1 w.1 h w.2 := Iff.rfl

/-- Admission is the labelled model's, at the run. -/
theorem model_advice_cost_admits_iff (a : AdvisedAlgo model_advice_hunt)
    (w : GraphAgentInstance × ℕ) :
    model_advice_cost.admits a w ↔ model_labelled_firstHit.admits (a.run w) w.1 := Iff.rfl

/-- A solver's cost of the hunt is at most the budget. -/
theorem model_advice_cost_time_le (a : AdvisedAlgo model_advice_hunt)
    (w : GraphAgentInstance × ℕ) (hs : model_advice_cost.Solves a w) :
    model_advice_cost.time a w ≤ w.2 := by
  obtain ⟨-, h, hc⟩ := hs
  exact huntCostOf_le h hc

/-! ### The parameters -/

/-- The distance `D` from the hunter's start to the treasure. -/
noncomputable def millerD (w : GraphAgentInstance × ℕ) : ℕ := treasureDist w.1
/-- The number `e` of edges. -/
noncomputable def millerE (w : GraphAgentInstance × ℕ) : ℕ := instanceEdges w.1

/-- The source's range `3 ≤ D ≤ C ≤ e` (Thm 3.1). -/
def MillerRange (w : GraphAgentInstance × ℕ) : Prop :=
  3 ≤ millerD w ∧ millerD w ≤ w.2 ∧ w.2 ≤ millerE w

/-- The range on trees (Thm 4.1). -/
def MillerTreeRange (w : GraphAgentInstance × ℕ) : Prop :=
  MillerRange w ∧ w.1.H.IsTree

/-- `D log₂(D·e/C) + log₂ log₂ e` (Thm 3.1). -/
noncomputable def millerGraphBound (w : GraphAgentInstance × ℕ) : ℕ :=
  millerD w * Nat.log 2 (millerD w * millerE w / w.2) + Nat.log 2 (Nat.log 2 (millerE w))

/-- `D (log₂(e/C) + 1) + log₂ log₂ e` (Thm 4.1, read as the proof on p.14 derives it,
`O(D(log(e/C) + 1))`).  Corrected by the coordinator ruling of 6 Dec 2026 (hub task #2977): with
`D log₂(e/C)` alone the floor `Nat.log 2 (e / C) = 0` for `C ≤ e < 2C` makes the row false (the
caterpillars `T(D, 2)` of §4.2 p.14 with `C = D + 1` force `D` bits of advice). -/
noncomputable def millerTreeBound (w : GraphAgentInstance × ℕ) : ℕ :=
  millerD w * (Nat.log 2 (millerE w / w.2) + 1) + Nat.log 2 (Nat.log 2 (millerE w))

/-- The advice model with the bound of Thm 3.1. -/
noncomputable def model_advice_graph : Model.WithNat "millerAdviceGraph" :=
  { model_advice_cost with q := fun w => millerGraphBound w }

/-- The advice model with the bound of Thm 4.1. -/
noncomputable def model_advice_tree : Model.WithNat "millerAdviceTree" :=
  { model_advice_cost with q := fun w => millerTreeBound w }

/-- The assumptions are the survey's. -/
theorem model_advice_graph_assumptions :
    model_advice_graph.assumptions = Claims.treasure_hunt.assumptions_advice :=
  model_advice_cost_assumptions

/-- The assumptions are the survey's. -/
theorem model_advice_tree_assumptions :
    model_advice_tree.assumptions = Claims.treasure_hunt.assumptions_advice :=
  model_advice_cost_assumptions

/-- **R1** ([Miller2015Tradeoffs] Thm 3.1, p.11): one hunter, advice `O(D log(D·e/C) + log log e)`
bits, cost at most `C` (in `Solves`), on every admitted instance with `3 ≤ D ≤ C ≤ e`. -/
def millerGraphUpper : Prop :=
  ClaimOn model_advice_graph.toModel (fun w => MillerRange w) (Bound.exact 1) .finite
    (Bound.bigO (fun w => model_advice_graph.q w)) .finite

/-- **R2** ([Miller2015Tradeoffs] Thm 4.1, p.14): on trees, advice `O(D log(e/C) + log log e)`. -/
def millerTreeUpper : Prop :=
  ClaimOn model_advice_tree.toModel (fun w => MillerTreeRange w) (Bound.exact 1) .finite
    (Bound.bigO (fun w => model_advice_tree.q w)) .finite

/-- **LB1** ([Miller2015Tradeoffs] Thms 3.2 p.12, 4.2 p.15): for `1 ≤ D ≤ C ≤ e`, every advised
algorithm fails at cost `C`, or uses `Ω(D log(e/C))` bits of advice, on some admitted tree with
`Θ(e)` edges and the treasure at distance `D`. -/
def millerTreeLower : Prop :=
  ∃ K : ℕ, ∀ D C e : ℕ, 1 ≤ D → D ≤ C → C ≤ e →
    ∀ a : model_advice_cost.Algo, ∃ w : GraphAgentInstance × ℕ,
      model_advice_cost.admits a w ∧ w.1.H.IsTree ∧ millerD w = D ∧ w.2 = C ∧
      e ≤ K * millerE w ∧ millerE w ≤ K * e ∧
      (¬ model_advice_cost.Solves a w ∨
        D * Nat.log 2 (e / C) ≤ K * model_advice_cost.bits a w + K)

/-! ### An admitted world of the class: the path of four nodes, `D = C = e = 3` -/

/-- The port graph of the path `0 - 1 - 2 - 3`: port `0` leads right (left at the end). -/

def pathPortGraph : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin 4) 2 where
  degree := fun v => if v.val = 0 ∨ v.val = 3 then 1 else 2
  degree_le := fun v => by split_ifs <;> omega
  nbr := fun v p =>
    ⟨if v.val = 3 then 2 else if p.val = 0 then v.val + 1 else v.val - 1, by
      have := v.isLt; split_ifs <;> omega⟩
  nbr_inj := by decide
  rev := fun v p => ⟨if p.val = 0 ∧ v.val ≠ 2 ∧ v.val ≠ 3 then 1 else 0, by split_ifs <;> omega⟩
  rev_valid := by decide
  rev_spec := by decide

/-- One hunter on the path, labels visible, start `0`, treasure `3`. -/
def pathInst : GraphAgentInstance where
  n := 4
  D := 2
  G := pathPortGraph
  H := SimpleGraph.pathGraph 4
  hAdj := fun _ _ => decidable_of_iff _ SimpleGraph.pathGraph_adj.symm
  compat := by
    intro v w
    rw [SimpleGraph.pathGraph_adj]
    revert v w
    decide
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 3
  labelsVisible := true

/-- The path is connected. -/
theorem pathInst_connected : pathInst.H.Connected := SimpleGraph.pathGraph_connected 3

/-- The path is a well-formed instance of the labelled model. -/
theorem pathInst_ok : parts_labelled_firstHit.instanceOk axes_labelled pathInst :=
  ⟨le_rfl, trivial, fun i => i.isLt, ⟨le_rfl, le_rfl, fun _ => rfl⟩, trivial, pathInst_connected,
    fun _ => pathInst_connected, fun _ _ _ huv => huv.symm, le_rfl,
    ⟨inferInstance, fun _ => Set.toFinite _⟩, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

/-- A walk on a path graph covers at least the difference of the indices. -/
theorem path_walk_length {n : ℕ} {u v : Fin n} (p : (SimpleGraph.pathGraph n).Walk u v) :
    v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.pathGraph_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- The treasure is at distance `3`. -/
theorem pathInst_dist : treasureDist pathInst = 3 := by
  show (SimpleGraph.pathGraph 4).dist 0 3 = 3
  apply le_antisymm
  · have h01 : (SimpleGraph.pathGraph 4).Adj 0 1 := SimpleGraph.pathGraph_adj.2 (Or.inl rfl)
    have h12 : (SimpleGraph.pathGraph 4).Adj 1 2 := SimpleGraph.pathGraph_adj.2 (Or.inl rfl)
    have h23 : (SimpleGraph.pathGraph 4).Adj 2 3 := SimpleGraph.pathGraph_adj.2 (Or.inl rfl)
    exact SimpleGraph.dist_le (.cons h01 (.cons h12 (.cons h23 .nil)))
  · obtain ⟨p, hp⟩ := ((SimpleGraph.pathGraph_connected 3).preconnected (0 : Fin 4) 3).exists_walk_length_eq_dist
    exact le_of_le_of_eq (by have := path_walk_length p; simpa using this) hp

/-- The path has `3` edges. -/
theorem pathInst_edges : instanceEdges pathInst = 3 := by
  unfold instanceEdges
  decide

/-- The idle hunter (never moves). -/
def idleHunter : model_labelled.Algo :=
  ⟨idleAlgorithm 1 le_rfl, fun _ => idleProgram_silent 1 le_rfl⟩

/-- An advised algorithm of one agent is admitted on `(pathInst, 3)`. -/
theorem pathWorld_admits (a : AdvisedAlgo model_advice_hunt) (ha : (a.run (pathInst, 3)).1.program.agents = 1) :
    model_advice_cost.admits a (pathInst, 3) :=
  ⟨ha.symm, pathInst_ok⟩

/-- `(pathInst, 3)` is in the source's range. -/
theorem pathWorld_range : MillerRange (pathInst, 3) := by
  unfold MillerRange millerD millerE
  rw [pathInst_dist, pathInst_edges]
  omega

/-- **The idle hunter fails** on `(pathInst, 3)`: it never leaves the start. -/
theorem idle_fails : ¬ model_advice_cost.Solves (noAdvice idleHunter) (pathInst, 3) := by
  rintro ⟨⟨-, -, -, -, hall⟩, -⟩
  have := hall rfl (parts_labelled_firstHit.idleExecution pathInst).toRelaxed
    (parts_labelled_firstHit.idleExecution_isFSync pathInst) rfl
    ⟨parts_labelled_firstHit.idleExecution_noFaults pathInst, fun _ _ _ => rfl, nofun, nofun⟩
  obtain ⟨t, ht⟩ := this
  have h0 : (0 : Fin 4) = 3 := ht
  exact absurd h0 (by decide)

/-- `MoveCost` of a walk up to round `T` is at most `T`. -/
theorem moveCost_le_rounds {V : Type*} (w : AgentWalk V) (T : ℕ) : MoveCost w T ≤ T := by
  unfold MoveCost
  refine (Finset.sum_le_sum (g := fun _ => 1) fun _ _ => ?_).trans ?_
  · split <;> omega
  · simp

/-- The walker: one agent that always leaves through port `0`. -/
def walkerProgram : GraphAgentProgram where
  agents := 1
  hagents := le_rfl
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D _ snap =>
    (0, snap.own, if h : 0 < D then .leave ⟨0, h⟩ else .stay)

/-- The walker's algorithm (no output). -/
def walkerAlgorithm : GraphAgentAlgorithm where
  program := walkerProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The walker reads no other agent. -/
theorem walkerProgram_silent : walkerProgram.Silent := fun _ _ _ => rfl

/-- The walker, an algorithm of the labelled model. -/
def walkerHunter : model_labelled.Algo := ⟨walkerAlgorithm, fun _ => walkerProgram_silent⟩

/-- In an admitted run on the path, the walker moves through port `0` every round. -/
theorem walker_step (e : GraphAgentExecution walkerAlgorithm pathInst)
    (h : walkerAlgorithm.program.agents = pathInst.team)
    (he : AdmittedRun walkerAlgorithm pathInst h e) (t : ℕ) :
    hunterWalk e (t + 1) = pathPortGraph.nbr (hunterWalk e t) ⟨0, by decide⟩ := by
  obtain ⟨hs, -, hnf, -⟩ := he
  have hi : (⟨0, walkerAlgorithm.program.hagents⟩ : Fin walkerAlgorithm.program.agents) ∈
      e.sched t := by
    rw [hs t]; trivial
  have hf := hnf t ⟨0, walkerAlgorithm.program.hagents⟩
  show (e.conf (t + 1) _).1.1 = _
  rw [hf, Common.step_active_position _ _ _ _ _ hi]
  -- port `0` is a port of every node of the path (every degree is `1` or `2`)
  have hdeg : ∀ v : Fin 4, (0 : ℕ) < pathPortGraph.degree v := by decide
  exact if_pos (hdeg _)

/-- The walker is at the treasure at round `3`. -/
theorem walker_found (e : GraphAgentExecution walkerAlgorithm pathInst)
    (h : walkerAlgorithm.program.agents = pathInst.team)
    (he : AdmittedRun walkerAlgorithm pathInst h e) : hunterWalk e 3 = pathInst.treasure := by
  have h0 : hunterWalk e 0 = (0 : Fin 4) := by
    show (e.conf 0 _).1.1 = _
    rw [he.2.1]
    rfl
  rw [walker_step e h he 2, walker_step e h he 1, walker_step e h he 0, h0]
  show _ = (3 : Fin 4)
  decide

/-- **The walker solves the witness at cost `3`.** -/
theorem walker_solves : model_advice_cost.Solves (noAdvice walkerHunter) (pathInst, 3) := by
  refine ⟨⟨rfl, ⟨fun _ => walkerProgram_silent,
    parts_labelled_firstHit.regBoundedOn_of_not_usesReg axes_labelled pathInst walkerProgram rfl⟩,
    nofun, nofun, fun h e hs h0 hok => ⟨3, walker_found e h ⟨hs, h0, hok⟩⟩⟩, rfl, ?_⟩
  intro e he
  exact ⟨3, walker_found e rfl he, moveCost_le_rounds _ 3⟩

/-- **A solver and a failing algorithm on one admitted world of the class.** -/
theorem witness_distinguishes :
    model_advice_cost.admits (noAdvice walkerHunter) (pathInst, 3) ∧
    model_advice_cost.admits (noAdvice idleHunter) (pathInst, 3) ∧ MillerRange (pathInst, 3) ∧
    model_advice_cost.Solves (noAdvice walkerHunter) (pathInst, 3) ∧
    ¬ model_advice_cost.Solves (noAdvice idleHunter) (pathInst, 3) :=
  ⟨pathWorld_admits _ rfl, pathWorld_admits _ rfl, pathWorld_range, walker_solves, idle_fails⟩

end MobilityMatters.Survey.TreasureHunt.Models
