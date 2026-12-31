module

public import MobilityMatters.Survey.TreasureHunt.BallEdgesModel
public import MobilityMatters.Assemble.GraphAgents.DesignerLabels
public import MobilityMatters.Survey.TreasureHunt.Goal
public import MobilityMatters.Formalization.Claims.TreasureHunt.Pebbles

@[expose] public section

/-!
# Treasure hunt guided by pebbles: the model of `treasure-hunt/pebbles` (hub task #836)

Hand-written, additive (coordinator ruling of 8 Dec 2026 on the #836 contract; the pattern of
`AdviceModel.lean`, #834).  The engine does not read `help = pebbles` (defect queue item 38), and
the pebble engine of #396 (`Assemble/GraphAgents/Pebbles.lean`) has no oracle placement and
distinguishable pebbles, so the variant gets this model.

**Source** ([Gorain2022Pebble], arXiv 2103.05933v1, §1.1 p.2): one deterministic agent on an
undirected connected port-labelled graph with anonymous nodes; it knows neither the graph nor `n`,
`Δ` or `D`.  At a node it sees the degree of the node and, after a move, the port by which it
entered.  An oracle that knows the graph, the start and the treasure places pebbles, **at most one
per node, all identical**; the agent sees a pebble only at its current node, and detects the
treasure only on reaching it.  The **time** is the number of edge traversals; the survey's
**memory** of the variant is the **number of pebbles**.

**Reading.**
* A world is an engine instance `GraphAgentInstance` (anonymous nodes, start of agent `0`, the
  treasure); it is admitted when its graph is connected and its team is the one hunter.
* An algorithm (`OraclePebbleAlgo`) is an oracle `oracle w : Fin w.n → Bool` (a node holds a
  pebble or not: one identical pebble per node at most) **and** a deterministic agent with a
  state in `ℕ`, an initial state and a step `ℕ → OracleView → ℕ × Option ℕ` (the next state, and
  the port to leave by, or none to stay).  The state is `ℕ` without loss of generality for the
  source's **unbounded memory**: the agent's state after `t` steps is a function of its finite
  history of views, and finite histories of views are countable (ruling condition 1).  The oracle
  is part of the algorithm: an upper bound exhibits both, a lower bound quantifies over both
  (ruling condition 2).
* The run (`pebbleConf`, `pebbleWalk`) is the deterministic walk: at its node the agent sees
  `OracleView` (degree, entry port, pebble); a port that is not a port of the node is a stay.
* **Solving** is the source's goal: the walk reaches the treasure (`FindsTreasure`).
  The **time** is `HuntCost`, the edge traversals until the **first** arrival at the treasure
  (`Survey/TreasureHunt/Goal.lean`); a hunt that never finds the treasure is a failure (its time
  is unbounded, `timeBounded`, and the junk value `0`).  Rounds are not counted.
* The **memory** slot `bits` is the number of pebbles the oracle places (`pebbleCount`).
* `D` is `treasureDist` (the distance from the start to the treasure, `BallEdgesModel.lean`) and
  `Δ` is the **actual** maximum degree `DesignerLabels.maxDegree` of the graph (not the port bound
  `w.D`).  `log Δ` is read as `pebbleLog w = Nat.log2 Δ + 1`: it replaces `log Δ = 0` for `Δ = 1`
  (a graph of two nodes, where one traversal is still needed) and agrees with `log₂ Δ` up to a
  factor `2` for `Δ ≥ 2` (ruling condition 3).

| Source | Lean | Status |
|---|---|---|
| the agent, the oracle, the view | `OracleView`, `OraclePebbleAlgo` | DEFINED |
| the run; time = edge traversals until the first arrival | `pebbleConf`, `pebbleWalk`, `pebbleTime` (`HuntCost`) | DEFINED |
| the number of pebbles (the survey's memory) | `pebbleCount` | DEFINED |
| the model | `model_pebbles_hunt` | DEFINED |
| assumptions = the survey's record | `model_pebbles_hunt_assumptions` | PROVED |
| Thm 2.1 p.22 (R1): `O(D log Δ + log³ Δ)` time with `O(D log Δ)` pebbles | `gorainUpper` | PROVED in `Rows/PebblesUpper.lean` (`gorainUpper_holds`) |
| Thm 3.1 p.23 (LB): `Ω(D log Δ)` time, any number of pebbles | `gorainLower` | PROVED in `Rows/PebblesLower.lean` (`gorainLower_proved`) |
| an admitted world, a solver and a failing algorithm | `pebble_witness_distinguishes` (path of 3 nodes) | PROVED |

**Quantifiers.**  Thm 2.1: one algorithm (agent and oracle, uniform: it is not told `n`, `Δ`
or `D`) and one constant `c` work on every admitted world.  Thm 3.1 is stated in the paper as
"there exists a graph of maximum degree `Δ (≥ 2)` and diameter `D (≥ 3)`"; its proof shows, for
every algorithm and every oracle, a complete tree of height `D` and degree `Δ` (start at the root,
treasure at a leaf, so the **distance** is `D`, the diameter `2D`) on which the treasure is not
found within `D log(Δ-1)/2` traversals.  The row follows the proof: `∀ Δ ≥ 2, ∀ D ≥ 1, ∀`
algorithm, `∃` an admitted tree with `treasureDist = D` and maximum degree `Δ` that the algorithm
does not solve within `D log₂ Δ / c` traversals.  The survey's precondition is "`d` = distance
to the treasure" (the "diameter" wording of the theorem was recorded by #320).  The proof needs
`Δ ≥ 3`; for `Δ = 2` the bound is the trivial one (`D` traversals are needed to reach a node at
distance `D`), so the row keeps the statement's `Δ ≥ 2`.

**Optimality rows.**  The survey records time `near` (an additive `log³ Δ`) and memory `unknown`;
neither is a proposition (as in `Formalization/Claims/TreasureHunt/Pebbles.lean`).
-/
namespace MobilityMatters.Survey.TreasureHunt.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-! ### The agent, the oracle and the run -/

/-- What the agent sees at its node: the degree of the node, the port by which it entered it
(`none` at the start), and whether a pebble lies on it. -/
structure OracleView where
  /-- the degree of the node -/
  deg : ℕ
  /-- the port by which the agent entered the node (`none` before its first move) -/
  entry : Option ℕ
  /-- whether a pebble lies on the node -/
  pebble : Bool

/-- **An algorithm of the variant**: the oracle that places the pebbles (at most one identical
pebble per node: a node holds one or not) and the deterministic agent, with its states in `ℕ`
(unbounded memory). -/
structure OraclePebbleAlgo where
  /-- the oracle: whether a node of the world gets a pebble; it sees the whole world -/
  oracle : (w : GraphAgentInstance) → Fin w.n → Bool
  /-- the initial state of the agent -/
  init : ℕ
  /-- the step: the next state, and the port to leave by (`none`: stay) -/
  step : ℕ → OracleView → ℕ × Option ℕ

/-- One move of the agent from `v`, with the entry port `e`, by the port it chose: through a
port of `v` it reaches the neighbour and learns the entry port; otherwise it stays. -/
def pebbleMove (w : GraphAgentInstance) (v : Fin w.n) (e : Option ℕ) :
    Option ℕ → Fin w.n × Option ℕ
  | some p =>
    if h : p < w.G.degree v then
      (w.G.nbr v ⟨p, lt_of_lt_of_le h (w.G.degree_le v)⟩,
        some (w.G.rev v ⟨p, lt_of_lt_of_le h (w.G.degree_le v)⟩).val)
    else (v, e)
  | none => (v, e)

/-- The view of the agent at `v` with the entry port `e`. -/
def pebbleView (a : OraclePebbleAlgo) (w : GraphAgentInstance) (v : Fin w.n) (e : Option ℕ) :
    OracleView :=
  ⟨w.G.degree v, e, a.oracle w v⟩

/-- **The run**: at step `t`, the node of the agent, its entry port and its state.  It starts at
the start of agent `0`, with no entry port, in the initial state. -/
def pebbleConf (a : OraclePebbleAlgo) (w : GraphAgentInstance) : ℕ → Fin w.n × Option ℕ × ℕ
  | 0 => (w.start ⟨0, w.hteam⟩, none, a.init)
  | t + 1 =>
    let c := pebbleConf a w t
    let r := a.step c.2.2 (pebbleView a w c.1 c.2.1)
    let m := pebbleMove w c.1 c.2.1 r.2
    (m.1, m.2, r.1)

/-- The walk of the agent. -/
def pebbleWalk (a : OraclePebbleAlgo) (w : GraphAgentInstance) : AgentWalk (Fin w.n) :=
  fun t => (pebbleConf a w t).1

/-- **Solving**: the agent reaches the treasure. -/
abbrev PebbleSolves (a : OraclePebbleAlgo) (w : GraphAgentInstance) : Prop :=
  MobilityMatters.Specs.FindsTreasure (pebbleWalk a w) w.treasure

/-- **The time**: the edge traversals until the first arrival at the treasure (`HuntCost`);
`0` (junk, the time is unbounded) when the agent never reaches it. -/
noncomputable def pebbleTime (a : OraclePebbleAlgo) (w : GraphAgentInstance) : ℕ :=
  open Classical in
  if h : PebbleSolves a w then HuntCost (pebbleWalk a w) w.treasure h else 0

/-- **The number of pebbles** the oracle places on the world. -/
def pebbleCount (a : OraclePebbleAlgo) (w : GraphAgentInstance) : ℕ :=
  (Finset.univ.filter fun v => a.oracle w v = true).card

/-- **Admission**: the graph is connected and the instance has the one hunter. -/
def PebbleAdmits (w : GraphAgentInstance) : Prop :=
  w.H.Connected ∧ w.team = 1

/-! ### The model -/

/-- The axes the survey records for `treasure-hunt/pebbles` (`direction = undirected`,
`dynamics = static`, `graph-size = finite`, `help = pebbles`), the other axes at the family's
defaults (those of the generated `axes_advice`, with `help := .pebbles`). -/
def axes_pebbles_recorded : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .arbitrary
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .finite
  start := .delay
  help := .pebbles
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- They are the survey's assumptions of the variant. -/
theorem axes_pebbles_recorded_assumptions :
    axesToAssumptions axes_pebbles_recorded familyGoal = Claims.treasure_hunt.assumptions_pebbles := by
  decide

/-- **The model of `treasure-hunt/pebbles`** ([Gorain2022Pebble]): oracle-placed identical
pebbles, at most one per node; one deterministic hunter with unbounded memory; solving is
reaching the treasure, the time is the edge traversals until the first arrival, the memory slot
is the number of pebbles, the degree is the actual maximum degree. -/
noncomputable def model_pebbles_hunt : Model where
  assumptions := axesToAssumptions axes_pebbles_recorded familyGoal
  World := GraphAgentInstance
  Algo := OraclePebbleAlgo
  goal a w := PebbleSolves a w
  Solves a w := PebbleSolves a w
  team w := w.team
  size w := w.n
  edges w := instanceEdges w
  degree w := DesignerLabels.maxDegree w
  agents _ := 1
  colours _ := 0
  bits a w := pebbleCount a w
  time a w := pebbleTime a w
  admits _ w := PebbleAdmits w
  timeBounded a w := PebbleSolves a w

/-- The assumptions of the model are the survey's. -/
theorem model_pebbles_hunt_assumptions :
    model_pebbles_hunt.assumptions = Claims.treasure_hunt.assumptions_pebbles :=
  axes_pebbles_recorded_assumptions

/-- The memory slot is the number of pebbles. -/
theorem model_pebbles_hunt_bits (a : OraclePebbleAlgo) (w : GraphAgentInstance) :
    model_pebbles_hunt.bits a w = pebbleCount a w := rfl

/-- The time of a solver is the cost of its hunt. -/
theorem model_pebbles_hunt_time (a : OraclePebbleAlgo) (w : GraphAgentInstance)
    (h : model_pebbles_hunt.Solves a w) :
    model_pebbles_hunt.time a w = HuntCost (pebbleWalk a w) w.treasure h := by
  show pebbleTime a w = _
  unfold pebbleTime
  exact dite_eq_left h

/-! ### The parameters and the rows -/

/-- `D`: the distance from the start to the treasure. -/
noncomputable def pebbleD (w : GraphAgentInstance) : ℕ := treasureDist w

/-- `Δ`: the actual maximum degree of the graph. -/
def pebbleΔ (w : GraphAgentInstance) : ℕ := DesignerLabels.maxDegree w

/-- `log Δ`, read as `Nat.log2 Δ + 1` (positive for `Δ = 1`; within a factor `2` of `log₂ Δ`
for `Δ ≥ 2`). -/
def pebbleLog (w : GraphAgentInstance) : ℕ := Nat.log2 (pebbleΔ w) + 1

/-- **R1** ([Gorain2022Pebble] Thm 2.1, p.22, with the pebble count of its proof and §1.2): one
algorithm (agent and oracle) and one constant `c`: on every admitted world it finds the treasure
within `c (D log Δ + log³ Δ)` edge traversals, with at most `c D log Δ` pebbles; and it admits a
world. -/
def gorainUpper : Prop :=
  ∃ c : ℕ, ∃ a : OraclePebbleAlgo, (∃ w, model_pebbles_hunt.admits a w) ∧
    ∀ w, model_pebbles_hunt.admits a w →
      model_pebbles_hunt.Solves a w ∧
      model_pebbles_hunt.time a w ≤ c * (pebbleD w * pebbleLog w + pebbleLog w ^ 3) ∧
      model_pebbles_hunt.bits a w ≤ c * (pebbleD w * pebbleLog w)

/-- **LB** ([Gorain2022Pebble] Thm 3.1, p.23, quantifiers of its proof): one constant `c > 0`;
for every `Δ ≥ 2`, `D ≥ 1` and every algorithm (agent and oracle, any number of pebbles) there is
an admitted tree with the treasure at distance `D` and maximum degree `Δ` on which the algorithm
does not find the treasure within fewer than `D log₂ Δ / c` edge traversals. -/
def gorainLower : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ Δ D : ℕ, 2 ≤ Δ → 1 ≤ D → ∀ a : OraclePebbleAlgo,
    ∃ w : GraphAgentInstance, model_pebbles_hunt.admits a w ∧ w.H.IsTree ∧
      pebbleD w = D ∧ pebbleΔ w = Δ ∧
      ¬ (model_pebbles_hunt.Solves a w ∧ c * model_pebbles_hunt.time a w < D * Nat.log2 Δ)

/-! ### An admitted world, a solver and a failing algorithm: the path of three nodes -/

/-- The port graph of the path `0 - 1 - 2`: port `0` leads right (left at the end `2`). -/
def path3PortGraph : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin 3) 2 where
  degree := fun v => if v.val = 1 then 2 else 1
  degree_le := fun v => by split_ifs <;> omega
  nbr := fun v p =>
    ⟨if v.val = 2 then 1 else if p.val = 0 then v.val + 1 else v.val - 1, by
      have := v.isLt; split_ifs <;> omega⟩
  nbr_inj := by decide
  rev := fun v p => ⟨if v.val = 0 ∧ p.val = 0 then 1 else 0, by split_ifs <;> omega⟩
  rev_valid := by decide
  rev_spec := by decide

/-- One hunter on the path, start `0`, treasure `2`, anonymous nodes. -/
def path3Inst : GraphAgentInstance where
  n := 3
  D := 2
  G := path3PortGraph
  H := SimpleGraph.pathGraph 3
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
  treasure := 2

/-- The path world is admitted. -/
theorem path3Inst_admits : PebbleAdmits path3Inst :=
  ⟨SimpleGraph.pathGraph_connected 2, rfl⟩

/-- The walker: no pebbles; the agent always leaves by port `0`. -/
def walkerPebble : OraclePebbleAlgo where
  oracle := fun _ _ => false
  init := 0
  step := fun q _ => (q, some 0)

/-- The idle hunter: no pebbles; the agent never moves. -/
def idlePebble : OraclePebbleAlgo where
  oracle := fun _ _ => false
  init := 0
  step := fun q _ => (q, none)

/-- The walker is at the treasure after two steps. -/
theorem walkerPebble_at_two : pebbleWalk walkerPebble path3Inst 2 = path3Inst.treasure := by
  decide

/-- **The walker solves the path world**, within `2` edge traversals. -/
theorem walkerPebble_solves :
    model_pebbles_hunt.Solves walkerPebble path3Inst ∧
      model_pebbles_hunt.time walkerPebble path3Inst ≤ 2 := by
  have hs : PebbleSolves walkerPebble path3Inst := ⟨2, walkerPebble_at_two⟩
  refine ⟨hs, ?_⟩
  rw [model_pebbles_hunt_time _ _ hs]
  show MoveCost (pebbleWalk walkerPebble path3Inst)
    (TreasureTime (pebbleWalk walkerPebble path3Inst) path3Inst.treasure hs) ≤ 2
  refine (moveCost_mono (treasureTime_min walkerPebble_at_two)).trans ?_
  unfold MoveCost
  refine (Finset.sum_le_sum (g := fun _ => 1) fun _ _ => ?_).trans ?_
  · split <;> omega
  · simp

/-- The idle hunter stays at its start. -/
theorem idlePebble_walk (w : GraphAgentInstance) (t : ℕ) :
    pebbleWalk idlePebble w t = w.start ⟨0, w.hteam⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- **The idle hunter fails** on the path world. -/
theorem idlePebble_fails : ¬ model_pebbles_hunt.Solves idlePebble path3Inst := by
  rintro ⟨t, ht⟩
  rw [idlePebble_walk] at ht
  exact absurd ht (by decide)

/-- **A solver and a failing algorithm on one admitted world**, with no pebbles. -/
theorem pebble_witness_distinguishes :
    model_pebbles_hunt.admits walkerPebble path3Inst ∧
    model_pebbles_hunt.admits idlePebble path3Inst ∧
    model_pebbles_hunt.Solves walkerPebble path3Inst ∧
    model_pebbles_hunt.time walkerPebble path3Inst ≤ 2 ∧
    model_pebbles_hunt.bits walkerPebble path3Inst = 0 ∧
    ¬ model_pebbles_hunt.Solves idlePebble path3Inst :=
  ⟨path3Inst_admits, path3Inst_admits, walkerPebble_solves.1, walkerPebble_solves.2,
    by decide, idlePebble_fails⟩

end MobilityMatters.Survey.TreasureHunt.Models
