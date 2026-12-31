module

public import MobilityMatters.Assemble.GraphAgents.Compose

@[expose] public section

/-!
# Exploration with stop guided by node labels chosen by the designer (hub task 377)

The engine of the variant `exploration/designer-labels` ([Cohen2008Label], TALG version,
`papers/Cohen2008Label.pdf`).

**The setting** ([Cohen2008Label] §1.1-1.2, pp. 112-113).  One robot, a finite automaton, on an
anonymous, connected, undirected graph.  "The port numbering is given as part of the input graph,
and the robot has no a priori information about it": the ports are the **adversary's** (`w.G`).
The **designer** labels the nodes "in a preprocessing stage": "If the robot R in state `s` enters a
node of degree `d`, labeled by `l`, through port `i`, then it switches to state `s'` and exits the
node through port `i'`, where `(s', i') = f(s, i, d, l)`".  So an **algorithm** is the pair
*node labelling × automaton* (`DLAlgo`).  The labelling may depend on the instance (graph and port
numbering: Thm 2.1 "for any m-edge graph G, it is possible to color the nodes of G") but not on the
start node: the robot must explore "starting from any given node" (`Explores` quantifies over
every start `v₀` for one labelling; the instance's own `w.start` is not read).

**Labels.**  A labelling uses `labels` values ("color the nodes of G with three colors (or
alternatively, assign each node a 2-bit label)", Thm 2.1; two colours in Thm 3.1).  The number of
values is a field of the algorithm and is read as the model's **colours** measure, so a claim
bounds it (`colours a = a.labels`).

**Stop** ([Cohen2008Label] Thm 2.1/3.1: "terminating after identifying that the entire graph has
been traversed").  The transition function may answer `none`: the robot stops (`Halted`).  The goal
(`Explores`): from every start node the robot stops, and every node is visited by then.

**Time** (Thm 2.1: "the total number of edge traversals by the robot is at most 20m"): the number of
moves before the stop (`haltTime`), maximised over the start node (`time`).  On a connected graph of
at least two nodes every move is an edge traversal (`move_adj`); at a node without ports the robot
stays.  If the robot does not stop from some start the time is unbounded (`timeBounded` fails; the
value `0` is junk).

**Memory**: "The size of the robot's memory equals the logarithm of the number of states" (p. 112):
`⌈log₂ #states⌉`.  The labels are not memory.

**Degree**: the maximum degree `Δ` of the graph `w.H` (`maxDegree`), not the adversary's bound
`w.D` (engine finding D-vs-Delta): Thm 3.1 is "for any integer Δ ... any graph G of degree bounded
by Δ".

| source | Lean name | status |
|---|---|---|
| [Cohen2008Label] p. 113, `(s', i') = f(s, i, d, l)`, with stop | `LabelAutomaton`, `move` | DEFINED |
| [Cohen2008Label] p. 113, labels assigned by the designer | `DLAlgo.labelling` | DEFINED |
| Thm 2.1/3.1, explore from any node and terminate | `Explores` | DEFINED |
| Thm 2.1, number of edge traversals | `haltTime`, `time` | DEFINED |
| a labelling exists for every graph | `constLabelling`, `exists_labelling` | PROVED |
| a move stays or follows an edge of `w.H` | `move_node`, `move_adj` | PROVED |
| non-vacuity: the stopping robot explores every one-node instance | `explores_stopAtOnce` | PROVED |
| not every algorithm: the robot that never stops explores nothing | `not_explores_neverStop` | PROVED |
| non-vacuity with a 3-valued labelling: a one-node instance of one robot, solved | `stopAtOnce3`, `oneNodeInstance`, `explores_stopAtOnce3`, `oneNodeInstance_solved` | PROVED |
| non-vacuity in the model: an admitted, solved instance with colours 3 (when the parts admit the one-node instance) | `modelDesignerLabels_nonvacuous_threeLabels` | PROVED |
| the model | `modelDesignerLabels` | DEFINED |
-/

namespace MobilityMatters.Assemble.GraphAgents.DesignerLabels

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

/-! ## The algorithm: a node labelling and an automaton -/

/-- **The robot**: a Mealy automaton with `states` states, the state `0` initial, reading node
labels from `Fin labels`.  `step s i d l`: in state `s`, having entered a node of degree `d` and
label `l` through the port `i` (`none` before the first move), the robot either stops (`none`) or
switches to `s'` and leaves through the port `i' mod d` (`some (s', i')`). -/
structure LabelAutomaton (labels : ℕ) where
  /-- the number of states -/
  states : ℕ
  /-- there is a state -/
  states_pos : 0 < states
  /-- the transition function `f(s, i, d, l)`; `none` is the stop -/
  step : Fin states → Option ℕ → ℕ → Fin labels → Option (Fin states × ℕ)

/-- The initial state. -/
def LabelAutomaton.init {L : ℕ} (A : LabelAutomaton L) : Fin A.states := ⟨0, A.states_pos⟩

/-- **An algorithm of the variant**: the number of label values, the designer's labelling of the
nodes of every instance, and the robot. -/
structure DLAlgo where
  /-- the number of label values (colours) -/
  labels : ℕ
  /-- the designer's labelling of the nodes of the instance -/
  labelling : (w : GraphAgentInstance) → Fin w.n → Fin labels
  /-- the robot -/
  auto : LabelAutomaton labels

/-- A labelling exists for every graph as soon as there is a label value. -/
def constLabelling {L : ℕ} (l : Fin L) : (w : GraphAgentInstance) → Fin w.n → Fin L :=
  fun _ _ => l

/-- Hypothesis: `0 < L`, a label space `Fin L` with a value, and any instance `w`. Conclusion: the type of labellings `Fin w.n → Fin L` of the nodes of `w` is nonempty; the witness is the constant labelling `constLabelling ⟨0, hL⟩ w`. -/
theorem exists_labelling {L : ℕ} (hL : 0 < L) (w : GraphAgentInstance) :
    Nonempty (Fin w.n → Fin L) :=
  ⟨constLabelling ⟨0, hL⟩ w⟩

/-! ## The run -/

/-- A **configuration**: the node of the robot, its state, and the port through which it entered
the node (`none` before its first move). -/
abbrev Conf (a : DLAlgo) (w : GraphAgentInstance) : Type :=
  Fin w.n × Fin a.auto.states × Option (Fin w.D)

/-- The output of the automaton in a configuration: it reads the state, the entry port, the
degree of the node in the adversary's port graph, and the designer's label of the node. -/
def output (a : DLAlgo) (w : GraphAgentInstance) (c : Conf a w) : Option (Fin a.auto.states × ℕ) :=
  a.auto.step c.2.1 (c.2.2.map Fin.val) (w.G.degree c.1) (a.labelling w c.1)

/-- The robot has stopped in the configuration. -/
def Halted (a : DLAlgo) (w : GraphAgentInstance) (c : Conf a w) : Prop :=
  output a w c = none

instance (a : DLAlgo) (w : GraphAgentInstance) (c : Conf a w) : Decidable (Halted a w c) :=
  inferInstanceAs (Decidable (output a w c = none))

/-- **One move**: a stopped robot stays; otherwise it leaves through the port its automaton names
(modulo the degree) and enters the neighbour through the port `rev`; at a node without ports it
only changes its state. -/
def move (a : DLAlgo) (w : GraphAgentInstance) (c : Conf a w) : Conf a w :=
  match output a w c with
  | none => c
  | some (s', i') =>
    if h : 0 < w.G.degree c.1 then
      let p : Fin w.D := ⟨i' % w.G.degree c.1,
        lt_of_lt_of_le (Nat.mod_lt _ h) (w.G.degree_le c.1)⟩
      (w.G.nbr c.1 p, s', some (w.G.rev c.1 p))
    else (c.1, s', c.2.2)

/-- The start configuration from the node `v₀`. -/
def startConf (a : DLAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) : Conf a w :=
  (v₀, a.auto.init, none)

/-- The **run** from the start node `v₀`. -/
def orbit (a : DLAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) (t : ℕ) : Conf a w :=
  (move a w)^[t] (startConf a w v₀)

/-- The robot stops from `v₀`. -/
def Stops (a : DLAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) : Prop :=
  ∃ t, Halted a w (orbit a w v₀ t)

open Classical in
/-- **The stop time** from `v₀`: the number of moves before the robot stops (`0` if it never
stops; junk, see `timeBounded`). -/
noncomputable def haltTime (a : DLAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) : ℕ :=
  if h : Stops a w v₀ then Nat.find h else 0

/-- **The time**: the stop time for the worst start node. -/
noncomputable def time (a : DLAlgo) (w : GraphAgentInstance) : ℕ :=
  Finset.univ.sup (haltTime a w)

/-- **Exploration with stop from every start node**: the robot stops, and every node is visited
by the stop. -/
def Explores (a : DLAlgo) (w : GraphAgentInstance) : Prop :=
  ∀ v₀ : Fin w.n, Stops a w v₀ ∧
    ∀ v : Fin w.n, ∃ t ≤ haltTime a w v₀, (orbit a w v₀ t).1 = v

/-- **The maximum degree** `Δ` of the instance's graph `w.H`. -/
def maxDegree (w : GraphAgentInstance) : ℕ :=
  letI := w.hAdj
  Finset.univ.sup fun v => (w.H.neighborFinset v).card

/-! ## Facts of the run -/

/-- Hypotheses: an algorithm `a`, an instance `w`, a start node `v₀` and a time `t`. Conclusion: the run at time `t + 1` is one `move` applied to the run at time `t`, `orbit a w v₀ (t + 1) = move a w (orbit a w v₀ t)`. -/
theorem orbit_succ (a : DLAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) (t : ℕ) :
    orbit a w v₀ (t + 1) = move a w (orbit a w v₀ t) := by
  unfold orbit
  rw [Function.iterate_succ_apply']

/-- A stopped robot stays stopped. -/
theorem move_of_halted (a : DLAlgo) (w : GraphAgentInstance) (c : Conf a w)
    (h : Halted a w c) : move a w c = c := by
  unfold move
  rw [show output a w c = none from h]

/-- **A move stays or follows an edge** of the instance's graph. -/
theorem move_node (a : DLAlgo) (w : GraphAgentInstance) (c : Conf a w) :
    (move a w c).1 = c.1 ∨ w.H.Adj c.1 (move a w c).1 := by
  unfold move
  rcases output a w c with _ | ⟨s', i'⟩
  · exact Or.inl rfl
  · dsimp only
    split
    · rename_i h
      exact Or.inr ((w.compat _ _).mpr ⟨_, Nat.mod_lt _ h, rfl⟩)
    · exact Or.inl rfl

/-- A robot that does not stop, at a node with a port, follows an edge. -/
theorem move_adj (a : DLAlgo) (w : GraphAgentInstance) (c : Conf a w)
    (hc : ¬ Halted a w c) (h : 0 < w.G.degree c.1) : w.H.Adj c.1 (move a w c).1 := by
  unfold Halted at hc
  unfold move
  rcases ho : output a w c with _ | ⟨s', i'⟩
  · exact absurd ho hc
  · dsimp only
    split
    · exact (w.compat _ _).mpr ⟨_, Nat.mod_lt _ h, rfl⟩
    · contradiction

/-! ## Sanity: the goal is met by some algorithm and not by every one -/

/-- The robot that stops at once (one state, one label). -/
def stopAtOnce : DLAlgo where
  labels := 1
  labelling := constLabelling 0
  auto := { states := 1, states_pos := Nat.one_pos, step := fun _ _ _ _ => none }

/-- The robot that never stops: it always leaves by port `0`. -/
def neverStop : DLAlgo where
  labels := 1
  labelling := constLabelling 0
  auto := { states := 1, states_pos := Nat.one_pos, step := fun s _ _ _ => some (s, 0) }

/-- Hypotheses: any instance `w` and start node `v₀`. Conclusion: the robot `stopAtOnce` has stop time `0` from `v₀`, since it is halted in its start configuration. -/
theorem haltTime_stopAtOnce (w : GraphAgentInstance) (v₀ : Fin w.n) :
    haltTime stopAtOnce w v₀ = 0 := by
  classical
  have hs : Stops stopAtOnce w v₀ := ⟨0, rfl⟩
  unfold haltTime
  simp only [hs, ↓reduceDIte]
  exact (Nat.find_eq_zero hs).2 rfl

/-- **Non-vacuity**: the robot that stops at once explores every one-node instance. -/
theorem explores_stopAtOnce (w : GraphAgentInstance) (hn : w.n = 1) :
    Explores stopAtOnce w := by
  intro v₀
  refine ⟨⟨0, rfl⟩, fun v => ⟨0, Nat.zero_le _, ?_⟩⟩
  have h1 : ∀ x y : Fin w.n, x = y := fun x y => Fin.ext (by have := x.isLt; have := y.isLt; omega)
  exact h1 _ _

/-- **Not every algorithm meets the goal**: the robot that never stops explores no instance with a
node. -/
theorem not_explores_neverStop (w : GraphAgentInstance) (v₀ : Fin w.n) :
    ¬ Explores neverStop w := by
  intro h
  obtain ⟨t, ht⟩ := (h v₀).1
  exact Option.some_ne_none _ ht


/-- The robot that stops at once, with a **3-valued** labelling (the label space of Thm 2.1). -/
def stopAtOnce3 : DLAlgo where
  labels := 3
  labelling := constLabelling 0
  auto := { states := 1, states_pos := Nat.one_pos, step := fun _ _ _ _ => none }

/-- The robot with three label values that stops at once explores every one-node instance. -/
theorem explores_stopAtOnce3 (w : GraphAgentInstance) (hn : w.n = 1) :
    Explores stopAtOnce3 w := by
  intro v₀
  refine ⟨⟨0, rfl⟩, fun v => ⟨0, Nat.zero_le _, ?_⟩⟩
  exact Fin.ext (by have := v₀.isLt; have := v.isLt; simp only [orbit, Function.iterate_zero,
    id, startConf]; omega)

/-- The instance with one node, no port and one robot. -/
def oneNodeInstance : GraphAgentInstance where
  n := 1
  D := 0
  G :=
    { degree := fun _ => 0
      degree_le := fun _ => le_rfl
      nbr := fun _ q => Fin.elim0 q
      nbr_inj := fun _ q => Fin.elim0 q
      rev := fun _ q => Fin.elim0 q
      rev_valid := fun _ q => Fin.elim0 q
      rev_spec := fun _ q => Fin.elim0 q }
  H := ⊥
  hAdj := inferInstance
  compat := by decide
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- **Non-vacuity with three label values**: the one-node instance has one robot and is explored
by the 3-label robot that stops at once. -/
theorem oneNodeInstance_solved :
    oneNodeInstance.team = 1 ∧ Explores stopAtOnce3 oneNodeInstance :=
  ⟨rfl, explores_stopAtOnce3 _ rfl⟩

/-! ## The model -/

/-- **The model of the variant** `designer-labels`: the algorithms are the pairs *node labelling ×
automaton*, the instances the graph-agent instances with one agent that meet the instance
conditions of the parts `X`, the goal exploration with stop from every start node, the time the
number of moves before the stop (worst start), the memory `⌈log₂ #states⌉` bits, the colours the
number of label values, the degree the maximum degree `Δ` of `w.H`.  The `goal` record is read
only for the assumptions (`axesToAssumptions`). -/
noncomputable def modelDesignerLabels (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) :
    Model where
  assumptions := axesToAssumptions axes goal
  World := GraphAgentInstance
  Algo := DLAlgo
  goal a w := w.team = 1 ∧ Explores a w
  Solves a w := w.team = 1 ∧ Explores a w
  team w := w.team
  size w := instanceSize w
  edges w := instanceEdges w
  degree w := maxDegree w
  diameter w := graphDiameter w.H
  agents _ := 1
  teamAt _ w := w.team
  colours a := a.labels
  bits a _ := Nat.clog 2 a.auto.states
  time a w := time a w
  admits _ w := w.team = 1 ∧ X.instanceOk axes w
  timeBounded a w := ∀ v₀ : Fin w.n, Stops a w v₀

/-- The model carries the assumptions of the variant. -/
theorem modelDesignerLabels_assumptions (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (X : Parts) : (modelDesignerLabels axes goal X).assumptions = axesToAssumptions axes goal :=
  rfl

/-- On the instances it solves, the time of an algorithm is a uniform bound. -/
theorem modelDesignerLabels_timeBounded_of_solves (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (X : Parts) (a : DLAlgo) (w : GraphAgentInstance)
    (h : (modelDesignerLabels axes goal X).Solves a w) :
    (modelDesignerLabels axes goal X).timeBounded a w :=
  fun v₀ => (h.2 v₀).1

/-- **Non-vacuity of the model with a 3-valued labelling**: when the parts admit the one-node
instance, the model has an algorithm with three label values (colours `3`) that is admitted on an
instance and solves it. -/
theorem modelDesignerLabels_nonvacuous_threeLabels (axes : GraphAgentAxes)
    (goal : GraphAgentGoal) (X : Parts) (hX : X.instanceOk axes oneNodeInstance) :
    ∃ (a : (modelDesignerLabels axes goal X).Algo) (w : (modelDesignerLabels axes goal X).World),
      (modelDesignerLabels axes goal X).colours a = 3 ∧
      (modelDesignerLabels axes goal X).admits a w ∧
      (modelDesignerLabels axes goal X).Solves a w :=
  ⟨stopAtOnce3, oneNodeInstance, rfl, ⟨rfl, hX⟩, oneNodeInstance_solved⟩

end MobilityMatters.Assemble.GraphAgents.DesignerLabels
