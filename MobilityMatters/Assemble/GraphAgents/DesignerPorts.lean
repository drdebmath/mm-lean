module

public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Problems.Exploration

@[expose] public section

/-!
# Periodic exploration with port numbers chosen by the designer (hub task 124, 17 Nov 2026)

The engine of the variant `exploration/designer-ports` ([Czyzowicz2012Periodic],
[Ilcinkas2008Ports], [Gasieniec2008Periodic], [Kosowski2012Decomposition]).

**The setting** ([Czyzowicz2012Periodic], arXiv version, §1 pp. 2-3).  One agent, a finite
automaton, on an anonymous, connected, undirected graph.  "Edges at a node `v` are assigned port
numbers in `{1, …, d_v}` in a one-to-one manner"; the agent is a **Mealy automaton**: "If the
automaton enters a node `v` of degree `d_v` through port `i` in state `s`, it switches to state
`s'` and exits the node through port `i'`, where `(s', i') = f(s, i, d_v)`."  The port numbers
are **not** the adversary's: "if port numbers are carefully assigned (still satisfying the
condition that at each node `v`, port numbers from 1 to `d_v` are used), then a simple agent,
even oblivious, can perform periodic graph exploration".  So an **algorithm** is the pair
*port labelling × automaton* (`DPAlgo`): the designer's labelling is part of the algorithm and not
of the instance.  It may depend on the instance (`PortChoice.relabel`), and it must work from
every start node (`Explores`, `period`).  The adversary's port graph `w.G` of the instance is
read only through the underlying graph `w.H` (`PortChoice.compat`); `PortChoice.adversary`
shows that the adversary's labelling is one of the designer's choices.

**The period** ([Czyzowicz2012Periodic] p. 3): "we want to minimise the maximum number of edge
traversals performed by the agent between two consecutive visits of a generic node, while the
agent enters this node in the same state through the same port".  The run of the agent is
deterministic on a static graph, so it is eventually periodic in its **configuration** (node,
state, entry port) (`Conf`, `move`, `orbit`); the period is the length of the cycle of that orbit
(`cycleLength`, Mathlib's `Function.minimalPeriod` at the configuration reached after
`card Conf` steps, which lies on the cycle), maximised over the start node (`period`).
[Ilcinkas2008Ports] words the period per node ("between two consecutive visits of a node"),
which is at most the cycle length, so its upper bounds transfer.  On a connected graph of at least
two nodes every node has a port, so every step of `move` is an edge traversal; on the one-node
graph the agent stays, and the cycle has length `1` (the paper's count would be `0`).

**Memory** ([Czyzowicz2012Periodic] p. 2): "the number of bits needed to encode these states. For
example an oblivious agent has a single state, or equivalently zero memory bits":
`bits = ⌈log₂ #states⌉`.

**Instances.**  The graph-agent instances (`GraphAgentInstance`), with one agent, and the instance
conditions of the variant's parts (`Parts.instanceOk`: connected, undirected, …), as in the
variant `perpetual`.  No file of task 90 (`Core`, `Compose`, `ComposeFacts`, `Dynamic`) is
changed; this file imports `Compose` only for `Parts` and its instance conditions.

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2012Periodic] §1 pp. 2-3, the agent (Mealy automaton `f(s, i, d_v)`) | `PortAutomaton`, `move` | DEFINED |
| [Czyzowicz2012Periodic] p. 2, port numbers chosen by the designer | `PortChoice`, `DPAlgo` | DEFINED |
| [Czyzowicz2012Periodic] p. 3, the period | `cycleLength`, `period` | DEFINED |
| periodic exploration (`ExploreInfinitelyOften`, every start) | `Explores` | DEFINED |
| the run is eventually periodic (finite configurations) | `exists_isPeriodicPt_cycleStart`, `cycleLength_pos` | PROVED |
| a step stays or follows an edge of `w.H` | `move_node`, `move_adj` | PROVED |
| the model | `modelDesignerPorts` | DEFINED |
-/

namespace MobilityMatters.Assemble.GraphAgents.DesignerPorts

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

/-! ## The algorithm: a port labelling and an automaton -/

/-- **The designer's port labelling**: for every instance, a port graph on the instance's
underlying graph `w.H` (two nodes are adjacent exactly when a port of one leads to the other).
The adversary's port graph `w.G` is not read. -/
structure PortChoice where
  /-- the port graph the designer chooses on the instance -/
  relabel : (w : GraphAgentInstance) → PortGraph (Fin w.n) w.D
  /-- it is a port labelling of the instance's graph -/
  compat : ∀ (w : GraphAgentInstance) (u v : Fin w.n),
    w.H.Adj u v ↔ ∃ p : Fin w.D, p.val < (relabel w).degree u ∧ (relabel w).nbr u p = v

/-- The adversary's own labelling is one of the designer's choices. -/
def PortChoice.adversary : PortChoice where
  relabel w := w.G
  compat w := w.compat

/-- **The agent**: a Mealy automaton with `states` states, the state `0` initial.
`step s i d = (s', i')`: in state `s`, having entered a node of degree `d` through the port `i`
(`none` before the first move), the agent switches to `s'` and leaves through the port
`i' mod d` ([Czyzowicz2012Periodic] p. 2, `(s', i') = f(s, i, d_v)`). -/
structure PortAutomaton where
  /-- the number of states -/
  states : ℕ
  /-- there is a state -/
  states_pos : 0 < states
  /-- the transition function `f(s, i, d)` -/
  step : Fin states → Option ℕ → ℕ → Fin states × ℕ

/-- The initial state. -/
def PortAutomaton.init (A : PortAutomaton) : Fin A.states := ⟨0, A.states_pos⟩

/-- **An algorithm of the variant**: the designer's port labelling and the agent's automaton. -/
structure DPAlgo where
  /-- the port labelling -/
  ports : PortChoice
  /-- the automaton -/
  auto : PortAutomaton

/-! ## The run -/

/-- A **configuration**: the node of the agent, its state, and the port through which it entered
the node (`none` before its first move). -/
abbrev Conf (a : DPAlgo) (w : GraphAgentInstance) : Type :=
  Fin w.n × Fin a.auto.states × Option (Fin w.D)

/-- The output of the automaton in a configuration. -/
def output (a : DPAlgo) (w : GraphAgentInstance) (c : Conf a w) : Fin a.auto.states × ℕ :=
  a.auto.step c.2.1 (c.2.2.map Fin.val) ((a.ports.relabel w).degree c.1)

/-- The port the agent leaves through, at a node with a port. -/
def exitPort (a : DPAlgo) (w : GraphAgentInstance) (c : Conf a w)
    (h : 0 < (a.ports.relabel w).degree c.1) : Fin w.D :=
  ⟨(output a w c).2 % (a.ports.relabel w).degree c.1,
    lt_of_lt_of_le (Nat.mod_lt _ h) ((a.ports.relabel w).degree_le c.1)⟩

/-- The exit port chosen by `exitPort` at a node of positive degree `h` is a valid port of the designer's labelling there: its value is below the node's degree (it is the automaton's output reduced modulo the degree). -/
theorem exitPort_valid (a : DPAlgo) (w : GraphAgentInstance) (c : Conf a w)
    (h : 0 < (a.ports.relabel w).degree c.1) :
    (exitPort a w c h).val < (a.ports.relabel w).degree c.1 :=
  Nat.mod_lt _ h

/-- **One move** of the agent: it leaves through the port its automaton names, and enters the
neighbour through the port `rev`; at a node without ports it stays. -/
def move (a : DPAlgo) (w : GraphAgentInstance) (c : Conf a w) : Conf a w :=
  if h : 0 < (a.ports.relabel w).degree c.1 then
    ((a.ports.relabel w).nbr c.1 (exitPort a w c h), (output a w c).1,
      some ((a.ports.relabel w).rev c.1 (exitPort a w c h)))
  else (c.1, (output a w c).1, c.2.2)

/-- The start configuration from the node `v₀`. -/
def startConf (a : DPAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) : Conf a w :=
  (v₀, a.auto.init, none)

/-- The **orbit** of the configurations from the start node `v₀`. -/
def orbit (a : DPAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) (t : ℕ) : Conf a w :=
  (move a w)^[t] (startConf a w v₀)

/-- The configuration after `card Conf` moves: it lies on the cycle of the orbit. -/
def cycleStart (a : DPAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) : Conf a w :=
  orbit a w v₀ (Fintype.card (Conf a w))

/-- **The length of the cycle** of the orbit from `v₀`. -/
noncomputable def cycleLength (a : DPAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) : ℕ :=
  Function.minimalPeriod (move a w) (cycleStart a w v₀)

/-- **The period**: the length of the cycle, for the worst start node. -/
noncomputable def period (a : DPAlgo) (w : GraphAgentInstance) : ℕ :=
  Finset.univ.sup (cycleLength a w)

/-- **Periodic exploration**: from every start node, the agent visits every node infinitely
often. -/
def Explores (a : DPAlgo) (w : GraphAgentInstance) : Prop :=
  ∀ v₀ : Fin w.n, Problems.ExploreInfinitelyOften (fun t => (orbit a w v₀ t).1)

/-! ## Facts of the run -/

/-- Moves compose along the orbit: the configuration after `s + t` moves from `v₀` is the result of `s` further moves applied to the configuration after `t` moves. -/
theorem orbit_add (a : DPAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) (s t : ℕ) :
    orbit a w v₀ (s + t) = (move a w)^[s] (orbit a w v₀ t) := by
  unfold orbit
  rw [Function.iterate_add_apply]

/-- Iterating `move` `s` times from `cycleStart` (the configuration after `card Conf` moves) gives the orbit configuration at time `s + card Conf`. -/
theorem iterate_cycleStart (a : DPAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) (s : ℕ) :
    (move a w)^[s] (cycleStart a w v₀) = orbit a w v₀ (s + Fintype.card (Conf a w)) := by
  unfold cycleStart
  rw [orbit_add]

/-- Two equal configurations of the orbit, the first one before `card Conf`, make the
configuration after `card Conf` moves periodic. -/
theorem isPeriodicPt_of_eq (a : DPAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) {i j : ℕ}
    (hij : i < j) (hiN : i ≤ Fintype.card (Conf a w)) (h : orbit a w v₀ i = orbit a w v₀ j) :
    Function.IsPeriodicPt (move a w) (j - i) (cycleStart a w v₀) := by
  show (move a w)^[j - i] (cycleStart a w v₀) = cycleStart a w v₀
  rw [iterate_cycleStart]
  have e1 : j - i + Fintype.card (Conf a w) = (Fintype.card (Conf a w) - i) + j := by omega
  rw [e1, orbit_add, ← h, ← orbit_add]
  unfold cycleStart
  congr 1
  omega

/-- **The run is eventually periodic**: the configuration after `card Conf` moves is periodic,
with a positive period (pigeonhole on the `card Conf + 1` first configurations). -/
theorem exists_isPeriodicPt_cycleStart (a : DPAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) :
    ∃ p, 0 < p ∧ Function.IsPeriodicPt (move a w) p (cycleStart a w v₀) := by
  classical
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card (Conf a w) + 1) => orbit a w v₀ k.val)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have heq' : orbit a w v₀ i.val = orbit a w v₀ j.val := heq
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨j.val - i.val, by omega, isPeriodicPt_of_eq a w v₀ h (by omega) heq'⟩
  · exact ⟨i.val - j.val, by omega, isPeriodicPt_of_eq a w v₀ h (by omega) heq'.symm⟩

/-- The cycle has a positive length. -/
theorem cycleLength_pos (a : DPAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) :
    0 < cycleLength a w v₀ := by
  obtain ⟨p, hp, hper⟩ := exists_isPeriodicPt_cycleStart a w v₀
  exact Function.IsPeriodicPt.minimalPeriod_pos hp hper

/-- The configuration after `card Conf` moves is on the cycle. -/
theorem isPeriodicPt_cycleLength (a : DPAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) :
    Function.IsPeriodicPt (move a w) (cycleLength a w v₀) (cycleStart a w v₀) :=
  Function.isPeriodicPt_minimalPeriod _ _

/-- The period bounds the cycle of every start. -/
theorem cycleLength_le_period (a : DPAlgo) (w : GraphAgentInstance) (v₀ : Fin w.n) :
    cycleLength a w v₀ ≤ period a w :=
  Finset.le_sup (f := cycleLength a w) (Finset.mem_univ v₀)

/-- **A move stays or follows an edge** of the instance's graph. -/
theorem move_node (a : DPAlgo) (w : GraphAgentInstance) (c : Conf a w) :
    (move a w c).1 = c.1 ∨ w.H.Adj c.1 (move a w c).1 := by
  unfold move
  split
  · rename_i h
    exact Or.inr ((a.ports.compat w _ _).mpr ⟨exitPort a w c h, exitPort_valid a w c h, rfl⟩)
  · exact Or.inl rfl

/-- At a node with a port, a move follows an edge. -/
theorem move_adj (a : DPAlgo) (w : GraphAgentInstance) (c : Conf a w)
    (h : 0 < (a.ports.relabel w).degree c.1) : w.H.Adj c.1 (move a w c).1 := by
  unfold move
  split
  · rename_i h'
    exact (a.ports.compat w _ _).mpr ⟨exitPort a w c h', exitPort_valid a w c h', rfl⟩
  · rename_i h'
    exact absurd h h'

/-! ## The model -/

/-- **The model of the variant** `designer-ports`: the algorithms are the pairs *port labelling ×
automaton*, the instances the graph-agent instances with one agent that meet the instance
conditions of the parts `X` (those of the variant `perpetual`), the goal periodic exploration from
every start node, the time the **period**, the memory `⌈log₂ #states⌉` bits.  The `goal` record is
read only for the assumptions (`axesToAssumptions`). -/
noncomputable def modelDesignerPorts (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) :
    Model where
  assumptions := axesToAssumptions axes goal
  World := GraphAgentInstance
  Algo := DPAlgo
  goal a w := w.team = 1 ∧ Explores a w
  Solves a w := w.team = 1 ∧ Explores a w
  team w := w.team
  size w := instanceSize w
  edges w := instanceEdges w
  degree w := w.D
  diameter w := graphDiameter w.H
  agents _ := 1
  teamAt _ w := w.team
  colours _ := 0
  bits a _ := Nat.clog 2 a.auto.states
  time a w := period a w
  admits _ w := w.team = 1 ∧ X.instanceOk axes w
  timeBounded a w := ∀ v₀ : Fin w.n, 0 < cycleLength a w v₀

/-- The model carries the assumptions of the variant. -/
theorem modelDesignerPorts_assumptions (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (X : Parts) : (modelDesignerPorts axes goal X).assumptions = axesToAssumptions axes goal :=
  rfl

/-- The time is always a uniform bound: the cycle exists from every start. -/
theorem modelDesignerPorts_timeBounded (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (X : Parts) (a : DPAlgo) (w : GraphAgentInstance) :
    (modelDesignerPorts axes goal X).timeBounded a w :=
  fun v₀ => cycleLength_pos a w v₀

end MobilityMatters.Assemble.GraphAgents.DesignerPorts
