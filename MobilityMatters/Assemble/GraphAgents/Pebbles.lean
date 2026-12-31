module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The pebble slot of the one-agent graph engine (hub task #396, engine finding GA-no-pebble)

NOT GENERATED. Additive: `Core.lean`, `Compose.lean` and the framework's `Model` are unchanged.
The `markers` axis of the graph-agent atlas (`Core.lean`, `Markers`) had no engine: the view of
the composed engine has no slot for a marker (`scripts/generate_models.py`, `UNIMPLEMENTED_VALUES`).
This file is that slot, for one exploring agent.

## The sources

* **one pebble** ([Fraigniaud2005Space] §4 p.151): "the robot is placed initially in the node with
  the pebble"; the transition function is `f : S × {0,1} → S × Δ × {pick, drop}`: the agent reads
  whether the pebble lies on its node, and picks it up or drops it.
* **pebbles** ([Disser2019Pebbles] §2.2.2 p.7): a set `P = {1, …, p}` of **distinguishable**
  pebbles, all carried by the agent at the start; the agent sees the pebbles on its node and those
  it carries, and picks up and drops pebbles; "no space is needed to manage the pebbles": the
  memory is `log₂` of the number of states, the pebbles are not memory.

## The design (contract posted on #396 before the engine; reused by #393 unchanged)

* `PortMoves V`: what the slot needs of a graph -- the degree of a node, the head of a port, and
  the port by which the agent arrives at the head (`none` when the graph gives none, as on the
  directed graphs of #393, whose out-degrees are padded by self-loops and whose agent sees no
  in-port). `PortMoves.ofPortGraph` reads an undirected port graph (`Graphs.AgentsRound.PortGraph`).
* `PebbleSlot`: whether the pebbles start on the start node (one pebble) or in the agent's hand
  (pebbles), whether the view shows the entry port (the free entry-port input of engine finding
  E6, follow-up F-a of #180, needed for the `O(1)`-bit rows of [Disser2019Pebbles] on graphs of
  unbounded degree), and an optional fixed number of pebbles (exactly `1` for one pebble).
* `PebbleView p`: the degree of the node, the entry port (if shown), the pebbles lying on the node
  and the pebbles carried. `PebbleAction p`: the pebbles to pick up and to drop, the port to leave
  by (`none`: stay), and whether to halt.
* `PebbleProgram`: the number `p` of pebbles (a measure of the algorithm), the number of states,
  the initial state and the transition. The program is uniform: it is not told `n` or the degrees.
* the configuration keeps, for every pebble, the node it lies on or `none` (carried): the number of
  pebbles is conserved by construction (`pebble_count`), and the agent never holds more than `p`
  (`carried_card_le`).
* the measures: `pBits` = `⌈log₂ states⌉` (the pebbles are not memory), `pTime` the first round
  at which the goal is reached, and the pebble count `PebbleModel.pebbles`, the measure the family
  file `Survey/Exploration/Goal.lean` lists as PENDING. The framework's `Model` has no field for
  it, and adding one would rebuild every model of the library, so `PebbleModel` extends `Model`
  with it.
* the goals: with stop, the walk covers every node by a round `T` at which the agent has halted
  (its halt flag is set); with return, it has also halted at its start node; perpetual, every node
  is visited. They imply the shared predicates on the walk (`goalAt_stop_explore`,
  `goalAt_return_explore`).

The whiteboard slot (`NodeMemory.whiteboard`) is not used: a word at every node is much stronger
than `p` carried pebbles.
-/

namespace MobilityMatters.Assemble.GraphAgents.Pebbles

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents (GraphAgentAxes GraphAgentGoal axesToAssumptions)

/-! ## What the slot needs of a graph -/

/-- **The moves of a port graph**: the degree of a node, the head of the port `j` of `v` (the
agent stays on `v` when `j` is not a port of `v`), and the port of the head by which the agent
arrives (`none` when the graph does not give it, e.g. on a directed graph). -/
structure PortMoves (V : Type) where
  /-- the number of ports of a node (the out-degree on a directed graph) -/
  deg : V → ℕ
  /-- the head of the port `j` of `v` -/
  next : V → ℕ → V
  /-- the port of the head through which the agent arrives -/
  entry : V → ℕ → Option ℕ

/-- **The moves of an undirected port graph**: the head of a port is its neighbour, the entry
port is the reverse port. -/
def PortMoves.ofPortGraph {V : Type} {D : ℕ} (G : PortGraph V D) : PortMoves V where
  deg := G.degree
  next v j := if h : j < D then (if j < G.degree v then G.nbr v ⟨j, h⟩ else v) else v
  entry v j := if h : j < D then (if j < G.degree v then some (G.rev v ⟨j, h⟩).val else none)
    else none

/-! ## The slot -/

/-- **The pebble slot of a variant**. -/
structure PebbleSlot where
  /-- the pebbles start on the start node ([Fraigniaud2005Space] §4 p.151), not in the agent's
  hand ([Disser2019Pebbles] §2.2.2 p.7) -/
  placedAtStart : Bool
  /-- the view shows the port by which the agent entered its node (engine finding E6) -/
  showEntry : Bool
  /-- the number of pebbles the variant fixes (`none`: the number is free, it is the measure) -/
  fixedPebbles : Option ℕ

/-- The program's number of pebbles is one the slot allows (exactly the fixed number, if any). -/
def PebbleSlot.pebblesOk (S : PebbleSlot) (p : ℕ) : Prop :=
  match S.fixedPebbles with
  | none => True
  | some m => p = m

/-- **The slot of the variant `one-pebble`** ([Fraigniaud2005Space] §4 p.151): one pebble, lying
on the start node at the start, exactly one (a program with no pebble is not admitted). The
source's robot learns the port by which it entered a node and the degree ([Fraigniaud2005Space]
§2 p.142: "it learns the label at t's endpoint of the edge once it enters t"; the DFS of Thm 3
p.153 backtracks by it), so the variant's slot is `onePebbleSlot true` (the default); `false`
hides the entry port. -/
def onePebbleSlot (showEntry : Bool := true) : PebbleSlot := ⟨true, showEntry, some 1⟩

/-- **The slot of the variant `pebbles`** ([Disser2019Pebbles] §2.2.2 p.7): `p` distinguishable
pebbles, all carried at the start, `p` the algorithm's measure. -/
def pebblesSlot (showEntry : Bool) : PebbleSlot := ⟨false, showEntry, none⟩

/-- **What the agent reads**: the degree of its node, the port it entered by (when the slot shows
it), the pebbles lying on its node and the pebbles it carries. -/
structure PebbleView (p : ℕ) where
  /-- the degree of the node -/
  deg : ℕ
  /-- the entry port (`none` before the first move, or when the slot hides it) -/
  entry : Option ℕ
  /-- the pebbles lying on the node -/
  here : Finset (Fin p)
  /-- the pebbles the agent carries -/
  carried : Finset (Fin p)

/-- **What the agent does**: pick up pebbles of its node, drop carried pebbles, leave by a port
(`none`: stay), halt (a halting agent picks and drops but does not move, and never acts again). -/
structure PebbleAction (p : ℕ) where
  /-- the pebbles to pick up (only those lying on the node are picked) -/
  pick : Finset (Fin p)
  /-- the pebbles to drop (only carried ones are dropped) -/
  drop : Finset (Fin p)
  /-- the port to leave by -/
  move : Option ℕ
  /-- halt -/
  halt : Bool

/-- **A program** with pebbles: its number of pebbles, its states, its initial state and its
transition. -/
structure PebbleProgram where
  /-- the number `p` of pebbles -/
  pebbles : ℕ
  /-- the number of states -/
  states : ℕ
  /-- at least one state -/
  hstates : 1 ≤ states
  /-- the initial state -/
  init : Fin states
  /-- the transition -/
  step : Fin states → PebbleView pebbles → Fin states × PebbleAction pebbles

/-- **A configuration**: the agent's node, state and entry port, where each pebble is (`none`:
carried), and whether the agent has halted. -/
structure PConf (V : Type) (A : PebbleProgram) where
  /-- the agent's node -/
  node : V
  /-- the agent's state -/
  state : Fin A.states
  /-- the port by which the agent entered its node -/
  entry : Option ℕ
  /-- the node of each pebble (`none`: carried) -/
  pos : Fin A.pebbles → Option V
  /-- the agent has halted -/
  halted : Bool

variable {V : Type} [DecidableEq V] {A : PebbleProgram}

/-- The pebbles lying on the agent's node. -/
def PConf.here (c : PConf V A) : Finset (Fin A.pebbles) :=
  Finset.univ.filter fun q => c.pos q = some c.node

/-- The pebbles the agent carries. -/
def PConf.carried (c : PConf V A) : Finset (Fin A.pebbles) :=
  Finset.univ.filter fun q => c.pos q = none

/-- The pebbles lying on the node `v`. -/
def PConf.at (c : PConf V A) (v : V) : Finset (Fin A.pebbles) :=
  Finset.univ.filter fun q => c.pos q = some v

/-- **The view** of the agent. -/
def view (S : PebbleSlot) (M : PortMoves V) (c : PConf V A) : PebbleView A.pebbles where
  deg := M.deg c.node
  entry := if S.showEntry then c.entry else none
  here := c.here
  carried := c.carried

/-- The pebbles after the action: the carried pebbles of `drop` lie on the node, the pebbles of
`pick` lying on the node are carried, the others stay. -/
def movePebbles (c : PConf V A) (a : PebbleAction A.pebbles) : Fin A.pebbles → Option V :=
  fun q => if q ∈ a.drop ∧ c.pos q = none then some c.node
    else if q ∈ a.pick ∧ c.pos q = some c.node then none else c.pos q

/-- **One round**: a halted agent does nothing; otherwise it reads, computes, picks and drops,
then halts or moves (a name that is not a port of the node leaves it where it is). -/
def step (S : PebbleSlot) (M : PortMoves V) (c : PConf V A) : PConf V A :=
  if c.halted then c else
    let out := A.step c.state (view S M c)
    let a := out.2
    if a.halt then
      { node := c.node, state := out.1, entry := c.entry, pos := movePebbles c a, halted := true }
    else
      match a.move with
      | none => { node := c.node, state := out.1, entry := c.entry, pos := movePebbles c a,
                  halted := false }
      | some j =>
        if j < M.deg c.node then
          { node := M.next c.node j, state := out.1, entry := M.entry c.node j,
            pos := movePebbles c a, halted := false }
        else
          { node := c.node, state := out.1, entry := c.entry, pos := movePebbles c a,
            halted := false }

/-- **The start**: the agent on `s` in its initial state, with no entry port, the pebbles on `s`
(one pebble) or in its hand (pebbles). -/
def initConf (S : PebbleSlot) (A : PebbleProgram) (s : V) : PConf V A where
  node := s
  state := A.init
  entry := none
  pos := fun _ => if S.placedAtStart then some s else none
  halted := false

/-- **The run** (one agent, synchronous, deterministic). -/
def run (S : PebbleSlot) (M : PortMoves V) (A : PebbleProgram) (s : V) : ℕ → PConf V A
  | 0 => initConf S A s
  | t + 1 => step S M (run S M A s t)

/-- **The walk** of the agent: its node in each round. -/
def walk (S : PebbleSlot) (M : PortMoves V) (A : PebbleProgram) (s : V) : ℕ → V :=
  fun t => (run S M A s t).node

/-! ## The pebbles are conserved -/

omit [DecidableEq V] in
/-- **The agent never holds more than `p` pebbles.** -/
theorem carried_card_le (c : PConf V A) : c.carried.card ≤ A.pebbles := by
  simpa using Finset.card_le_univ c.carried

/-- **The number of pebbles is conserved**: the carried pebbles and the pebbles lying on the
nodes are `p` in all. -/
theorem pebble_count [Fintype V] (c : PConf V A) :
    c.carried.card + ∑ v : V, (c.at v).card = A.pebbles := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin A.pebbles)))
    (t := (Finset.univ : Finset (Option V))) (f := c.pos) (fun _ _ => Finset.mem_univ _)
  rw [Fintype.sum_option] at h
  simpa [PConf.carried, PConf.at] using h.symm

/-- **In every round of every run**, the agent holds at most `p` pebbles and the pebbles are `p`
in all. -/
theorem run_pebbles [Fintype V] (S : PebbleSlot) (M : PortMoves V) (A : PebbleProgram) (s : V)
    (t : ℕ) : (run S M A s t).carried.card ≤ A.pebbles ∧
      (run S M A s t).carried.card + ∑ v : V, ((run S M A s t).at v).card = A.pebbles :=
  ⟨carried_card_le _, pebble_count _⟩

/-! ## Halting -/

/-- A halted agent does nothing. -/
theorem step_of_halted (S : PebbleSlot) (M : PortMoves V) {c : PConf V A}
    (h : c.halted = true) : step S M c = c := by
  simp [step, h]

/-- Once halted, the run is frozen. -/
theorem run_of_halted {S : PebbleSlot} {M : PortMoves V} {A : PebbleProgram} {s : V} {T : ℕ}
    (h : (run S M A s T).halted = true) : ∀ t, T ≤ t → run S M A s t = run S M A s T := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    show step S M (run S M A s t) = _
    rw [ih]
    exact step_of_halted S M h

/-! ## The goals -/

/-- The termination of the variant. -/
inductive PebbleTerm where
  /-- explore and halt anywhere -/
  | stop
  /-- explore and halt at the start node -/
  | return_
  /-- explore, never halt -/
  | perpetual
  deriving DecidableEq, Repr

/-- **The goal is reached at round `T`**: every node is visited by round `T`, and (stop) the
agent has halted at `T`, (return) at its start node. -/
def GoalAt (term : PebbleTerm) (S : PebbleSlot) (M : PortMoves V) (A : PebbleProgram) (s : V)
    (T : ℕ) : Prop :=
  match term with
  | .stop => Problems.CoversBy (walk S M A s) T ∧ (run S M A s T).halted = true
  | .return_ => Problems.CoversBy (walk S M A s) T ∧ (run S M A s T).halted = true ∧
      (run S M A s T).node = s
  | .perpetual => Problems.CoversBy (walk S M A s) T

/-- **The goal**: it is reached at some round. -/
def Goal (term : PebbleTerm) (S : PebbleSlot) (M : PortMoves V) (A : PebbleProgram) (s : V) :
    Prop :=
  ∃ T, GoalAt term S M A s T

/-- **Exploration with stop** (halt flag) gives the shared predicate on the walk. -/
theorem goalAt_stop_explore {S : PebbleSlot} {M : PortMoves V} {A : PebbleProgram} {s : V}
    {T : ℕ} (h : GoalAt .stop S M A s T) : Problems.ExploreStop (walk S M A s) :=
  ⟨T, h.1, fun t ht => congrArg PConf.node (run_of_halted h.2 t ht)⟩

/-- **Exploration with return** (halt flag) gives the shared predicate on the walk. -/
theorem goalAt_return_explore {S : PebbleSlot} {M : PortMoves V} {A : PebbleProgram} {s : V}
    {T : ℕ} (h : GoalAt .return_ S M A s T) : Problems.ExploreReturn (walk S M A s) :=
  ⟨T, h.1, fun t ht => congrArg PConf.node (run_of_halted h.2.1 t ht), h.2.2⟩

/-- **Perpetual exploration** gives the shared predicate on the walk. -/
theorem goalAt_perpetual_explore {S : PebbleSlot} {M : PortMoves V} {A : PebbleProgram}
    {s : V} {T : ℕ} (h : GoalAt .perpetual S M A s T) :
    Problems.ExplorePerpetual (walk S M A s) := fun v => by
  obtain ⟨t, -, ht⟩ := h v
  exact ⟨t, ht⟩

/-! ## The measures -/

/-- **The memory in bits**: `⌈log₂ states⌉` ([Disser2019Pebbles] p.7: the pebbles are not
memory). It is `Common.bits` of the state type. -/
def pBits (A : PebbleProgram) : ℕ := Nat.clog 2 A.states

/-- **`pBits` is `Common.bits` of the state type.** For every program `A`, `pBits A = Nat.clog 2 A.states` equals `Common.bits` of `Fin A.states`; no hypothesis is needed (the proof unfolds both definitions). -/
theorem pBits_eq_bits (A : PebbleProgram) : pBits A = Common.bits (S := Fin A.states) := by
  simp [pBits, Common.bits]

/-- **The time**: the first round at which the goal is reached (`0` when it never is). -/
noncomputable def pTime (term : PebbleTerm) (S : PebbleSlot) (M : PortMoves V)
    (A : PebbleProgram) (s : V) : ℕ := by
  classical
  exact if h : Goal term S M A s then Nat.find h else 0

/-- **`pTime` is at most any round at which the goal holds.** If `GoalAt term S M A s T` holds at round `T`, then `pTime term S M A s ≤ T`: the goal is then reached, so `pTime` is the least such round (`Nat.find`), which is `≤ T`. -/
theorem pTime_le {term : PebbleTerm} {S : PebbleSlot} {M : PortMoves V} {A : PebbleProgram}
    {s : V} {T : ℕ} (h : GoalAt term S M A s T) : pTime term S M A s ≤ T := by
  classical
  unfold pTime
  split_ifs with hg
  · exact Nat.find_min' hg h
  · exact absurd ⟨T, h⟩ hg

/-! ## Instances and the model -/

/-- **An instance**: an undirected port-labelled graph on `Fin n`, its simple graph, and the
start node (the adversary's). -/
structure PebbleInstance where
  /-- the number of nodes -/
  n : ℕ
  /-- a bound on the degrees -/
  D : ℕ
  /-- the port graph -/
  G : PortGraph (Fin n) D
  /-- the underlying simple graph -/
  H : SimpleGraph (Fin n)
  /-- its adjacency is decidable -/
  hAdj : DecidableRel H.Adj
  /-- the two graphs agree -/
  compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w
  /-- the start node -/
  start : Fin n

/-- The moves of the instance's port graph. -/
def PebbleInstance.moves (w : PebbleInstance) : PortMoves (Fin w.n) := .ofPortGraph w.G

/-- The maximum degree `Δ`. -/
def PebbleInstance.maxDegree (w : PebbleInstance) : ℕ := Finset.univ.sup w.G.degree

/-- The number of edges. -/
def PebbleInstance.edges (w : PebbleInstance) : ℕ :=
  letI := w.hAdj
  w.H.edgeFinset.card

/-- **A model with a pebble count**: the framework's `Model` and the number of pebbles the
algorithm uses (the measure `Survey/Exploration/Goal.lean` lists as PENDING). -/
structure PebbleModel extends Model where
  /-- the number of pebbles the algorithm uses -/
  pebbles : Algo → ℕ

/-- **The model of a pebble variant** of the family `exploration`: one agent on a connected
undirected port graph, the pebble slot `S`, the termination `term`. -/
noncomputable def composePebbles (axes : GraphAgentAxes) (goal : GraphAgentGoal) (S : PebbleSlot)
    (term : PebbleTerm) : PebbleModel where
  assumptions := axesToAssumptions axes goal
  World := PebbleInstance
  Algo := PebbleProgram
  goal alg w := Goal term S w.moves alg w.start
  Solves alg w := Goal term S w.moves alg w.start
  team _ := 1
  size w := w.n
  edges w := w.edges
  degree w := w.maxDegree
  diameter w := graphDiameter w.H
  agents _ := 1
  colours _ := 0
  bits alg _ := pBits alg
  time alg w := pTime term S w.moves alg w.start
  admits alg w := w.H.Connected ∧ S.pebblesOk alg.pebbles
  timeBounded alg w := Goal term S w.moves alg w.start
  teamAt _ _ := 1
  pebbles alg := alg.pebbles

/-! ## Sanity: the two-node graph -/

/-- The port graph of `K₂`: one port at each node, leading to the other node. -/
def k2Graph : PortGraph (Fin 2) 1 where
  degree _ := 1
  degree_le _ := le_rfl
  nbr v _ := if v = 0 then 1 else 0
  nbr_inj _ p q _ _ hne := absurd (Subsingleton.elim p q) hne
  rev _ _ := 0
  rev_valid _ _ _ := Nat.zero_lt_one
  rev_spec v _ _ := by fin_cases v <;> rfl

/-- **`K₂`**, started on node `0`. -/
abbrev k2 : PebbleInstance where
  n := 2
  D := 1
  G := k2Graph
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  start := 0

/-- **A one-pebble program that explores `K₂` and stops**: it leaves its pebble on the start
node, crosses the edge, sees no pebble, and halts. -/
def k2Explorer : PebbleProgram where
  pebbles := 1
  states := 2
  hstates := by norm_num
  init := 0
  step s v :=
    if s = 0 then (1, ⟨∅, ∅, some 0, false⟩)
    else if v.here = ∅ then (1, ⟨∅, ∅, none, true⟩) else (1, ⟨∅, ∅, some 0, false⟩)

/-- **The program halting at once.** -/
def haltAtOnce : PebbleProgram where
  pebbles := 1
  states := 1
  hstates := le_rfl
  init := 0
  step _ _ := (0, ⟨∅, ∅, none, true⟩)

/-- **Sanity 1**: the one-pebble program explores `K₂` and stops (at round `2`). -/
theorem k2Explorer_goal : GoalAt .stop (onePebbleSlot) k2.moves k2Explorer k2.start 2 := by
  refine ⟨?_, by decide⟩
  intro v
  fin_cases v
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, by decide⟩

/-- **Sanity 1 in the model**: `K₂` is admitted and the program solves it. -/
theorem k2Explorer_solves (axes : GraphAgentAxes) (goal : GraphAgentGoal) (showEntry : Bool) :
    (composePebbles axes goal (onePebbleSlot showEntry) .stop).admits k2Explorer k2 ∧
      (composePebbles axes goal (onePebbleSlot showEntry) .stop).Solves k2Explorer k2 := by
  refine ⟨⟨SimpleGraph.connected_top, rfl⟩, 2, ?_⟩
  refine ⟨?_, ?_⟩
  · intro v
    fin_cases v
    · exact ⟨0, by omega, rfl⟩
    · cases showEntry <;> exact ⟨1, by omega, by decide⟩
  · cases showEntry <;> decide

/-- The program halting at once stays on its start node. -/
theorem haltAtOnce_walk (S : PebbleSlot) (t : ℕ) : walk S k2.moves haltAtOnce k2.start t = 0 := by
  have h1 : (run S k2.moves haltAtOnce k2.start 1).halted = true := by
    simp [run, step, initConf, haltAtOnce]
  have hn : (run S k2.moves haltAtOnce k2.start 1).node = 0 := by
    simp [run, step, initConf, haltAtOnce, k2]
  rcases t with _ | t
  · rfl
  · show (run S k2.moves haltAtOnce k2.start (t + 1)).node = 0
    rw [run_of_halted h1 (t + 1) (by omega), hn]

/-- **Sanity 2**: the program halting at once does not explore `K₂`, for every slot and every
termination. -/
theorem haltAtOnce_fails (S : PebbleSlot) (term : PebbleTerm) :
    ¬ Goal term S k2.moves haltAtOnce k2.start := by
  rintro ⟨T, hT⟩
  have hc : Problems.CoversBy (walk S k2.moves haltAtOnce k2.start) T := by
    cases term
    · exact hT.1
    · exact hT.1
    · exact hT
  obtain ⟨t, -, ht⟩ := hc 1
  rw [haltAtOnce_walk] at ht
  exact absurd ht (by decide)

/-- **Sanity 2 in the model.** -/
theorem haltAtOnce_not_solves (axes : GraphAgentAxes) (goal : GraphAgentGoal) (S : PebbleSlot)
    (term : PebbleTerm) : ¬ (composePebbles axes goal S term).Solves haltAtOnce k2 :=
  haltAtOnce_fails S term

/-- **Sanity 3**: in every run of every program on `K₂`, the agent holds at most `p` pebbles and
the pebbles are `p` in all. -/
theorem k2_pebbles (S : PebbleSlot) (A : PebbleProgram) (t : ℕ) :
    (run S k2.moves A k2.start t).carried.card ≤ A.pebbles ∧
      (run S k2.moves A k2.start t).carried.card +
        ∑ v : Fin 2, ((run S k2.moves A k2.start t).at v).card = A.pebbles :=
  run_pebbles S k2.moves A k2.start t

end MobilityMatters.Assemble.GraphAgents.Pebbles
