module

public import MobilityMatters.Assemble.GraphAgents.DirectedCore
public import MobilityMatters.Assemble.GraphAgents.Pebbles

@[expose] public section

/-!
# The one-agent directed exploration builder (hub task #393, engine finding GA-bidirected)

NOT GENERATED. Additive: `DirectedCore.lean`, `Pebbles.lean`, `Core.lean`, `Compose.lean` and the
framework's `Model` are unchanged. Step-1 contract posted on #393 and approved by the coordinator
(ruling of 8 Dec 2026).

The composed graph-agent engine has only bidirected port graphs (a reverse port for every port,
given in the view), so `model_directed_labelled` was the undirected model: every admitted
instance has deficiency `0` and arcs can be walked backwards (engine finding GA-bidirected,
finding DL-G of audit #233). This file is the directed builder for ONE exploring robot.

## The model
* **graph**: `DirectedAgents.DiGraph n` unchanged: out-ports only, parallel arcs and self-loops
  allowed (so the padding of out-degrees to `d` by self-loops of [Bender2002Pebble] p.2 is
  representable, finding DPK-M1 of #234). The robot traverses an arc only from tail to head
  ([Fleischer2005Exploring] p.12 "We can traverse edges only from tail to head") and is given no
  in-port ([Albers2000Exploring] p.1164 "The robot does not know the head of unvisited edges ...
  or the unvisited edges leading into a visited node"; [Fraigniaud2004Digraphs] p.5 "There is no
  access to the input port number"): `PortMoves.ofDiGraph` has `entry = none`, hence
  `view_entry_none`.
* **instances** (`DXInstance`): the digraph, the start node and the adversary's node labels
  (injective, seen only in the labelled slot); admitted iff **strongly connected** (and the
  program's pebble count is one the slot allows).
* **slots** (`DXSlot`): `labels` (directed-labelled: the view shows the label of the node, so the
  robot recognises visited nodes, and the out-degree, [Deng1999Exploring] p.265) and the pebble
  slot of #396 unchanged (`Pebbles.PebbleSlot`). `labelledSlot`: labels, no pebble.
  `pebbleSlot placed`: no labels, exactly one pebble, no entry port ([Fraigniaud2004Digraphs]
  pp.4-5: the robot reads the out-degree and the presence of the pebble); `placed` says whether
  the pebble lies on the start node (`true`) or is carried (`false`) at the start. Both sources
  start with the pebble CARRIED, so their slot is `pebbleSlot false`: [Fraigniaud2004Digraphs]
  p.4 "The robot is originally given a source of indistinguishable pebbles", each step "dropping
  a pebble at v, removing a pebble from v ... or doing nothing", p.5 "when the robot is given a
  unique pebble"; [Bender2002Pebble] p.6 "The exploring robot starts at an arbitrary vertex of G.
  The robot has a single pebble", it "may drop the pebble at the vertex or pick up the pebble that
  it has previously dropped". What the robot reads: [Fraigniaud2004Digraphs] p.5 "In digraphs, the
  robot reads the out-degree d of the node it enters, and check the presence or not of a pebble
  at this node", p.4 "Edges incoming to a node v are not labeled at v"; [Bender2002Pebble] p.2
  "the vertices have no labels", "The vertices' indegrees are not assumed to be seen".
* **view**: the #396 `PebbleView p` (degree = out-degree, entry port = `none` always, the pebbles
  on the node and carried) paired with `Option ℕ` (the node label, `some` iff `labels`).
  **action**: the #396 `PebbleAction p` unchanged.
* **program** (`DXProgram`): the number of pebbles, an initial register and a transition on a
  NATURAL-number register (approved deviation Q1 from #396's `Fin` states): the sources' memory
  depends on the instance ([Deng1999Exploring] p.265, [Fraigniaud2004Digraphs] Thm 2 p.7
  `O(n d log n)`). The memory is measured as in `DirectedCore.MemBound` (engine finding
  GA-dir-mem, #363): `MemBound S w A B` says every register of the run has at most `B` bits, and
  `Solves` is "goal ∧ ∃ B, MemBound": **a program whose register is unbounded on an instance does
  not solve it** (the GA-dir-mem guard). A `k`-state automaton ([Fraigniaud2004Digraphs] Thm 1,
  "deterministic finite automaton") is the special case of registers `< k`
  (`finite_states_memBound`: `MemBound (clog₂ k)`); every #396 `PebbleProgram` embeds
  (`ofPebbleProgram`) with the guard satisfied and `bits ≤ pBits` (`ofPebbleProgram_solves_iff`,
  `ofPebbleProgram_bits_le`).
* **goals**: the #396 termination `PebbleTerm` and a flag `arcs`: the walk covers every node by
  round `T` (`Problems.CoversBy`), the agent has halted (stop) / halted at its start (return), and
  if `arcs` every arc `(v, p)` has been traversed before round `T` (`ArcsBy`). DEVIATION RECORDED
  (approved Q2): [Deng1999Exploring] p.266, [Albers2000Exploring] p.1164, [Fleischer2005Exploring]
  p.12 require all EDGES to be traversed: their rows use `arcs = true` (and the upper rows imply
  `Problems.ExploreStop`, `goalAt_stop_explore`); the lower row `Ω(φ² m)` uses `arcs = true` (a
  lower bound for arc cover does not transfer to node cover). [Fraigniaud2004Digraphs] and
  [Bender2002Pebble] require mapping (DPK-M2): their rows use `arcs = false`, upper rows by the
  mapping → `ExploreStop` transfer.
* **measures**: time = the first round at which the goal is reached (`0` if none); bits = the
  least register bound (`0` if none); `size` = `n`, `edges` = the number of arcs `m`, `degree` =
  `Δ_out`, `diameter` = the directed diameter; **deficiency** `φ = ∑ v, max(0, out(v) − in(v))`
  ([Deng1999Exploring] p.266), a field of `DXModel` together with the pebble count (approved Q3
  (b): the generator is to support these fields through `Model.WithNat`-style obligations; until
  that 2b lands the directed rows stay RESULT_NOT_STATED).

## Table: source → Lean name → status
| source | Lean | status |
|---|---|---|
| directed port graph, no in-port (Albers p.1164, Fleischer p.12, Fraigniaud2004 p.5) | `PortMoves.ofDiGraph`, `view_entry_none` | PROVED |
| deficiency φ (Deng p.266) | `DiGraph.inDeg`, `DiGraph.deficiency`, `DXModel.deficiency` | DEFINED |
| strongly connected instances (all four sources) | `composeDirectedExplore.admits` | DEFINED |
| node labels + out-degree (Deng p.265) | `labelledSlot` | DEFINED |
| one pebble carried at the start, out-degree, pebble presence (Fraigniaud2004 pp.4-5, Bender2002 pp.2,6) | `pebbleSlot false` | DEFINED |
| memory guard (GA-dir-mem) and finite automata (Fraigniaud2004 Thm 1) | `finite_states_memBound`, `ofPebbleProgram_solves_iff`, `ofPebbleProgram_bits_le` | PROVED |
| edge-cover goal (Deng, Albers, Fleischer) | `ArcsBy`, `GoalAt` with `arcs = true` | DEFINED (deviation recorded) |
| sanity (a): a program explores the 2-cycle, all arcs, both slots | `cycleWalker_goal`, `cycleWalker_solves` | PROVED |
| sanity (b): the always-stay program fails on the 2-cycle | `stay_fails`, `stay_not_solves` | PROVED |
| sanity (c): an admitted instance with deficiency `1 > 0` | `defic1_admitted`, `defic1_deficiency` | PROVED |
| sanity (d): no entry port in any view | `view_entry_none` | PROVED |
| sanity (e): the pebbles are conserved | `pebble_count`, `run_pebbles` | PROVED |
| the directed rows of Deng1999, Albers2000, Fleischer2005, Fraigniaud2004, Bender2002 | — | NOT STATED (generator 2b pending) |
-/

namespace MobilityMatters.Assemble.GraphAgents.DirectedExplore

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents (DiGraph)
open MobilityMatters.Assemble.GraphAgents.Pebbles
  (PortMoves PebbleSlot PebbleView PebbleAction PebbleProgram PebbleTerm onePebbleSlot pBits)
open MobilityMatters.Assemble.GraphAgents (GraphAgentAxes GraphAgentGoal axesToAssumptions)

/-! ## The directed graph: moves, in-degree, deficiency -/

/-- **The moves of a directed port graph**: the out-degree, the head of an out-port (a name that is
not an out-port leaves the robot where it is, `DirectedAgents.moveBy`), and NO entry port
([Fraigniaud2004Digraphs] p.5 "There is no access to the input port number"). -/
def _root_.MobilityMatters.Assemble.GraphAgents.Pebbles.PortMoves.ofDiGraph {n : ℕ}
    (G : DiGraph n) : PortMoves (Fin n) where
  deg := G.deg
  next v j := DirectedAgents.moveBy G v (some j)
  entry _ _ := none

/-- **The in-degree** of `v`: the number of arcs `(u, p)` whose head is `v`. -/
def _root_.MobilityMatters.Assemble.DirectedAgents.DiGraph.inDeg {n : ℕ} (G : DiGraph n)
    (v : Fin n) : ℕ :=
  (Finset.univ.filter fun a : (Σ u : Fin n, Fin (G.deg u)) => G.head a.1 a.2 = v).card

/-- **The deficiency** `φ = ∑ v, max(0, out(v) − in(v))` ([Deng1999Exploring] p.266; truncated
subtraction is `max(0, ·)`). -/
def _root_.MobilityMatters.Assemble.DirectedAgents.DiGraph.deficiency {n : ℕ} (G : DiGraph n) :
    ℕ :=
  ∑ v, (G.deg v - G.inDeg v)

/-! ## Instances, slots, programs -/

/-- **An instance**: a directed port graph, the start node, and the adversary's node labels
(distinct; the robot sees them only in the labelled slot). -/
structure DXInstance where
  /-- the number of nodes -/
  n : ℕ
  /-- the directed port graph -/
  G : DiGraph n
  /-- the start node -/
  start : Fin n
  /-- the node labels -/
  ids : Fin n → ℕ
  /-- the labels are distinct -/
  hids : Function.Injective ids

/-- The moves of the instance's digraph. -/
def DXInstance.moves (w : DXInstance) : PortMoves (Fin w.n) := .ofDiGraph w.G

/-- **The slot of a directed variant**: whether the view shows node labels, and the #396 pebble
slot. -/
structure DXSlot where
  /-- the view shows the label of the node ([Deng1999Exploring] p.265) -/
  labels : Bool
  /-- the pebble slot of #396 -/
  pebble : PebbleSlot

/-- **directed-labelled** ([Deng1999Exploring] p.265, [Albers2000Exploring],
[Fleischer2005Exploring]): labels shown, no pebble (a program with a pebble is not admitted). -/
def labelledSlot : DXSlot := ⟨true, ⟨false, false, some 0⟩⟩

/-- **directed-pebble** ([Fraigniaud2004Digraphs] pp.4-5, [Bender2002Pebble] pp.2,6): no labels,
exactly one pebble, no entry port; `placed`: the pebble lies on the start node at the start
(otherwise it is carried). Both sources carry it at the start: their slot is `pebbleSlot false`. -/
def pebbleSlot (placed : Bool) : DXSlot := ⟨false, ⟨placed, false, some 1⟩⟩

/-- **A program** with a natural-number register: its number of pebbles, the initial register,
and the transition on the register and the view (the #396 view and the node label). -/
structure DXProgram where
  /-- the number of pebbles -/
  pebbles : ℕ
  /-- the initial register -/
  init : ℕ
  /-- the transition -/
  step : ℕ → PebbleView pebbles × Option ℕ → ℕ × PebbleAction pebbles

/-- **A configuration**: the node, the register, the entry port, the node of each pebble (`none`:
carried), and whether the robot has halted. -/
structure DXConf (n : ℕ) (A : DXProgram) where
  /-- the node -/
  node : Fin n
  /-- the register -/
  state : ℕ
  /-- the port by which the robot entered (always `none` on a digraph) -/
  entry : Option ℕ
  /-- the node of each pebble (`none`: carried) -/
  pos : Fin A.pebbles → Option (Fin n)
  /-- halted -/
  halted : Bool

variable {A : DXProgram}

/-- The pebbles lying on the robot's node. -/
def DXConf.here {n : ℕ} (c : DXConf n A) : Finset (Fin A.pebbles) :=
  Finset.univ.filter fun q => c.pos q = some c.node

/-- The pebbles the robot carries. -/
def DXConf.carried {n : ℕ} (c : DXConf n A) : Finset (Fin A.pebbles) :=
  Finset.univ.filter fun q => c.pos q = none

/-- The pebbles lying on `v`. -/
def DXConf.at {n : ℕ} (c : DXConf n A) (v : Fin n) : Finset (Fin A.pebbles) :=
  Finset.univ.filter fun q => c.pos q = some v

/-- **The view**: the #396 view (out-degree, entry port if the slot shows it, pebbles on the node
and carried) and the node label in the labelled slot. -/
def view (S : DXSlot) (w : DXInstance) (c : DXConf w.n A) : PebbleView A.pebbles × Option ℕ :=
  (⟨w.moves.deg c.node, if S.pebble.showEntry then c.entry else none, c.here, c.carried⟩,
    if S.labels then some (w.ids c.node) else none)

/-- The pebbles after the action (as in #396). -/
def movePebbles {n : ℕ} (c : DXConf n A) (a : PebbleAction A.pebbles) :
    Fin A.pebbles → Option (Fin n) :=
  fun q => if q ∈ a.drop ∧ c.pos q = none then some c.node
    else if q ∈ a.pick ∧ c.pos q = some c.node then none else c.pos q

/-- **One round** (as in #396): a halted robot does nothing; otherwise it reads, computes, picks
and drops, then halts or moves along an out-port. -/
def step (S : DXSlot) (w : DXInstance) (c : DXConf w.n A) : DXConf w.n A :=
  if c.halted then c else
    let out := A.step c.state (view S w c)
    let a := out.2
    if a.halt then
      { node := c.node, state := out.1, entry := c.entry, pos := movePebbles c a, halted := true }
    else
      match a.move with
      | none => { node := c.node, state := out.1, entry := c.entry, pos := movePebbles c a,
                  halted := false }
      | some j =>
        if j < w.moves.deg c.node then
          { node := w.moves.next c.node j, state := out.1, entry := w.moves.entry c.node j,
            pos := movePebbles c a, halted := false }
        else
          { node := c.node, state := out.1, entry := c.entry, pos := movePebbles c a,
            halted := false }

/-- **The start**: on the start node, initial register, no entry port, the pebbles on the start
node or carried. -/
def initConf (S : DXSlot) (w : DXInstance) (A : DXProgram) : DXConf w.n A where
  node := w.start
  state := A.init
  entry := none
  pos := fun _ => if S.pebble.placedAtStart then some w.start else none
  halted := false

/-- **The run** (one robot, synchronous, deterministic). -/
def run (S : DXSlot) (w : DXInstance) (A : DXProgram) : ℕ → DXConf w.n A
  | 0 => initConf S w A
  | t + 1 => step S w (run S w A t)

/-- **The walk**: the robot's node in each round. -/
def walk (S : DXSlot) (w : DXInstance) (A : DXProgram) : ℕ → Fin w.n :=
  fun t => (run S w A t).node

/-- The action of the robot in round `t`. -/
def actionAt (S : DXSlot) (w : DXInstance) (A : DXProgram) (t : ℕ) : PebbleAction A.pebbles :=
  (A.step (run S w A t).state (view S w (run S w A t))).2

/-! ## No entry port; the pebbles are conserved -/

/-- On a digraph the configuration never holds an entry port. -/
theorem run_entry (S : DXSlot) (w : DXInstance) (A : DXProgram) (t : ℕ) :
    (run S w A t).entry = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show (step S w (run S w A t)).entry = none
    unfold step
    dsimp only
    split_ifs
    · exact ih
    · exact ih
    · split
      · exact ih
      · split_ifs
        · rfl
        · exact ih

/-- **Sanity (d)**: the robot is never given an entry (reverse) port, in every slot and every
round (contrast engine finding E4). -/
theorem view_entry_none (S : DXSlot) (w : DXInstance) (A : DXProgram) (t : ℕ) :
    (view S w (run S w A t)).1.entry = none := by
  simp [view, run_entry]

/-- The robot never holds more than `p` pebbles. -/
theorem carried_card_le {n : ℕ} (c : DXConf n A) : c.carried.card ≤ A.pebbles := by
  simpa using Finset.card_le_univ c.carried

/-- **The number of pebbles is conserved** (as in #396). -/
theorem pebble_count {n : ℕ} (c : DXConf n A) :
    c.carried.card + ∑ v : Fin n, (c.at v).card = A.pebbles := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin A.pebbles)))
    (t := (Finset.univ : Finset (Option (Fin n)))) (f := c.pos) (fun _ _ => Finset.mem_univ _)
  rw [Fintype.sum_option] at h
  simpa [DXConf.carried, DXConf.at] using h.symm

/-- **Sanity (e)**: in every round of every run, at most `p` pebbles are carried and the pebbles
are `p` in all. -/
theorem run_pebbles (S : DXSlot) (w : DXInstance) (A : DXProgram) (t : ℕ) :
    (run S w A t).carried.card ≤ A.pebbles ∧
      (run S w A t).carried.card + ∑ v : Fin w.n, ((run S w A t).at v).card = A.pebbles :=
  ⟨carried_card_le _, pebble_count _⟩

/-! ## Halting -/

/-- A halted configuration is a fixed point of `step`: if `c.halted = true`, then `step S w c = c`, in every slot `S` and on every instance `w`. -/
theorem step_of_halted (S : DXSlot) (w : DXInstance) {c : DXConf w.n A}
    (h : c.halted = true) : step S w c = c := by
  simp [step, h]

/-- Once halted, the run is frozen. -/
theorem run_of_halted {S : DXSlot} {w : DXInstance} {A : DXProgram} {T : ℕ}
    (h : (run S w A T).halted = true) : ∀ t, T ≤ t → run S w A t = run S w A T := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    show step S w (run S w A t) = _
    rw [ih]
    exact step_of_halted S w h

/-! ## The goals -/

/-- **The robot traverses the arc `(v, p)` in round `t`**: it is on `v`, has not halted, and its
action leaves by the out-port `p` without halting. -/
def TraversesAt (S : DXSlot) (w : DXInstance) (A : DXProgram) (t : ℕ) (v : Fin w.n)
    (p : Fin (w.G.deg v)) : Prop :=
  (run S w A t).node = v ∧ (run S w A t).halted = false ∧ (actionAt S w A t).halt = false ∧
    (actionAt S w A t).move = some p.val

/-- **Every arc is traversed before round `T`** (the edge-cover goal of [Deng1999Exploring]
p.266, [Albers2000Exploring] p.1164, [Fleischer2005Exploring] p.12). -/
def ArcsBy (S : DXSlot) (w : DXInstance) (A : DXProgram) (T : ℕ) : Prop :=
  ∀ v (p : Fin (w.G.deg v)), ∃ t < T, TraversesAt S w A t v p

/-- **The goal is reached at round `T`**: the #396 node goal of the termination `term`, and, if
`arcs`, every arc has been traversed before round `T`. -/
def GoalAt (term : PebbleTerm) (arcs : Bool) (S : DXSlot) (w : DXInstance) (A : DXProgram)
    (T : ℕ) : Prop :=
  (match term with
    | .stop => Problems.CoversBy (walk S w A) T ∧ (run S w A T).halted = true
    | .return_ => Problems.CoversBy (walk S w A) T ∧ (run S w A T).halted = true ∧
        (run S w A T).node = w.start
    | .perpetual => Problems.CoversBy (walk S w A) T) ∧
  (arcs = true → ArcsBy S w A T)

/-- **The goal**: it is reached at some round. -/
def Goal (term : PebbleTerm) (arcs : Bool) (S : DXSlot) (w : DXInstance) (A : DXProgram) :
    Prop :=
  ∃ T, GoalAt term arcs S w A T

/-- The walk covers every node by the round at which the goal is reached. -/
theorem GoalAt.covers {term : PebbleTerm} {arcs : Bool} {S : DXSlot} {w : DXInstance}
    {A : DXProgram} {T : ℕ} (h : GoalAt term arcs S w A T) :
    Problems.CoversBy (walk S w A) T := by
  cases term
  · exact h.1.1
  · exact h.1.1
  · exact h.1

/-- **Exploration with stop** (with or without the arcs) gives the shared predicate on the walk. -/
theorem goalAt_stop_explore {arcs : Bool} {S : DXSlot} {w : DXInstance} {A : DXProgram}
    {T : ℕ} (h : GoalAt .stop arcs S w A T) : Problems.ExploreStop (walk S w A) :=
  ⟨T, h.1.1, fun t ht => congrArg DXConf.node (run_of_halted h.1.2 t ht)⟩

/-- **Exploration with return** gives the shared predicate on the walk. -/
theorem goalAt_return_explore {arcs : Bool} {S : DXSlot} {w : DXInstance} {A : DXProgram}
    {T : ℕ} (h : GoalAt .return_ arcs S w A T) : Problems.ExploreReturn (walk S w A) :=
  ⟨T, h.1.1, fun t ht => congrArg DXConf.node (run_of_halted h.1.2.1 t ht), h.1.2.2⟩

/-- The arc-cover goal implies the node goal (`arcs = true` is the stronger goal). -/
theorem GoalAt.of_arcs {term : PebbleTerm} {S : DXSlot} {w : DXInstance} {A : DXProgram}
    {T : ℕ} (h : GoalAt term true S w A T) : GoalAt term false S w A T :=
  ⟨h.1, fun h' => absurd h' (by decide)⟩

/-! ## The measures and the memory guard -/

/-- **A memory bound** `B` (as `DirectedCore.MemBound`, engine finding GA-dir-mem): every register
of the run has at most `B` bits. -/
def MemBound (S : DXSlot) (w : DXInstance) (A : DXProgram) (B : ℕ) : Prop :=
  ∀ t, Nat.size (run S w A t).state ≤ B

/-- **The memory**: the least register bound (`0` when there is none; such a program does not
solve the instance). -/
noncomputable def dxBits (S : DXSlot) (w : DXInstance) (A : DXProgram) : ℕ := by
  classical
  exact if h : ∃ B, MemBound S w A B then Nat.find h else 0

/-- **The time**: the first round at which the goal is reached (`0` when it never is). -/
noncomputable def dxTime (term : PebbleTerm) (arcs : Bool) (S : DXSlot) (w : DXInstance)
    (A : DXProgram) : ℕ := by
  classical
  exact if h : Goal term arcs S w A then Nat.find h else 0

/-- If the goal holds at round `T` (`GoalAt term arcs S w A T`), then `dxTime term arcs S w A ≤ T`: the time is the first round at which the goal is reached. -/
theorem dxTime_le {term : PebbleTerm} {arcs : Bool} {S : DXSlot} {w : DXInstance}
    {A : DXProgram} {T : ℕ} (h : GoalAt term arcs S w A T) : dxTime term arcs S w A ≤ T := by
  classical
  unfold dxTime
  split_ifs with hg
  · exact Nat.find_min' hg h
  · exact absurd ⟨T, h⟩ hg

/-- If `B` is a memory bound of the run (`MemBound S w A B`), then `dxBits S w A ≤ B`: `dxBits` is the least such bound. -/
theorem dxBits_le {S : DXSlot} {w : DXInstance} {A : DXProgram} {B : ℕ}
    (h : MemBound S w A B) : dxBits S w A ≤ B := by
  classical
  unfold dxBits
  split_ifs with hg
  · exact Nat.find_min' hg h
  · exact absurd ⟨B, h⟩ hg

/-- **A `k`-state program**: the register starts and stays below `k` (a deterministic finite
automaton with `k` states, [Fraigniaud2004Digraphs] Thm 1). -/
def FiniteStates (A : DXProgram) (k : ℕ) : Prop :=
  A.init < k ∧ ∀ s v, s < k → (A.step s v).1 < k

/-- The register of a `k`-state program stays below `k`. -/
theorem run_state_lt {A : DXProgram} {k : ℕ} (hA : FiniteStates A k) (S : DXSlot)
    (w : DXInstance) (t : ℕ) : (run S w A t).state < k := by
  induction t with
  | zero => exact hA.1
  | succ t ih =>
    show (step S w (run S w A t)).state < k
    unfold step
    dsimp only
    split_ifs
    · exact ih
    · exact hA.2 _ _ ih
    · split
      · exact hA.2 _ _ ih
      · split_ifs
        · exact hA.2 _ _ ih
        · exact hA.2 _ _ ih

/-- **A `k`-state program has the memory bound `⌈log₂ k⌉`** on every instance and slot: the
finite automata of [Fraigniaud2004Digraphs] Thm 1 are the programs of this builder with bounded
registers, and pass the GA-dir-mem guard. -/
theorem finite_states_memBound {A : DXProgram} {k : ℕ} (hA : FiniteStates A k) (S : DXSlot)
    (w : DXInstance) : MemBound S w A (Nat.clog 2 k) := fun t =>
  Nat.size_le.2 (lt_of_lt_of_le (run_state_lt hA S w t) (Nat.le_pow_clog one_lt_two k))

/-- **The embedding of a #396 program** (`Fin` states) into this builder: the state is its value;
it ignores the node label. -/
def ofPebbleProgram (P : PebbleProgram) : DXProgram where
  pebbles := P.pebbles
  init := P.init.val
  step s v :=
    let s' : Fin P.states := if h : s < P.states then ⟨s, h⟩ else P.init
    ((P.step s' v.1).1.val, (P.step s' v.1).2)

/-- The embedding of a #396 program `P` is a `P.states`-state program: its initial register and every register after a transition are below `P.states` (`FiniteStates (ofPebbleProgram P) P.states`). -/
theorem ofPebbleProgram_finiteStates (P : PebbleProgram) :
    FiniteStates (ofPebbleProgram P) P.states :=
  ⟨P.init.isLt, fun _ _ _ => Fin.isLt _⟩

/-- An embedded #396 program uses at most `pBits` bits. -/
theorem ofPebbleProgram_bits_le (P : PebbleProgram) (S : DXSlot) (w : DXInstance) :
    dxBits S w (ofPebbleProgram P) ≤ pBits P :=
  dxBits_le (finite_states_memBound (ofPebbleProgram_finiteStates P) S w)

/-! ## The model -/

/-- **A directed exploration model**: the framework's `Model`, the pebble count of the algorithm
and the deficiency of the instance (fields the framework's `Model` does not have). -/
structure DXModel extends Model where
  /-- the number of pebbles the algorithm uses -/
  pebbles : Algo → ℕ
  /-- the deficiency `φ` of the instance ([Deng1999Exploring] p.266) -/
  deficiency : World → ℕ

/-- **The model of a directed variant** of the family `exploration`: one robot on a strongly
connected directed port graph, the slot `S`, the termination `term`, the arc-cover flag `arcs`.
`Solves` carries the GA-dir-mem guard `∃ B, MemBound`. -/
noncomputable def composeDirectedExplore (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (S : DXSlot) (term : PebbleTerm) (arcs : Bool) : DXModel where
  assumptions := axesToAssumptions axes goal
  World := DXInstance
  Algo := DXProgram
  goal alg w := Goal term arcs S w alg
  Solves alg w := Goal term arcs S w alg ∧ ∃ B, MemBound S w alg B
  team _ := 1
  size w := w.n
  edges w := w.G.arcs
  degree w := w.G.maxOut
  diameter w := w.G.diameter
  agents _ := 1
  colours _ := 0
  bits alg w := dxBits S w alg
  time alg w := dxTime term arcs S w alg
  admits alg w := w.G.StronglyConnected ∧ S.pebble.pebblesOk alg.pebbles
  timeBounded alg w := Goal term arcs S w alg
  teamAt _ _ := 1
  pebbles alg := alg.pebbles
  deficiency w := w.G.deficiency

/-- **The GA-dir-mem guard on the finite-state corollary**: an embedded #396 program solves an
instance iff it reaches the goal (the guard holds with `B = pBits`). -/
theorem ofPebbleProgram_solves_iff (axes : GraphAgentAxes) (goal : GraphAgentGoal) (S : DXSlot)
    (term : PebbleTerm) (arcs : Bool) (P : PebbleProgram) (w : DXInstance) :
    (composeDirectedExplore axes goal S term arcs).Solves (ofPebbleProgram P) w ↔
      Goal term arcs S w (ofPebbleProgram P) :=
  ⟨fun h => h.1, fun h => ⟨h, _, finite_states_memBound (ofPebbleProgram_finiteStates P) S w⟩⟩

/-! ## Sanity: the 2-cycle and a graph with deficiency 1 -/

/-- **The 2-cycle**: one arc `0 → 1` and one arc `1 → 0`. -/
def cycle2Graph : DiGraph 2 where
  deg _ := 1
  head v _ := if v = 0 then 1 else 0

/-- The 2-cycle `cycle2Graph` is strongly connected: each node reaches the other by its single out-port, and every node reaches itself. -/
theorem cycle2Graph_sc : cycle2Graph.StronglyConnected := by
  have h01 : cycle2Graph.Reach 0 1 := .step 0 ⟨0, Nat.zero_lt_one⟩ 1 (.refl 1)
  have h10 : cycle2Graph.Reach 1 0 := .step 1 ⟨0, Nat.zero_lt_one⟩ 0 (.refl 0)
  intro u v
  fin_cases u <;> fin_cases v
  · exact .refl 0
  · exact h01
  · exact h10
  · exact .refl 1

/-- **The 2-cycle instance**, started on node `0`. -/
abbrev cycle2 : DXInstance where
  n := 2
  G := cycle2Graph
  start := 0
  ids v := v.val
  hids := Fin.val_injective

/-- **Move by port `0` twice, then halt** (with `p` pebbles, never used). -/
def cycleWalker (p : ℕ) : DXProgram where
  pebbles := p
  init := 0
  step s _ := if s < 2 then (s + 1, ⟨∅, ∅, some 0, false⟩) else (s, ⟨∅, ∅, none, true⟩)

/-- For every pebble count `p`, `cycleWalker p` is a 3-state program (`FiniteStates (cycleWalker p) 3`): its register starts at `0` and stays below `3`. -/
theorem cycleWalker_finiteStates (p : ℕ) : FiniteStates (cycleWalker p) 3 := by
  refine ⟨by simp [cycleWalker], fun s v hs => ?_⟩
  simp only [cycleWalker]
  split_ifs <;> simp <;> omega

section cycleWalker
variable (S : DXSlot) (p : ℕ)

/-- After one round, in every slot `S` and for every `p`, `cycleWalker p` on the 2-cycle is on node `1`, has register `1`, and has not halted. -/
theorem cw_run1 : (run S cycle2 (cycleWalker p) 1).node = 1 ∧
    (run S cycle2 (cycleWalker p) 1).state = 1 ∧ (run S cycle2 (cycleWalker p) 1).halted = false := by
  simp [run, step, initConf, cycleWalker, DXInstance.moves, PortMoves.ofDiGraph, cycle2,
    cycle2Graph, DirectedAgents.moveBy]

/-- After two rounds, in every slot `S` and for every `p`, `cycleWalker p` on the 2-cycle is back on node `0`, has register `2`, and has not halted. -/
theorem cw_run2 : (run S cycle2 (cycleWalker p) 2).node = 0 ∧
    (run S cycle2 (cycleWalker p) 2).state = 2 ∧ (run S cycle2 (cycleWalker p) 2).halted = false := by
  obtain ⟨h1, h2, h3⟩ := cw_run1 S p
  rw [show run S cycle2 (cycleWalker p) 2 = step S cycle2 (run S cycle2 (cycleWalker p) 1) from rfl]
  simp only [step, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  simp [cycleWalker, DXInstance.moves, PortMoves.ofDiGraph, cycle2Graph, DirectedAgents.moveBy]

theorem cw_run3 : (run S cycle2 (cycleWalker p) 3).node = 0 ∧
    (run S cycle2 (cycleWalker p) 3).halted = true := by
  obtain ⟨h1, h2, h3⟩ := cw_run2 S p
  rw [show run S cycle2 (cycleWalker p) 3 = step S cycle2 (run S cycle2 (cycleWalker p) 2) from rfl]
  simp only [step, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  simp [cycleWalker]

theorem cw_act0 : (actionAt S cycle2 (cycleWalker p) 0).halt = false ∧
    (actionAt S cycle2 (cycleWalker p) 0).move = some 0 := by
  simp [actionAt, run, initConf, cycleWalker]

theorem cw_act1 : (actionAt S cycle2 (cycleWalker p) 1).halt = false ∧
    (actionAt S cycle2 (cycleWalker p) 1).move = some 0 := by
  obtain ⟨-, h2, -⟩ := cw_run1 S p
  simp only [actionAt, h2]
  simp [cycleWalker]

/-- **Sanity (a)**: in every slot, the program explores the 2-cycle, traverses both arcs and
halts by round `3` (the strongest goal: stop with `arcs = true`). -/
theorem cycleWalker_goal : GoalAt .stop true S cycle2 (cycleWalker p) 3 := by
  obtain ⟨h1, -, h1h⟩ := cw_run1 S p
  obtain ⟨-, h3h⟩ := cw_run3 S p
  obtain ⟨a0h, a0m⟩ := cw_act0 S p
  obtain ⟨a1h, a1m⟩ := cw_act1 S p
  refine ⟨⟨?_, h3h⟩, fun _ => ?_⟩
  · intro v
    fin_cases v
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, h1⟩
  · intro v q
    have hq : q.val = 0 := by have := q.isLt; simp [cycle2, cycle2Graph] at this; omega
    fin_cases v
    · exact ⟨0, by omega, rfl, rfl, a0h, by rw [a0m, hq]⟩
    · exact ⟨1, by omega, h1, h1h, a1h, by rw [a1m, hq]⟩

end cycleWalker

/-- **Sanity (a) in the model**: the 2-cycle is admitted and solved (guard included) in the
labelled slot (no pebble) and in the pebble slot (one pebble, placed or carried), for every
termination flag `arcs`. -/
theorem cycleWalker_solves (axes : GraphAgentAxes) (goal : GraphAgentGoal) (arcs : Bool)
    (placed : Bool) :
    ((composeDirectedExplore axes goal labelledSlot .stop arcs).admits (cycleWalker 0) cycle2 ∧
      (composeDirectedExplore axes goal labelledSlot .stop arcs).Solves (cycleWalker 0) cycle2) ∧
    ((composeDirectedExplore axes goal (pebbleSlot placed) .stop arcs).admits (cycleWalker 1)
        cycle2 ∧
      (composeDirectedExplore axes goal (pebbleSlot placed) .stop arcs).Solves (cycleWalker 1)
        cycle2) := by
  have g : ∀ S p, GoalAt .stop arcs S cycle2 (cycleWalker p) 3 := fun S p => by
    cases arcs
    · exact (cycleWalker_goal S p).of_arcs
    · exact cycleWalker_goal S p
  exact ⟨⟨⟨cycle2Graph_sc, rfl⟩, ⟨3, g _ _⟩, _,
      finite_states_memBound (cycleWalker_finiteStates 0) _ _⟩,
    ⟨⟨cycle2Graph_sc, rfl⟩, ⟨3, g _ _⟩, _, finite_states_memBound (cycleWalker_finiteStates 1) _ _⟩⟩

/-- **The always-stay program** (never moves, never halts). -/
def stay (p : ℕ) : DXProgram where
  pebbles := p
  init := 0
  step s _ := (s, ⟨∅, ∅, none, false⟩)

theorem stay_run (S : DXSlot) (w : DXInstance) (p : ℕ) (t : ℕ) :
    (run S w (stay p) t).node = w.start ∧ (run S w (stay p) t).halted = false := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    show (step S w (run S w (stay p) t)).node = w.start ∧
      (step S w (run S w (stay p) t)).halted = false
    have hs : ∀ s v, (stay p).step s v = (s, ⟨∅, ∅, none, false⟩) := fun _ _ => rfl
    simp [step, ih.2, hs, ih.1]

/-- **Sanity (b)**: the always-stay program never reaches the goal on the 2-cycle (every slot,
termination and arcs flag). -/
theorem stay_fails (S : DXSlot) (term : PebbleTerm) (arcs : Bool) (p : ℕ) :
    ¬ Goal term arcs S cycle2 (stay p) := by
  rintro ⟨T, hT⟩
  obtain ⟨t, -, ht⟩ := hT.covers (1 : Fin 2)
  have h0 := (stay_run S cycle2 p t).1
  simp only [walk] at ht
  rw [h0] at ht
  exact absurd ht (by decide)

/-- **Sanity (b) in the model.** -/
theorem stay_not_solves (axes : GraphAgentAxes) (goal : GraphAgentGoal) (S : DXSlot)
    (term : PebbleTerm) (arcs : Bool) (p : ℕ) :
    ¬ (composeDirectedExplore axes goal S term arcs).Solves (stay p) cycle2 :=
  fun h => stay_fails S term arcs p h.1

/-- **Two parallel arcs `0 → 1` and one arc `1 → 0`.** -/
def defic1Graph : DiGraph 2 where
  deg v := if v = 0 then 2 else 1
  head v _ := if v = 0 then 1 else 0

/-- The instance on `defic1Graph`, started on node `0`. -/
abbrev defic1 : DXInstance where
  n := 2
  G := defic1Graph
  start := 0
  ids v := v.val
  hids := Fin.val_injective

/-- **Sanity (c)**: the deficiency of `defic1Graph` is `1` (out − in = `1` at node `0`). -/
theorem defic1_deficiency : defic1Graph.deficiency = 1 := by
  decide

/-- **Sanity (c) in the model**: an admitted instance (strongly connected; for the labelled slot
and the program with no pebble) with deficiency `1 > 0`: the builder is not bidirected. -/
theorem defic1_admitted (axes : GraphAgentAxes) (goal : GraphAgentGoal) (term : PebbleTerm)
    (arcs : Bool) :
    (composeDirectedExplore axes goal labelledSlot term arcs).admits (cycleWalker 0) defic1 ∧
      0 < (composeDirectedExplore axes goal labelledSlot term arcs).deficiency defic1 := by
  have h01 : defic1Graph.Reach 0 1 := .step 0 ⟨0, by decide⟩ 1 (.refl 1)
  have h10 : defic1Graph.Reach 1 0 := .step 1 ⟨0, by decide⟩ 0 (.refl 0)
  refine ⟨⟨fun u v => ?_, rfl⟩, ?_⟩
  · fin_cases u <;> fin_cases v
    · exact .refl 0
    · exact h01
    · exact h10
    · exact .refl 1
  · show 0 < defic1Graph.deficiency
    rw [defic1_deficiency]
    exact Nat.one_pos

end MobilityMatters.Assemble.GraphAgents.DirectedExplore
