module

public import MobilityMatters.Graphs.Topology
public import MobilityMatters.Formalization.Framework.Core
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# One agent on a graph whose nodes carry colours: the shared base (hub task #6791)

HAND-WRITTEN.  The family `exploration-recolourable` has one agent on a finite connected simple
graph.  The agent reads and writes the colours of the nodes.  Its variants differ in what the agent
sees, in who sets the first colours and in when it has to end.  This file defines the instances and
the two kinds of agent; each variant has its own `Model` in its own file.

## Choices of a leaf

| axis of the survey | here |
|---|---|
| `view = own`, `ports = ports` | `PortAgent false`: the entry port is hidden (its type is `Unit`) |
| `view = own`, `ports = inport` | `PortAgent true`: the agent reads the entry port |
| `view = neighbours`, `ports = none` | `ViewAgent C` on a `GraphWorld` (no port numbers) |
| `colouring = adversarial` | the leaf quantifies over every `c₀ : a.Colouring w` |
| `colouring = uniform` | `PortAgent.uniform`; `ViewAgent.start` |
| `colouring = designer` | the leaf puts a function from the instance to a colouring into its `Algo` |
| `recolouring = once` / `fixed` | `ViewAgent.Once` / `PortAgent.NeverRecolours` |
| `termination = perpetual` | `PortAgent.Perpetual` |
| `termination = stop` | `PortAgent.Halted` |
| `termination = return` | `ViewAgent.ExploresReturn`, over **all** runs of the relation `Step` |
| `memory = oblivious` | `PortAgent.Oblivious`; a `ViewAgent` has no state |

**Condition for the leaves: the palette.**  Some rows of the variants `once-trees`, `once`,
`recolourable` and `label-guided` read `Model.colours`, one number per algorithm.  For an agent whose
number of colours is unbounded, `PortAgent.palette` is the junk value `0`, and such an agent would
pass for one with no colours.  A leaf with such a row therefore **must** take its algorithms from
`BoundedPortAgent` or `BoundedViewAgent` (or a subtype).  There the number is the true maximum
(`PortAgent.palette_isGreatest`), respectively the size of the colour type.  A leaf without such a
row may use `PortAgent` and read `PortAgent.paletteAt`, which is never a junk value.

## Contents

| Source | Lean name | Status |
|---|---|---|
| port-numbered graph, independent ends (reuses `Graphs.PortLabelling`) | `GraphWorld`, `PortWorld` | DEFINED |
| [Menc2017Rotor] p. 2: agent with node memory that may depend on the degree | `PortAgent`, `PortAgent.run` | DEFINED |
| [Bockenhauer2023Inports] Section 1.2; [Hiraoka2026Block] Section 2: agent that sees colours only | `ViewAgent`, `ViewAgent.Step`, `ViewAgent.ExploresReturn` | DEFINED |
| visiting once and visiting for ever agree over all instances (oblivious, hidden entry port) | `PortAgent.perpetual_iff_covered` | PROVED |
| a bounded palette has a true maximum; the junk value otherwise | `PortAgent.palette_isGreatest`, `PortAgent.palette_of_not_bounded` | PROVED |
| a run ends exactly at a stop or at a request for an absent colour | `ViewAgent.no_step_iff` | PROVED |
| a maximal run exists | `ViewAgent.exists_maximal` | PROVED |
| once-colourable nodes keep their colour | `ViewAgent.Once.step_col` | PROVED |
| the agent that stops at once explores exactly the one-node graph | `ViewAgent.stopper_explores_iff` | PROVED |
| `2mD ≤ n³` | `GraphWorld.two_mD_le` | PROVED |

`ViewAgent` has the action `stay` of [Hiraoka2026Block]; [Bockenhauer2023Inports] has none, so its
leaves exclude it.  In [Bockenhauer2023Inports] a rule may not ask for an absent colour; here such a
request ends the run and the run fails, as in [Hiraoka2026Block].
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization

/-! ## The instances -/

/-- **A graph and a start node**: a finite connected simple graph with no port numbers.  It is the
instance of the neighbour-view variants (`ports = none`). -/
structure GraphWorld where
  /-- the number of nodes -/
  n : ℕ
  /-- the graph -/
  G : SimpleGraph (Fin n)
  /-- adjacency is decidable -/
  dec : DecidableRel G.Adj
  /-- the graph is connected (so it has a node) -/
  conn : G.Connected
  /-- the start node of the agent -/
  start : Fin n

instance (w : GraphWorld) : DecidableRel w.G.Adj := w.dec

/-- **A port-numbered graph and a start node**: the ports of each node are numbered
`0, …, deg v - 1` by an adversary, independently at the two ends of an edge. -/
structure PortWorld extends GraphWorld where
  /-- the port numbers -/
  ports : MobilityMatters.Graphs.PortLabelling G

namespace GraphWorld

/-- the degree of a node -/
def deg (w : GraphWorld) (v : Fin w.n) : ℕ := w.G.degree v

/-- the number `m` of undirected edges -/
def m (w : GraphWorld) : ℕ := w.G.edgeFinset.card

/-- the diameter `D` -/
noncomputable def D (w : GraphWorld) : ℕ := graphDiameter w.G

/-- The degrees sum to `2m`, the number of arcs. -/
theorem sum_deg (w : GraphWorld) : ∑ v, w.deg v = 2 * w.m :=
  w.G.sum_degrees_eq_twice_card_edges

/-- With two nodes or more every degree is positive. -/
theorem deg_pos (w : GraphWorld) [Nontrivial (Fin w.n)] (v : Fin w.n) : 0 < w.deg v :=
  w.conn.preconnected.degree_pos_of_nontrivial v

/-- With one node every degree is `0`. -/
theorem deg_eq_zero (w : GraphWorld) [Subsingleton (Fin w.n)] (v : Fin w.n) : w.deg v = 0 := by
  unfold deg
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro u hu
  exact ((SimpleGraph.mem_neighborFinset _ _ _).1 hu).ne (Subsingleton.elim _ _)

/-- With one node there is no edge. -/
theorem m_eq_zero (w : GraphWorld) [Subsingleton (Fin w.n)] : w.m = 0 := by
  have h := w.sum_deg
  rw [Finset.sum_eq_zero (fun v _ => w.deg_eq_zero v)] at h
  omega

/-- With two nodes or more the diameter is positive. -/
theorem D_pos (w : GraphWorld) [Nontrivial (Fin w.n)] : 0 < w.D := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne (Fin w.n)
  exact lt_of_lt_of_le (w.conn.pos_dist_of_ne huv) (dist_le_graphDiameter w.conn u v)

/-- The diameter is below the number of nodes. -/
theorem D_lt (w : GraphWorld) : w.D < w.n := by
  have : Nonempty (Fin w.n) := w.conn.nonempty
  obtain ⟨u, v, huv⟩ := w.G.exists_dist_eq_diam
  obtain ⟨p, hp, hl⟩ := w.conn.exists_path_of_dist u v
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  unfold D graphDiameter
  omega

/-- `2mD ≤ n³`. -/
theorem two_mD_le (w : GraphWorld) : 2 * w.m * w.D ≤ w.n ^ 3 := by
  have h1 : 2 * w.m ≤ w.n * w.n := by
    rw [← w.sum_deg]
    calc ∑ v, w.deg v ≤ ∑ _v : Fin w.n, w.n := Finset.sum_le_sum fun v _ => by
          have := w.G.degree_lt_card_verts v
          rw [Fintype.card_fin] at this
          exact this.le
      _ = w.n * w.n := by simp
  calc 2 * w.m * w.D ≤ (w.n * w.n) * w.n := Nat.mul_le_mul h1 w.D_lt.le
    _ = w.n ^ 3 := by ring

end GraphWorld

namespace PortWorld

/-- the node reached from `v` by port `p` -/
def next (w : PortWorld) (v : Fin w.n) (p : Fin (w.deg v)) : Fin w.n := w.ports.neighbour v p

theorem next_adj (w : PortWorld) (v : Fin w.n) (p : Fin (w.deg v)) : w.G.Adj v (w.next v p) :=
  w.ports.adj v p

/-- the port of the edge at its other end -/
noncomputable def back (w : PortWorld) (v : Fin w.n) (p : Fin (w.deg v)) :
    Fin (w.deg (w.next v p)) := w.ports.reverse v _ (w.next_adj v p)

/-- the same graph and ports, another start node -/
def withStart (w : PortWorld) (x : Fin w.n) : PortWorld :=
  { toGraphWorld := { w.toGraphWorld with start := x }, ports := w.ports }

/-- Equal nodes and equal port numbers lead to the same node. -/
theorem next_congr (w : PortWorld) {u v : Fin w.n} {p : Fin (w.deg u)} {q : Fin (w.deg v)}
    (h : u = v) (hpq : p.1 = q.1) : w.next u p = w.next v q := by
  subst h; rw [Fin.ext hpq]

/-- Two ports of a node that lead to the same node are the same port. -/
theorem port_eq (w : PortWorld) {u v : Fin w.n} {p : Fin (w.deg u)} {q : Fin (w.deg v)}
    (h : u = v) (hpq : w.next u p = w.next v q) : p.1 = q.1 := by
  subst h; exact congrArg Fin.val (w.ports.injective u hpq)

end PortWorld

/-! ## The agent that sees its own node (`view = own`) -/

/-- What the agent is told about its entry port at a node of degree `d`: the port (`none` before
the first move) if `inport = true`, and nothing (`Unit`) if `inport = false`. -/
def Entry : Bool → ℕ → Type
  | true, d => Option (Fin d)
  | false, _ => Unit

/-- the entry before the first move -/
def noEntry : (i : Bool) → (d : ℕ) → Entry i d
  | true, _ => none
  | false, _ => ()

/-- the entry after arriving through port `p` -/
def mkEntry : (i : Bool) → {d : ℕ} → Fin d → Entry i d
  | true, _, p => some p
  | false, _, _ => ()

/-- **An agent on a port-numbered graph with node colours.**  It has `mem` states; a node of degree
`d` has `states d` colours ([Menc2017Rotor] p. 2: the node memory may depend on the degree).  From
its state, the degree, the colour of its node and the entry port (if visible) it chooses a new
state, a new colour for the node, and a port, or `none` to stay. -/
structure PortAgent (inport : Bool) where
  /-- the number of states of the agent -/
  mem : ℕ
  /-- the initial state -/
  init : Fin mem
  /-- the number of colours of a node of the given degree -/
  states : ℕ → ℕ
  /-- a node has at least one colour -/
  states_pos : ∀ d, 0 < states d
  /-- the transition -/
  step : (d : ℕ) → Fin mem → Fin (states d) → Entry inport d →
    Fin mem × Fin (states d) × Option (Fin d)

namespace PortAgent

variable {i : Bool}

/-- a colouring of the nodes -/
abbrev Colouring (a : PortAgent i) (w : PortWorld) := (v : Fin w.n) → Fin (a.states (w.deg v))

/-- the uniform initial colouring: colour `0` everywhere -/
def uniform (a : PortAgent i) (w : PortWorld) : a.Colouring w := fun _ => ⟨0, a.states_pos _⟩

/-- a configuration: the node, the state, the colours and the entry port -/
structure Conf (a : PortAgent i) (w : PortWorld) where
  /-- the node of the agent -/
  pos : Fin w.n
  /-- the state of the agent -/
  mem : Fin a.mem
  /-- the colours of the nodes -/
  col : a.Colouring w
  /-- the entry port, if visible -/
  entry : Entry i (w.deg pos)

/-- what the agent decides in a configuration -/
def act (a : PortAgent i) (w : PortWorld) (c : a.Conf w) :
    Fin a.mem × Fin (a.states (w.deg c.pos)) × Option (Fin (w.deg c.pos)) :=
  a.step (w.deg c.pos) c.mem (c.col c.pos) c.entry

/-- one step: recolour the node, then move through the port, or stay -/
noncomputable def next (a : PortAgent i) (w : PortWorld) (c : a.Conf w) : a.Conf w :=
  match (a.act w c).2.2 with
  | none => ⟨c.pos, (a.act w c).1, Function.update c.col c.pos (a.act w c).2.1, c.entry⟩
  | some p => ⟨w.next c.pos p, (a.act w c).1, Function.update c.col c.pos (a.act w c).2.1,
      mkEntry i (w.back c.pos p)⟩

theorem next_of_none (a : PortAgent i) (w : PortWorld) (c : a.Conf w)
    (h : (a.act w c).2.2 = none) :
    a.next w c = ⟨c.pos, (a.act w c).1, Function.update c.col c.pos (a.act w c).2.1, c.entry⟩ := by
  unfold next; rw [h]

theorem next_of_some (a : PortAgent i) (w : PortWorld) (c : a.Conf w) {p : Fin (w.deg c.pos)}
    (h : (a.act w c).2.2 = some p) :
    a.next w c = ⟨w.next c.pos p, (a.act w c).1,
      Function.update c.col c.pos (a.act w c).2.1, mkEntry i (w.back c.pos p)⟩ := by
  unfold next; rw [h]

/-- the initial configuration with the colouring `c₀` -/
def start (a : PortAgent i) (w : PortWorld) (c₀ : a.Colouring w) : a.Conf w :=
  ⟨w.start, a.init, c₀, noEntry i _⟩

/-- **The run** from the initial colouring `c₀`, after `t` steps -/
noncomputable def run (a : PortAgent i) (w : PortWorld) (c₀ : a.Colouring w) (t : ℕ) : a.Conf w :=
  (a.next w)^[t] (a.start w c₀)

theorem run_succ (a : PortAgent i) (w : PortWorld) (c₀ : a.Colouring w) (t : ℕ) :
    a.run w c₀ (t + 1) = a.next w (a.run w c₀ t) :=
  Function.iterate_succ_apply' _ _ _

/-- every node is visited within `T` steps -/
def CoveredBy (a : PortAgent i) (w : PortWorld) (c₀ : a.Colouring w) (T : ℕ) : Prop :=
  ∀ v, ∃ t ≤ T, (a.run w c₀ t).pos = v

/-- **Perpetual exploration**: every node is visited infinitely often. -/
def Perpetual (a : PortAgent i) (w : PortWorld) (c₀ : a.Colouring w) : Prop :=
  ∀ v T, ∃ t ≥ T, (a.run w c₀ t).pos = v

/-- **The cover time**: the first `T` such that every node is visited within `T` steps.  It is the
junk value `0` when there is none; a leaf marks that case with `timeBounded`. -/
noncomputable def coverTime (a : PortAgent i) (w : PortWorld) (c₀ : a.Colouring w) : ℕ :=
  sInf {T | a.CoveredBy w c₀ T}

theorem coverTime_le {a : PortAgent i} {w : PortWorld} {c₀ : a.Colouring w} {T : ℕ}
    (h : a.CoveredBy w c₀ T) : a.coverTime w c₀ ≤ T := Nat.sInf_le h

/-- When a cover time exists, `coverTime` is one: the junk value is not read. -/
theorem coveredBy_coverTime {a : PortAgent i} {w : PortWorld} {c₀ : a.Colouring w} {T : ℕ}
    (h : a.CoveredBy w c₀ T) : a.CoveredBy w c₀ (a.coverTime w c₀) :=
  Nat.sInf_mem (s := {T | a.CoveredBy w c₀ T}) ⟨T, h⟩

/-- Infinitely many visits to every node give a cover time. -/
theorem Perpetual.covered {a : PortAgent i} {w : PortWorld} {c₀ : a.Colouring w}
    (h : a.Perpetual w c₀) : ∃ T, a.CoveredBy w c₀ T := by
  choose f _ hf using fun v => h v 0
  exact ⟨Finset.univ.sup f, fun v => ⟨f v, Finset.le_sup (Finset.mem_univ v), hf v⟩⟩

/-- **Halted**: the step changes nothing (the agent stays, keeps its state and the colour).  The
leaves with termination `stop` or `return` read it. -/
def Halted (a : PortAgent i) (w : PortWorld) (c : a.Conf w) : Prop := a.next w c = c

/-- A halted agent stays halted. -/
theorem Halted.run_eq {a : PortAgent i} {w : PortWorld} {c₀ : a.Colouring w} {t : ℕ}
    (h : a.Halted w (a.run w c₀ t)) {s : ℕ} (hs : t ≤ s) : a.run w c₀ s = a.run w c₀ t := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s _ ih => rw [run_succ, ih]; exact h

/-! ### Classes of agents -/

/-- one state: no memory between steps -/
def Oblivious (a : PortAgent i) : Prop := a.mem = 1

/-- the agent leaves every node that has a port -/
def AlwaysMoves (a : PortAgent i) : Prop := ∀ d, 0 < d → ∀ q s e, (a.step d q s e).2.2.isSome

/-- the agent never changes a colour (`recolouring = fixed`) -/
def NeverRecolours (a : PortAgent i) : Prop := ∀ d q s e, (a.step d q s e).2.1 = s

/-- the same configuration, read on the graph with its own start node -/
def Conf.unstart {a : PortAgent i} {w : PortWorld} {x : Fin w.n} (c : a.Conf (w.withStart x)) :
    a.Conf w := ⟨c.pos, c.mem, c.col, c.entry⟩

/-- A step does not depend on the start node. -/
theorem unstart_next (a : PortAgent i) (w : PortWorld) (x : Fin w.n)
    (c : a.Conf (w.withStart x)) :
    (a.next (w.withStart x) c).unstart = a.next w c.unstart := by
  rcases h : (a.act (w.withStart x) c).2.2 with _ | p
  · rw [next_of_none a _ c h, next_of_none a w c.unstart h]; rfl
  · rw [next_of_some a _ c h, next_of_some a w c.unstart h]; rfl

/-- **Exploring once and exploring for ever agree** for an oblivious agent without the entry port
that must succeed on every instance and from every colouring: each later configuration is again
the start of an instance. -/
theorem perpetual_iff_covered (a : PortAgent false) (h1 : a.Oblivious) :
    (∀ w c₀, a.Perpetual w c₀) ↔ ∀ w c₀, ∃ T, a.CoveredBy w c₀ T := by
  refine ⟨fun h w c₀ => (h w c₀).covered, fun h w c₀ v T => ?_⟩
  have hsub : Subsingleton (Fin a.mem) := by rw [show a.mem = 1 from h1]; infer_instance
  obtain ⟨T', hT'⟩ := h (w.withStart (a.run w c₀ T).pos) (a.run w c₀ T).col
  obtain ⟨t, _, ht⟩ := hT' v
  refine ⟨t + T, by omega, ?_⟩
  have hc : a.run w c₀ T = ⟨(a.run w c₀ T).pos, a.init, (a.run w c₀ T).col, ()⟩ := by
    rcases a.run w c₀ T with ⟨p, q, c, e⟩
    have : q = a.init := Subsingleton.elim _ _
    subst this
    rfl
  have hr : a.run w c₀ (t + T) = (a.next w)^[t] (a.run w c₀ T) :=
    Function.iterate_add_apply _ _ _ _
  have hs := Function.Semiconj.iterate_right (f := Conf.unstart)
    (fun c => unstart_next a w (a.run w c₀ T).pos c) t
      (a.start (w.withStart (a.run w c₀ T).pos) (a.run w c₀ T).col)
  rw [hr, hc]
  exact (congrArg Conf.pos hs).symm.trans ht

/-! ### The palette -/

/-- **The palette of the agent**: the largest number of colours of a node, over all degrees.  If the
numbers are unbounded this is the junk value `0` (`palette_of_not_bounded`), so a leaf that reads it
must take its agents from `BoundedPortAgent`. -/
noncomputable def palette (a : PortAgent i) : ℕ := sSup (Set.range a.states)

/-- one number bounds the colours of a node, whatever its degree -/
def BoundedPalette (a : PortAgent i) : Prop := BddAbove (Set.range a.states)

/-- **With a bounded palette, `palette` is the true maximum.** -/
theorem palette_isGreatest {a : PortAgent i} (h : a.BoundedPalette) :
    IsGreatest (Set.range a.states) a.palette :=
  ⟨Nat.sSup_mem (Set.range_nonempty _) h, fun _ hx => le_csSup h hx⟩

theorem states_le_palette {a : PortAgent i} (h : a.BoundedPalette) (d : ℕ) :
    a.states d ≤ a.palette := (palette_isGreatest h).2 ⟨d, rfl⟩

theorem palette_pos {a : PortAgent i} (h : a.BoundedPalette) : 0 < a.palette :=
  (a.states_pos 0).trans_le (states_le_palette h 0)

/-- The junk value of an unbounded palette. -/
theorem palette_of_not_bounded {a : PortAgent i} (h : ¬ a.BoundedPalette) : a.palette = 0 :=
  Nat.sSup_of_not_bddAbove h

/-- **The colours used on an instance**: the largest number of colours of one of its nodes. -/
def paletteAt (a : PortAgent i) (w : PortWorld) : ℕ :=
  Finset.univ.sup fun v => a.states (w.deg v)

theorem paletteAt_le_palette {a : PortAgent i} (h : a.BoundedPalette) (w : PortWorld) :
    a.paletteAt w ≤ a.palette := Finset.sup_le fun _ _ => states_le_palette h _

end PortAgent

/-- **The agents with a bounded palette.**  Every leaf with a row that reads `Model.colours` has to
take its algorithms from this type (or a subtype of it), with `colours a := a.1.palette`. -/
def BoundedPortAgent (inport : Bool) := {a : PortAgent inport // a.BoundedPalette}

/-! ## The agent that sees the colours of the neighbours (`view = neighbours`) -/

/-- what the agent does after recolouring its node -/
inductive ViewAct (C : Type) where
  /-- go to a neighbour of this colour; the adversary chooses which one -/
  | move (d : C)
  /-- stay at the node -/
  | stay
  /-- stop for good -/
  | stop

/-- **An oblivious agent that sees colours only** ([Bockenhauer2023Inports] Section 1.2,
[Hiraoka2026Block] Section 2): from the colour of its node and the multiset of the colours of the
neighbours it chooses a new colour for its node and an action.  It is told no port, no entry port,
no node name and not `n`. -/
structure ViewAgent (C : Type) where
  /-- the initial colour `c₀` of every node -/
  init : C
  /-- the rule -/
  rule : C → Multiset C → C × ViewAct C

namespace ViewAgent

variable {C : Type}

/-- a configuration: the node of the agent and the colours -/
structure Conf (C : Type) (w : GraphWorld) where
  /-- the node of the agent -/
  pos : Fin w.n
  /-- the colours of the nodes -/
  col : Fin w.n → C

/-- the multiset of the colours of the neighbours -/
def nbrs {w : GraphWorld} (c : Conf C w) : Multiset C :=
  (w.G.neighborFinset c.pos).val.map c.col

/-- what the agent decides in a configuration -/
def act (a : ViewAgent C) {w : GraphWorld} (c : Conf C w) : C × ViewAct C :=
  a.rule (c.col c.pos) (nbrs c)

/-- **One step, a relation**: the adversary chooses the neighbour of the requested colour. -/
inductive Step (a : ViewAgent C) {w : GraphWorld} (c : Conf C w) : Conf C w → Prop
  /-- a move to some neighbour `u` of the requested colour -/
  | move {d : C} {u : Fin w.n} (h : (a.act c).2 = .move d) (hu : w.G.Adj c.pos u)
      (hd : c.col u = d) : Step a c ⟨u, Function.update c.col c.pos (a.act c).1⟩
  /-- the agent stays -/
  | stay (h : (a.act c).2 = .stay) :
      Step a c ⟨c.pos, Function.update c.col c.pos (a.act c).1⟩

/-- the agent stops -/
def Stops (a : ViewAgent C) {w : GraphWorld} (c : Conf C w) : Prop := (a.act c).2 = .stop

/-- the agent asks for a colour that no neighbour has -/
def Blocked (a : ViewAgent C) {w : GraphWorld} (c : Conf C w) : Prop :=
  ∃ d, (a.act c).2 = .move d ∧ d ∉ nbrs c

theorem mem_nbrs {w : GraphWorld} {c : Conf C w} {d : C} :
    d ∈ nbrs c ↔ ∃ u, w.G.Adj c.pos u ∧ c.col u = d := by
  simp [nbrs]

/-- **A run ends exactly when the agent stops or asks for an absent colour.** -/
theorem no_step_iff (a : ViewAgent C) {w : GraphWorld} (c : Conf C w) :
    (¬ ∃ c', a.Step c c') ↔ a.Stops c ∨ a.Blocked c := by
  constructor
  · intro h
    rcases hact : (a.act c).2 with d | _ | _
    · refine Or.inr ⟨d, hact, fun hd => ?_⟩
      obtain ⟨u, hu, hud⟩ := mem_nbrs.1 hd
      exact h ⟨_, .move hact hu hud⟩
    · exact (h ⟨_, .stay hact⟩).elim
    · exact Or.inl hact
  · rintro (h | ⟨d, h, hd⟩) ⟨c', hc⟩
    · cases hc with
      | move h' _ _ => rw [Stops, h'] at h; cases h
      | stay h' => rw [Stops, h'] at h; cases h
    · cases hc with
      | move h' hu hud =>
        rw [h'] at h; cases h
        exact hd (mem_nbrs.2 ⟨_, hu, hud⟩)
      | stay h' => rw [h'] at h; cases h

/-- the initial configuration: every node has the initial colour -/
def start (a : ViewAgent C) (w : GraphWorld) : Conf C w := ⟨w.start, fun _ => a.init⟩

/-- **`ρ` is a run up to time `T`**, for some choices of the adversary. -/
def IsRun (a : ViewAgent C) (w : GraphWorld) (ρ : ℕ → Conf C w) (T : ℕ) : Prop :=
  ρ 0 = a.start w ∧ ∀ t < T, a.Step (ρ t) (ρ (t + 1))

/-- **Exploration with return, against every adversary**: no run is infinite, and every run that has
ended has visited every node and ended with a stop at the start node.  A leaf's `Solves` is this
property, so it quantifies over all runs. -/
def ExploresReturn (a : ViewAgent C) (w : GraphWorld) : Prop :=
  (¬ ∃ ρ, ∀ T, a.IsRun w ρ T) ∧
  ∀ ρ T, a.IsRun w ρ T → (¬ ∃ c, a.Step (ρ T) c) →
    a.Stops (ρ T) ∧ (ρ T).pos = w.start ∧ ∀ v, ∃ t ≤ T, (ρ t).pos = v

/-- every run has at most `B` steps -/
def RunsWithin (a : ViewAgent C) (w : GraphWorld) (B : ℕ) : Prop :=
  ∀ ρ T, a.IsRun w ρ T → T ≤ B

/-- A bound on the length of the runs excludes an infinite run. -/
theorem RunsWithin.no_infinite {a : ViewAgent C} {w : GraphWorld} {B : ℕ}
    (h : a.RunsWithin w B) : ¬ ∃ ρ, ∀ T, a.IsRun w ρ T := by
  rintro ⟨ρ, hρ⟩
  have := h ρ (B + 1) (hρ _)
  omega

/-- **A maximal run exists**, so `ExploresReturn` is never true for want of runs. -/
theorem exists_maximal (a : ViewAgent C) (w : GraphWorld) :
    (∃ ρ, ∀ T, a.IsRun w ρ T) ∨ ∃ ρ T, a.IsRun w ρ T ∧ ¬ ∃ c, a.Step (ρ T) c := by
  classical
  let f : Conf C w → Conf C w := fun c => if h : ∃ c', a.Step c c' then h.choose else c
  have hf : ∀ c, (∃ c', a.Step c c') → a.Step c (f c) := fun c h => by
    simp only [f, h, dite_true]; exact h.choose_spec
  let ρ : ℕ → Conf C w := fun t => f^[t] (a.start w)
  have hs : ∀ t, ρ (t + 1) = f (ρ t) := fun t => Function.iterate_succ_apply' _ _ _
  by_cases hall : ∀ t, ∃ c', a.Step (ρ t) c'
  · exact Or.inl ⟨ρ, fun T => ⟨rfl, fun t _ => by rw [hs]; exact hf _ (hall t)⟩⟩
  · have hex : ∃ t, ¬ ∃ c', a.Step (ρ t) c' := not_forall.1 hall
    refine Or.inr ⟨ρ, Nat.find hex, ⟨rfl, fun t ht => ?_⟩, Nat.find_spec hex⟩
    rw [hs]; exact hf _ (not_not.1 (Nat.find_min hex ht))

/-- **Once-colourable nodes** (`recolouring = once`): only a node of the initial colour changes its
colour ([Bockenhauer2023Inports] Section 1.2: `c₁ = c₀` unless `c₀ = 0`). -/
def Once (a : ViewAgent C) : Prop := ∀ c M, c ≠ a.init → (a.rule c M).1 = c

/-- With once-colourable nodes, a coloured node keeps its colour. -/
theorem Once.step_col {a : ViewAgent C} (h : a.Once) {w : GraphWorld} {c c' : Conf C w}
    (hs : a.Step c c') {v : Fin w.n} (hv : c.col v ≠ a.init) : c'.col v = c.col v := by
  have key : Function.update c.col c.pos (a.act c).1 v = c.col v := by
    by_cases hvp : v = c.pos
    · subst hvp; rw [Function.update_self]; exact h _ _ hv
    · rw [Function.update_of_ne hvp]
  cases hs with
  | move _ _ _ => exact key
  | stay _ => exact key

/-- An agent that stops at once explores exactly the one-node graph. -/
theorem stopper_explores_iff (w : GraphWorld) :
    (⟨(), fun _ _ => ((), .stop)⟩ : ViewAgent Unit).ExploresReturn w ↔ w.n = 1 := by
  have hno : ∀ c : Conf Unit w,
      ¬ ∃ c', (⟨(), fun _ _ => ((), .stop)⟩ : ViewAgent Unit).Step c c' :=
    fun c => (no_step_iff _ c).2 (Or.inl rfl)
  constructor
  · rintro ⟨-, h⟩
    have h2 := (h (fun _ => ViewAgent.start _ w) 0 ⟨rfl, fun t ht => by omega⟩ (hno _)).2.2
    have : Subsingleton (Fin w.n) := ⟨fun u v => by
      obtain ⟨_, _, hu⟩ := h2 u
      obtain ⟨_, _, hv⟩ := h2 v
      exact hu.symm.trans hv⟩
    have h3 := Fintype.card_le_one_iff_subsingleton.2 this
    rw [Fintype.card_fin] at h3
    have := w.start.pos
    omega
  · intro hn
    have : Subsingleton (Fin w.n) := by rw [hn]; infer_instance
    refine ⟨?_, fun ρ T _ _ => ⟨rfl, Subsingleton.elim _ _, fun v => ⟨0, Nat.zero_le _,
      Subsingleton.elim _ _⟩⟩⟩
    rintro ⟨ρ, hρ⟩
    exact hno _ ⟨_, (hρ 1).2 0 Nat.one_pos⟩

end ViewAgent

/-- **A neighbour-view agent with a finite palette**, which counts the initial colour.  Every leaf
with a row that reads `Model.colours` has to use this type (or a subtype of it), with
`colours a := a.palette`. -/
structure BoundedViewAgent where
  /-- the number of colours, the initial one included -/
  palette : ℕ
  /-- the agent -/
  agent : ViewAgent (Fin palette)

/-- The palette contains the initial colour. -/
theorem BoundedViewAgent.palette_pos (a : BoundedViewAgent) : 0 < a.palette := a.agent.init.pos

end MobilityMatters.Survey.ExplorationRecolourable
