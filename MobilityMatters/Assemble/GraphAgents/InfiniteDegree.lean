module

public import MobilityMatters.Formalization.Framework.NatQuantity
public import MobilityMatters.Assemble.GraphAgents.Core
public import Mathlib.Logic.Equiv.List

@[expose] public section

/-!
# Graph agents on graphs with nodes of infinite degree (hub task #106, Step 2a, 8 Dec 2026)

New, additive engine module (contract #106 (1/5)-(5/5), APPROVED by the coordinator's ruling of
8 Dec 2026; audit #881 items D1-D5 and "FOR #106" (i)-(iii); #52 APPROVAL Q1/Q2).  No existing file
changes: `GraphAgentInstance`, `Core.lean`, `Compose.lean`, `Delay.lean` and every existing model are
untouched; this module only imports them (for the embedding S3).

Source: [Pattanayak2024Treasure] (printed pages).  p.2: "Port numbers at any node of finite degree
`d` are arbitrarily numbered `1,…,d`.  Port numbers at any node of infinite degree are arbitrarily
numbered by all distinct positive integers."  "When an agent enters a node, it learns the entry port
number."  Agents have unbounded memory.  p.3: synchronous rounds, an agent idles or takes a port, the
adversary wakes the agents, time is counted "since the wakeup of the earlier agent until the
meeting"; the weight `w(u, v)` is the least value `val(m, δ) = δ 2^δ m^δ` of the type `(m, δ)` of a
path from `u` to `v` (`m` its largest port, `δ` its length) and `W = max(w(v₁,v₂), w(v₂,v₁))`.  p.4
(Procedure Traverse: "it has no port 5, then the agent backtracks"): the agent learns whether a port
exists, so the view carries the degree.

* **Graph** `IPortGraph`: nodes `{v : ℕ // v < card}`, `card : ℕ∞` (finite or countably infinite);
  `deg v : ℕ∞` (`⊤` = countably infinite degree); ports `1 ≤ p ≤ deg v` (numbered from `1`, as in
  the paper); `nbr`, `back` with the edge axioms of a simple graph (no loop, distinct ports to
  distinct nodes); connectivity `Connected` is a property of the instance.
* **View** `IView`: the degree `deg : ℕ∞` and the entry port `entry : Option ℕ`.  At `deg = ⊤`
  the view carries no more than "every port `1, 2, …` exists" (ruling Q1).
* **Program** `IProgram`: memory `ℕ` (unbounded), `init label`, `step memory view`.  DISCLOSED
  DEVIATION (ruling Q2): `step` is an arbitrary function, not a Turing machine.  Lower rows over this
  class are stronger than the paper's; upper rows (`∃` a program) are weaker than the paper's, so no
  upper row is booked PROVED on this model until its witness is shown computable.
* **Runs**: synchronous; agent `i` sleeps at its start node before the round `wake i` (a sleeping
  agent can be met); a port that does not exist is read as idle.  Rendezvous: the two agents are at
  the same node in some round; the time is counted from the EARLIER wakeup (#881 D3).  Treasure hunt:
  the anonymous agent (program input `0`) reaches the treasure; the time is in rounds since its start
  (at least its number of edge traversals).
* **Models** `modelRV`, `modelTH`: `size = card.toNat`; `edges`, `degree` and `bits` are `0` and are
  read by no row (no finite value exists for an infinite graph; the paper's memory is unbounded).

| source | Lean | status |
|---|---|---|
| graphs with countably infinite degrees, ports `1, 2, …` (p.2) | `IPortGraph`, `PortOk` | DEFINED |
| view: degree and entry port (p.2, p.4) | `IView` | DEFINED |
| `val(m, δ)`, weight `w(u, v)` (§1.3, p.3) | `val`, `weight` | DEFINED |
| `W`, `L` (§1.4, p.3) | `RVInstance.W`, `RVInstance.L` | DEFINED |
| rendezvous model, time from the earlier wakeup (p.3) | `modelRV` | DEFINED |
| treasure-hunt model, `w(b, t)` (§1.2-1.3) | `modelTH`, `THInstance.weightST` | DEFINED |
| S1: two-node graph, `w = val(1,1) = 2` | `twoNode_weight` | PROVED |
| S2: tree `T` of Prop 2.1 (p.7), every degree `⊤`, `w(b, t_j) = 2j` | `tree_connected`, `tree_weight_child`, `treeTH`, `treeRV` | PROVED |
| S3: every finite `GraphAgentInstance` embeds, port `p ↦ p + 1` | `ofInstance`, `ofInstance_deg`, `ofInstance_nbr`, `ofInstance_back`, `ofInstance_connected` | PROVED |
| goal not vacuous: a program meets / finds | `stepAway_meets`, `takeOne_finds` | PROVED |
| goal not trivial: the idle program never meets / finds | `idleProg_never_meets`, `idleProg_never_finds` | PROVED |

The rows R1-R4 (Thm 3.1 p.9, Prop 3.1 p.9, Thm 2.1 p.6, Prop 2.1 p.7) are emitted by
`scripts/formalize.py` (2b) on the models of `Survey/Rendezvous/InfiniteDegreeModel.lean` and
`Survey/TreasureHunt/InfiniteDegreeModel.lean`: NOT STATED until then, STATED ONLY after.
-/

namespace MobilityMatters.Assemble.GraphAgents.InfiniteDegree

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound

/-! ## Graphs with nodes of countably infinite degree -/

/-- `p` is a port of a node of degree `d`: the ports are numbered `1, 2, …` (`d = ⊤`: every
positive integer is a port). -/
def PortOk (d : ℕ∞) (p : ℕ) : Prop := 1 ≤ p ∧ (p : ℕ∞) ≤ d

/-- The nodes of a graph with `card` nodes: the naturals below `card` (`card = ⊤`: all of `ℕ`). -/
abbrev INode (card : ℕ∞) : Type := {v : ℕ // (v : ℕ∞) < card}

/-- **A port-labelled simple graph whose nodes may have countably infinite degree.** -/
structure IPortGraph where
  /-- the number of nodes, `⊤` for a countably infinite graph -/
  card : ℕ∞
  /-- the degree of a node, `⊤` for a countably infinite degree -/
  deg : INode card → ℕ∞
  /-- the node at the other end of the port `p` of `v` (junk on a non-port) -/
  nbr : INode card → ℕ → INode card
  /-- the port number of that edge at its other end (junk on a non-port) -/
  back : INode card → ℕ → ℕ
  back_ok : ∀ v p, PortOk (deg v) p → PortOk (deg (nbr v p)) (back v p)
  nbr_back : ∀ v p, PortOk (deg v) p → nbr (nbr v p) (back v p) = v
  back_back : ∀ v p, PortOk (deg v) p → back (nbr v p) (back v p) = p
  loopless : ∀ v p, PortOk (deg v) p → nbr v p ≠ v
  nbr_inj : ∀ v p q, PortOk (deg v) p → PortOk (deg v) q → nbr v p = nbr v q → p = q

namespace IPortGraph

/-- The nodes of the graph. -/
abbrev Node (G : IPortGraph) : Type := INode G.card

/-- `p` is a port of `v`. -/
def Valid (G : IPortGraph) (v : G.Node) (p : ℕ) : Prop := PortOk (G.deg v) p

/-- `ps` is a walk of ports from `u` to `v`: every port taken exists. -/
def IsWalk (G : IPortGraph) : G.Node → List ℕ → G.Node → Prop
  | u, [], v => u = v
  | u, p :: ps, v => G.Valid u p ∧ IsWalk G (G.nbr u p) ps v

/-- The graph is connected: every two nodes are joined by a finite walk of ports. -/
def Connected (G : IPortGraph) : Prop := ∀ u v : G.Node, ∃ ps, G.IsWalk u ps v

theorem IsWalk.append {G : IPortGraph} :
    ∀ {u v x : G.Node} {ps qs : List ℕ}, G.IsWalk u ps v → G.IsWalk v qs x →
      G.IsWalk u (ps ++ qs) x
  | u, v, x, [], qs, h, h' => by
      have : u = v := h
      subst this; exact h'
  | u, v, x, p :: ps, qs, h, h' => ⟨h.1, IsWalk.append h.2 h'⟩

theorem IsWalk.ports_pos {G : IPortGraph} :
    ∀ {u v : G.Node} {ps : List ℕ}, G.IsWalk u ps v → ∀ p ∈ ps, 1 ≤ p
  | _, _, [], _, p, hp => by simp at hp
  | u, v, q :: ps, h, p, hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h.1.1
      · exact IsWalk.ports_pos h.2 p hp

end IPortGraph

/-! ## The weight of a pair of nodes ([Pattanayak2024Treasure] §1.3, p.3) -/

/-- The value of a path type `(m, δ)`: `val(m, δ) = δ 2^δ m^δ`. -/
def val (m δ : ℕ) : ℕ := δ * 2 ^ δ * m ^ δ

/-- The largest port of a walk (`0` for the empty walk). -/
def portMax (ps : List ℕ) : ℕ := ps.foldr max 0

theorem le_portMax : ∀ {ps : List ℕ} {p : ℕ}, p ∈ ps → p ≤ portMax ps
  | [], _, h => by simp at h
  | q :: ps, p, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (le_portMax h) (le_max_right _ _)

theorem two_mul_le_val {m δ : ℕ} (_hm : 1 ≤ m) (hδ : 1 ≤ δ) : 2 * m ≤ val m δ := by
  unfold val
  have h1 : m ≤ m ^ δ := Nat.le_self_pow (by omega) m
  have h2 : 2 ≤ δ * 2 ^ δ := by
    have : 2 ^ 1 ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) hδ
    nlinarith
  calc 2 * m ≤ (δ * 2 ^ δ) * m ^ δ := Nat.mul_le_mul h2 h1
    _ = δ * 2 ^ δ * m ^ δ := rfl

/-- **The weight `w(u, v)`**: the least value `val(m, δ)` of a walk of ports from `u` to `v`,
`m` its largest port and `δ` its length (a walk with a repeated node contains a path whose type is
no larger, so the least value over walks is the least value over paths). -/
noncomputable def weight (G : IPortGraph) (u v : G.Node) : ℕ :=
  sInf {x | ∃ ps, G.IsWalk u ps v ∧ x = val (portMax ps) ps.length}

theorem weight_le {G : IPortGraph} {u v : G.Node} {ps : List ℕ} (h : G.IsWalk u ps v) :
    weight G u v ≤ val (portMax ps) ps.length :=
  Nat.sInf_le ⟨ps, h, rfl⟩

theorem le_weight {G : IPortGraph} {u v : G.Node} {b : ℕ} (hc : ∃ ps, G.IsWalk u ps v)
    (hb : ∀ ps, G.IsWalk u ps v → b ≤ val (portMax ps) ps.length) : b ≤ weight G u v := by
  obtain ⟨ps, hps⟩ := hc
  refine le_csInf ⟨val (portMax ps) ps.length, ps, hps, rfl⟩ ?_
  rintro x ⟨qs, hqs, rfl⟩
  exact hb qs hqs

/-- A walk between two distinct nodes, of largest port at least `j ≥ 1`, has value at least
`2 j`. -/
theorem two_mul_le_val_of_walk {G : IPortGraph} {u v : G.Node} {ps : List ℕ} {j : ℕ}
    (hj : 1 ≤ j) (huv : u ≠ v) (h : G.IsWalk u ps v) (hmax : j ≤ portMax ps) :
    2 * j ≤ val (portMax ps) ps.length := by
  have hne : ps ≠ [] := by
    rintro rfl; exact huv h
  have hlen : 1 ≤ ps.length := List.length_pos_iff.mpr hne
  exact le_trans (Nat.mul_le_mul_left 2 hmax) (two_mul_le_val (by omega) hlen)

/-- Two distinct nodes of a connected graph have weight at least `2`. -/
theorem two_le_weight {G : IPortGraph} (hc : G.Connected) {u v : G.Node} (huv : u ≠ v) :
    2 ≤ weight G u v := by
  refine le_weight (hc u v) fun ps h => ?_
  have hne : ps ≠ [] := by
    rintro rfl; exact huv h
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hne
  have := two_mul_le_val_of_walk (j := 1) le_rfl huv h
    (le_trans (h.ports_pos p hp) (le_portMax hp))
  omega

/-! ## Agents: views, actions, programs, runs -/

/-- **The view** of an agent at a node: the degree of the node (`⊤` for an infinite degree,
which tells the agent no more than "every port `1, 2, …` exists") and the port by which it
entered the node (`none` at its start node and after a round in which it stayed). -/
structure IView where
  deg : ℕ∞
  entry : Option ℕ

/-- **An action**: stay idle, or take the port `p` (a port that does not exist is read as idle;
the agent sees the degree, so it can always avoid it). -/
inductive IAct where
  | idle
  | take (p : ℕ)

/-- **A program**: the initial memory as a function of the agent's label, and the step from the
memory and the view to the new memory and the action.  The memory is a natural number
(unbounded memory: the views are countable, so the reachable memories of a deterministic agent
are countable). -/
structure IProgram where
  init : ℕ → ℕ
  step : ℕ → IView → ℕ × IAct

/-- The configuration of one agent: its node, its memory and its entry port. -/
structure ACfg (G : IPortGraph) where
  pos : G.Node
  mem : ℕ
  entry : Option ℕ

open Classical in
/-- The effect of an action at `v`: the node reached and the entry port seen there. -/
noncomputable def move (G : IPortGraph) (v : G.Node) : IAct → G.Node × Option ℕ
  | .idle => (v, none)
  | .take p => if G.Valid v p then (G.nbr v p, some (G.back v p)) else (v, none)

/-- One synchronous round of one agent. -/
noncomputable def soloStep (G : IPortGraph) (A : IProgram) (c : ACfg G) : ACfg G :=
  let r := A.step c.mem ⟨G.deg c.pos, c.entry⟩
  let m := move G c.pos r.2
  ⟨m.1, r.1, m.2⟩

/-- The run of one agent of label `label` from the node `v`, `k` rounds after its wakeup. -/
noncomputable def solo (G : IPortGraph) (A : IProgram) (label : ℕ) (v : G.Node) : ℕ → ACfg G
  | 0 => ⟨v, A.init label, none⟩
  | k + 1 => soloStep G A (solo G A label v k)

/-! ## Rendezvous ([Pattanayak2024Treasure] §1.2, §3) -/

/-- **A rendezvous instance**: a connected graph with nodes of possibly infinite degree, two agents
at distinct start nodes, with distinct positive labels, woken by the adversary at the rounds
`wake i`. -/
structure RVInstance where
  G : IPortGraph
  connected : G.Connected
  start : Fin 2 → G.Node
  start_ne : start 0 ≠ start 1
  label : Fin 2 → ℕ
  label_pos : ∀ i, 1 ≤ label i
  label_ne : label 0 ≠ label 1
  wake : Fin 2 → ℕ

namespace RVInstance

/-- The node of agent `i` in the global round `r`: its start node before its wakeup, then its
run. -/
noncomputable def pos (w : RVInstance) (A : IProgram) (i : Fin 2) (r : ℕ) : w.G.Node :=
  if r < w.wake i then w.start i else (solo w.G A (w.label i) (w.start i) (r - w.wake i)).pos

/-- The agents meet in the round `r`: they are at the same node. -/
def MeetsAt (w : RVInstance) (A : IProgram) (r : ℕ) : Prop := w.pos A 0 r = w.pos A 1 r

/-- The agents meet. -/
def Meets (w : RVInstance) (A : IProgram) : Prop := ∃ r, w.MeetsAt A r

/-- The time: the rounds from the wakeup of the earlier agent to the first meeting (junk `0`
when the agents never meet). -/
noncomputable def time (w : RVInstance) (A : IProgram) : ℕ :=
  sInf {r | w.MeetsAt A r} - min (w.wake 0) (w.wake 1)

/-- `W = max (w(v₁, v₂), w(v₂, v₁))` ([Pattanayak2024Treasure] §1.4, p.3). -/
noncomputable def W (w : RVInstance) : ℕ :=
  max (weight w.G (w.start 0) (w.start 1)) (weight w.G (w.start 1) (w.start 0))

/-- `L`: the largest label (the least `L` such that the labels are in `{1, …, L}`). -/
def L (w : RVInstance) : ℕ := max (w.label 0) (w.label 1)

end RVInstance

/-- **The rendezvous model** with nodes of possibly infinite degree. -/
noncomputable def modelRV (as : Assumptions) : Model where
  assumptions := as
  World := RVInstance
  Algo := IProgram
  goal A w := w.Meets A
  Solves A w := w.Meets A
  team _ := 2
  size w := w.G.card.toNat
  edges _ := 0
  degree _ := 0
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time A w := w.time A
  timeBounded A w := w.Meets A

/-! ## Treasure hunt ([Pattanayak2024Treasure] §1.2, §2) -/

/-- **A treasure-hunt instance**: a connected graph with nodes of possibly infinite degree, the
start node of the (anonymous) agent and the node of the treasure. -/
structure THInstance where
  G : IPortGraph
  connected : G.Connected
  start : G.Node
  treasure : G.Node

namespace THInstance

/-- The agent is at the treasure `r` rounds after its start (the anonymous agent runs its
program with the constant input `0`). -/
def FoundAt (w : THInstance) (A : IProgram) (r : ℕ) : Prop :=
  (solo w.G A 0 w.start r).pos = w.treasure

def Found (w : THInstance) (A : IProgram) : Prop := ∃ r, w.FoundAt A r

noncomputable def time (w : THInstance) (A : IProgram) : ℕ := sInf {r | w.FoundAt A r}

/-- The weight `w(b, t)` of the start and the treasure. -/
noncomputable def weightST (w : THInstance) : ℕ := weight w.G w.start w.treasure

end THInstance

/-- **The treasure-hunt model** with nodes of possibly infinite degree. -/
noncomputable def modelTH (as : Assumptions) : Model where
  assumptions := as
  World := THInstance
  Algo := IProgram
  goal A w := w.Found A
  Solves A w := w.Found A
  team _ := 1
  size w := w.G.card.toNat
  edges _ := 0
  degree _ := 0
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time A w := w.time A
  timeBounded A w := w.Found A

/-! ## Sanity S1: the two-node graph, `w = 2` -/

def n0 : INode 2 := ⟨0, by norm_num⟩
def n1 : INode 2 := ⟨1, by norm_num⟩

theorem node2_cases (v : INode 2) : v = n0 ∨ v = n1 := by
  obtain ⟨k, hk⟩ := v
  have : k < 2 := by exact_mod_cast hk
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem n0_ne_n1 : n0 ≠ n1 := by simp [n0, n1]

theorem portOk_one {p : ℕ} : PortOk 1 p ↔ p = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have : p ≤ 1 := by exact_mod_cast h2
    omega
  · rintro rfl; exact ⟨le_rfl, by simp⟩

/-- The graph of two nodes joined by one edge, of port `1` at both ends. -/
def twoNode : IPortGraph where
  card := 2
  deg _ := 1
  nbr v _ := if v.val = 0 then n1 else n0
  back _ _ := 1
  back_ok := fun _ _ _ => portOk_one.2 rfl
  nbr_back := by
    intro v p _
    rcases node2_cases v with rfl | rfl <;> simp [n0, n1]
  back_back := by
    intro v p hp
    exact (portOk_one.1 hp).symm
  loopless := by
    intro v p _
    rcases node2_cases v with rfl | rfl <;> simp [n0, n1]
  nbr_inj := by
    intro v p q hp hq _
    rw [portOk_one.1 hp, portOk_one.1 hq]

theorem twoNode_valid (v : twoNode.Node) : twoNode.Valid v 1 := portOk_one.2 rfl

theorem twoNode_nbr0 : twoNode.nbr n0 1 = n1 := by simp [twoNode, n0]
theorem twoNode_nbr1 : twoNode.nbr n1 1 = n0 := by simp [twoNode, n1]

theorem twoNode_walk01 : twoNode.IsWalk n0 [1] n1 := ⟨twoNode_valid _, twoNode_nbr0⟩
theorem twoNode_walk10 : twoNode.IsWalk n1 [1] n0 := ⟨twoNode_valid _, twoNode_nbr1⟩

theorem twoNode_connected : twoNode.Connected := by
  intro u v
  rcases node2_cases u with rfl | rfl <;> rcases node2_cases v with rfl | rfl
  · exact ⟨[], rfl⟩
  · exact ⟨[1], twoNode_walk01⟩
  · exact ⟨[1], twoNode_walk10⟩
  · exact ⟨[], rfl⟩

/-- **S1** ([Pattanayak2024Treasure] §1.3): in the two-node graph, `w(v₁, v₂) = val(1, 1) = 2`. -/
theorem twoNode_weight : weight twoNode n0 n1 = 2 := by
  apply le_antisymm
  · exact le_trans (weight_le twoNode_walk01) (by simp [val, portMax])
  · exact two_le_weight twoNode_connected n0_ne_n1

/-- The rendezvous instance on the two-node graph: labels `1, 2`, both woken at round `0`. -/
def rvTwo : RVInstance where
  G := twoNode
  connected := twoNode_connected
  start := ![n0, n1]
  start_ne := n0_ne_n1
  label := ![1, 2]
  label_pos := by intro i; fin_cases i <;> simp
  label_ne := by simp
  wake := fun _ => 0

/-- The agent of label `1` stays; every other agent takes the port `1`. -/
def stepAway : IProgram where
  init := id
  step m _ := (m, if m = 1 then .idle else .take 1)

/-- The program that always stays idle. -/
def idleProg : IProgram where
  init := id
  step m _ := (m, .idle)

/-- **The goal is not vacuous**: `stepAway` meets on `rvTwo`, in the round `1`. -/
theorem stepAway_meets : rvTwo.Meets stepAway := by
  refine ⟨1, ?_⟩
  have hv := twoNode_valid n1
  simp [RVInstance.MeetsAt, RVInstance.pos, rvTwo, solo, soloStep, move, stepAway, hv,
    twoNode_nbr1]
  rfl

theorem solo_idle (G : IPortGraph) (l : ℕ) (v : G.Node) :
    ∀ r, (solo G idleProg l v r).pos = v
  | 0 => rfl
  | r + 1 => by
      simp only [solo, soloStep, idleProg, move]
      exact solo_idle G l v r

/-- **The goal is not trivial**: the idle program never meets, on any instance. -/
theorem idleProg_never_meets (w : RVInstance) : ¬ w.Meets idleProg := by
  rintro ⟨r, hr⟩
  apply w.start_ne
  have h0 : w.pos idleProg 0 r = w.start 0 := by
    unfold RVInstance.pos; split_ifs <;> simp [solo_idle]
  have h1 : w.pos idleProg 1 r = w.start 1 := by
    unfold RVInstance.pos; split_ifs <;> simp [solo_idle]
  unfold RVInstance.MeetsAt at hr
  rw [h0, h1] at hr
  exact hr

/-- The treasure-hunt instance on the two-node graph. -/
def thTwo : THInstance := ⟨twoNode, twoNode_connected, n0, n1⟩

/-- The program that always takes the port `1`. -/
def takeOne : IProgram where
  init := id
  step m _ := (m, .take 1)

theorem takeOne_finds : thTwo.Found takeOne := by
  refine ⟨1, ?_⟩
  have hv := twoNode_valid n0
  simp [THInstance.FoundAt, thTwo, solo, soloStep, move, takeOne, hv, twoNode_nbr0]
  rfl

theorem idleProg_never_finds (w : THInstance) (h : w.start ≠ w.treasure) :
    ¬ w.Found idleProg := by
  rintro ⟨r, hr⟩
  unfold THInstance.FoundAt at hr
  rw [solo_idle] at hr
  exact h hr

/-! ## Sanity S2: the tree `T` of Proposition 2.1, every degree infinite -/

/-- The tree `T` on `List ℕ`: the root is `[]`, its port `j ≥ 1` leads to `[j - 1]`; at a node
`c :: rest` the port `1` leads to the parent `rest` and the port `j ≥ 2` to the child
`(j - 2) :: c :: rest`.  Every node has infinite degree. -/
def tNbr : List ℕ → ℕ → List ℕ
  | [], j => [j - 1]
  | c :: rest, j => if j = 1 then rest else (j - 2) :: c :: rest

/-- The port at the far end of an edge of `T`. -/
def tBack : List ℕ → ℕ → ℕ
  | [], _ => 1
  | c :: rest, j => if j = 1 then (if rest = [] then c + 1 else c + 2) else 1

theorem tBack_pos (x : List ℕ) (p : ℕ) : 1 ≤ tBack x p := by
  cases x with
  | nil => simp [tBack]
  | cons c rest => simp only [tBack]; split_ifs <;> omega

theorem tNbr_tBack (x : List ℕ) {p : ℕ} (hp : 1 ≤ p) : tNbr (tNbr x p) (tBack x p) = x := by
  cases x with
  | nil => simp [tNbr, tBack]
  | cons c rest =>
    by_cases h1 : p = 1
    · subst h1
      cases rest with
      | nil => simp [tNbr, tBack]
      | cons d r => simp [tNbr, tBack]
    · simp [tNbr, tBack, h1]

theorem tBack_tBack (x : List ℕ) {p : ℕ} (hp : 1 ≤ p) : tBack (tNbr x p) (tBack x p) = p := by
  cases x with
  | nil => simp [tNbr, tBack]; omega
  | cons c rest =>
    by_cases h1 : p = 1
    · subst h1
      cases rest with
      | nil => simp [tNbr, tBack]
      | cons d r => simp [tNbr, tBack]
    · simp [tNbr, tBack, h1]; omega

theorem tNbr_ne (x : List ℕ) (p : ℕ) : tNbr x p ≠ x := by
  intro h
  have := congrArg List.length h
  cases x with
  | nil => simp [tNbr] at this
  | cons c rest =>
    simp only [tNbr] at this
    split_ifs at this <;> simp at this

theorem tNbr_inj (x : List ℕ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : tNbr x p = tNbr x q) :
    p = q := by
  cases x with
  | nil => simp [tNbr] at h; omega
  | cons c rest =>
    simp only [tNbr] at h
    have hl := congrArg List.length h
    split_ifs at h hl with h1 h2 h2
    all_goals simp only [List.length_cons] at hl
    all_goals first | omega | (simp at h; omega)

/-- The bijection of the nodes of `T` with `ℕ`. -/
def tEquiv : List ℕ ≃ ℕ := Denumerable.eqv (List ℕ)

def toT (x : List ℕ) : INode ⊤ := ⟨tEquiv x, ENat.natCast_lt_top _⟩
def ofT (v : INode ⊤) : List ℕ := tEquiv.symm v.val

@[simp] theorem ofT_toT (x : List ℕ) : ofT (toT x) = x := by simp [ofT, toT]
@[simp] theorem toT_ofT (v : INode ⊤) : toT (ofT v) = v := by
  apply Subtype.ext; simp [ofT, toT]

theorem portOk_top {p : ℕ} : PortOk ⊤ p ↔ 1 ≤ p := ⟨fun h => h.1, fun h => ⟨h, le_top⟩⟩

/-- **The tree `T`** of [Pattanayak2024Treasure] Proposition 2.1 (p.7): countably many nodes,
every node of infinite degree. -/
def tree : IPortGraph where
  card := ⊤
  deg _ := ⊤
  nbr v p := toT (tNbr (ofT v) p)
  back v p := tBack (ofT v) p
  back_ok := fun v p _ => portOk_top.2 (by simpa using tBack_pos (ofT v) p)
  nbr_back := fun v p hp => by
    simp only [ofT_toT, tNbr_tBack _ (portOk_top.1 hp), toT_ofT]
  back_back := fun v p hp => by
    simp only [ofT_toT, tBack_tBack _ (portOk_top.1 hp)]
  loopless := fun v p _ h => tNbr_ne (ofT v) p (by
    have := congrArg ofT h; simpa using this)
  nbr_inj := fun v p q hp hq h => tNbr_inj (ofT v) (portOk_top.1 hp) (portOk_top.1 hq) (by
    have := congrArg ofT h; simpa using this)

theorem tree_deg (v : tree.Node) : tree.deg v = ⊤ := rfl

theorem tree_walk_cons {x : List ℕ} {p : ℕ} {ps : List ℕ} {v : tree.Node} :
    tree.IsWalk (toT x) (p :: ps) v ↔ 1 ≤ p ∧ tree.IsWalk (toT (tNbr x p)) ps v := by
  show (PortOk ⊤ p ∧ _) ↔ _
  rw [portOk_top]
  simp only [tree, ofT_toT]

theorem tree_up (x : List ℕ) : tree.IsWalk (toT x) (List.replicate x.length 1) (toT []) := by
  induction x with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.length_cons, List.replicate_succ]
    exact tree_walk_cons.2 ⟨le_rfl, by simpa [tNbr] using ih⟩

theorem tree_down (x : List ℕ) : ∃ ps, tree.IsWalk (toT []) ps (toT x) := by
  induction x with
  | nil => exact ⟨[], rfl⟩
  | cons c rest ih =>
    obtain ⟨ps, hps⟩ := ih
    refine ⟨ps ++ [if rest = [] then c + 1 else c + 2], hps.append ?_⟩
    refine tree_walk_cons.2 ⟨by split_ifs <;> omega, ?_⟩
    show toT _ = toT _
    congr 1
    cases rest with
    | nil => simp [tNbr]
    | cons d r => simp [tNbr]

theorem tree_connected : tree.Connected := by
  intro u v
  obtain ⟨ps, hps⟩ := tree_down (ofT v)
  have hup := tree_up (ofT u)
  have e1 := toT_ofT u
  have e2 := toT_ofT v
  have := hup.append hps
  rw [e1, e2] at this
  exact ⟨_, this⟩

/-- A walk whose ports are all below `j` never enters the subtree of `[j - 1]` from outside. -/
theorem tree_avoid {j : ℕ} :
    ∀ (ps : List ℕ) (x : List ℕ) (v : tree.Node), tree.IsWalk (toT x) ps v →
      (∀ p ∈ ps, p < j) → x.getLast? ≠ some (j - 1) → v ≠ toT [j - 1]
  | [], x, v, h, _, hx => by
      have hv : toT x = v := h
      subst hv
      intro he
      have := congrArg ofT he
      simp only [ofT_toT] at this
      subst this
      simp at hx
  | p :: ps, x, v, h, hlt, hx => by
      obtain ⟨hp, h'⟩ := tree_walk_cons.1 h
      have hpj : p < j := hlt p (by simp)
      refine tree_avoid ps (tNbr x p) v h' (fun q hq => hlt q (by simp [hq])) ?_
      cases x with
      | nil => simp [tNbr]; omega
      | cons c rest =>
        by_cases h1 : p = 1
        · simp only [tNbr, h1, ite_true]
          cases rest with
          | nil => simp
          | cons d r => simpa [List.getLast?_cons_cons] using hx
        · simp only [tNbr, h1, ite_false]
          simpa [List.getLast?_cons_cons] using hx

/-- **S2** ([Pattanayak2024Treasure] proof of Proposition 2.1, p.7): in `T`, the child of the
root by the port `j ≥ 1` has weight `w(b, t_j) = 2 j`. -/
theorem tree_weight_child {j : ℕ} (hj : 1 ≤ j) : weight tree (toT []) (toT [j - 1]) = 2 * j := by
  have hw : tree.IsWalk (toT []) [j] (toT [j - 1]) := tree_walk_cons.2 ⟨hj, rfl⟩
  have hne : (toT [] : tree.Node) ≠ toT [j - 1] := by
    intro h; have := congrArg ofT h; simp at this
  apply le_antisymm
  · refine le_trans (weight_le hw) (le_of_eq ?_)
    simp [val, portMax]
  · refine le_weight ⟨_, hw⟩ fun ps hps => ?_
    apply two_mul_le_val_of_walk hj hne hps
    by_contra hlt
    exact tree_avoid ps [] _ hps (fun p hp => lt_of_le_of_lt (le_portMax hp) (not_le.mp hlt))
      (by simp) rfl

/-- `T` is a treasure-hunt instance (start at the root, treasure at the child by port `j`): the
instances of Proposition 2.1, with nodes of infinite degree. -/
def treeTH (j : ℕ) : THInstance := ⟨tree, tree_connected, toT [], toT [j - 1]⟩

theorem treeTH_weight {j : ℕ} (hj : 1 ≤ j) : (treeTH j).weightST = 2 * j :=
  tree_weight_child hj

/-- `T` with two agents at the root and at its child by port `1` is a rendezvous instance. -/
def treeRV : RVInstance where
  G := tree
  connected := tree_connected
  start := ![toT [], toT [0]]
  start_ne := by
    intro h; have := congrArg ofT h; simp at this
  label := ![1, 2]
  label_pos := by intro i; fin_cases i <;> simp
  label_ne := by simp
  wake := fun _ => 0

/-! ## Sanity S3: every finite instance of the graph-agents engine embeds (port `p ↦ p + 1`) -/

section Embed

variable {n D : ℕ}

def toF (v : INode (n : ℕ∞)) : Fin n := ⟨v.val, by exact_mod_cast v.prop⟩
def ofF (x : Fin n) : INode (n : ℕ∞) := ⟨x.val, by exact_mod_cast x.isLt⟩

@[simp] theorem toF_ofF (x : Fin n) : toF (ofF x) = x := rfl
@[simp] theorem ofF_toF (v : INode (n : ℕ∞)) : ofF (toF v) = v := rfl

/-- The far node of the port `p` (the engine's port `p - 1`). -/
def pgNbr (G : PortGraph (Fin n) D) (v : INode (n : ℕ∞)) (p : ℕ) : INode (n : ℕ∞) :=
  if h : 1 ≤ p ∧ p - 1 < D then ofF (G.nbr (toF v) ⟨p - 1, h.2⟩) else v

/-- The far port of the port `p` (the engine's reverse port, plus one). -/
def pgBack (G : PortGraph (Fin n) D) (v : INode (n : ℕ∞)) (p : ℕ) : ℕ :=
  if h : 1 ≤ p ∧ p - 1 < D then (G.rev (toF v) ⟨p - 1, h.2⟩).val + 1 else 0

theorem pgNbr_of (G : PortGraph (Fin n) D) (v : INode (n : ℕ∞)) (q : Fin D) :
    pgNbr G v (q.val + 1) = ofF (G.nbr (toF v) q) := by
  simp [pgNbr, q.isLt]

theorem pgBack_of (G : PortGraph (Fin n) D) (v : INode (n : ℕ∞)) (q : Fin D) :
    pgBack G v (q.val + 1) = (G.rev (toF v) q).val + 1 := by
  simp [pgBack, q.isLt]

theorem portOk_succ {k q : ℕ} : PortOk (k : ℕ∞) (q + 1) ↔ q < k := by
  constructor
  · rintro ⟨-, h⟩
    have : q + 1 ≤ k := by exact_mod_cast h
    omega
  · intro h
    exact ⟨by omega, by exact_mod_cast (show q + 1 ≤ k by omega)⟩

theorem portOk_cases (G : PortGraph (Fin n) D) (x : Fin n) {p : ℕ}
    (hp : PortOk (G.degree x : ℕ∞) p) : ∃ q : Fin D, p = q.val + 1 ∧ q.val < G.degree x := by
  obtain ⟨h1, h2⟩ := hp
  have h2' : p ≤ G.degree x := by exact_mod_cast h2
  have hD := G.degree_le x
  exact ⟨⟨p - 1, by omega⟩, by simp; omega, by simp; omega⟩

/-- **The embedding of a finite port graph** with no self-loop: the node `v` is the natural
`v`, the degree is the engine's, and the engine's port `q` is the port `q + 1`. -/
def ofPortGraph (G : PortGraph (Fin n) D)
    (hloop : ∀ v (q : Fin D), q.val < G.degree v → G.nbr v q ≠ v) : IPortGraph where
  card := n
  deg v := (G.degree (toF v) : ℕ∞)
  nbr := pgNbr G
  back := pgBack G
  back_ok := fun v p hp => by
    obtain ⟨q, rfl, hq⟩ := portOk_cases G _ hp
    rw [pgNbr_of, pgBack_of, toF_ofF, portOk_succ]
    exact G.rev_valid _ _ hq
  nbr_back := fun v p hp => by
    obtain ⟨q, rfl, hq⟩ := portOk_cases G _ hp
    rw [pgNbr_of, pgBack_of, pgNbr_of, toF_ofF, G.rev_spec _ _ hq, ofF_toF]
  back_back := fun v p hp => by
    obtain ⟨q, rfl, hq⟩ := portOk_cases G _ hp
    rw [pgNbr_of, pgBack_of, pgBack_of, toF_ofF]
    have hr := G.rev_valid _ _ hq
    have hspec := G.rev_spec _ _ hq
    have hs := G.rev_valid _ _ hr
    have hs2 := G.rev_spec _ _ hr
    rw [hspec] at hs hs2
    by_contra hne
    exact G.nbr_inj _ _ _ hs hq (fun e => hne (by rw [e])) hs2
  loopless := fun v p hp h => by
    obtain ⟨q, rfl, hq⟩ := portOk_cases G _ hp
    rw [pgNbr_of] at h
    exact hloop _ q hq (by have := congrArg toF h; simpa using this)
  nbr_inj := fun v p p' hp hp' h => by
    obtain ⟨q, rfl, hq⟩ := portOk_cases G _ hp
    obtain ⟨q', rfl, hq'⟩ := portOk_cases G _ hp'
    rw [pgNbr_of, pgNbr_of] at h
    have h' : G.nbr (toF v) q = G.nbr (toF v) q' := by
      have := congrArg toF h; simpa using this
    by_contra hne
    exact G.nbr_inj _ _ _ hq hq' (fun e => hne (by rw [e])) h'

/-- **S3**: the port graph of every instance of the graph-agents engine
(`GraphAgentInstance`, nodes `Fin n`, ports `0, …, degree - 1`) is a graph of this module, with
the port `p` renumbered `p + 1` and the same degrees (it has no self-loop: its underlying simple
graph has none). -/
def ofInstance (w : GraphAgentInstance) : IPortGraph :=
  ofPortGraph w.G (fun v q hq h => w.H.irrefl ((w.compat v v).2 ⟨q, hq, h⟩))

theorem ofInstance_deg (w : GraphAgentInstance) (x : Fin w.n) :
    (ofInstance w).deg (ofF x) = (w.G.degree x : ℕ∞) := rfl

theorem ofInstance_nbr (w : GraphAgentInstance) (x : Fin w.n) (q : Fin w.D) :
    (ofInstance w).nbr (ofF x) (q.val + 1) = ofF (w.G.nbr x q) := pgNbr_of _ _ _

theorem ofInstance_back (w : GraphAgentInstance) (x : Fin w.n) (q : Fin w.D) :
    (ofInstance w).back (ofF x) (q.val + 1) = (w.G.rev x q).val + 1 := pgBack_of _ _ _

/-- A connected finite instance embeds as a connected graph. -/
theorem ofInstance_connected (w : GraphAgentInstance) (hc : w.H.Connected) :
    (ofInstance w).Connected := by
  have key : ∀ {a b : Fin w.n} (P : w.H.Walk a b),
      ∃ ps, (ofInstance w).IsWalk (ofF a) ps (ofF b) := by
    intro a b P
    induction P with
    | nil => exact ⟨[], rfl⟩
    | cons hadj P ih =>
      obtain ⟨ps, hps⟩ := ih
      obtain ⟨q, hq, hn⟩ := (w.compat _ _).1 hadj
      refine ⟨(q.val + 1) :: ps, portOk_succ.2 hq, ?_⟩
      rw [ofInstance_nbr, hn]
      exact hps
  intro u v
  obtain ⟨P⟩ := hc.preconnected (toF u) (toF v)
  exact key P

end Embed

end MobilityMatters.Assemble.GraphAgents.InfiniteDegree
