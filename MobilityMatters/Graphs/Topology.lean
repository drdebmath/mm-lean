module

public import MobilityMatters.Graphs.Dynamics

@[expose] public section

/-!
# Graphs: topology

The *topology* of the survey is the shape of the network the robots (or agents)
move in: a **ring**, a **path**, a **grid**, a **torus**, a **tree**, a
**hypercube**, or an arbitrary connected graph.  This file fixes those shapes
once and for all.

Two things are needed.

* **Port-labelled graphs.**  The model of mobile agents on graphs has *anonymous
  nodes* whose incident edges carry *ports*: the edges incident to a node `v`
  carry distinct labels `1, …, deg(v)`, and the two endpoints of an edge label
  it independently.  A robot (or agent) standing at `v` sees `deg(v)` and, after
  arriving through an edge, the port through which it entered.  `PortLabelling`
  below is exactly this: a numbering of the neighbours of every node, together
  with the *reverse port*, the port at the other end of an edge that leads back.

* **The standard families and their distances.**  `cycleGraph` (the ring `C_n`),
  `pathGraph` (the path), `gridGraph` (the grid, from `Graphs.Dynamics`),
  `torusGraph` (the torus), `hypercube` (the hypercube `Q_j`, from
  `Graphs.Dynamics`), together with the graph distance `SimpleGraph.dist` and
  the diameter of the ring.

The results proved here are the "sanity" facts about these families: every
locally finite graph carries a port labelling; the ring `C_n` is 2-regular and
connected as soon as `n ≥ 3`; the distance between two nodes of the ring is the
length of the shorter of the two arcs between them, so the diameter of `C_n` is
`⌊n/2⌋`; the grid and the torus are connected as soon as they have a node in
each direction, and the torus is 4-regular as soon as both of its sides have
three nodes or more; the path is connected and bipartite; and the hypercube
`Q_j` has `2^j` nodes.

The *values* of the `topology` axis itself (`arbitrary`, `ring`, `tree`,
`grid`, `complete`, `hypercube`, `bipartite`) are defined once and for all in
`Graphs/Dynamics.lean`; this file supplies the shapes that realise them (and
carries the `-- atlas:` tags of those values), together with the distances.

**The torus is 4-regular.**  Every node of the torus with sides `m` and `n`,
`m, n ≥ 3`, has exactly four neighbours: its successor and its predecessor in
the ring `C_m`, and its successor and its predecessor in the ring `C_n`.  To
count them one needs the bridge between the modular successor of a node of a
ring and its `Fin` successor -- the bridge that `cycleGraph_adj_mod` sets up for
the ring -- and that bridge is `fin_succ_val` and `fin_pred_val` below.
-/

namespace MobilityMatters.Graphs

open SimpleGraph

variable {V : Type*}

/-! ## Cyclic arithmetic on `Fin n`

The successor and the predecessor of a node of a ring of `n` nodes are the two
neighbours of that node.  They are distinct as soon as the ring has three nodes
or more; these are the arithmetic facts behind that. -/

/-- On a ring of at least two nodes, the successor of a node is not the node
itself. -/
theorem mod_succ_ne_self {n : ℕ} (hn : 2 ≤ n) {a : ℕ} (ha : a < n) : (a + 1) % n ≠ a := by
  intro h
  rcases Nat.lt_or_ge (a + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    omega
  · have h2 : a + 1 = n := by omega
    rw [h2, Nat.mod_self] at h
    omega

/-- On a ring of at least three nodes, the successor and the predecessor of a node
are distinct: the two neighbours of a node are two different nodes. -/
theorem mod_succ_ne_pred {n : ℕ} (hn : 3 ≤ n) {a : ℕ} (ha : a < n) :
    (a + 1) % n ≠ (a + n - 1) % n := by
  intro h
  rcases Nat.lt_or_ge (a + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0] at h
      have hl : 0 + 1 = 1 := by omega
      have hr : (0 + n - 1) % n = n - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hl, hr] at h
      omega
    · have h2 : (a + n - 1) % n = a - 1 := by
        have heq : a + n - 1 = (a - 1) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2] at h
      omega
  · have h2 : a = n - 1 := by omega
    have hl : ((n - 1) + 1) % n = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hr : ((n - 1) + n - 1) % n = n - 2 := by
      have heq : n - 1 + n - 1 = (n - 2) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h2] at h
    rw [hl, hr] at h
    omega

/-- Reducing modulo `n` does not change the residue of a sum: for all `x, y`,
`((x % n) + y) % n = (x + y) % n`. -/
theorem mod_add_mod (n x y : ℕ) : ((x % n) + y) % n = (x + y) % n := by
  have h1 : ((x % n) + y) % n = (((x % n) % n) + (y % n)) % n := Nat.add_mod _ _ _
  have h2 : (x % n) % n = x % n := Nat.mod_mod _ _
  have h3 : (x + y) % n = ((x % n) + (y % n)) % n := Nat.add_mod _ _ _
  rw [h1, h2, h3]

/-- On a ring of at least two nodes, the number `((n - y) + x) mod n` is `1`
exactly when `y + 1` reduced modulo `n` is `x`: stepping backwards from `y` by
one node lands on `x`. -/
private theorem sub_mod_one {n x y : ℕ} (hn : 2 ≤ n) (hx : x + 1 ≤ n) (hy : y + 1 ≤ n) :
    ((n - y) + x) % n = 1 ↔ (y + 1) % n = x := by
  by_cases hxy : x + 1 ≤ y
  · have hle : n - y + x < n := by omega
    rw [Nat.mod_eq_of_lt hle]
    by_cases hyn : y + 1 = n
    · rw [hyn, Nat.mod_self]
      have hny : n - y = 1 := by omega
      omega
    · have hlt2 : y + 1 < n := by omega
      have hny : 2 ≤ n - y := by omega
      rw [Nat.mod_eq_of_lt hlt2]
      omega
  · have hyx : y ≤ x := by omega
    have heq : n - y + x = n + (x - y) := by omega
    rw [heq, Nat.add_mod, Nat.mod_self]
    simp only [Nat.zero_add, Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    by_cases hyn : y + 1 = n
    · rw [hyn, Nat.mod_self]
      have hxy' : x = y := by omega
      omega
    · have hlt2 : y + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt2]
      omega

/-- The number of a node of `Fin n`, increased by one, is still a number of a
ring of `n` nodes. -/
theorem fin_val_succ_le (n : ℕ) (a : Fin n) : a.val + 1 ≤ n := by
  have := a.isLt
  omega

/-- The value of the `Fin` successor of a node of a ring is the modular
successor of that node: `(a + 1).val = (a.val + 1) % n`.  This is the bridge
between the modular successor of `cycleGraph_adj_mod` and the `Fin` successor
`a + 1`; the two coincide, so a node of a ring and its `Fin` successor can be
used interchangeably. -/
theorem fin_succ_val {n : ℕ} (hn : 2 ≤ n) [NeZero n] (a : Fin n) :
    ((a + 1 : Fin n).val) = (a.val + 1) % n := by
  rw [Fin.val_add]
  have h1 : (1 : Fin n).val = 1 := by
    have h0 : (1 : Fin n) = Fin.ofNat n 1 := rfl
    rw [h0, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]

/-- The value of the `Fin` predecessor of a node of a ring is the modular
predecessor of that node: `(a - 1).val = (a.val + n - 1) % n`.  This is the
bridge between the modular predecessor and the `Fin` predecessor `a - 1`. -/
theorem fin_pred_val {n : ℕ} (hn : 2 ≤ n) [NeZero n] (a : Fin n) :
    ((a - 1 : Fin n).val) = (a.val + n - 1) % n := by
  rw [Fin.val_sub]
  have h1 : (1 : Fin n).val = 1 := by
    have h0 : (1 : Fin n) = Fin.ofNat n 1 := rfl
    rw [h0, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have h2 : (n - 1) + a.val = a.val + n - 1 := by omega
  rw [h2]

/-- On a ring of at least two nodes, the modular predecessor of a node is not
the node itself. -/
private theorem mod_pred_ne_self {n a : ℕ} (hn : 2 ≤ n) (ha : a < n) :
    (a + n - 1) % n ≠ a := by
  by_cases h0 : a = 0
  · subst h0
    have h1 : 0 + n - 1 = n - 1 := by omega
    rw [h1]
    have h2 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h2]
    omega
  · have h1 : a + n - 1 = (a - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Stepping backwards from `v` by one node lands on `u` exactly when the
modular predecessor of `u` is `v`: this is the ring counterpart of
`mod_succ_ne_self`, the fact that lets one recognise the predecessor of a node
from the successor relation. -/
private theorem mod_pred_eq {n u v : ℕ} (hu : u < n) (hv : v < n) :
    (v + 1) % n = u ↔ (u + n - 1) % n = v := by
  constructor
  · intro h
    by_cases hlt : v + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at h
      have h1 : u + n - 1 = (u - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have heq : v + 1 = n := by omega
      have h1 : u = 0 := by
        rw [heq, Nat.mod_self] at h
        omega
      subst h1
      have h2 : 0 + n - 1 = n - 1 := by omega
      rw [h2]
      have h3 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h3]
      omega
  · intro h
    by_cases h0 : u = 0
    · subst h0
      have h1 : 0 + n - 1 = n - 1 := by omega
      rw [h1] at h
      have h2 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2] at h
      have h3 : v + 1 = n := by omega
      rw [h3]
      exact Nat.mod_self n
    · have h1 : u + n - 1 = (u - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      have h2 : v + 1 = u := by omega
      rw [h2, Nat.mod_eq_of_lt (by omega)]

/-- On a ring of at least two nodes, the successor of a node is not the node
itself: the two neighbours of a node are two different nodes. -/
theorem fin_succ_ne_self {n : ℕ} (hn : 2 ≤ n) [NeZero n] (a : Fin n) :
    (a + 1 : Fin n) ≠ a := by
  intro h
  have hv : (a.val + 1) % n = a.val := by
    rw [← fin_succ_val hn a]
    exact congrArg Fin.val h
  exact mod_succ_ne_self hn a.isLt hv

/-- On a ring of at least two nodes, the predecessor of a node is not the node
itself. -/
theorem fin_pred_ne_self {n : ℕ} (hn : 2 ≤ n) [NeZero n] (a : Fin n) :
    (a - 1 : Fin n) ≠ a := by
  intro h
  have hv : (a.val + n - 1) % n = a.val := by
    rw [← fin_pred_val hn a]
    exact congrArg Fin.val h
  exact mod_pred_ne_self hn a.isLt hv

/-- On a ring of at least three nodes, the successor and the predecessor of a
node are distinct: the two neighbours of a node are two different nodes. -/
theorem fin_succ_ne_pred {n : ℕ} (hn : 3 ≤ n) [NeZero n] (a : Fin n) :
    (a + 1 : Fin n) ≠ a - 1 := by
  have hn2 : 2 ≤ n := by omega
  intro h
  have hv : (a.val + 1) % n = (a.val + n - 1) % n := by
    rw [← fin_succ_val hn2 a, ← fin_pred_val hn2 a]
    exact congrArg Fin.val h
  exact mod_succ_ne_pred hn a.isLt hv

/-! ## Port-labelled graphs

The model of mobile agents on graphs: the edges incident to a node `v` carry
distinct labels `1, …, deg(v)`, and the two endpoints of an edge label it
independently.  A robot at `v` therefore sees `deg(v)` ports and, after arriving
through an edge, the port through which it entered. -/

/-- A *port labelling* of a simple graph `G`: at each node `v` the `G.degree v`
edges incident with `v` are numbered by the ports `Fin (G.degree v)`.  The
numbering at the two ends of an edge is chosen independently, as in the survey's
model of a port-labelled graph. -/
structure PortLabelling (G : SimpleGraph V) [G.LocallyFinite] where
  /-- the neighbour of `v` reached through its port `i` -/
  neighbour : ∀ v : V, Fin (G.degree v) → V
  /-- the ports of `v` lead to pairwise distinct neighbours -/
  injective : ∀ v : V, Function.Injective (neighbour v)
  /-- every port of `v` leads to a neighbour of `v` -/
  adj : ∀ (v : V) (i : Fin (G.degree v)), G.Adj v (neighbour v i)
  /-- every neighbour of `v` is reached through one of its ports -/
  surjective : ∀ (v : V) (w : V), G.Adj v w → ∃ i : Fin (G.degree v), neighbour v i = w

variable {G : SimpleGraph V} [G.LocallyFinite]

/-- The port of `v` that leads to the neighbour `w`.  It is a number, not a
proof: it does not depend on the witness of the adjacency. -/
noncomputable def PortLabelling.port (P : PortLabelling G) (v : V) (w : V) (h : G.Adj v w) :
    Fin (G.degree v) :=
  (P.surjective v w h).choose

/-- The neighbour reached through the port of `v` towards `w` is `w` itself. -/
theorem PortLabelling.port_neighbour (P : PortLabelling G) (v : V) (w : V) (h : G.Adj v w) :
    P.neighbour v (P.port v w h) = w :=
  (P.surjective v w h).choose_spec

/-- The port number does not depend on the witness of the adjacency. -/
theorem PortLabelling.port_congr (P : PortLabelling G) (v : V) (w : V) (h₁ h₂ : G.Adj v w) :
    P.port v w h₁ = P.port v w h₂ := by
  have h3 : P.neighbour v (P.port v w h₁) = P.neighbour v (P.port v w h₂) := by
    rw [P.port_neighbour]
  exact P.injective v h3

/-- The neighbour reached through a port of `v` is adjacent to `v`. -/
theorem PortLabelling.adj_neighbour (P : PortLabelling G) (v : V) (i : Fin (G.degree v)) :
    G.Adj v (P.neighbour v i) := P.adj v i

/-- The *reverse port* of an edge `v — w`: the port of `w` that leads back to
`v`.  The two ends of an edge are numbered independently, so the reverse port is
a port of the *other* node. -/
noncomputable def PortLabelling.reverse (P : PortLabelling G) (v : V) (w : V) (h : G.Adj v w) :
    Fin (G.degree w) :=
  P.port w v h.symm

/-- The neighbour reached through the reverse port is the node one came from. -/
theorem PortLabelling.reverse_neighbour (P : PortLabelling G) (v : V) (w : V) (h : G.Adj v w) :
    P.neighbour w (P.reverse v w h) = v :=
  P.port_neighbour w v h.symm

/-- Traversing an edge and coming back returns to the original port: the reverse
of the reverse port is the port one started from. -/
theorem PortLabelling.reverse_reverse (P : PortLabelling G) (v : V) (i : Fin (G.degree v))
    (h : G.Adj (P.neighbour v i) v) : P.reverse (P.neighbour v i) v h = i := by
  have h3 : P.neighbour v (P.port v (P.neighbour v i) h.symm) = P.neighbour v i :=
    P.port_neighbour v (P.neighbour v i) h.symm
  exact P.injective v h3

/-- The port labelling built from an equivalence between the ports of every
node and its neighbours. -/
def PortLabelling.ofEquiv {G : SimpleGraph V} [G.LocallyFinite]
    (ports : ∀ v : V, Fin (G.degree v) ≃ ↥(G.neighborSet v)) : PortLabelling G :=
  { neighbour := fun v i => (ports v i).1
    injective := by
      intro v i j hij
      dsimp only at hij
      exact (ports v).injective (Subtype.ext hij)
    adj := by
      intro v i
      exact (ports v i).2
    surjective := by
      intro v w h
      obtain ⟨i, hi⟩ := (ports v).surjective ⟨w, (mem_neighborSet G v w).mpr h⟩
      exact ⟨i, congrArg Subtype.val hi⟩ }

-- atlas: mobile-agents-on-graphs/topology/arbitrary
/-- Every connected graph is a valid environment for the agents: this is the
`arbitrary` value of the topology axis, which assumes nothing about the shape of
the network. -/
theorem connected_isArbitraryTopology {G : SimpleGraph V} (h : G.Connected) :
    ArbitraryTopology G := h

-- atlas: mobile-agents-on-graphs/topology/complete
/-- The complete graph is connected: it is the shape that realises the `complete`
value of the topology axis. -/
theorem completeGraph_isConnected (n : ℕ) : (completeGraph (Fin (n + 1))).Connected := by
  refine ⟨?_⟩
  intro u v
  by_cases huv : (u : Fin (n + 1)) = v
  · subst huv
    exact ⟨.nil⟩
  · have hadj : (completeGraph (Fin (n + 1))).Adj u v := by
      rw [completeGraph_eq_top]
      exact (top_adj u v).mpr (fun h => huv h)
    exact ⟨.cons hadj .nil⟩

/-- **Every locally finite graph carries a port labelling.**  This is the
*arbitrary* port labelling of the survey's model: the ports of a node are an
arbitrary numbering of its neighbours, and the two ends of an edge are numbered
independently. -/
theorem PortLabelling.exists {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj] :
    Nonempty (PortLabelling G) := by
  classical
  have key : ∀ v : V, Fin (G.degree v) ≃ ↥(G.neighborSet v) := by
    intro v
    have hcard : Fintype.card ↥(G.neighborSet v) = G.degree v := card_neighborSet_eq_degree G v
    exact (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨PortLabelling.ofEquiv key⟩

/-! ## The ring `C_n`

The ring is the topology of the ring literature: Mathlib's `cycleGraph n`, on
the nodes `Fin n`.  A ring is *oriented* when all its nodes number their two
ports the same way round, so that the robots agree on a direction of travel; two
robots that start at the same node of an oriented ring and move in the same
direction keep their distance forever [Pelc2019Survey]. -/

/-- The ring `C_n` is 2-regular as soon as it has three nodes: every node has
exactly two neighbours, its successor and its predecessor. -/
theorem cycleGraph_isRegularOfDegree_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have hk' : n = k + 3 := by omega
  subst hk'
  intro v
  exact cycleGraph_degree_three_le

/-- The ring `C_n` is connected as soon as it has three nodes. -/
theorem cycleGraph_connected_of_three {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  have hk' : n = k + 1 := by omega
  subst hk'
  exact cycleGraph_connected

-- atlas: mobile-agents-on-graphs/topology/ring
/-- The ring `C_n` is a ring in the sense of the survey's `topology` axis: it is
connected and every node has degree two.  This is the shape that realises the
`ring` value of the topology axis. -/
theorem cycleGraph_isRing {n : ℕ} (hn : 3 ≤ n) : IsRing (cycleGraph n) :=
  ⟨cycleGraph_connected_of_three hn, cycleGraph_isRegularOfDegree_two hn⟩

/-- On the ring `C_{k+3}` the successor and the predecessor of a node are two
different nodes: the two ports of a node lead to two different neighbours. -/
theorem cycleGraph_succ_ne_pred {k : ℕ} (v : Fin (k + 3)) :
    (v + 1 : Fin (k + 3)) ≠ v - 1 := by
  have hne : (cycleGraph (k + 3)).neighborFinset v = {v - 1, v + 1} := by
    rw [cycleGraph_neighborFinset]
  have hcard : ((cycleGraph (k + 3)).neighborFinset v).card = 2 := by
    rw [card_neighborFinset_eq_degree]
    exact cycleGraph_degree_three_le
  intro h
  have h1 : ({v - 1, v + 1} : Finset (Fin (k + 3))) = {v - 1} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      rcases hw with hw | hw
      · exact hw
      · exact h ▸ hw
    · intro hw
      exact Or.inl hw
  rw [hne, h1, Finset.card_singleton] at hcard
  omega

/-- In the ring `C_n`, for `n ≥ 3`, two nodes are adjacent exactly when one of
them is the successor of the other: the adjacency is `(u + 1) mod n = v` or
`(v + 1) mod n = u`. -/
theorem cycleGraph_adj_mod {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ (u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val := by
  rw [cycleGraph_adj']
  constructor
  · intro h
    rcases h with h | h
    · right
      have hsub := congrArg Fin.val (Fin.sub_def u v)
      rw [hsub] at h
      exact (sub_mod_one (by omega) (fin_val_succ_le n u) (fin_val_succ_le n v)).mp h
    · left
      have hsub := congrArg Fin.val (Fin.sub_def v u)
      rw [hsub] at h
      exact (sub_mod_one (by omega) (fin_val_succ_le n v) (fin_val_succ_le n u)).mp h
  · intro h
    rcases h with h | h
    · right
      have hsub := congrArg Fin.val (Fin.sub_def v u)
      rw [hsub]
      exact (sub_mod_one (by omega) (fin_val_succ_le n v) (fin_val_succ_le n u)).mpr h
    · left
      have hsub := congrArg Fin.val (Fin.sub_def u v)
      rw [hsub]
      exact (sub_mod_one (by omega) (fin_val_succ_le n u) (fin_val_succ_le n v)).mpr h

/-- In the ring `C_n`, for `n ≥ 3`, two nodes are adjacent exactly when one of
them is the `Fin` successor of the other: the successor and the predecessor of a
node are its two neighbours.  This is the form of `cycleGraph_adj_mod` that
bridges the modular successor to the `Fin` successor `a + 1`. -/
theorem cycleGraph_adj_fin {n : ℕ} (hn : 3 ≤ n) [NeZero n] (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ (v = u + 1 ∨ v = u - 1) := by
  have hn2 : 2 ≤ n := by omega
  rw [cycleGraph_adj_mod hn]
  constructor
  · rintro (h | h)
    · left
      apply Fin.ext
      rw [fin_succ_val hn2]
      exact h.symm
    · right
      apply Fin.ext
      rw [fin_pred_val hn2]
      exact (mod_pred_eq u.isLt v.isLt).mp h |>.symm
  · rintro (h | h)
    · left
      rw [← fin_succ_val hn2]
      exact (congrArg Fin.val h).symm
    · right
      have hv : (u.val + n - 1) % n = v.val := by
        rw [← fin_pred_val hn2]
        exact (congrArg Fin.val h).symm
      exact (mod_pred_eq u.isLt v.isLt).mpr hv

/-- The ring `C_n` has no loop: a node is not adjacent to itself. -/
theorem cycleGraph_loopless {n : ℕ} (u : Fin n) : ¬(cycleGraph n).Adj u u := by
  rw [cycleGraph_adj']
  intro h
  have hval : (u - u).val = (n - u.val + u.val) % n := congrArg Fin.val (Fin.sub_def u u)
  rw [hval] at h
  have hn' : (n - u.val) + u.val = n := Nat.sub_add_cancel (by omega)
  rw [hn', Nat.mod_self] at h
  omega

/-- The successor of a node of the ring: the node one step clockwise. -/
def ringNext (n : ℕ) (a : Fin n) : Fin n :=
  ⟨(a.val + 1) % n, Nat.mod_lt _ a.pos⟩

/-- The predecessor of a node of the ring: the node one step counterclockwise. -/
def ringPrev (n : ℕ) (a : Fin n) : Fin n :=
  ⟨(a.val + n - 1) % n, Nat.mod_lt _ a.pos⟩

/-- The successor of a node of the ring is adjacent to it. -/
theorem cycleGraph_adj_ringNext {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    (cycleGraph n).Adj a (ringNext n a) := by
  rw [cycleGraph_adj_mod hn]
  exact Or.inl rfl

/-- The predecessor of a node of the ring is adjacent to it. -/
theorem cycleGraph_adj_ringPrev {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    (cycleGraph n).Adj a (ringPrev n a) := by
  rw [cycleGraph_adj_mod hn]
  right
  have hval : (ringPrev n a).val = (a.val + n - 1) % n := rfl
  rw [hval]
  have h1 : ((a.val + n - 1) % n + 1) % n = (a.val + n) % n := by
    rw [mod_add_mod]
    congr 1
    omega
  rw [h1, Nat.add_mod, Nat.mod_self]
  simp [Nat.mod_eq_of_lt a.isLt]

/-- The *oriented* port labelling of the ring `C_{k+3}`: the port `0` of a node
leads to its clockwise neighbour and the port `1` to its counterclockwise
neighbour.  All the nodes of the ring number their two ports the same way
round, which is exactly what it means for the ring to be *oriented*. -/
def cyclePortLabelling (k : ℕ) : PortLabelling (cycleGraph (k + 3)) :=
  { neighbour := fun v i => if i.val = 0 then v + 1 else v - 1
    injective := by
      intro v i j hij
      have hdeg : (cycleGraph (k + 3)).degree v = 2 := cycleGraph_degree_three_le
      dsimp only at hij
      by_cases hi : i.val = 0
      · by_cases hj : j.val = 0
        · exact Fin.ext (by omega)
        · have hjval : j.val = 1 := by omega
          rw [ite_eq_left hi, ite_eq_right hj] at hij
          exact (cycleGraph_succ_ne_pred v hij).elim
      · have hival : i.val = 1 := by omega
        by_cases hj : j.val = 0
        · rw [ite_eq_right hi, ite_eq_left hj] at hij
          exact (cycleGraph_succ_ne_pred v hij.symm).elim
        · exact Fin.ext (by omega)
    adj := by
      intro v i
      by_cases hi : i.val = 0
      · rw [ite_eq_left hi]
        rw [← mem_neighborSet, cycleGraph_neighborSet, Set.mem_insert_iff]
        exact Or.inr (by simp)
      · have hival : i.val = 1 := by
          have hdeg : (cycleGraph (k + 3)).degree v = 2 := cycleGraph_degree_three_le
          omega
        rw [ite_eq_right hi]
        rw [← mem_neighborSet, cycleGraph_neighborSet, Set.mem_insert_iff]
        exact Or.inl rfl
    surjective := by
      intro v w hvw
      rw [← mem_neighborSet, cycleGraph_neighborSet] at hvw
      rcases hvw with hvw | hvw
      · refine ⟨⟨1, by
          have hdeg : (cycleGraph (k + 3)).degree v = 2 := cycleGraph_degree_three_le
          omega⟩, ?_⟩
        rw [ite_eq_right (by simp)]
        exact hvw.symm
      · refine ⟨⟨0, by
          have hdeg : (cycleGraph (k + 3)).degree v = 2 := cycleGraph_degree_three_le
          omega⟩, ?_⟩
        rw [ite_eq_left (by simp)]
        exact hvw.symm }

/-- The port `0` of a node of the oriented ring leads to its clockwise
neighbour, and the port `1` to its counterclockwise neighbour. -/
theorem cyclePortLabelling_neighbour {k : ℕ} (v : Fin (k + 3))
    (i : Fin ((cycleGraph (k + 3)).degree v)) :
    (cyclePortLabelling k).neighbour v i = if i.val = 0 then v + 1 else v - 1 := rfl

/-! ## Distances on the ring

The distance between two nodes of the ring `C_n` is the length of the shorter of
the two arcs that join them; the diameter of the ring is therefore `⌊n/2⌋`. -/

/-- The node reached after `k` steps clockwise around the ring, starting at `a`. -/
def ringStep (n : ℕ) (a : Fin n) (k : ℕ) : Fin n :=
  ⟨(a.val + k) % n, Nat.mod_lt _ a.pos⟩

/-- The difference of the numbers of two nodes of the ring. -/
def nodeDiff {n : ℕ} (u v : Fin n) : ℕ :=
  if u.val ≤ v.val then v.val - u.val else u.val - v.val

/-- The distance along the ring between two nodes: the length of the shorter of
the two arcs that join them. -/
def cycleDist (n : ℕ) (u v : Fin n) : ℕ :=
  min (nodeDiff u v) (n - nodeDiff u v)

/-- The two arcs between two nodes of the ring have the lengths `d` and `n - d`,
where `d` is the difference of the numbers of the nodes. -/
theorem cycleDist_eq_min_sub {n : ℕ} (u v : Fin n) :
    cycleDist n u v = min (nodeDiff u v) (n - nodeDiff u v) := rfl

/-- Walking `k` steps clockwise around the ring from `a` reaches `ringStep`, at
distance at most `k`. -/
theorem cycleGraph_dist_ringStep {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (a : Fin n) :
    (cycleGraph n).dist a (ringStep n a k) ≤ k := by
  induction k generalizing a with
  | zero =>
    have h0 : ringStep n a 0 = a := by
      apply Fin.ext
      simp only [ringStep, Nat.add_zero]
      exact Nat.mod_eq_of_lt a.isLt
    rw [h0]
    simp
  | succ k ih =>
    have hstep : ringStep n a (k + 1) = ringNext n (ringStep n a k) := by
      apply Fin.ext
      simp only [ringStep, ringNext]
      rw [mod_add_mod]
      congr 1
    rw [hstep]
    have h1 : (cycleGraph n).dist a (ringStep n a k) ≤ k := ih a
    have h2 : (cycleGraph n).dist (ringStep n a k) (ringNext n (ringStep n a k)) = 1 :=
      dist_eq_one_iff_adj.mpr (cycleGraph_adj_ringNext hn _)
    have h3 := (cycleGraph_connected_of_three hn).dist_triangle (u := a) (v := ringStep n a k)
      (w := ringNext n (ringStep n a k))
    omega

/-- The distance between two nodes of the ring is at most the length of the
clockwise arc between them. -/
theorem cycleGraph_dist_le {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v ≤ (v.val + n - u.val) % n := by
  have h := cycleGraph_dist_ringStep hn ((v.val + n - u.val) % n) u
  have hstep : ringStep n u ((v.val + n - u.val) % n) = v := by
    apply Fin.ext
    simp only [ringStep]
    by_cases hle : u.val ≤ v.val
    · have hk : (v.val + n - u.val) % n = v.val - u.val := by
        rw [show v.val + n - u.val = n + (v.val - u.val) by omega, Nat.add_mod, Nat.mod_self,
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hk, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hk : (v.val + n - u.val) % n = n - (u.val - v.val) := by
        rw [show v.val + n - u.val = n - (u.val - v.val) by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hk, show u.val + (n - (u.val - v.val)) = n + v.val by omega, Nat.add_mod, Nat.mod_self,
        Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hstep] at h
  exact h

/-- The distance between two nodes of the ring is at most the length of the
counterclockwise arc between them. -/
theorem cycleGraph_dist_le_sym {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v ≤ (u.val + n - v.val) % n := by
  rw [dist_comm]
  exact cycleGraph_dist_le hn v u

/-- The height of a node of the ring: its distance from the node `0`, measured
along the shorter arc. -/
def ringHeight (n : ℕ) (a : Fin n) : ℕ := min a.val (n - a.val)

/-- Two neighbouring nodes of the ring have heights that differ by at most one:
the height is a step function along the ring. -/
theorem ringHeight_le {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (h : (cycleGraph n).Adj a b) :
    ringHeight n a ≤ ringHeight n b + 1 := by
  rw [cycleGraph_adj_mod hn] at h
  rcases h with h | h
  · by_cases h1 : a.val + 1 < n
    · have hb : b.val = a.val + 1 := by
        rw [Nat.mod_eq_of_lt h1] at h
        exact h.symm
      rw [ringHeight, ringHeight, hb]
      omega
    · have ha : a.val + 1 = n := by omega
      have hz : (a.val + 1) % n = 0 := by rw [ha, Nat.mod_self]
      have hb : b.val = 0 := by rw [hz] at h; exact h.symm
      have ha' : a.val = n - 1 := by omega
      rw [ringHeight, ringHeight, ha', hb]
      omega
  · by_cases h1 : b.val + 1 < n
    · have ha : a.val = b.val + 1 := by
        rw [Nat.mod_eq_of_lt h1] at h
        exact h.symm
      rw [ringHeight, ringHeight, ha]
      omega
    · have hb : b.val + 1 = n := by omega
      have hz : (b.val + 1) % n = 0 := by rw [hb, Nat.mod_self]
      have ha : a.val = 0 := by rw [hz] at h; exact h.symm
      have hb' : b.val = n - 1 := by omega
      rw [ringHeight, ringHeight, hb', ha]
      omega

/-- Two neighbouring nodes of the ring have heights that differ by at most one:
the height is a step function along the ring. -/
theorem ringHeight_adj {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (h : (cycleGraph n).Adj a b) :
    ringHeight n a ≤ ringHeight n b + 1 ∧ ringHeight n b ≤ ringHeight n a + 1 :=
  ⟨ringHeight_le hn h, ringHeight_le hn h.symm⟩

/-- A walk on the ring from `a` to `b` has at least the difference of the two
heights in length. -/
theorem ringHeight_walk {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (p : (cycleGraph n).Walk a b) :
    ringHeight n b ≤ ringHeight n a + p.length := by
  have key : ∀ (a b : Fin n) (p : (cycleGraph n).Walk a b),
      ringHeight n b ≤ ringHeight n a + p.length := by
    intro a b p
    induction p with
    | nil =>
      simp
    | cons h p ih =>
      have hl := ringHeight_adj hn h
      rw [Walk.length_cons]
      omega
  exact key a b p

/-- The distance from the node `0` of the ring to a node `v` is at least the
height of `v`: no walk around the ring is shorter. -/
theorem cycleGraph_dist_ge {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).dist 0 v ≥ ringHeight n v := by
  by_contra h
  push Not at h
  obtain ⟨p, hp⟩ := (cycleGraph_connected_of_three hn).exists_walk_length_eq_dist 0 v
  have hb := ringHeight_walk hn p
  have h0 : ringHeight n 0 = 0 := by simp [ringHeight]
  rw [h0] at hb
  omega

/-- The distance between the node `0` of the ring and the node `⌊n/2⌋` is
`⌊n/2⌋`: the two of them are opposite ends of a diameter. -/
theorem cycleGraph_dist_zero_half {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cycleGraph n).dist 0 ⟨n / 2, by omega⟩ = n / 2 := by
  have hv : (⟨n / 2, by omega⟩ : Fin n).val = n / 2 := rfl
  have h1 := cycleGraph_dist_ge hn ⟨n / 2, by omega⟩
  have h2 := cycleGraph_dist_le hn 0 ⟨n / 2, by omega⟩
  simp only [Fin.val_zero] at h2
  have h3 : ringHeight n ⟨n / 2, by omega⟩ = n / 2 := by
    simp only [ringHeight]
    omega
  rw [h3] at h1
  have h4 : n / 2 + n - 0 = n / 2 + n := by omega
  rw [h4] at h2
  have h5 : (n / 2 + n) % n = n / 2 := by
    rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h5] at h2
  omega

/-- The diameter of the ring `C_n` is `⌊n/2⌋`. -/
theorem cycleGraph_diam {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (cycleGraph n).diam = n / 2 := by
  have hconn : (cycleGraph n).Connected := cycleGraph_connected_of_three hn
  have hle : ∀ u v : Fin n, (cycleGraph n).dist u v ≤ n / 2 := by
    intro u v
    have h1 := cycleGraph_dist_le hn u v
    have h2 := cycleGraph_dist_le_sym hn u v
    by_cases hle : u.val ≤ v.val
    · have hf : (v.val + n - u.val) % n = v.val - u.val := by
        rw [show v.val + n - u.val = n + (v.val - u.val) by omega, Nat.add_mod, Nat.mod_self,
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hb : (u.val + n - v.val) % n ≤ n - (v.val - u.val) := by
        rw [show u.val + n - v.val = n - (v.val - u.val) by omega]
        exact Nat.mod_le _ _
      omega
    · have hf : (v.val + n - u.val) % n ≤ n - (u.val - v.val) := by
        rw [show v.val + n - u.val = n - (u.val - v.val) by omega]
        exact Nat.mod_le _ _
      have hb : (u.val + n - v.val) % n = u.val - v.val := by
        rw [show u.val + n - v.val = n + (u.val - v.val) by omega, Nat.add_mod, Nat.mod_self,
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      omega
  have hediam : (cycleGraph n).ediam ≤ ((n / 2 : ℕ) : ℕ∞) := by
    rw [ediam_le_iff]
    intro u v
    rw [← (hconn u v).coe_dist_eq_edist]
    simpa using hle u v
  have hediam_ne : (cycleGraph n).ediam ≠ ⊤ :=
    (connected_iff_ediam_ne_top (G := cycleGraph n)).mp hconn
  have h1 : (cycleGraph n).diam ≥ n / 2 := by
    have h := dist_le_diam hediam_ne (u := 0) (v := ⟨n / 2, by omega⟩)
    rw [cycleGraph_dist_zero_half hn] at h
    exact h
  have h2 : (cycleGraph n).diam ≤ n / 2 := by
    rw [diam]
    exact ENat.toNat_le_toNat hediam (by simp)
  omega

/-! ## The path, the grid, the tree and the hypercube

The remaining shapes of the survey: the **path** (the other shape of the `ring`
topology value), the **grid**, the **tree** and the **hypercube**.  The grid and
the hypercube come from `Graphs/Dynamics.lean`; what is proved here are the
sanity facts about them. -/

-- atlas: mobile-agents-on-graphs/topology/ring
/-- The path `P_n` of `n` nodes is connected: it is the other shape of the
survey's `ring` topology value ("a cycle `C_n` (every node of degree 2), or a
path when stated"). -/
theorem pathGraph_isConnected (n : ℕ) : (pathGraph (n + 1)).Connected := pathGraph_connected n

-- atlas: mobile-agents-on-graphs/topology/bipartite
/-- The path is bipartite: its nodes are coloured by the parity of their number.
This is the shape that realises the `bipartite` value of the topology axis. -/
theorem pathGraph_isBipartite (n : ℕ) : (pathGraph n).IsBipartite := by
  have C : (pathGraph n).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun u => decide (u.val % 2 = 0)) (by
      intro u v h
      simp only [pathGraph_adj] at h
      rcases h with h | h <;> simp only [decide_eq_decide, ne_eq] <;> omega)
  simpa using C.colorable

-- atlas: mobile-agents-on-graphs/topology/tree
/-- A tree is connected: the survey's `tree` topology value is a connected
graph.  This is the shape that realises the `tree` value of the topology axis. -/
theorem IsTreeTopology.connected {G : SimpleGraph V} (h : IsTreeTopology G) : G.Connected :=
  h.1

-- atlas: mobile-agents-on-graphs/topology/hypercube
/-- The hypercube `Q_j` has `2^j` nodes.  This is the shape that realises the
`hypercube` value of the topology axis. -/
theorem hypercube_card (j : ℕ) : Fintype.card (Fin j → Bool) = 2 ^ j := by
  simp [Fintype.card_pi]

/-- The value of a node of `Fin n`, decreased by one. -/
theorem fin_val_pred {n : ℕ} (a : Fin n) (h : 0 < a.val) :
    (⟨a.val - 1, by omega⟩ : Fin n).val = a.val - 1 := rfl

/-- If every node of a graph other than a root has a neighbour of smaller rank,
then every node reaches the root: the graph is connected. -/
theorem reachable_of_rank {G : SimpleGraph V} (r : V) (rank : V → ℕ)
    (h : ∀ x, x ≠ r → ∃ y, G.Adj x y ∧ rank y < rank x) :
    ∀ x, G.Reachable x r := by
  have key : ∀ (m : ℕ) (x : V), rank x ≤ m → G.Reachable x r := by
    intro m
    induction m with
    | zero =>
      intro x hx
      by_cases hxr : x = r
      · rw [hxr]
      · obtain ⟨y, hadj, hrank⟩ := h x hxr
        exfalso
        omega
    | succ m ih =>
      intro x hx
      by_cases hxr : x = r
      · rw [hxr]
      · obtain ⟨y, hadj, hrank⟩ := h x hxr
        have hlt : rank y < rank x := hrank
        have hy : rank y ≤ m := by omega
        exact hadj.reachable.trans (ih y hy)
  intro x
  exact key (rank x) x le_rfl

-- atlas: mobile-agents-on-graphs/topology/grid
/-- The grid with `a` rows and `b` columns is connected as soon as it has a node
in each direction: from every node one walks to the corner `(0, 0)`.  This is the
shape that realises the `grid` value of the topology axis. -/
theorem gridGraph_connected {a b : ℕ} [NeZero a] [NeZero b] :
    (gridGraph a b).Connected := by
  have key : ∀ x : Fin a × Fin b,
      (gridGraph a b).Reachable x (⟨(0 : ℕ), NeZero.pos _⟩, ⟨(0 : ℕ), NeZero.pos _⟩) := by
    intro x
    refine reachable_of_rank (r := (⟨(0 : ℕ), NeZero.pos _⟩, ⟨(0 : ℕ), NeZero.pos _⟩))
      (fun x => x.1.val + x.2.val) ?_ x
    intro x hxne
    have hx1 := x.1.isLt
    have hx2 := x.2.isLt
    by_cases h1 : x.1.val = 0
    · have h2 : 0 < x.2.val := by
        by_contra hcon
        push Not at hcon
        apply hxne
        apply Prod.ext
        · apply Fin.ext
          rw [h1]
        · apply Fin.ext
          have hz : x.2.val = 0 := Nat.eq_zero_of_le_zero hcon
          rw [hz]
      let y : Fin a × Fin b := (x.1, ⟨x.2.val - 1, by omega⟩)
      have hy1 : y.1.val = x.1.val := rfl
      have hy2 : y.2.val = x.2.val - 1 := rfl
      refine ⟨y, ?_, ?_⟩
      · simp only [gridGraph]
        exact Or.inl ⟨rfl, Or.inr (by rw [hy2]; omega)⟩
      · rw [hy1, hy2]
        omega
    · let y : Fin a × Fin b := (⟨x.1.val - 1, by omega⟩, x.2)
      have hy1 : y.1.val = x.1.val - 1 := rfl
      have hy2 : y.2.val = x.2.val := rfl
      refine ⟨y, ?_, ?_⟩
      · simp only [gridGraph]
        exact Or.inr ⟨rfl, Or.inr (by rw [hy1]; omega)⟩
      · rw [hy1, hy2]
        omega
  exact ⟨fun u v => (key u).trans (key v).symm⟩

/-! ## The torus

The torus is the grid with wrap-around edges: the nodes are the pairs
`(i, j)` of `Fin m × Fin n`, and two nodes are adjacent when they differ by one
step in one coordinate, the coordinates being taken modulo the side lengths --
that is, when they are neighbours in the ring `C_m` resp. `C_n`.  The sides are
at least three, so that the two directions are distinct. -/

/-- The torus with sides `m` and `n`. -/
def torusGraph (m n : ℕ) [NeZero m] [NeZero n] : SimpleGraph (Fin m × Fin n) where
  Adj x y :=
    (x.2.val = y.2.val ∧ (cycleGraph m).Adj x.1 y.1) ∨
    (x.1.val = y.1.val ∧ (cycleGraph n).Adj x.2 y.2)
  symm := ⟨fun x y h => by
    rcases h with h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h | h
    · exact cycleGraph_loopless x.1 h.2
    · exact cycleGraph_loopless x.2 h.2⟩

-- atlas: exploration-luminous/network/torus
/-- The torus with sides `m` and `n` is connected as soon as `m, n ≥ 3`: from
every node one walks to the corner `(0, 0)`.  This is the shape that realises the
`torus` value of the `network` axis of the luminous-exploration family. -/
theorem torusGraph_connected {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (torusGraph m n).Connected := by
  have key : ∀ x : Fin m × Fin n,
      (torusGraph m n).Reachable x (⟨(0 : ℕ), NeZero.pos _⟩, ⟨(0 : ℕ), NeZero.pos _⟩) := by
    intro x
    refine reachable_of_rank (r := (⟨(0 : ℕ), NeZero.pos _⟩, ⟨(0 : ℕ), NeZero.pos _⟩))
      (fun x => x.1.val + x.2.val) ?_ x
    intro x hxne
    have hx1 := x.1.isLt
    have hx2 := x.2.isLt
    by_cases h1 : x.1.val = 0
    · have h2 : 0 < x.2.val := by
        by_contra hcon
        push Not at hcon
        apply hxne
        apply Prod.ext
        · apply Fin.ext
          rw [h1]
        · apply Fin.ext
          have hz : x.2.val = 0 := Nat.eq_zero_of_le_zero hcon
          rw [hz]
      let y : Fin m × Fin n := (x.1, ⟨x.2.val - 1, by omega⟩)
      have hy1 : y.1.val = x.1.val := rfl
      have hy2 : y.2.val = x.2.val - 1 := rfl
      refine ⟨y, ?_, ?_⟩
      · rw [torusGraph]
        refine Or.inr ⟨by rw [hy1], ?_⟩
        rw [cycleGraph_adj_mod hn]
        exact Or.inr (by rw [hy2, Nat.mod_eq_of_lt (by omega)]; omega)
      · rw [hy1, hy2]
        omega
    · let y : Fin m × Fin n := (⟨x.1.val - 1, by omega⟩, x.2)
      have hy1 : y.1.val = x.1.val - 1 := rfl
      have hy2 : y.2.val = x.2.val := rfl
      refine ⟨y, ?_, ?_⟩
      · rw [torusGraph]
        refine Or.inl ⟨by rw [hy2], ?_⟩
        rw [cycleGraph_adj_mod hm]
        exact Or.inr (by rw [hy1, Nat.mod_eq_of_lt (by omega)]; omega)
      · rw [hy1, hy2]
        omega
  exact ⟨fun u v => (key u).trans (key v).symm⟩

/-- The adjacency of the torus is decidable. -/
instance torusGraph_decidableAdj (m n : ℕ) [NeZero m] [NeZero n] :
    DecidableRel (torusGraph m n).Adj := by
  unfold torusGraph
  infer_instance

/-- The torus is locally finite: it has finitely many nodes. -/
instance torusGraph_locallyFinite (m n : ℕ) [NeZero m] [NeZero n] :
    (torusGraph m n).LocallyFinite := fun _ => inferInstance

/-! ### The torus is 4-regular

A node of the torus `(i, j)` has four neighbours: the two neighbours of `i` in
the ring `C_m` and the two neighbours of `j` in the ring `C_n`, the two rings
being the two directions of the torus.  The two directions are distinct as soon
as both sides have three nodes or more, so the four neighbours are four
different nodes. -/

/-- In the torus, two nodes are adjacent exactly when they are neighbours in one
of the two rings: the modular successor of one coordinate is the coordinate of
the neighbour.  This is the analogue of `cycleGraph_adj_mod` for the torus. -/
theorem torusGraph_adj_mod {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x y : Fin m × Fin n) :
    (torusGraph m n).Adj x y ↔
      (x.2.val = y.2.val ∧ ((x.1.val + 1) % m = y.1.val ∨ (y.1.val + 1) % m = x.1.val)) ∨
      (x.1.val = y.1.val ∧ ((x.2.val + 1) % n = y.2.val ∨ (y.2.val + 1) % n = x.2.val)) := by
  rw [torusGraph]
  constructor
  · rintro h
    rcases h with ⟨hxy2, hadj⟩ | ⟨hxy1, hadj⟩
    · left
      exact ⟨hxy2, (cycleGraph_adj_mod hm x.1 y.1).mp hadj⟩
    · right
      exact ⟨hxy1, (cycleGraph_adj_mod hn x.2 y.2).mp hadj⟩
  · rintro h
    rcases h with ⟨hxy2, (h1 | h2)⟩ | ⟨hxy1, (h3 | h4)⟩
    · exact Or.inl ⟨hxy2, (cycleGraph_adj_mod hm x.1 y.1).mpr (Or.inl h1)⟩
    · exact Or.inl ⟨hxy2, (cycleGraph_adj_mod hm x.1 y.1).mpr (Or.inr h2)⟩
    · exact Or.inr ⟨hxy1, (cycleGraph_adj_mod hn x.2 y.2).mpr (Or.inl h3)⟩
    · exact Or.inr ⟨hxy1, (cycleGraph_adj_mod hn x.2 y.2).mpr (Or.inr h4)⟩

/-- In the torus, two nodes are adjacent exactly when they are the successor or
the predecessor in one of the two coordinates: the four neighbours of a node of
the torus are its two neighbours in the ring `C_m` and its two neighbours in the
ring `C_n`.  This is the form of `torusGraph_adj_mod` that bridges the modular
successor to the `Fin` successor `a + 1`. -/
theorem torusGraph_adj_fin {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x y : Fin m × Fin n) :
    (torusGraph m n).Adj x y ↔
      (x.2 = y.2 ∧ (y.1 = x.1 + 1 ∨ y.1 = x.1 - 1)) ∨
      (x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ y.2 = x.2 - 1)) := by
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  rw [torusGraph_adj_mod hm hn x y]
  constructor
  · rintro h
    rcases h with ⟨hxy2, (h1 | h2)⟩ | ⟨hxy1, (h3 | h4)⟩
    · left
      refine ⟨Fin.ext hxy2, ?_⟩
      left
      apply Fin.ext
      rw [fin_succ_val hm2]
      exact h1.symm
    · left
      refine ⟨Fin.ext hxy2, ?_⟩
      right
      apply Fin.ext
      rw [fin_pred_val hm2]
      exact (mod_pred_eq x.1.isLt y.1.isLt).mp h2 |>.symm
    · right
      refine ⟨Fin.ext hxy1, ?_⟩
      left
      apply Fin.ext
      rw [fin_succ_val hn2]
      exact h3.symm
    · right
      refine ⟨Fin.ext hxy1, ?_⟩
      right
      apply Fin.ext
      rw [fin_pred_val hn2]
      exact (mod_pred_eq x.2.isLt y.2.isLt).mp h4 |>.symm
  · rintro h
    rcases h with ⟨hxy2, (h1 | h2)⟩ | ⟨hxy1, (h3 | h4)⟩
    · left
      refine ⟨congrArg Fin.val hxy2, ?_⟩
      left
      rw [← fin_succ_val hm2]
      exact (congrArg Fin.val h1).symm
    · left
      refine ⟨congrArg Fin.val hxy2, ?_⟩
      right
      have hv : (x.1.val + m - 1) % m = y.1.val := by
        rw [← fin_pred_val hm2]
        exact (congrArg Fin.val h2).symm
      exact (mod_pred_eq x.1.isLt y.1.isLt).mpr hv
    · right
      refine ⟨congrArg Fin.val hxy1, ?_⟩
      left
      rw [← fin_succ_val hn2]
      exact (congrArg Fin.val h3).symm
    · right
      refine ⟨congrArg Fin.val hxy1, ?_⟩
      right
      have hv : (x.2.val + n - 1) % n = y.2.val := by
        rw [← fin_pred_val hn2]
        exact (congrArg Fin.val h4).symm
      exact (mod_pred_eq x.2.isLt y.2.isLt).mpr hv

/-- The neighbours of a node of the torus are its four neighbours: the successor
and the predecessor in each of the two coordinates. -/
theorem torusGraph_neighborFinset {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : Fin m × Fin n) :
    (torusGraph m n).neighborFinset x =
      {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)} := by
  ext y
  rw [mem_neighborFinset]
  rw [torusGraph_adj_fin hm hn x y]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro h
    rcases h with ⟨hxy2, (h1 | h2)⟩ | ⟨hxy1, (h3 | h4)⟩
    · refine Or.inl ?_
      exact Prod.ext h1 hxy2.symm
    · refine Or.inr (Or.inl ?_)
      exact Prod.ext h2 hxy2.symm
    · refine Or.inr (Or.inr (Or.inl ?_))
      exact Prod.ext hxy1.symm h3
    · refine Or.inr (Or.inr (Or.inr ?_))
      exact Prod.ext hxy1.symm h4
  · intro h
    rcases h with h | h | h | h
    · left
      refine ⟨(congrArg Prod.snd h).symm, Or.inl (congrArg Prod.fst h)⟩
    · left
      refine ⟨(congrArg Prod.snd h).symm, Or.inr (congrArg Prod.fst h)⟩
    · right
      refine ⟨(congrArg Prod.fst h).symm, Or.inl (congrArg Prod.snd h)⟩
    · right
      refine ⟨(congrArg Prod.fst h).symm, Or.inr (congrArg Prod.snd h)⟩

/-- A finset of four pairwise distinct elements has four elements. -/
private lemma card_four {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  have ha : a ∉ ({b, c, d} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hac, had⟩
  have hb : b ∉ ({c, d} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hbc, hbd⟩
  have hc : c ∉ ({d} : Finset α) := by
    simp only [Finset.mem_singleton]
    exact hcd
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc, Finset.card_singleton]

/-- Every node of the torus with sides `m` and `n`, `m, n ≥ 3`, has degree four:
the torus is 4-regular, the two rings `C_m` and `C_n` being its two
directions. -/
theorem torusGraph_isRegularOfDegree_four {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    (hn : 3 ≤ n) : (torusGraph m n).IsRegularOfDegree 4 := by
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  intro x
  have h12 : (x.1 + 1, x.2) ≠ (x.1 - 1, x.2) := by
    intro h
    exact fin_succ_ne_pred hm x.1 (congrArg Prod.fst h)
  have h13 : (x.1 + 1, x.2) ≠ (x.1, x.2 + 1) := by
    intro h
    exact fin_succ_ne_self hm2 x.1 (congrArg Prod.fst h)
  have h14 : (x.1 + 1, x.2) ≠ (x.1, x.2 - 1) := by
    intro h
    exact fin_succ_ne_self hm2 x.1 (congrArg Prod.fst h)
  have h23 : (x.1 - 1, x.2) ≠ (x.1, x.2 + 1) := by
    intro h
    exact fin_pred_ne_self hm2 x.1 (congrArg Prod.fst h)
  have h24 : (x.1 - 1, x.2) ≠ (x.1, x.2 - 1) := by
    intro h
    exact fin_pred_ne_self hm2 x.1 (congrArg Prod.fst h)
  have h34 : (x.1, x.2 + 1) ≠ (x.1, x.2 - 1) := by
    intro h
    exact fin_succ_ne_pred hn x.2 (congrArg Prod.snd h)
  have hdeg : (torusGraph m n).degree x = ((torusGraph m n).neighborFinset x).card := rfl
  rw [hdeg, torusGraph_neighborFinset hm hn x]
  exact card_four h12 h13 h14 h23 h24 h34

/-- The degree of a node of the torus with sides `m` and `n`, `m, n ≥ 3`, is four:
the torus is 4-regular. -/
theorem torusGraph_degree_four {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : Fin m × Fin n) : (torusGraph m n).degree x = 4 :=
  (torusGraph_isRegularOfDegree_four hm hn) x

/-! ## The distances of the grid and of the torus

The φ-hop view of `Graphs/Robots.lean` needs a **distance** on the graph the
robots walk on.  Two are given here.

* The **distance of a grid** is the *Manhattan distance*: the sum of the
  differences of the numbers of the two coordinates.
* The **distance of a torus** is the sum of the two ring distances, the ring
  distance being the length of the shorter of the two arcs that join two nodes
  (`cycleDist`).

What is proved here are the facts a distance has to have for the model of
`Graphs/Robots.lean` -- it is zero on the diagonal, it is symmetric, and two
adjacent nodes are at distance one -- together with the *arc* formula of the
ring: the difference of the numbers of two nodes is one, or the length of the
other arc, when the two nodes are neighbours. -/

/-- The **difference of the numbers of two nodes** is zero when the two nodes
are the same node. -/
theorem nodeDiff_self {n : ℕ} (u : Fin n) : nodeDiff u u = 0 := by
  simp [nodeDiff]

/-- The **difference of the numbers of two nodes** does not depend on the order
of the two nodes: it is the distance between them on the number line. -/
theorem nodeDiff_comm {n : ℕ} (u v : Fin n) : nodeDiff u v = nodeDiff v u := by
  by_cases h : u.val ≤ v.val
  · by_cases h' : v.val ≤ u.val
    · have heq : u.val = v.val := by omega
      simp [nodeDiff, heq]
    · simp [nodeDiff, h, h']
  · have h' : v.val ≤ u.val := by omega
    simp [nodeDiff, h, h']

/-- The difference of the numbers of two nodes, the first of which is not larger
than the second. -/
theorem nodeDiff_of_le {n : ℕ} {u v : Fin n} (h : u.val ≤ v.val) :
    nodeDiff u v = v.val - u.val := by
  simp only [nodeDiff]
  split <;> rename_i h'
  · rfl
  · exact absurd h h'

/-- The difference of the numbers of two nodes, the first of which is larger
than the second. -/
theorem nodeDiff_of_not_le {n : ℕ} {u v : Fin n} (h : ¬ u.val ≤ v.val) :
    nodeDiff u v = u.val - v.val := by
  simp only [nodeDiff]
  split <;> rename_i h'
  · exact absurd h' h
  · rfl

/-- Two nodes whose numbers differ by one are at **difference one**. -/
theorem nodeDiff_eq_one {n : ℕ} {u v : Fin n} (h : u.val + 1 = v.val ∨ v.val + 1 = u.val) :
    nodeDiff u v = 1 := by
  rcases h with h | h
  · rw [nodeDiff_of_le (by omega)]
    omega
  · rw [nodeDiff_of_not_le (by omega)]
    omega

/-- The **distance on a grid**: the *Manhattan distance*, the sum of the
differences of the numbers of the two coordinates.  Two nodes of a grid that are
one step apart are at distance one. -/
def gridDist {a b : ℕ} (x y : Fin a × Fin b) : ℕ :=
  nodeDiff x.1 y.1 + nodeDiff x.2 y.2

/-- The distance on a grid is zero on the diagonal. -/
theorem gridDist_self {a b : ℕ} (x : Fin a × Fin b) : gridDist x x = 0 := by
  simp [gridDist, nodeDiff_self]

/-- The distance on a grid is symmetric. -/
theorem gridDist_comm {a b : ℕ} (x y : Fin a × Fin b) : gridDist x y = gridDist y x := by
  simp [gridDist, nodeDiff_comm]

/-- In a grid, two nodes are adjacent exactly when they agree in one coordinate
and their numbers differ by one in the other.  This is the form of the
adjacency of the grid that the symmetries of the grid are proved with. -/
theorem gridGraph_adj_iff {a b : ℕ} {x y : Fin a × Fin b} :
    (gridGraph a b).Adj x y ↔
      (x.1.val = y.1.val ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
      (x.2.val = y.2.val ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val)) := by
  simp only [gridGraph]

/-- Two adjacent nodes of a grid are at distance one. -/
theorem gridDist_adj {a b : ℕ} {x y : Fin a × Fin b} (h : (gridGraph a b).Adj x y) :
    gridDist x y = 1 := by
  rw [gridGraph_adj_iff] at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have hz : nodeDiff x.1 y.1 = 0 := by
      rw [nodeDiff_of_le (by omega)]
      omega
    have ho : nodeDiff x.2 y.2 = 1 := nodeDiff_eq_one (Or.inl h2)
    rw [gridDist, hz, ho]
  · have hz : nodeDiff x.1 y.1 = 0 := by
      rw [nodeDiff_of_le (by omega)]
      omega
    have ho : nodeDiff x.2 y.2 = 1 := nodeDiff_eq_one (Or.inr h2)
    rw [gridDist, hz, ho]
  · have hz : nodeDiff x.2 y.2 = 0 := by
      rw [nodeDiff_of_le (by omega)]
      omega
    have ho : nodeDiff x.1 y.1 = 1 := nodeDiff_eq_one (Or.inl h2)
    rw [gridDist, hz, ho]
  · have hz : nodeDiff x.2 y.2 = 0 := by
      rw [nodeDiff_of_le (by omega)]
      omega
    have ho : nodeDiff x.1 y.1 = 1 := nodeDiff_eq_one (Or.inr h2)
    rw [gridDist, hz, ho]

/-- The adjacency of the grid is decidable: two nodes are adjacent when they
agree in one coordinate and their numbers differ by one in the other. -/
instance gridGraph_decidableAdj (a b : ℕ) : DecidableRel (gridGraph a b).Adj := by
  unfold gridGraph
  infer_instance

/-! ### The reversal of a path -/

/-- The **reversal** of a path of `n` nodes: the map that takes the node `i` to
the node `n - 1 - i`.  It reverses the path, and with it the two axes of a
grid. -/
def pathRev (n : ℕ) (i : Fin n) : Fin n := ⟨n - 1 - i.val, by omega⟩

/-- The number of the reversed node. -/
theorem pathRev_apply (n : ℕ) (i : Fin n) : (pathRev n i).val = n - 1 - i.val := rfl

/-- The reversal of a path is an involution: reversing twice gives the path
back. -/
theorem pathRev_involutive (n : ℕ) (i : Fin n) : pathRev n (pathRev n i) = i := by
  apply Fin.ext
  simp only [pathRev_apply]
  omega

/-- The reversal of a path is injective. -/
theorem pathRev_eq_iff {n : ℕ} {i j : Fin n} : pathRev n i = pathRev n j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    have h' := congrArg Fin.val h
    simp only [pathRev_apply] at h'
    omega
  · intro h
    subst h
    rfl

/-- **The reversal of a path exchanges the two directions**: a step forwards
becomes a step backwards, and a step backwards becomes a step forwards. -/
theorem pathRev_step {n : ℕ} {i j : Fin n} :
    (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔
      ((pathRev n i).val + 1 = (pathRev n j).val ∨ (pathRev n j).val + 1 = (pathRev n i).val) := by
  constructor
  · rintro (h | h)
    · right
      simp only [pathRev_apply]
      omega
    · left
      simp only [pathRev_apply]
      omega
  · rintro (h | h)
    · right
      simp only [pathRev_apply] at h
      omega
    · left
      simp only [pathRev_apply] at h
      omega

/-- **A symmetry of the grid that acts on the two axes separately.**  If `f` and
`g` preserve the steps of the first and of the second axis, and `f` is
injective, then the map `(x, y) ↦ (f x, g y)` is a symmetry of the grid: it
preserves adjacency. -/
theorem gridGraph_adj_map {a b : ℕ} (f : Fin a → Fin a) (g : Fin b → Fin b)
    (hfeq : ∀ u v : Fin a, f u = f v ↔ u = v)
    (hgeq : ∀ u v : Fin b, g u = g v ↔ u = v)
    (hfstep : ∀ u v : Fin a, (u.val + 1 = v.val ∨ v.val + 1 = u.val) ↔
      ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val))
    (hgstep : ∀ u v : Fin b, (u.val + 1 = v.val ∨ v.val + 1 = u.val) ↔
      ((g u).val + 1 = (g v).val ∨ (g v).val + 1 = (g u).val)) :
    ∀ x y : Fin a × Fin b,
      (gridGraph a b).Adj x y ↔ (gridGraph a b).Adj (f x.1, g x.2) (f y.1, g y.2) := by
  intro x y
  rw [gridGraph_adj_iff, gridGraph_adj_iff]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · refine Or.inl ⟨congrArg Fin.val ((hfeq x.1 y.1).mpr (Fin.ext_iff.mpr h1)), ?_⟩
      exact (hgstep x.2 y.2).mp (Or.inl h2)
    · refine Or.inl ⟨congrArg Fin.val ((hfeq x.1 y.1).mpr (Fin.ext_iff.mpr h1)), ?_⟩
      exact (hgstep x.2 y.2).mp (Or.inr h2)
    · refine Or.inr ⟨congrArg Fin.val ((hgeq x.2 y.2).mpr (Fin.ext_iff.mpr h1)), ?_⟩
      exact (hfstep x.1 y.1).mp (Or.inl h2)
    · refine Or.inr ⟨congrArg Fin.val ((hgeq x.2 y.2).mpr (Fin.ext_iff.mpr h1)), ?_⟩
      exact (hfstep x.1 y.1).mp (Or.inr h2)
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · refine Or.inl ⟨congrArg Fin.val ((hfeq x.1 y.1).mp (Fin.ext_iff.mpr h1)), ?_⟩
      exact (hgstep x.2 y.2).mpr (Or.inl h2)
    · refine Or.inl ⟨congrArg Fin.val ((hfeq x.1 y.1).mp (Fin.ext_iff.mpr h1)), ?_⟩
      exact (hgstep x.2 y.2).mpr (Or.inr h2)
    · refine Or.inr ⟨congrArg Fin.val ((hgeq x.2 y.2).mp (Fin.ext_iff.mpr h1)), ?_⟩
      exact (hfstep x.1 y.1).mpr (Or.inl h2)
    · refine Or.inr ⟨congrArg Fin.val ((hgeq x.2 y.2).mp (Fin.ext_iff.mpr h1)), ?_⟩
      exact (hfstep x.1 y.1).mpr (Or.inr h2)

/-! ### The distance of the torus -/

/-- The **distance on a ring** is zero on the diagonal. -/
theorem cycleDist_self {n : ℕ} (u : Fin n) : cycleDist n u u = 0 := by
  rw [cycleDist_eq_min_sub, nodeDiff_self]
  simp

/-- The **distance on a ring** is symmetric. -/
theorem cycleDist_comm {n : ℕ} (u v : Fin n) : cycleDist n u v = cycleDist n v u := by
  have h1 : nodeDiff u v = nodeDiff v u := nodeDiff_comm u v
  rw [cycleDist_eq_min_sub, cycleDist_eq_min_sub, h1, min_comm]

/-- The **distance on a ring** is zero between two nodes that are the same
node. -/
theorem cycleDist_eq_zero_of_eq {n : ℕ} {u v : Fin n} (h : u = v) : cycleDist n u v = 0 := by
  subst h
  exact cycleDist_self u

/-- When `n ≤ x < 2 * n`, the remainder of `x` modulo `n` is `x - n`. -/
theorem mod_eq_sub_of_two_mul {n x : ℕ} (h1 : n ≤ x) (h2 : x < 2 * n) : x % n = x - n := by
  have hx : x = n + (x - n) := by omega
  have hlt : x - n < n := by omega
  conv => lhs; rw [hx]
  rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]

/-- The difference of the numbers of two neighbouring nodes of a ring is one,
or the length of the other arc: the two arcs between them have lengths one and
`n - 1`. -/
theorem nodeDiff_sub_eq_one {n : ℕ} {u v : Fin n} (h : (u - v).val = 1) :
    nodeDiff u v = 1 ∨ nodeDiff u v = n - 1 := by
  have hval : (u - v).val = (n - v.val + u.val) % n := congrArg Fin.val (Fin.sub_def u v)
  rw [hval] at h
  have hx1 : 1 ≤ n - v.val + u.val := by omega
  have hx2 : n - v.val + u.val < 2 * n := by omega
  by_cases hlt : n - v.val + u.val < n
  · have hmod : (n - v.val + u.val) % n = n - v.val + u.val := Nat.mod_eq_of_lt hlt
    rw [hmod] at h
    right
    rw [nodeDiff_of_le (by omega)]
    omega
  · have hmod : (n - v.val + u.val) % n = n - v.val + u.val - n :=
      mod_eq_sub_of_two_mul (by omega) hx2
    rw [hmod] at h
    left
    rw [nodeDiff_of_not_le (by omega)]
    omega

/-- Two neighbouring nodes of a ring are at distance one. -/
theorem cycleDist_adj {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} (h : (cycleGraph n).Adj u v) :
    cycleDist n u v = 1 := by
  have h' : nodeDiff u v = 1 ∨ nodeDiff u v = n - 1 := by
    rcases (SimpleGraph.cycleGraph_adj').mp h with h | h
    · exact nodeDiff_sub_eq_one h
    · rcases nodeDiff_sub_eq_one (n := n) (u := v) (v := u) h with h1 | h1
      · exact Or.inl (by rw [nodeDiff_comm, h1])
      · exact Or.inr (by rw [nodeDiff_comm, h1])
  rw [cycleDist_eq_min_sub]
  rcases h' with h' | h'
  · rw [h', Nat.min_eq_left (by omega)]
  · rw [h', Nat.min_eq_right (by omega)]
    omega

/-- The **distance on a torus**: the sum of the two ring distances, that is, the
number of steps of the shortest way round the torus. -/
def torusDist {m n : ℕ} (x y : Fin m × Fin n) : ℕ :=
  cycleDist m x.1 y.1 + cycleDist n x.2 y.2

/-- The distance on a torus is zero on the diagonal. -/
theorem torusDist_self {m n : ℕ} (x : Fin m × Fin n) : torusDist x x = 0 := by
  simp [torusDist, cycleDist_self]

/-- The distance on a torus is symmetric. -/
theorem torusDist_comm {m n : ℕ} (x y : Fin m × Fin n) : torusDist x y = torusDist y x := by
  have h1 : cycleDist m x.1 y.1 = cycleDist m y.1 x.1 := cycleDist_comm x.1 y.1
  have h2 : cycleDist n x.2 y.2 = cycleDist n y.2 x.2 := cycleDist_comm x.2 y.2
  rw [torusDist, torusDist, h1, h2, add_comm]

/-- Two adjacent nodes of a torus are at distance one. -/
theorem torusDist_adj {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    {x y : Fin m × Fin n} (h : (torusGraph m n).Adj x y) : torusDist x y = 1 := by
  rw [torusGraph] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd1 : cycleDist m x.1 y.1 = 1 := cycleDist_adj hm h2
    have hd2 : cycleDist n x.2 y.2 = 0 := cycleDist_eq_zero_of_eq (Fin.ext h1)
    rw [torusDist, hd1, hd2]
  · have hd1 : cycleDist m x.1 y.1 = 0 := cycleDist_eq_zero_of_eq (Fin.ext h1)
    have hd2 : cycleDist n x.2 y.2 = 1 := cycleDist_adj hn h2
    rw [torusDist, hd1, hd2]

end MobilityMatters.Graphs
