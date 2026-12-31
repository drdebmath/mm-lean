module

public import MobilityMatters.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Mobile agents on graphs: the graph

Axes `dynamics`, `direction`, `topology`, and the problem-specific `graph-size` and
`network` axes.
-/

namespace MobilityMatters.Graphs

open AtlasAxis

/-! ## Graph dynamics -/

/-- A temporal graph on a fixed node set `V`: one snapshot `G t` per time `t`. -/
def TemporalGraph (V : Type*) := ℕ → SimpleGraph V

variable {V : Type*}

/-- A journey from `u` to `v` starting at time `t`: a walk `p 0 = u, …, p m = v` whose
`i`-th edge is present at time `τ i`, with `t ≤ τ 0 ≤ τ 1 ≤ …` (non-decreasing times, as
in the atlas). -/
def Journey (G : TemporalGraph V) (t : ℕ) (u v : V) : Prop :=
  ∃ (m : ℕ) (p : ℕ → V) (τ : ℕ → ℕ), p 0 = u ∧ p m = v ∧
    (∀ i < m, t ≤ τ i ∧ (G (τ i)).Adj (p i) (p (i + 1))) ∧
    (∀ i, i + 1 < m → τ i ≤ τ (i + 1))

/-- A *strict* journey takes at most one edge per time step (`τ` strictly increasing):
the journeys an agent that moves one edge per round can follow. -/
def StrictJourney (G : TemporalGraph V) (t : ℕ) (u v : V) : Prop :=
  ∃ (m : ℕ) (p : ℕ → V) (τ : ℕ → ℕ), p 0 = u ∧ p m = v ∧
    (∀ i < m, t ≤ τ i ∧ (G (τ i)).Adj (p i) (p (i + 1))) ∧
    (∀ i, i + 1 < m → τ i < τ (i + 1))

theorem StrictJourney.journey {G : TemporalGraph V} {t : ℕ} {u v : V}
    (h : StrictJourney G t u v) : Journey G t u v := by
  obtain ⟨m, p, τ, h0, hm, hadj, hmono⟩ := h
  exact ⟨m, p, τ, h0, hm, hadj, fun i hi => (hmono i hi).le⟩

-- atlas: mobile-agents-on-graphs/dynamics/temporal
/-- **Temporally connected**: from every node, at every time, there is a journey to
every node. No snapshot need be connected. -/
def TemporallyConnected (G : TemporalGraph V) : Prop :=
  ∀ u v t, Journey G t u v

/-- `T`-interval connectivity: for every `t` the edges present throughout
`[t, t+T-1]` form a connected graph. -/
def IntervalConnected (T : ℕ) (G : TemporalGraph V) : Prop :=
  ∀ t, (⨅ i : Fin T, G (t + i)).Connected

-- atlas: mobile-agents-on-graphs/dynamics/1-interval
/-- **1-interval connected**: every snapshot is connected. -/
def OneIntervalConnected (G : TemporalGraph V) : Prop :=
  ∀ t, (G t).Connected

theorem intervalConnected_one_iff (G : TemporalGraph V) :
    IntervalConnected 1 G ↔ OneIntervalConnected G := by
  unfold IntervalConnected OneIntervalConnected
  have : ∀ t, (⨅ i : Fin 1, G (t + i)) = G t := fun t => by
    rw [iInf_unique]; simp
  simp only [this]

-- atlas: mobile-agents-on-graphs/dynamics/static
/-- **Static**: the edge set never changes. (Connectivity comes from the topology
axis, whose weakest value is "any connected graph".) -/
def Static (G : TemporalGraph V) : Prop :=
  ∀ t, G t = G 0

/-- A path in a single connected snapshot is a journey (all edges at the same time). -/
theorem journey_of_reachable {G : TemporalGraph V} {t : ℕ} {u v : V}
    (h : (G t).Reachable u v) : Journey G t u v := by
  obtain ⟨w⟩ := h
  refine ⟨w.length, fun i => w.getVert i, fun _ => t, w.getVert_zero, w.getVert_length,
    fun i hi => ⟨le_rfl, w.adj_getVert_succ hi⟩, fun _ _ => le_rfl⟩

theorem OneIntervalConnected.temporallyConnected {G : TemporalGraph V}
    (h : OneIntervalConnected G) : TemporallyConnected G :=
  fun u v t => journey_of_reachable ((h t).preconnected u v)

theorem Static.oneIntervalConnected {G : TemporalGraph V} (hs : Static G)
    (hc : (G 0).Connected) : OneIntervalConnected G := fun t => by rw [hs t]; exact hc

/-- The values of the `dynamics` axis. -/
inductive Dynamics | temporal | oneInterval | static
  deriving DecidableEq

instance : AtlasAxis Dynamics where
  level | .temporal => 0 | .oneInterval => 1 | .static => 2
  none := .temporal
  level_eq_zero_iff a := by cases a <;> simp

/-- The reading of each value, for a graph that is connected at time 0. -/
def Dynamics.holds : Dynamics → TemporalGraph V → Prop
  | .temporal, G => TemporallyConnected G
  | .oneInterval, G => OneIntervalConnected G
  | .static, G => Static G ∧ (G 0).Connected

/-- The atlas order on graph dynamics is sound: a static connected graph is
1-interval connected, and a 1-interval connected graph is temporally connected. -/
theorem Dynamics.monotone : AtlasAxis.Monotone (Dynamics.holds (V := V)) := by
  apply monotone_of_lt
  intro a b hab G hG
  cases a <;> cases b <;> simp [AtlasAxis.level] at hab <;> simp only [Dynamics.holds] at *
  · exact hG.temporallyConnected
  · exact (hG.1.oneIntervalConnected hG.2).temporallyConnected
  · exact hG.1.oneIntervalConnected hG.2

/-! ## Edge direction -/

-- atlas: mobile-agents-on-graphs/direction/directed
/-- **Directed, strongly connected**: an agent moves along arcs only, and every node
can reach every node along arcs. -/
def StronglyConnected (G : Digraph V) : Prop :=
  ∀ u v, Relation.ReflTransGen G.Adj u v

-- atlas: mobile-agents-on-graphs/direction/undirected
/-- **Undirected**: every arc can be traversed in both directions. -/
def Undirected (G : Digraph V) : Prop :=
  ∀ u v, G.Adj u v → G.Adj v u

/-- A simple graph read as a digraph: every edge becomes two arcs. -/
def toDigraph (G : SimpleGraph V) : Digraph V := ⟨G.Adj⟩

/-- A connected simple graph, read as a digraph, is undirected and strongly
connected: the undirected value is a special case of the directed one. -/
theorem stronglyConnected_of_connected {G : SimpleGraph V} (h : G.Connected) :
    StronglyConnected (toDigraph G) ∧ Undirected (toDigraph G) := by
  refine ⟨fun u v => ?_, fun u v huv => (show G.Adj u v from huv).symm⟩
  obtain ⟨w⟩ := h.preconnected u v
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons hadj _ ih => exact Relation.ReflTransGen.head hadj ih

/-! ## Topology -/

-- atlas: mobile-agents-on-graphs/topology/arbitrary
-- atlas: exploration-luminous/network/arbitrary
/-- **Arbitrary**: any connected graph. -/
def ArbitraryTopology (G : SimpleGraph V) : Prop := G.Connected

-- atlas: mobile-agents-on-graphs/topology/ring
-- atlas: exploration-luminous/network/ring
/-- **Ring**: a connected graph in which every node has degree 2 (a cycle `C_n`). -/
def IsRing [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ G.IsRegularOfDegree 2

-- atlas: mobile-agents-on-graphs/topology/tree
/-- **Tree**: connected and acyclic. -/
def IsTreeTopology (G : SimpleGraph V) : Prop := G.IsTree

-- atlas: mobile-agents-on-graphs/topology/complete
/-- **Complete**: every pair of distinct nodes is adjacent. -/
def IsComplete (G : SimpleGraph V) : Prop := G = ⊤

-- atlas: mobile-agents-on-graphs/topology/bipartite
/-- **Bipartite**: the nodes split into two sides with every edge between them
(Mathlib's `SimpleGraph.IsBipartite`, i.e. `G.Colorable 2`). -/
def IsBipartiteTopology (G : SimpleGraph V) : Prop := G.IsBipartite

/-- The `a × b` grid graph: nodes `(i, j)`, edges between nodes at Manhattan
distance one. -/
def gridGraph (a b : ℕ) : SimpleGraph (Fin a × Fin b) where
  Adj x y := ((x.1 : ℕ) = y.1 ∧ ((x.2 : ℕ) + 1 = y.2 ∨ (y.2 : ℕ) + 1 = x.2)) ∨
             ((x.2 : ℕ) = y.2 ∧ ((x.1 : ℕ) + 1 = y.1 ∨ (y.1 : ℕ) + 1 = x.1))
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

-- atlas: mobile-agents-on-graphs/topology/grid
-- atlas: exploration-luminous/network/grid
/-- **Grid**: isomorphic to a grid graph (any `a × b` grid; the atlas's square grid is
`a = b`). -/
def IsGrid (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ a b, Nonempty (G ≃g gridGraph a b)

/-- The hypercube `Q_j`: binary strings of length `j`, adjacent when they differ in
exactly one bit. -/
def hypercube (j : ℕ) : SimpleGraph (Fin j → Bool) where
  Adj x y := ∃ i, x i ≠ y i ∧ ∀ i', i' ≠ i → x i' = y i'
  symm := ⟨fun _ _ ⟨i, h1, h2⟩ => ⟨i, Ne.symm h1, fun i' h => (h2 i' h).symm⟩⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ => h rfl⟩

-- atlas: mobile-agents-on-graphs/topology/hypercube
/-- **Hypercube**: isomorphic to `Q_j` for some `j`. -/
def IsHypercube (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ j, Nonempty (G ≃g hypercube j)

/-- Every grid graph is bipartite (colour a node by the parity of `i + j`). -/
theorem gridGraph_isBipartite (a b : ℕ) : (gridGraph a b).IsBipartite := by
  have C : (gridGraph a b).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun x => decide (((x.1 : ℕ) + x.2) % 2 = 0)) (by
      intro u v h
      simp only [gridGraph] at h
      simp only [ne_eq, decide_eq_decide]
      omega)
  simpa using C.colorable

/-- Parity of the number of `true` bits. -/
def bitParity {j : ℕ} (x : Fin j → Bool) : Bool :=
  decide ((Finset.univ.filter fun i => x i = true).card % 2 = 0)

/-- Flipping one bit changes the number of `true` bits by one. -/
theorem card_true_flip {j : ℕ} (x y : Fin j → Bool) (i : Fin j) (hi : x i ≠ y i)
    (h : ∀ i', i' ≠ i → x i' = y i') :
    (Finset.univ.filter fun i => x i = true).card + 1 =
      (Finset.univ.filter fun i => y i = true).card ∨
    (Finset.univ.filter fun i => y i = true).card + 1 =
      (Finset.univ.filter fun i => x i = true).card := by
  have hx : (Finset.univ.filter fun i' => x i' = true) =
      (Finset.univ.filter fun i' => i' ≠ i ∧ y i' = true) ∪
        (if x i then {i} else ∅) := by
    ext i'
    by_cases h' : i' = i
    · subst h'; cases hxi : x i' <;> simp [hxi]
    · split_ifs <;> simp [h', h i' h']
  have hy : (Finset.univ.filter fun i' => y i' = true) =
      (Finset.univ.filter fun i' => i' ≠ i ∧ y i' = true) ∪
        (if y i then {i} else ∅) := by
    ext i'
    by_cases h' : i' = i
    · subst h'; cases hyi : y i' <;> simp [hyi]
    · split_ifs <;> simp [h']
  rw [hx, hy]
  cases hxi : x i <;> cases hyi : y i <;> simp_all

/-- Every hypercube is bipartite (colour a node by the parity of its weight). -/
theorem hypercube_isBipartite (j : ℕ) : (hypercube j).IsBipartite := by
  have C : (hypercube j).Coloring Bool :=
    SimpleGraph.Coloring.mk bitParity (by
      rintro u v ⟨i, hi, h⟩
      simp only [bitParity, ne_eq, decide_eq_decide]
      rcases card_true_flip u v i hi h with e | e <;> omega)
  simpa using C.colorable

/-- **A tree is bipartite.** The atlas lists `tree` and `bipartite` as alternatives on
the same level of the topology axis, but a tree is a special case of a bipartite
graph (as the atlas's definition of `bipartite` says), and so are grids and
hypercubes. -/
theorem IsTreeTopology.isBipartite {G : SimpleGraph V} (h : IsTreeTopology G) :
    IsBipartiteTopology G := SimpleGraph.IsTree.isBipartite h

theorem IsGrid.isBipartite {G : SimpleGraph V} (h : IsGrid G) : IsBipartiteTopology G := by
  obtain ⟨-, a, b, ⟨e⟩⟩ := h
  exact (gridGraph_isBipartite a b).of_hom e.toHom

theorem IsHypercube.isBipartite {G : SimpleGraph V} (h : IsHypercube G) :
    IsBipartiteTopology G := by
  obtain ⟨-, j, ⟨e⟩⟩ := h
  exact (hypercube_isBipartite j).of_hom e.toHom

end MobilityMatters.Graphs
