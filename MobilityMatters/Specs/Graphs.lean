module

public import MobilityMatters.Graphs.Dynamics

@[expose] public section

/-!
# Problem specifications: mobile agents on graphs

What each representative problem asks the agents to achieve, as a predicate on what
they do. `pos t a` is agent `a`'s node at time `t`. Each specification is tagged
`-- problem: <id>` with the atlas's problem id.
-/

namespace MobilityMatters.Specs

open Classical

variable {V : Type*} {k : ℕ}

/-- Agents move only along edges (or stay): `G t` is the graph in round `t`. -/
def MovesAlongEdges (G : ℕ → SimpleGraph V) (pos : ℕ → Fin k → V) : Prop :=
  ∀ t a, pos (t + 1) a = pos t a ∨ (G t).Adj (pos t a) (pos (t + 1) a)

-- problem: dispersion
/-- **Dispersion**: the agents reach a configuration with at most one agent per node,
and stay there. -/
def Disperses (pos : ℕ → Fin k → V) : Prop :=
  ∃ T, Function.Injective (pos T) ∧ ∀ t ≥ T, pos t = pos T

-- problem: gathering-graphs
/-- **Gathering in graphs**: all good agents are at one node at the same time, and
(with detection) each of them declares it. -/
def GathersInGraph (good : Finset (Fin k)) (pos : ℕ → Fin k → V) (declares : ℕ → Fin k → Prop) :
    Prop :=
  ∃ T v, ∀ a ∈ good, pos T a = v ∧ declares T a

-- problem: rendezvous
/-- **Rendezvous**: two agents are at the same node in the same round. -/
def Meet (pos : ℕ → Fin 2 → V) : Prop := ∃ t, pos t 0 = pos t 1

-- problem: collaborative-exploration
-- problem: dynamic-exploration
/-- **Collaborative exploration**: every node is visited by some agent by time `T`. -/
def TeamExploresBy (pos : ℕ → Fin k → V) (T : ℕ) : Prop := ∀ v, ∃ t ≤ T, ∃ a, pos t a = v

/-- Exploration of a dynamic graph: the agents follow the edges present in each round
and visit every node. -/
def ExploresDynamic (G : ℕ → SimpleGraph V) (pos : ℕ → Fin k → V) : Prop :=
  MovesAlongEdges G pos ∧ ∃ T, TeamExploresBy pos T

-- problem: treasure-hunt
/-- **Treasure hunt**: the agent reaches the treasure. Its cost is the first such time. -/
def FindsTreasure (w : ℕ → V) (treasure : V) : Prop := ∃ t, w t = treasure

-- problem: black-hole-search
/-- **Black hole search**: an agent that enters the black hole `bh` is destroyed;
at least one agent survives and reports `bh`. -/
def LocatesBlackHole (pos : ℕ → Fin k → V) (bh : V) (alive : ℕ → Fin k → Prop)
    (answer : ℕ → Fin k → Option V) : Prop :=
  (∀ t a, pos t a = bh → ∀ t' ≥ t, ¬ alive t' a) ∧
  ∃ T a, alive T a ∧ answer T a = some bh

/-- Recontamination: an unguarded node becomes contaminated if it is joined to a
contaminated node through unguarded nodes. -/
def recontaminate (G : SimpleGraph V) (C occ : Set V) : Set V :=
  {v | v ∉ occ ∧ ∃ u ∈ C, u ∉ occ ∧
    Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ∉ occ ∧ y ∉ occ) u v}

-- problem: decontamination
/-- **Decontamination**: all nodes start contaminated except where agents stand; a
node is cleaned when an agent visits it and recontaminated by an unguarded path from
a contaminated node; eventually no node is contaminated. -/
def Decontaminates (G : SimpleGraph V) (pos : ℕ → Fin k → V) (C : ℕ → Set V) : Prop :=
  C 0 = (Set.range (pos 0))ᶜ ∧
  (∀ t, C (t + 1) = recontaminate G (C t) (Set.range (pos (t + 1)))) ∧
  ∃ T, C T = ∅

/-- A map: a graph on `Fin N` and the agent's node in it. -/
structure GraphMap where
  N : ℕ
  graph : SimpleGraph (Fin N)
  here : Fin N

-- problem: map-construction
/-- **Map construction**: the agent outputs a map isomorphic to the graph, with its
current node marked. (Port labels are kept implicit here.) -/
def BuildsMap (G : SimpleGraph V) (pos : ℕ → V) (out : ℕ → Option GraphMap) : Prop :=
  ∃ T M, out T = some M ∧ ∃ e : G ≃g M.graph, e (pos T) = M.here

-- problem: leader-election-agents
/-- **Leader election**: from some time on, exactly one agent (the same one) is the
leader and every other agent knows it is not. -/
def ElectsLeader {ι : Type*} (leader : ℕ → ι → Prop) : Prop :=
  ∃ T a, ∀ t ≥ T, ∀ b, leader t b ↔ b = a

-- problem: mis-agents
/-- **Maximal independent set**: no two chosen nodes are adjacent, and every other node
has a chosen neighbour. -/
def IsMaximalIndependent (G : SimpleGraph V) (S : Set V) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧ ∀ v ∉ S, ∃ u ∈ S, G.Adj u v

/-- Every node is chosen or has a chosen neighbour. -/
def IsDominating (G : SimpleGraph V) (S : Set V) : Prop := ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

-- problem: mds-agents
/-- **Minimal dominating set**: dominating, and no chosen node can be dropped. -/
def IsMinimalDominating (G : SimpleGraph V) (S : Set V) : Prop :=
  IsDominating G S ∧ ∀ x ∈ S, ¬ IsDominating G (S \ {x})

-- problem: mst-agents
/-- **Minimum spanning tree**: a spanning tree of `G` whose total weight is at most that
of every spanning tree. -/
def IsMST (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ T', T' ≤ G → T'.IsTree →
    ∑ᶠ e ∈ T.edgeSet, w e ≤ ∑ᶠ e ∈ T'.edgeSet, w e

-- problem: bfs-agents
/-- **BFS tree** from root `r`: every other node's parent is a neighbour one step closer
to `r`. -/
def IsBFSTree (G : SimpleGraph V) (r : V) (parent : V → Option V) : Prop :=
  parent r = none ∧ ∀ v ≠ r, ∃ u, parent v = some u ∧ G.Adj u v ∧ G.dist r u + 1 = G.dist r v

/-- The triangles through `v`: 3-cliques containing `v`. -/
noncomputable def trianglesAt [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ((G.cliqueFinset 3).filter (v ∈ ·)).card

/-- A butterfly through `v`: four nodes forming a 4-cycle `a b c d a`, one of them `v`. -/
def IsButterfly (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∃ a b c d, s = {a, b, c, d} ∧ s.card = 4 ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

noncomputable def butterfliesAt [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ((Finset.univ.powersetCard 4).filter fun s => v ∈ s ∧ IsButterfly G s).card

-- problem: subgraph-counting-agents
/-- **Subgraph counting**: at every node the agents output the number of triangles (or
butterflies) through it. -/
def CountsSubgraphs [Fintype V] (count : SimpleGraph V → V → ℕ) (G : SimpleGraph V)
    (out : V → ℕ) : Prop :=
  ∀ v, out v = count G v

theorem countsTriangles_iff [Fintype V] (G : SimpleGraph V) (out : V → ℕ) :
    CountsSubgraphs trianglesAt G out ↔ out = trianglesAt G := by
  simp [CountsSubgraphs, funext_iff]

end MobilityMatters.Specs
