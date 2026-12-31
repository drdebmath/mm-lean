module

public import MobilityMatters.Survey.CollisionFreeExploration.TreeCover
public import MobilityMatters.Assemble.CollisionFreeSpanningTree

@[expose] public section

/-!
# A minimum degree spanning tree as a port-labelled graph (hub task 901)

For *Network-Exploration* of [Czyzowicz2017Collisionfree, Proposition 3.3, p. 9 (printed; PDF
p. 10)]: the agents explore a spanning tree of minimum degree as they explore a tree.  A spanning
tree of maximum degree `∆*` of the graph under the ports of `g`, with its own port numbers: the
same nodes, at most `∆*` ports at every node, every port leading where a port of `g` leads.

| statement | Lean | status |
|---|---|---|
| the tree neighbours of a node as a list, the port-labelled graph of a graph on `Fin n` | `nbrs`, `tg` | DEFINED |
| its ports are proper, port walks follow the walks of the tree, its graph is the tree | `tg_portsOk`, `tg_connected`, `graphOf_tg` | PROVED |
| a port-labelled spanning tree of degree at most `∆*` | `exists_treeGraph` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.MapGraphsTree

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.TreeCover

open Classical in
/-- The neighbours of a node in `T`, as a list without repetition. -/
noncomputable def nbrs {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : List (Fin n) :=
  (T.neighborFinset v).toList

open Classical in
/-- Membership in `nbrs T v` is adjacency in `T`: `u` is in the neighbour list of `v` exactly when `T.Adj v u`. -/
theorem mem_nbrs {n : ℕ} (T : SimpleGraph (Fin n)) {v u : Fin n} :
    u ∈ nbrs T v ↔ T.Adj v u := by
  unfold nbrs
  rw [Finset.mem_toList, SimpleGraph.mem_neighborFinset]

open Classical in
/-- The neighbour list `nbrs T v` has no repeated node, since it comes from a finset. -/
theorem nbrs_nodup {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : (nbrs T v).Nodup :=
  Finset.nodup_toList _

open Classical in
/-- The length of `nbrs T v` is the degree of `v` in `T`. -/
theorem nbrs_length {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) :
    (nbrs T v).length = T.degree v := by
  unfold nbrs
  rw [Finset.length_toList]
  rfl

/-- The entry of a list at a position below its length. -/
theorem getD_eq {α : Type*} (l : List α) (d : α) {p : ℕ} (hp : p < l.length) :
    l.getD p d = l[p] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

/-- **The port-labelled graph of `T`**: the port `p` of `v` leads to the `p`-th neighbour of `v`
in `T`, and comes back by the position of `v` among the neighbours of that node. -/
noncomputable def tg {n : ℕ} (T : SimpleGraph (Fin n)) : CFGraph where
  n := n
  deg v := (nbrs T v).length
  nbr v p := (nbrs T v).getD p v
  back v p := (nbrs T ((nbrs T v).getD p v)).idxOf v

/-- A port leads to a neighbour in `T`. -/
theorem adj_of_port {n : ℕ} (T : SimpleGraph (Fin n)) {v : Fin n} {p : ℕ}
    (hp : p < (nbrs T v).length) : T.Adj v ((nbrs T v).getD p v) := by
  rw [getD_eq _ _ hp]
  exact (mem_nbrs T).1 (List.getElem_mem hp)

/-- A neighbour in `T` is behind a port: its position in the list. -/
theorem port_of_adj {n : ℕ} (T : SimpleGraph (Fin n)) {v u : Fin n} (h : T.Adj v u) :
    (nbrs T v).idxOf u < (nbrs T v).length ∧ (nbrs T v).getD ((nbrs T v).idxOf u) v = u := by
  have h1 : (nbrs T v).idxOf u < (nbrs T v).length :=
    List.idxOf_lt_length_iff.2 ((mem_nbrs T).2 h)
  exact ⟨h1, by rw [getD_eq _ _ h1]; exact List.getElem_idxOf h1⟩

/-- The ports of `tg T` are a proper port labelling. -/
theorem tg_portsOk {n : ℕ} (T : SimpleGraph (Fin n)) : (tg T).PortsOk := by
  refine ⟨fun (v : Fin n) p hp => ?_, fun (v : Fin n) p hp => ?_,
    fun (v : Fin n) p q hp hq h => ?_⟩
  · have hp' : p < (nbrs T v).length := hp
    have hadj := adj_of_port T hp'
    obtain ⟨h1, h2⟩ := port_of_adj T hadj.symm
    refine ⟨h1, h2, ?_⟩
    show (nbrs T ((nbrs T ((nbrs T v).getD p v)).getD
      ((nbrs T ((nbrs T v).getD p v)).idxOf v) ((nbrs T v).getD p v))).idxOf
        ((nbrs T v).getD p v) = p
    rw [h2, getD_eq _ _ hp']
    exact (nbrs_nodup T v).idxOf_getElem p hp'
  · have hp' : p < (nbrs T v).length := hp
    exact (adj_of_port T hp').ne.symm
  · have hp' : p < (nbrs T v).length := hp
    have hq' : q < (nbrs T v).length := hq
    have h' : (nbrs T v).getD p v = (nbrs T v).getD q v := h
    rw [getD_eq _ _ hp', getD_eq _ _ hq'] at h'
    exact (nbrs_nodup T v).getElem_inj_iff.1 h'

/-- A walk of `T` is a port walk of `tg T`. -/
theorem tg_walk {n : ℕ} (T : SimpleGraph (Fin n)) {u v : Fin n} (w : T.Walk u v) :
    ∀ i : ℕ, ∃ ws j, (tg T).walkEnd u i ws = some (v, j) := by
  induction w with
  | nil => exact fun i => ⟨[], i, rfl⟩
  | @cons a b c h p ih =>
    intro i
    obtain ⟨h1, h2⟩ := port_of_adj T h
    obtain ⟨ws, j, hw⟩ := ih ((tg T).back a ((nbrs T a).idxOf b))
    refine ⟨(nbrs T a).idxOf b :: ws, j, ?_⟩
    have hd : (nbrs T a).idxOf b < (tg T).deg a := h1
    have hn : (tg T).nbr a ((nbrs T a).idxOf b) = b := h2
    show (if (nbrs T a).idxOf b < (tg T).deg a then
      (tg T).walkEnd ((tg T).nbr a ((nbrs T a).idxOf b))
        ((tg T).back a ((nbrs T a).idxOf b)) ws else none) = some (c, j)
    rw [if_pos hd, hn]
    exact hw

/-- `tg T` is connected when `T` is. -/
theorem tg_connected {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.Connected) :
    (tg T).Connected := by
  intro u v
  obtain ⟨w⟩ := hT.preconnected u v
  obtain ⟨ws, j, h⟩ := tg_walk T w 0
  refine ⟨ws, ?_⟩
  unfold CFGraph.endNode
  rw [h]
  rfl

/-- The graph under the ports of `tg T` is `T`. -/
theorem graphOf_tg {n : ℕ} (T : SimpleGraph (Fin n)) : graphOf (tg T) = T := by
  ext u v
  rw [graphOf, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩
    · exact adj_of_port T hp
    · exact (adj_of_port T hp).symm
  · intro h
    exact ⟨h.ne, Or.inl ⟨_, (port_of_adj T h).1, (port_of_adj T h).2⟩⟩

/-- **A port-labelled minimum degree spanning tree** of a connected port-labelled graph. -/
theorem exists_treeGraph (g : CFGraph) (hg : g.PortsOk) (hc : g.Connected) (hn : 0 < g.n) :
    ∃ (deg' : Fin g.n → ℕ) (nbr' : Fin g.n → ℕ → Fin g.n) (back' : Fin g.n → ℕ → ℕ),
      (CFGraph.mk g.n deg' nbr' back').PortsOk ∧ (CFGraph.mk g.n deg' nbr' back').Connected ∧
      (graphOf (CFGraph.mk g.n deg' nbr' back')).IsAcyclic ∧
      (∀ v, deg' v ≤ MobilityMatters.Graphs.minSpanningTreeDegree g.toSimpleGraph) ∧
      ∀ v p, p < deg' v → ∃ q, q < g.deg v ∧ g.nbr v q = nbr' v p := by
  classical
  have hconn : g.toSimpleGraph.Connected := g.toSimpleGraph_connected hc hn
  obtain ⟨T, hle, hT, hdeg⟩ :=
    MobilityMatters.Graphs.exists_isTree_degree_le_minSpanningTreeDegree hconn
  refine ⟨_, _, _, tg_portsOk T, tg_connected T hT.1, ?_, ?_, ?_⟩
  · show (graphOf (tg T)).IsAcyclic
    rw [graphOf_tg]
    exact hT.2
  · intro v
    show (nbrs T v).length ≤ _
    rw [nbrs_length]
    convert hdeg v
  · intro v p hp
    have hp' : p < (nbrs T v).length := hp
    have hadj := hle (adj_of_port T hp')
    rw [CFGraph.toSimpleGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨-, ⟨q, hq, hx⟩ | ⟨q, hq, hx⟩⟩
    · exact ⟨q, hq, hx⟩
    · obtain ⟨h1, h2, -⟩ := hg.1 _ q hq
      rw [hx] at h1 h2
      exact ⟨_, h1, h2⟩

end MobilityMatters.Survey.CollisionFreeExploration.MapGraphsTree
