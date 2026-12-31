module

public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Specs.Graphs

@[expose] public section

/-!
# mst-agents: weight domain, output by ports, round-indexed goal (task #142, Step 2)

LEAF MODULE, engine-independent (approved Step-1 contract of 4 Dec 2026, coordinator ruling
6 Dec 2026).  It gives the predicates the restated mst-agents rows will read; the engine changes
(C1 `AgentSnap.portWeight`, C3 `MSTOutput.ports`, C4 the family goal) are the coordinator's 2b and
are posted as patch text, batched with #2389 and #140 (D).

Sources.
* [Kshemkalyani2024AgentLE] §1.2 p.3: "at any node v, it is aware of the weight w(e) (if G is
  weighted) of the edge e_vu that connects v to its neighbor u"; §1.4 p.5: "the graph-level tasks
  (such as MST) demand each node of G to have an agent positioned on it to be able to provide a
  solution".
* [Chand2025Trees] §2 p.4: "the edge weights are positive numbers bounded by O(n^c) for some
  constant c ≥ 1. The edge weights are associated with the port numbers of the respective edges.
  An agent at a node v can see the weights of the edges adjacent to v"; §2.1 p.4: "To construct an
  MST of G such that each edge belonging to the MST is known to at least one of its endpoint
  agents"; §4.3 p.11: distinct edge weights (hypothesis of that row only).

**Settled agents stay at their nodes** (condition of the ruling on C4).  Both sources place the
output in the agents *positioned at* the endpoints of the MST edges (Kshemkalyani p.5: an agent
positioned at each node provides the solution; Chand p.4: each MST edge is known to one of its
"endpoint agents"), so the output is read at the agents' final nodes; neither source lets an agent
move after it has output.  `MstSettledFrom` therefore asks that from round `t` on the positions and
the outputs no longer change.

* `WeightsOk c H weights`: every edge weight is a natural number in `[1, n^c]` (`n` the number of
  nodes); the sources allow any constant `c`, the variant instantiates `c = 2` (ruling Q2).
  `weight_eq_floor`: under it the weight is its own floor (the `Nat.floor` of patch C1).
* `DistinctWeights H weights`: injective on the edges ([Chand2025Trees] p.11; ruling Q4: a
  hypothesis of the Chand row only, not a variant axis).
* `portTo G v p`: the neighbour behind the port `p` of `v`, if `p` is a port of `v`.
* `PortMSTAt G tree pos out`: every declared port of an agent leads along a tree edge, and every
  tree edge is declared by an agent at one of its ends.  `PortMSTAt.declaredEdges_eq`: the declared
  edges are exactly the tree's edges.
* `MstSettledFrom`, `MstRead`: some MST is declared from round `t` on, with positions and outputs
  frozen (the MIS convention of #125: the goal at `t` and every later round); `mono`,
  `mstRead_iff_exists`.

| Source | Lean name | Status |
|---|---|---|
| Chand2025Trees §2 p.4 (weights in `[1, O(n^c)]`) | `WeightsOk`, `weight_eq_floor`, `one_le_floor_weight` | DEFINED / PROVED |
| Chand2025Trees §4.3 p.11 (distinct weights) | `DistinctWeights` | DEFINED |
| both sources (output by ports of the agent's node) | `portTo`, `PortMSTAt`, `declaredEdges`, `PortMSTAt.declaredEdges_eq`, `not_portMSTAt_empty` | DEFINED / PROVED |
| round-indexed goal (C4) | `MstSettledFrom`, `MstSettledFrom.mono`, `MstRead`, `mstRead_iff_exists` | DEFINED / PROVED |
| sanity | `oneNode_settled` (1 node), `twoNode_settled` (2 nodes), `twoNode_empty_fails` | PROVED |
| MST uniqueness under distinct weights | — | NOT STATED (optional, not claimed) |
| the four rows withdrawn by #126 | generated `Claims.mst_agents.*` | STATED ONLY after the coordinator's 2b |
-/

namespace MobilityMatters.Survey.MstAgents.WeightedView

open MobilityMatters.Specs
open MobilityMatters.Graphs.AgentsRound (PortGraph)

variable {V : Type*} {D k : ℕ}

/-! ## Weight domain -/

/-- **The weight domain**: every edge weight is a natural number between `1` and `n ^ c`. -/
def WeightsOk [Fintype V] (c : ℕ) (H : SimpleGraph V) (weights : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ H.edgeSet, ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card V ^ c ∧ weights e = m

/-- Under `WeightsOk` an edge weight is its own floor. -/
theorem weight_eq_floor [Fintype V] {c : ℕ} {H : SimpleGraph V} {weights : Sym2 V → ℝ}
    (h : WeightsOk c H weights) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    weights e = ((Nat.floor (weights e) : ℕ) : ℝ) := by
  obtain ⟨m, -, -, hm⟩ := h e he
  rw [hm, Nat.floor_natCast]

/-- Under `WeightsOk`, the floor of the weight of an edge of `H` is at least `1`: the weights are
natural numbers in `[1, n ^ c]`. -/
theorem one_le_floor_weight [Fintype V] {c : ℕ} {H : SimpleGraph V} {weights : Sym2 V → ℝ}
    (h : WeightsOk c H weights) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    1 ≤ Nat.floor (weights e) := by
  obtain ⟨m, h1, -, hm⟩ := h e he
  rw [hm, Nat.floor_natCast]
  exact h1

/-- **Distinct edge weights** ([Chand2025Trees] p.11). -/
def DistinctWeights (H : SimpleGraph V) (weights : Sym2 V → ℝ) : Prop :=
  Set.InjOn weights H.edgeSet

/-! ## Output by ports -/

/-- The neighbour behind the port `p` of `v`, when `p` is a port of `v`. -/
def portTo (G : PortGraph V D) (v : V) (p : ℕ) : Option V :=
  if h : p < G.degree v then some (G.nbr v ⟨p, lt_of_lt_of_le h (G.degree_le v)⟩) else none

/-- **The declared ports describe the tree**: every port an agent declares leads along a tree
edge, and every tree edge is declared by an agent standing at one of its ends. -/
def PortMSTAt (G : PortGraph V D) (tree : SimpleGraph V) (pos : Fin k → V)
    (out : Fin k → Finset ℕ) : Prop :=
  (∀ i, ∀ p ∈ out i, ∃ u, portTo G (pos i) p = some u ∧ tree.Adj (pos i) u) ∧
  (∀ u v, tree.Adj u v → ∃ i, ∃ p ∈ out i,
    (pos i = u ∧ portTo G u p = some v) ∨ (pos i = v ∧ portTo G v p = some u))

/-- The edges the agents declare. -/
def declaredEdges (G : PortGraph V D) (pos : Fin k → V) (out : Fin k → Finset ℕ) :
    Set (Sym2 V) :=
  {e | ∃ i, ∃ p ∈ out i, ∃ u, portTo G (pos i) p = some u ∧ e = s(pos i, u)}

/-- **The port goal is the tree**: the declared edges are exactly the tree's edges. -/
theorem PortMSTAt.declaredEdges_eq {G : PortGraph V D} {tree : SimpleGraph V} {pos : Fin k → V}
    {out : Fin k → Finset ℕ} (h : PortMSTAt G tree pos out) :
    declaredEdges G pos out = tree.edgeSet := by
  ext e
  simp only [declaredEdges, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, p, hp, u, hu, rfl⟩
    obtain ⟨u', hu', hadj⟩ := h.1 i p hp
    rw [hu] at hu'
    obtain rfl := Option.some.inj hu'
    simpa using hadj
  · intro he
    induction e using Sym2.ind with
    | h u v =>
      have huv : tree.Adj u v := by simpa using he
      obtain ⟨i, p, hp, hcase⟩ := h.2 u v huv
      rcases hcase with ⟨hpos, hport⟩ | ⟨hpos, hport⟩
      · exact ⟨i, p, hp, v, by rw [hpos]; exact hport, by rw [hpos]⟩
      · exact ⟨i, p, hp, u, by rw [hpos]; exact hport, by rw [hpos, Sym2.eq_swap]⟩

/-- **The empty output never describes a tree with an edge.** -/
theorem not_portMSTAt_empty {G : PortGraph V D} {tree : SimpleGraph V} {pos : Fin k → V}
    {u v : V} (huv : tree.Adj u v) : ¬ PortMSTAt G tree pos (fun _ => ∅) := by
  rintro ⟨-, h2⟩
  obtain ⟨i, p, hp, -⟩ := h2 u v huv
  simp at hp

/-! ## The round-indexed goal -/

/-- **Settled from round `t`**: some MST of `(H, weights)` is described by the declared ports,
and from round `t` on neither the positions nor the outputs change. -/
def MstSettledFrom (H : SimpleGraph V) (weights : Sym2 V → ℝ) (G : PortGraph V D)
    (pos : ℕ → Fin k → V) (out : ℕ → Fin k → Finset ℕ) (t : ℕ) : Prop :=
  ∃ tree, IsMST H weights tree ∧
    ∀ t' ≥ t, pos t' = pos t ∧ out t' = out t ∧ PortMSTAt G tree (pos t) (out t)

/-- Settled from `t`, settled from every later round. -/
theorem MstSettledFrom.mono {H : SimpleGraph V} {weights : Sym2 V → ℝ} {G : PortGraph V D}
    {pos : ℕ → Fin k → V} {out : ℕ → Fin k → Finset ℕ} {t : ℕ}
    (h : MstSettledFrom H weights G pos out t) {t' : ℕ} (ht : t ≤ t') :
    MstSettledFrom H weights G pos out t' := by
  obtain ⟨tree, hmst, hs⟩ := h
  obtain ⟨hp', ho', -⟩ := hs t' ht
  refine ⟨tree, hmst, fun t'' ht'' => ?_⟩
  obtain ⟨hp'', ho'', hport⟩ := hs t'' (ht.trans ht'')
  exact ⟨hp''.trans hp'.symm, ho''.trans ho'.symm, by rw [hp', ho']; exact hport⟩

/-- **The goal is read** when it is settled from some round. -/
def MstRead (H : SimpleGraph V) (weights : Sym2 V → ℝ) (G : PortGraph V D)
    (pos : ℕ → Fin k → V) (out : ℕ → Fin k → Finset ℕ) : Prop :=
  ∃ t, MstSettledFrom H weights G pos out t

/-- `MstRead` unfolds to `∃ t, MstSettledFrom …`: the goal is read exactly when it is settled
from some round (true by `Iff.rfl`). -/
theorem mstRead_iff_exists (H : SimpleGraph V) (weights : Sym2 V → ℝ) (G : PortGraph V D)
    (pos : ℕ → Fin k → V) (out : ℕ → Fin k → Finset ℕ) :
    MstRead H weights G pos out ↔ ∃ t, MstSettledFrom H weights G pos out t := Iff.rfl

/-! ## Sanity witnesses -/

/-- The port graph of one node and no port. -/
def onePG : PortGraph (Fin 1) 0 where
  degree _ := 0
  degree_le _ := le_rfl
  nbr _ p := p.elim0
  nbr_inj _ p := p.elim0
  rev _ p := p.elim0
  rev_valid _ p := p.elim0
  rev_spec _ p := p.elim0

/-- On one node the empty graph `⊥` is a minimum spanning tree of `⊥` for every weight function:
it is a tree (connected, acyclic), and any spanning subgraph of `⊥` equals `⊥`. -/
theorem isMST_bot_one (weights : Sym2 (Fin 1) → ℝ) :
    IsMST (⊥ : SimpleGraph (Fin 1)) weights ⊥ := by
  refine ⟨le_rfl, ⟨⟨fun u v => ?_⟩, SimpleGraph.isAcyclic_bot⟩, fun T' hT' _ => ?_⟩
  · obtain rfl := Subsingleton.elim u v
    exact SimpleGraph.Reachable.refl _
  · exact le_of_eq (by rw [le_bot_iff.1 hT'])

/-- **Sanity (1 node)**: the lone agent, declaring nothing, is settled from round `0`. -/
theorem oneNode_settled (weights : Sym2 (Fin 1) → ℝ) :
    MstSettledFrom (⊥ : SimpleGraph (Fin 1)) weights onePG (fun _ (_ : Fin 1) => 0)
      (fun _ _ => ∅) 0 :=
  ⟨⊥, isMST_bot_one weights, fun _ _ => ⟨rfl, rfl, fun _ _ hp => by simp at hp,
    fun _ _ h => absurd h (by simp)⟩⟩

/-- The port graph of two nodes joined by one edge (port `0` on each side). -/
def twoPG : PortGraph (Fin 2) 1 where
  degree _ := 1
  degree_le _ := le_rfl
  nbr v _ := v.rev
  nbr_inj _ p q _ _ h := absurd (Subsingleton.elim p q) h
  rev _ _ := 0
  rev_valid _ _ _ := Nat.zero_lt_one
  rev_spec v _ _ := Fin.rev_rev v

/-- On two nodes the only tree is the edge. -/
theorem tree_two_eq_top {T : SimpleGraph (Fin 2)} (hT : T.IsTree) : T = ⊤ := by
  have h01 : T.Adj 0 1 := by
    by_contra h
    have hbot : T = ⊥ := by
      ext u v
      fin_cases u <;> fin_cases v <;> simp [h, T.adj_comm]
    have hr := hT.connected.preconnected 0 1
    rw [hbot, SimpleGraph.reachable_bot] at hr
    exact absurd hr (by decide)
  ext u v
  fin_cases u <;> fin_cases v <;> simp [h01, T.adj_comm]

/-- The complete graph `⊤` on two nodes (a single edge) is a tree. -/
theorem isTree_top_two : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · by_cases huv : u = v
    · rw [huv]
    · exact (SimpleGraph.top_adj u v |>.2 huv).reachable
  · simp [Nat.card_eq_fintype_card]
    decide

/-- On two nodes the single edge `⊤` is a minimum spanning tree of `⊤` for every weight function,
since it is the only tree there (`tree_two_eq_top`). -/
theorem isMST_top_two (weights : Sym2 (Fin 2) → ℝ) :
    IsMST (⊤ : SimpleGraph (Fin 2)) weights ⊤ :=
  ⟨le_rfl, isTree_top_two, fun _ _ hT' => le_of_eq (by rw [tree_two_eq_top hT'])⟩

/-- Agent `0` declares its port `0`; agent `1` declares nothing. -/
def twoOut : Fin 2 → Finset ℕ := fun i => if i = 0 then {0} else ∅

/-- On `twoPG`, with agent `i` at node `i` and outputs `twoOut`, the declared ports describe the
tree `⊤`: agent `0` declares port `0`, which leads to node `1`, and that covers the only edge. -/
theorem two_portMSTAt : PortMSTAt twoPG ⊤ (fun i : Fin 2 => i) twoOut := by
  have h01 : portTo twoPG 0 0 = some 1 := by decide
  refine ⟨?_, ?_⟩
  · intro i p hp
    fin_cases i
    · simp [twoOut] at hp
      subst hp
      exact ⟨1, h01, by simp⟩
    · simp [twoOut] at hp
  · intro u v huv
    refine ⟨0, 0, by simp [twoOut], ?_⟩
    fin_cases u <;> fin_cases v
    · exact absurd huv (by simp)
    · exact Or.inl ⟨rfl, h01⟩
    · exact Or.inr ⟨rfl, h01⟩
    · exact absurd huv (by simp)

/-- **Sanity (2 nodes)**: the two agents at the two ends, agent `0` declaring its port, are
settled from round `0`, for every weight. -/
theorem twoNode_settled (weights : Sym2 (Fin 2) → ℝ) :
    MstSettledFrom (⊤ : SimpleGraph (Fin 2)) weights twoPG (fun _ i => i) (fun _ => twoOut) 0 :=
  ⟨⊤, isMST_top_two weights, fun _ _ => ⟨rfl, rfl, two_portMSTAt⟩⟩

/-- **Sanity (the empty output fails)**: on two nodes no run whose agents declare nothing is ever
settled. -/
theorem twoNode_empty_fails (weights : Sym2 (Fin 2) → ℝ) (pos : ℕ → Fin k → Fin 2) (t : ℕ) :
    ¬ MstSettledFrom (⊤ : SimpleGraph (Fin 2)) weights twoPG pos (fun _ _ => ∅) t := by
  rintro ⟨tree, hmst, hs⟩
  have htop := tree_two_eq_top hmst.2.1
  have h01 : tree.Adj 0 1 := by rw [htop]; decide
  exact not_portMSTAt_empty (pos := pos t) h01 (hs t le_rfl).2.2

end MobilityMatters.Survey.MstAgents.WeightedView
