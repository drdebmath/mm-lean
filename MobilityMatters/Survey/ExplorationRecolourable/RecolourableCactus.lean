module

public import MobilityMatters.Survey.ExplorationRecolourable.ViewAgentRuns
public import MobilityMatters.Survey.ExplorationRecolourable.Shared.DupPathgraphIstree
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.RecolourableCactus
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-!
# Recolourable nodes on cacti: four colours and `O(n)` moves, for cacti only (hub task #6817)

HAND-WRITTEN.  The variant `recolourable-cactus` of the family `exploration-recolourable`: one agent
without memory on a finite cactus.  It sees the colour of its node and the colours of the neighbours,
no port numbers, and may recolour its node at every visit.  It has to visit every node, return to its
start and stop.  [Hiraoka2026Block] Theorem 6 is about the graphs whose blocks are cycles or complete
bipartite graphs; it is proved here **for cacti only**, the network of the variant.

## The model `model_recolourable_cactus`

* `World`: a `GraphWorld` (a finite connected simple graph and any start node, one node included) whose
  graph is a cactus.  `IsCactus`: two cycles with a common edge have the same edges.  The condition of
  [Takahashi2025Recolorable] p. 12, "no two cycles share more than one node", implies it
  (`IsCactus.of_shared_nodes`).
* `Algo = BoundedViewAgent`: a finite palette, and a rule from the colour of the node and the multiset
  of the colours of the neighbours to a new colour and an action: go to a neighbour of a given colour,
  stay, or stop ([Hiraoka2026Block] Section 2, p. 4).  Any recolouring is allowed.
* `Solves` (= `goal`) is `ViewAgent.ExploresReturn`: over **all** choices of the adversary, no run is
  infinite, and every run that has ended has visited every node and has stopped at the start.  A
  request for an absent colour is a failure.
* `colours`: the palette, `c₀` included, as in the source.
* `time`: the number of steps of the longest run.  A step is one use of the rule followed by a move or
  a stay.  `timeBounded`: the runs have a common bound.
* `bits = 0`: a `ViewAgent` has no state at all, so no memory is left out of the count.
* `team = agents = 1`; `size = n`, `edges = m`, `degree`, `diameter = D`: of the graph.

**Deviations.**  The final stop is not counted as a step (the source counts it: one more).  At a node
coloured `fin`, and at an `init` node that sees only `init` and `fin`, Algorithm 2 has no output (p. 7:
such observations do not occur); here the agent stops there.

## Rows and theorems

| Source | Lean name | Status |
|---|---|---|
| [Hiraoka2026Block] Thm 6, p. 10 (Algorithm 2, p. 8), **on cacti**: four colours, every run at most `4(n-1)` steps (source: `O(n)`; the constant is ours) | `RecolourableCactus.ac4_solves`, `RecolourableCactus.ac4_time` | PROVED |
| [Hiraoka2026Block] Thm 6 for graphs with complete bipartite blocks | none | NOT FORMALISED (outside the variant's network) |
| generated row `obligation_Hiraoka2026Block_recolourable_cactus_1` | `Hiraoka2026Block_recolourable_cactus_1_at_model` | PROVED |
| generated row `obligation_optimal_memory_recolourable_cactus` | `optimal_memory_recolourable_cactus_at_model` | PROVED |
| generated row `obligation_optimal_time_recolourable_cactus`: `Θ(n)` | `optimal_time_recolourable_cactus_at_model` | PROVED; Thm 13 is not needed |
| generated row `obligation_lb_Bojko2022Dual_recolourable_cactus_1`: time `Ω(n)` | `lb_Bojko2022Dual_recolourable_cactus_1_at_model` | PROVED, on paths |
| every solver with bounded time needs `n - 1` steps, on every instance | `RecolourableCactus.size_le_time` | PROVED |
| generated row `obligation_Takahashi2025Recolorable_recolourable_cactus_0`: five colours | `five_colours_recolourable_cactus_at_model` | the row's statement is PROVED **with Algorithm 2 of [Hiraoka2026Block]** (four colours; the palette bound is monotone) |
| [Takahashi2025Recolorable] Thm 3, p. 15: their five-colour algorithm, on φ-free graphs | none | NOT FORMALISED |
| generated row `obligation_lb_Hiraoka2026Block_recolourable_cactus_0` (uniform since 29 Dec 2026) | none | STATED ONLY (Thm 13) |
| its earlier shape per instance (`Needs … 4`) | `lb_Hiraoka2026Block_recolourable_cactus_0_false` | FALSE; the negation is PROVED |
| [Hiraoka2026Block] Thm 13, p. 15: no rule with at most three colours explores every subcubic pseudotree | `RecolourableCactus.Theorem13` | STATED ONLY (the source uses a SAT certificate) |
| generated row `obligation_optimal_colours_recolourable_cactus` | `optimal_colours_recolourable_cactus_of_theorem13` | STATED ONLY; the implication from Thm 13 is PROVED |
| the earlier generated `open_recolourable_cactus_exploration_recolourable_0` (withdrawn 29 Dec 2026) | `open_recolourable_cactus_exploration_recolourable_0_false` | FALSE (it ranges over the cacti; the survey asks about φ-free graphs and maximum degree three); the negation is PROVED |
| an admitted cactus that is not a tree | `RecolourableCactus.triangle`, solved by `RecolourableCactus.ac4_solves` | PROVED |
| an algorithm that fails: stop at once | `RecolourableCactus.stopper_solves_iff` | PROVED |

## The proof of Theorem 6

The algorithm and the theorem are the source's.  **The proof is ours**: the source uses an induction on
the block-cut tree (Lemma 5); here one invariant (`Inv`) holds along the run.

The nodes coloured `front` or `path` form a path from the start to the *top*, the stack.  A node of it
is *closing* (`Cl`) if it is adjacent to a stack node below its predecessor.  `Good`: the predecessor
of a closing node is `front`, every other node below the top is `path`.  The agent is on the top, on a
new `init` node next to the top, or on the old top between Rules C7 and C8.
* *The cactus condition* is used in one lemma (`no_two_chords`): if a new top closes a cycle down to `x`, no
  node between them is closing, since two different cycles would share an edge.  So a request for
  `front` or `path` has exactly one possible target, the predecessor, or the new node in Rule C8.
* *Coverage:* a `fin` node never has an `init` neighbour (`Base.fin`).  The agent stops only when the
  stack is the start alone and the start has no `init` neighbour; the graph is connected, so every
  other node is `fin`.
* *Time:* `4 · #init` plus the height of the stack, corrected by a constant in each of the three
  positions, falls in every step (`Inv.prog`), from `4(n-1)` on.

`pathGraph_isTree` is a thin alias of the shared
`Shared.pathGraph_isTree`, so this file imports no proof file of another row.
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization

namespace RecolourableCactus

/-- **A cactus**: every edge lies on at most one cycle (two cycles with a common edge have the same
edges). -/
def IsCactus {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (c : G.Walk u u) (d : G.Walk v v), c.IsCycle → d.IsCycle →
    ∀ e ∈ c.edges, e ∈ d.edges → c.edges.toFinset = d.edges.toFinset

/-- The condition of [Takahashi2025Recolorable] p. 12: no two cycles share more than one node. -/
theorem IsCactus.of_shared_nodes {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (h : ∀ ⦃u v : V⦄ (c : G.Walk u u) (d : G.Walk v v), c.IsCycle → d.IsCycle →
      c.edges.toFinset ≠ d.edges.toFinset →
      ∀ x y, x ∈ c.support → x ∈ d.support → y ∈ c.support → y ∈ d.support → x = y) :
    IsCactus G := by
  intro u v c d hc hd e he hd'
  by_contra hne
  induction e using Sym2.ind with
  | h a b =>
    exact (c.adj_of_mem_edges he).ne (h c d hc hd hne a b (c.fst_mem_support_of_mem_edges he)
      (d.fst_mem_support_of_mem_edges hd') (c.snd_mem_support_of_mem_edges he)
      (d.snd_mem_support_of_mem_edges hd'))

/-- trees are cacti -/
theorem isCactus_of_isAcyclic {V : Type} [DecidableEq V] {G : SimpleGraph V} (h : G.IsAcyclic) :
    IsCactus G := fun _ _ c _ hc _ _ _ _ => (h c hc).elim

/-- the instances: a finite cactus and a start node -/
def CactusWorld := {w : GraphWorld // IsCactus w.G}

end RecolourableCactus

open RecolourableCactus OnceTrees

/-- **The model of the variant `recolourable-cactus`**: one agent without memory that sees colours
only, on every finite cactus; any node may be recoloured at any visit. -/
noncomputable def model_recolourable_cactus : Model where
  assumptions := [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"),
    ("memory", "oblivious"), ("network", "cactus"), ("ports", "none"),
    ("recolouring", "unrestricted"), ("termination", "return"), ("view", "neighbours")]
  World := CactusWorld
  Algo := BoundedViewAgent
  goal a w := a.agent.ExploresReturn w.1
  Solves a w := a.agent.ExploresReturn w.1
  team _ := 1
  size w := w.1.n
  edges w := w.1.m
  degree w := w.1.G.maxDegree
  agents _ := 1
  colours a := a.palette
  bits _ _ := 0
  time a w := sSup (runLengths a.agent w.1)
  timeBounded a w := ∃ B, a.agent.RunsWithin w.1 B
  diameter w := w.1.D

theorem model_recolourable_cactus_assumptions : model_recolourable_cactus.assumptions = Claims.exploration_recolourable.assumptions_recolourable_cactus := rfl

namespace RecolourableCactus

/-- Algorithm 2 (AC4), p. 8: `0 = init`, `1 = fin`, `2 = front`, `3 = path`; at a node coloured
`fin` (excluded in the paper) the agent stops -/
def ac4Rule (c : Fin 4) (M : Multiset (Fin 4)) : Fin 4 × ViewAct (Fin 4) :=
  if c = 1 then (1, .stop)
  else if 0 ∉ M ∧ 2 ∉ M ∧ 3 ∉ M then (1, .stop)          -- C1
  else if 1 ∉ M ∧ 2 ∉ M ∧ 3 ∉ M then (2, .move 0)        -- C2
  else if c = 0 then
    if 2 ∉ M ∧ 0 ∉ M then (1, .move 3)                   -- C3
    else if 0 ∉ M then (1, .move 2)                      -- C4
    else if 2 ∈ M ∧ 3 ∈ M then (3, .move 0)              -- C5
    else if 3 ∈ M then (2, .move 0)                      -- C6
    else if 2 ∈ M then (2, .move 2)                      -- C7
    else (1, .stop)                                      -- init and fin only: unreachable (p. 7)
  else if c = 2 then
    if 2 ∈ M then (3, .move 2)                           -- C8
    else if 0 ∈ M then (2, .move 0)                      -- C9
    else (1, .move 3)                                    -- C10
  else
    if 2 ∉ M ∧ 0 ∈ M then (2, .move 0)                   -- C11
    else if 2 ∈ M ∧ 0 ∈ M then (3, .move 0)              -- C12
    else if 2 ∈ M then (1, .move 2)                      -- C13
    else (1, .move 3)                                    -- C14

/-- the agent of Algorithm 2; its palette is the four colours, `c₀ = init` included -/
def ac4 : BoundedViewAgent := ⟨4, ⟨0, ac4Rule⟩⟩

/-- The path on `n + 1` nodes is a tree, via
`MobilityMatters.Survey.ExplorationRecolourable.Shared.pathGraph_isTree`. -/
theorem pathGraph_isTree (n : ℕ) : (SimpleGraph.pathGraph (n + 1)).IsTree :=
  MobilityMatters.Survey.ExplorationRecolourable.Shared.pathGraph_isTree n


/-- the path with `N + 1` nodes, started at an end -/
noncomputable def pathWorld (N : ℕ) : CactusWorld :=
  ⟨⟨N + 1, SimpleGraph.pathGraph (N + 1), Classical.decRel _, SimpleGraph.pathGraph_connected N, 0⟩,
    isCactus_of_isAcyclic (pathGraph_isTree N).2⟩

/-- the triangle, a cactus that is not a tree -/
def triangle : CactusWorld :=
  ⟨⟨3, ⊤, inferInstance, SimpleGraph.connected_top, 0⟩, by
    have key : ∀ ⦃u : Fin 3⦄ (c : (⊤ : SimpleGraph (Fin 3)).Walk u u), c.IsCycle →
        c.edges.toFinset = (⊤ : SimpleGraph (Fin 3)).edgeFinset := fun u c hc => by
      refine Finset.eq_of_subset_of_card_le (fun e he => ?_) ?_
      · exact SimpleGraph.mem_edgeFinset.2 (c.edges_subset_edgeSet (List.mem_toFinset.1 he))
      · rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
        exact le_trans (by decide) hc.three_le_length
    intro u v c d hc hd _ _ _
    rw [key c hc, key d hd]⟩

/-- the class of Theorem 13: at most one cycle (connected, `m ≤ n`), degrees at most three -/
def IsSubcubicPseudotree (w : CactusWorld) : Prop := w.1.m ≤ w.1.n ∧ w.1.G.maxDegree ≤ 3

/-- **[Hiraoka2026Block] Theorem 13, p. 15**, "No single rule with at most three colors explores every
subcubic pseudotree", as a uniform statement.  STATED ONLY: the source rests on a SAT certificate
(Lemma 14).  The class ranges over the cacti with `m ≤ n`; every pseudotree is a cactus (this is
not proved here). -/
def Theorem13 : Prop :=
  QuestionOnT model_recolourable_cactus IsSubcubicPseudotree .finite (.atMost fun _ => 3) .finite .finite


/-! ## The stack of the `front` and `path` nodes -/

section Stack

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
/-- Down a path in list form there is a walk to every node `x` from `b` on, through the edge `ab`. -/
theorem path_down : ∀ (R : List V) (z : V), (z :: R).IsChain G.Adj → (z :: R).Nodup →
    ∀ (a b : V) (B : List V), (a :: b :: B) <:+ z :: R → ∀ x ∈ b :: B,
    ∃ p : G.Walk z x, p.IsPath ∧ (∀ y ∈ p.support, y ∈ z :: R) ∧ s(a, b) ∈ p.edges ∧
      ∀ y, s(z, y) ∈ p.edges → R.head? = some y := by
  -- a path to every node of the list
  have base : ∀ (R : List V) (z : V), (z :: R).IsChain G.Adj → (z :: R).Nodup → ∀ x ∈ z :: R,
      ∃ p : G.Walk z x, p.IsPath ∧ ∀ y ∈ p.support, y ∈ z :: R := by
    intro R
    induction R with
    | nil =>
      intro z _ _ x hx
      obtain rfl := List.mem_singleton.1 hx
      exact ⟨.nil, .nil, fun y hy => by simpa using hy⟩
    | cons c R ih =>
      intro z hc hn x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨.nil, .nil, fun y hy => by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
          exact hy ▸ List.mem_cons_self⟩
      · rw [List.isChain_cons_cons] at hc
        obtain ⟨hz, hn'⟩ := List.nodup_cons.1 hn
        obtain ⟨p, hp, hs⟩ := ih c hc.2 hn' x hx
        refine ⟨.cons hc.1 p, hp.cons fun h => hz (hs _ h), fun y hy => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
        exact hy.elim (fun h => h ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (hs _ h)
  have extend : ∀ (R : List V) (z c x : V) (hzc : G.Adj z c) (p : G.Walk c x), p.IsPath →
      (∀ y ∈ p.support, y ∈ c :: R) → z ∉ c :: R →
      (SimpleGraph.Walk.cons hzc p).IsPath ∧
      (∀ y ∈ (SimpleGraph.Walk.cons hzc p).support, y ∈ z :: c :: R) ∧
      ∀ y, s(z, y) ∈ (SimpleGraph.Walk.cons hzc p).edges → (c :: R).head? = some y := by
    intro R z c x hzc p hp hs hz
    refine ⟨hp.cons fun h => hz (hs _ h), fun y hy => ?_, fun y hy => ?_⟩
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      exact hy.elim (fun h => h ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (hs _ h)
    · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
      rcases hy with hy | hy
      · rcases Sym2.eq_iff.1 hy with ⟨-, h⟩ | ⟨h, -⟩
        · rw [h]; rfl
        · exact (hzc.ne h).elim
      · exact (hz (hs _ (p.fst_mem_support_of_mem_edges hy))).elim
  intro R
  induction R with
  | nil =>
    intro z _ _ a b B h
    have := h.length_le
    simp at this
  | cons c R ih =>
    intro z hc hn a b B h x hx
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hz, hn'⟩ := List.nodup_cons.1 hn
    rcases List.suffix_cons_iff.1 h with h | h
    · injection h with h1 h2
      injection h2 with h2 h3
      subst h1 h2 h3
      obtain ⟨p, hp, hs⟩ := base _ _ hc.2 hn' x hx
      obtain ⟨e1, e2, e3⟩ := extend _ _ _ _ hc.1 p hp hs hz
      exact ⟨_, e1, e2, by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self, e3⟩
    · obtain ⟨p, hp, hs, he, -⟩ := ih c hc.2 hn' a b B h x hx
      obtain ⟨e1, e2, e3⟩ := extend _ _ _ _ hc.1 p hp hs hz
      exact ⟨_, e1, e2, by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he, e3⟩

omit [DecidableEq V] in
/-- The chord `vx` closes a cycle, through every edge of the path above `x`. -/
theorem cycle_of_chord {R : List V} {v c : V} (hc : (v :: c :: R).IsChain G.Adj)
    (hn : (v :: c :: R).Nodup) {a b : V} {B : List V} (hs : (a :: b :: B) <:+ v :: c :: R)
    {x : V} (hx : x ∈ b :: B) (hxc : x ≠ c) (hvx : G.Adj v x) :
    ∃ C : G.Walk x x, C.IsCycle ∧ (∀ y ∈ C.support, y ∈ v :: c :: R) ∧ s(a, b) ∈ C.edges ∧
      s(x, v) ∈ C.edges := by
  obtain ⟨p, hp, h1, h2, h3⟩ := path_down _ _ hc hn a b B hs x hx
  refine ⟨.cons hvx.symm p, (SimpleGraph.Walk.cons_isCycle_iff p hvx.symm).2 ⟨hp, fun h => ?_⟩,
    fun y hy => ?_, ?_, ?_⟩
  · have := h3 x (by rwa [Sym2.eq_swap] at h)
    exact hxc (Option.some.inj this).symm
  · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
    exact hy.elim (fun h => h ▸ h1 _ p.end_mem_support) (h1 _)
  · rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ h2
  · rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self

/-- **The one use of the cactus condition**: if the top `v` is adjacent to a node `x` below its
predecessor, no node `a` between them is adjacent to a node below its own predecessor `b`: the two
cycles would share the edge `ab`, and only one of them contains `v`. -/
theorem no_two_chords (hG : IsCactus G) {v w : V} {L : List V}
    (hc : (v :: w :: L).IsChain G.Adj) (hn : (v :: w :: L).Nodup) {x : V} (hx : x ∈ L)
    (hvx : G.Adj v x) {a b : V} {B : List V} (hs : (a :: b :: B) <:+ w :: L) (hxB : x ∈ b :: B)
    {y : V} (hy : y ∈ B) (hay : G.Adj a y) : False := by
  obtain ⟨hv, hn'⟩ := List.nodup_cons.1 hn
  have hxw : x ≠ w := fun h => (List.nodup_cons.1 hn').1 (h ▸ hx)
  have hs' : (a :: b :: B) <:+ v :: w :: L := List.suffix_cons_iff.2 (Or.inr hs)
  obtain ⟨C, hC, -, hC1, hC2⟩ := cycle_of_chord hc hn hs' hxB hxw hvx
  have hnB := hn.sublist hs'.sublist
  have hyb : y ≠ b := fun h => (List.nodup_cons.1 (List.nodup_cons.1 hnB).2).1 (h ▸ hy)
  obtain ⟨D, hD, hD0, hD1, -⟩ := cycle_of_chord (hc.suffix hs') hnB List.suffix_rfl
    (List.mem_cons_of_mem _ hy) hyb hay
  have he := hG C D hC hD _ hC1 hD1
  have : s(x, v) ∈ D.edges := List.mem_toFinset.1 (he ▸ List.mem_toFinset.2 hC2)
  exact hv (hs.subset (hD0 _ (D.snd_mem_support_of_mem_edges this)))

/-- `v`, on top of the list `L`, is *closing*: it is adjacent to a node below its predecessor -/
def Cl (G : SimpleGraph V) (v : V) (L : List V) : Prop := ∃ x ∈ L.tail, G.Adj v x

/-- **The stack** (top first): a path down to the start; the predecessor of a closing node is
`front`, every other node below the top is `path`. -/
def Good (G : SimpleGraph V) (s : V) (col : V → Fin 4) : List V → Prop
  | [] => False
  | [v] => v = s
  | v :: w :: L => G.Adj v w ∧ (Cl G v (w :: L) → col w = 2) ∧ (¬ Cl G v (w :: L) → col w = 3) ∧
      Good G s col (w :: L)

variable {s : V} {col : V → Fin 4}

omit [DecidableEq V] in
theorem Good.isChain : ∀ {L : List V}, Good G s col L → L.IsChain G.Adj
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, h => List.isChain_cons_cons.2 ⟨h.1, h.2.2.2.isChain⟩

omit [DecidableEq V] in
theorem Good.congr {col' : V → Fin 4} : ∀ {L : List V}, Good G s col L →
    (∀ x ∈ L.tail, col' x = col x) → Good G s col' L
  | [], h, _ => h
  | [_], h, _ => h
  | _ :: w :: _, h, he => by
    have hw : col' w = col w := he w List.mem_cons_self
    exact ⟨h.1, fun hc => hw.trans (h.2.1 hc), fun hc => hw.trans (h.2.2.1 hc),
      h.2.2.2.congr fun x hx => he x (List.mem_cons_of_mem _ hx)⟩

omit [DecidableEq V] in
/-- the node above `x` fixes the colour of `x` -/
theorem Good.above : ∀ {L : List V} {w x : V}, Good G s col (w :: L) → x ∈ L →
    ∃ a B, (a :: x :: B) <:+ w :: L ∧ (¬ Cl G a (x :: B) → col x = 3)
  | [], _, _, _, hx => (List.not_mem_nil hx).elim
  | c :: L, w, x, h, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w, L, List.suffix_rfl, h.2.2.1⟩
    · obtain ⟨a, B, h1, h2⟩ := h.2.2.2.above hx
      exact ⟨a, B, List.suffix_cons_iff.2 (Or.inr h1), h2⟩

/-- A stack neighbour below the predecessor is `path`. -/
theorem Good.path_of_adj (hG : IsCactus G) {v w : V} {L : List V} (h : Good G s col (w :: L))
    (hvw : G.Adj v w) (hn : (v :: w :: L).Nodup) {x : V} (hx : x ∈ L) (hvx : G.Adj v x) :
    col x = 3 := by
  obtain ⟨a, B, h1, h2⟩ := h.above hx
  exact h2 fun ⟨y, hy, hay⟩ => no_two_chords hG (List.isChain_cons_cons.2 ⟨hvw, h.isChain⟩) hn hx hvx
    h1 List.mem_cons_self hy hay

/-- The predecessor of a closing node is not closing. -/
theorem Good.not_cl (hG : IsCactus G) {v w : V} {L : List V} (h : Good G s col (w :: L))
    (hvw : G.Adj v w) (hn : (v :: w :: L).Nodup) (hc : Cl G v (w :: L)) : ¬ Cl G w L := by
  rintro ⟨y, hy, hwy⟩
  obtain ⟨x, hx, hvx⟩ := hc
  cases L with
  | nil => exact List.not_mem_nil hy
  | cons b B =>
    exact no_two_chords hG (List.isChain_cons_cons.2 ⟨hvw, h.isChain⟩) hn hx hvx
      List.suffix_rfl hx hy hwy

/-- What a colouring satisfies when `L` is the stack: `L` lists the nodes coloured `front` or `path`,
and a node coloured `fin` has no neighbour coloured `init`. -/
structure Base (G : SimpleGraph V) (s : V) (col : V → Fin 4) (L : List V) : Prop where
  /-- the colours below the top -/
  good : Good G s col L
  /-- no node twice -/
  nodup : L.Nodup
  /-- the stack is the set of the nodes coloured `front` or `path` -/
  mem : ∀ v, v ∈ L ↔ col v = 2 ∨ col v = 3
  /-- a `fin` node has no `init` neighbour -/
  fin : ∀ v u, col v = 1 → G.Adj v u → col u ≠ 0

theorem Base.recolour {t : V} {R : List V} (h : Base G s col (t :: R)) {e : Fin 4}
    (he : e = 2 ∨ e = 3) : Base G s (Function.update col t e) (t :: R) := by
  have ht := (List.nodup_cons.1 h.nodup).1
  refine ⟨h.good.congr fun x hx => Function.update_of_ne (fun hxt : x = t => ht (hxt ▸ hx)) _ _, h.nodup,
    fun v => ?_, fun v u hv hvu => ?_⟩
  · by_cases hvt : v = t
    · subst hvt; simp [he]
    · rw [Function.update_of_ne hvt]; exact h.mem v
  · by_cases hvt : v = t
    · subst hvt
      rw [Function.update_self] at hv
      rcases he with rfl | rfl <;> exact absurd hv (by decide)
    · rw [Function.update_of_ne hvt] at hv
      by_cases hut : u = t
      · subst hut; rw [Function.update_self]; rcases he with rfl | rfl <;> decide
      · rw [Function.update_of_ne hut]; exact h.fin v u hv hvu

theorem fin_update {p : V} (h : ∀ v u, col v = 1 → G.Adj v u → col u ≠ 0)
    (h0 : ∀ u, G.Adj p u → col u ≠ 0) :
    ∀ v u, Function.update col p 1 v = 1 → G.Adj v u → Function.update col p 1 u ≠ 0 := by
  intro v u hv hvu
  by_cases hup : u = p
  · subst hup; rw [Function.update_self]; decide
  · rw [Function.update_of_ne hup]
    by_cases hvp : v = p
    · subst hvp; exact h0 u hvu
    · rw [Function.update_of_ne hvp] at hv; exact h v u hv hvu

/-- the top is completed -/
theorem Base.pop {t w : V} {R : List V} (h : Base G s col (t :: w :: R))
    (h0 : ∀ u, G.Adj t u → col u ≠ 0) : Base G s (Function.update col t 1) (w :: R) := by
  obtain ⟨ht, hn⟩ := List.nodup_cons.1 h.nodup
  refine ⟨h.good.2.2.2.congr fun x hx => Function.update_of_ne
    (fun hxt : x = t => ht (hxt ▸ List.mem_cons_of_mem _ hx)) _ _, hn, fun v => ?_, fin_update h.fin h0⟩
  by_cases hvt : v = t
  · subst hvt; simp [ht]
  · rw [Function.update_of_ne hvt, ← h.mem v]; simp [hvt]

/-- a new node is completed at once -/
theorem Base.skip {u : V} {L : List V} (h : Base G s col L) (hu : col u = 0)
    (h0 : ∀ v, G.Adj u v → col v ≠ 0) : Base G s (Function.update col u 1) L := by
  have huL : u ∉ L := fun hm => by
    rcases (h.mem u).1 hm with h | h <;> rw [hu] at h <;> exact absurd h (by decide)
  refine ⟨h.good.congr fun x hx => Function.update_of_ne
    (fun hxu : x = u => huL (hxu ▸ List.mem_of_mem_tail hx)) _ _, h.nodup, fun v => ?_, fin_update h.fin h0⟩
  by_cases hvu : v = u
  · subst hvu; simp [huL]
  · rw [Function.update_of_ne hvu]; exact h.mem v

/-- a new node is put on the stack -/
theorem Base.push {u t : V} {R : List V} (h : Base G s col (t :: R)) (hu : col u = 0)
    (hut : G.Adj u t) {e : Fin 4} (he : e = 2 ∨ e = 3) (h2 : Cl G u (t :: R) → col t = 2)
    (h3 : ¬ Cl G u (t :: R) → col t = 3) :
    Base G s (Function.update col u e) (u :: t :: R) := by
  have huL : u ∉ t :: R := fun hm => by
    rcases (h.mem u).1 hm with h | h <;> rw [hu] at h <;> exact absurd h (by decide)
  have hg : Good G s col (u :: t :: R) := ⟨hut, h2, h3, h.good⟩
  refine ⟨hg.congr fun x hx => Function.update_of_ne (fun hxu : x = u => huL (hxu ▸ hx)) _ _,
    List.nodup_cons.2 ⟨huL, h.nodup⟩, fun v => ?_, fun v x hv hvx => ?_⟩
  · by_cases hvu : v = u
    · subst hvu; simp [he]
    · rw [Function.update_of_ne hvu, ← h.mem v]; simp [hvu]
  · by_cases hxu : x = u
    · subst hxu; rw [Function.update_self]; rcases he with rfl | rfl <;> decide
    · rw [Function.update_of_ne hxu]
      by_cases hvu : v = u
      · subst hvu
        rw [Function.update_self] at hv
        rcases he with rfl | rfl <;> exact absurd hv (by decide)
      · rw [Function.update_of_ne hvu] at hv; exact h.fin v x hv hvx

/-- The stack neighbours of a closing node `p`: the predecessor `w` is `front`, the others `path`. -/
theorem Base.nbr_cl (hG : IsCactus G) {p w : V} {L Q : List V} (hb : Base G s col Q)
    (hQ : ∀ x ∈ Q, x = p ∨ x ∈ w :: L) (h : Good G s col (w :: L)) (hpw : G.Adj p w)
    (hn : (p :: w :: L).Nodup) (u : V) (hu : G.Adj p u) (h2 : col u = 2) : u = w := by
  rcases hQ u ((hb.mem u).2 (Or.inl h2)) with h' | h'
  · exact (hu.ne h'.symm).elim
  · rcases List.mem_cons.1 h' with h' | h'
    · exact h'
    · rw [h.path_of_adj hG hpw hn h' hu] at h2; exact absurd h2 (by decide)

omit [DecidableEq V] in
/-- A node that is not closing has no stack neighbour but its predecessor. -/
theorem Base.nbr_not_cl {p w : V} {L Q : List V} (hb : Base G s col Q)
    (hQ : ∀ x ∈ Q, x = p ∨ x ∈ w :: L) (hcl : ¬ Cl G p (w :: L)) (u : V) (hu : G.Adj p u)
    (h2 : col u = 2 ∨ col u = 3) : u = w := by
  rcases hQ u ((hb.mem u).2 h2) with h' | h'
  · exact (hu.ne h'.symm).elim
  · rcases List.mem_cons.1 h' with h' | h'
    · exact h'
    · exact (hcl ⟨u, h', hu⟩).elim

/-! ## The invariant and one step -/

variable [Fintype V]

/-- the number of `init` nodes -/
def inits (col : V → Fin 4) : ℕ := (Finset.univ.filter fun v => col v = 0).card

theorem inits_update_of_ne {p : V} {e : Fin 4} (hp : col p ≠ 0) (he : e ≠ 0) :
    inits (Function.update col p e) = inits col := by
  unfold inits
  congr 1
  ext v
  by_cases hv : v = p
  · subst hv; simp [hp, he]
  · simp [Function.update_of_ne hv]

theorem inits_update {p : V} {e : Fin 4} (hp : col p = 0) (he : e ≠ 0) :
    inits (Function.update col p e) + 1 = inits col := by
  unfold inits
  rw [← Finset.card_erase_add_one (s := Finset.univ.filter fun v => col v = 0)
    (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩)]
  congr 2
  ext v
  by_cases hv : v = p
  · subst hv; simp [he]
  · simp [hv]

/-- **The invariant**, with a bound `k` on the number of the steps left.  The agent is on the top `t`
of the stack; or on a new `init` node next to the top; or on `t` between Rules C7 and C8, when the
new node `u` and `t` are both `front`. -/
def Inv (G : SimpleGraph V) (s p : V) (col : V → Fin 4) (k : ℕ) : Prop :=
  (∃ R, Base G s col (p :: R) ∧ (Cl G p R → col p = 3) ∧ k = 4 * inits col + R.length) ∨
  (∃ t R, Base G s col (t :: R) ∧ (Cl G t R → col t = 3) ∧ (¬ Cl G t R → col t = 2) ∧ G.Adj p t ∧
    col p = 0 ∧ k + 1 = 4 * inits col + R.length) ∨
  (∃ u R, Base G s (Function.update col p 3) (u :: p :: R) ∧ col p = 2 ∧ col u = 2 ∧ ¬ Cl G p R ∧
    ¬ Cl G u (p :: R) ∧ k = 4 * inits col + R.length + 2)

/-- One use of the rule at the node `p` that sees `M`: the agent goes on, to a neighbour that exists,
and every choice of the adversary keeps the invariant; or it stops at the start, and no other node is
`init`. -/
def Prog (G : SimpleGraph V) (s p : V) (col : V → Fin 4) (k : ℕ) (r : Fin 4 × ViewAct (Fin 4)) :
    Prop :=
  (∃ d, r.2 = .move d ∧ (∃ u, G.Adj p u ∧ col u = d) ∧
    ∀ u, G.Adj p u → col u = d → ∃ k' < k, Inv G s u (Function.update col p r.1) k') ∨
  (r.2 = .stop ∧ p = s ∧ ∀ v, v = s ∨ col v ≠ 0)

/-- a request with only one possible target -/
theorem Prog.of_unique {p w : V} {k : ℕ} {e d : Fin 4} (hw : G.Adj p w) (hd : col w = d)
    (hu : ∀ u, G.Adj p u → col u = d → u = w)
    (h : ∃ k' < k, Inv G s w (Function.update col p e) k') : Prog G s p col k (e, .move d) :=
  Or.inl ⟨d, rfl, ⟨w, hw, hd⟩, fun u h1 h2 => by rw [hu u h1 h2]; exact h⟩

variable {M : Multiset (Fin 4)}

/-- from the top of the stack -/
theorem prog_top (hG : IsCactus G) (hcon : G.Connected) {p : V} {k : ℕ}
    (hM : ∀ i, i ∈ M ↔ ∃ u, G.Adj p u ∧ col u = i) {R : List V} (hb : Base G s col (p :: R))
    (hcl : Cl G p R → col p = 3) (hk : k = 4 * inits col + R.length) :
    Prog G s p col k (ac4Rule (col p) M) := by
  have hp : col p = 2 ∨ col p = 3 := (hb.mem p).1 List.mem_cons_self
  have hp0 : col p ≠ 0 := by rcases hp with h | h <;> rw [h] <;> decide
  have hp1 : col p ≠ 1 := by rcases hp with h | h <;> rw [h] <;> decide
  have hsub : ∀ x ∈ p :: R, x = p ∨ x ∈ R := fun x hx => List.mem_cons.1 hx
  by_cases h0 : (0 : Fin 4) ∈ M
  · -- an `init` neighbour is left
    have hgo : ∀ e : Fin 4, e = 2 ∨ e = 3 → (Cl G p R → e = 3) → (¬ Cl G p R → e = 2) →
        Prog G s p col k (e, .move 0) := by
      intro e he h3 h2
      have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> decide
      refine Or.inl ⟨0, rfl, (hM 0).1 h0, fun u hu hu0 => ?_⟩
      have hpos : 0 < inits col := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu0⟩⟩
      refine ⟨k - 1, by omega, Or.inr (Or.inl ⟨p, R, hb.recolour he, ?_, ?_, hu.symm, ?_, ?_⟩)⟩
      · rw [Function.update_self]; exact h3
      · rw [Function.update_self]; exact h2
      · rw [Function.update_of_ne hu.ne']; exact hu0
      · rw [inits_update_of_ne hp0 he0]; omega
    by_cases hc : Cl G p R
    · have h3 := hcl hc
      have h2 : (2 : Fin 4) ∈ M := by
        cases R with
        | nil => obtain ⟨x, hx, -⟩ := hc; exact (List.not_mem_nil hx).elim
        | cons w L => exact (hM 2).2 ⟨w, hb.good.1, hb.good.2.1 hc⟩
      have : ac4Rule (col p) M = (3, .move 0) := by simp [ac4Rule, h3, h2, h0]
      rw [this]
      exact hgo 3 (Or.inr rfl) (fun _ => rfl) (fun h => (h hc).elim)
    · have h2 : (2 : Fin 4) ∉ M := fun h => by
        obtain ⟨u, hu, hu2⟩ := (hM 2).1 h
        cases R with
        | nil =>
          exact hu.ne' (List.mem_singleton.1 ((hb.mem u).2 (Or.inl hu2)))
        | cons w L =>
          have := hb.nbr_not_cl hsub hc u hu (Or.inl hu2)
          rw [this, hb.good.2.2.1 hc] at hu2
          exact absurd hu2 (by decide)
      have : ac4Rule (col p) M = (2, .move 0) := by
        rcases hp with h | h <;> simp [ac4Rule, h, h2, h0]
      rw [this]
      exact hgo 2 (Or.inl rfl) (fun h => (hc h).elim) (fun _ => rfl)
  · have h0' : ∀ u, G.Adj p u → col u ≠ 0 := fun u hu h => h0 ((hM 0).2 ⟨u, hu, h⟩)
    cases R with
    | nil =>
      -- the stop
      have hps : p = s := hb.good
      have hno : ∀ i : Fin 4, i = 2 ∨ i = 3 → i ∉ M := fun i hi h => by
        obtain ⟨u, hu, hui⟩ := (hM i).1 h
        exact hu.ne' (List.mem_singleton.1 ((hb.mem u).2 (by rw [hui]; exact hi)))
      have : ac4Rule (col p) M = (1, .stop) := by
        simp [ac4Rule, hp1, h0, hno 2 (Or.inl rfl), hno 3 (Or.inr rfl)]
      rw [this]
      refine Or.inr ⟨rfl, hps, fun v => ?_⟩
      have key : v = p ∨ col v = 1 := by
        have hr := (hcon.preconnected p v).some
        have : ∀ {a b : V}, G.Walk a b → a = p ∨ col a = 1 → b = p ∨ col b = 1 := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a c b hac q ih =>
            intro ha
            refine ih ?_
            have hc0 : col c ≠ 0 := by
              rcases ha with rfl | ha
              · exact h0' c hac
              · exact hb.fin a c ha hac
            by_cases hcs : col c = 2 ∨ col c = 3
            · exact Or.inl (List.mem_singleton.1 ((hb.mem c).2 hcs))
            · right
              generalize col c = i at hc0 hcs
              revert i; decide
        exact this hr (Or.inl rfl)
      rcases key with h | h
      · exact Or.inl (h.trans hps)
      · exact Or.inr (by rw [h]; decide)
    | cons w L =>
      have hpw : G.Adj p w := hb.good.1
      have hw := hb.good.2.2.2
      have hwp : w ≠ p := hpw.ne'
      have hdone : ∀ c : Fin 4, col w = c → (Cl G w L → c = 3) →
          ∃ k' < k, Inv G s w (Function.update col p 1) k' := fun c hc h3 => by
        refine ⟨_, ?_, Or.inl ⟨L, hb.pop h0', fun h => ?_, rfl⟩⟩
        · rw [inits_update_of_ne hp0 (by decide), hk, List.length_cons]; omega
        · rw [Function.update_of_ne hwp, hc]; exact h3 h
      by_cases hc : Cl G p (w :: L)
      · have hw2 := hb.good.2.1 hc
        have h2 : (2 : Fin 4) ∈ M := (hM 2).2 ⟨w, hpw, hw2⟩
        have : ac4Rule (col p) M = (1, .move 2) := by simp [ac4Rule, hcl hc, h2, h0]
        rw [this]
        exact .of_unique hpw hw2 (hb.nbr_cl hG hsub hw hpw hb.nodup)
          (hdone 2 hw2 fun h => (hw.not_cl hG hpw hb.nodup hc h).elim)
      · have hw3 := hb.good.2.2.1 hc
        have h3 : (3 : Fin 4) ∈ M := (hM 3).2 ⟨w, hpw, hw3⟩
        have h2 : (2 : Fin 4) ∉ M := fun h => by
          obtain ⟨u, hu, hu2⟩ := (hM 2).1 h
          rw [hb.nbr_not_cl hsub hc u hu (Or.inl hu2), hw3] at hu2
          exact absurd hu2 (by decide)
        have : ac4Rule (col p) M = (1, .move 3) := by
          rcases hp with h | h <;> simp [ac4Rule, h, h2, h3, h0]
        rw [this]
        exact .of_unique hpw hw3 (fun u hu hu3 => hb.nbr_not_cl hsub hc u hu (Or.inr hu3))
          (hdone 3 hw3 fun _ => rfl)

/-- from a new node -/
theorem prog_new (hG : IsCactus G) {p : V} {k : ℕ}
    (hM : ∀ i, i ∈ M ↔ ∃ u, G.Adj p u ∧ col u = i) {t : V} {R : List V} (hb : Base G s col (t :: R))
    (hcl : Cl G t R → col t = 3) (hcl' : ¬ Cl G t R → col t = 2) (hpt : G.Adj p t) (hp : col p = 0)
    (hk : k + 1 = 4 * inits col + R.length) :
    Prog G s p col k (ac4Rule (col p) M) := by
  have hpL : p ∉ t :: R := fun hm => by
    rcases (hb.mem p).1 hm with h | h <;> rw [hp] at h <;> exact absurd h (by decide)
  have hn : (p :: t :: R).Nodup := List.nodup_cons.2 ⟨hpL, hb.nodup⟩
  have hsub : ∀ x ∈ t :: R, x = p ∨ x ∈ t :: R := fun x hx => Or.inr hx
  have htp : t ≠ p := hpt.ne'
  have hi : ∀ e : Fin 4, e ≠ 0 → inits (Function.update col p e) + 1 = inits col :=
    fun e he => inits_update hp he
  -- the node is completed
  have hback : (0 : Fin 4) ∉ M → ∃ k' < k, Inv G s t (Function.update col p 1) k' := fun h0 => by
    refine ⟨_, ?_, Or.inl ⟨R, hb.skip hp fun u hu h => h0 ((hM 0).2 ⟨u, hu, h⟩), fun h => ?_, rfl⟩⟩
    · have := hi 1 (by decide); omega
    · rw [Function.update_of_ne htp]; exact hcl h
  -- the node goes on the stack and the agent goes on to the next new node
  have hon : ∀ e : Fin 4, e = 2 ∨ e = 3 → (0 : Fin 4) ∈ M → (Cl G p (t :: R) → e = 3) →
      (¬ Cl G p (t :: R) → e = 2) → (Cl G p (t :: R) → col t = 2) →
      (¬ Cl G p (t :: R) → col t = 3) → Prog G s p col k (e, .move 0) := by
    intro e he h0 h3 h2 ht2 ht3
    have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> decide
    refine Or.inl ⟨0, rfl, (hM 0).1 h0, fun u hu hu0 => ?_⟩
    have h1 := hi e he0
    have hu0' : Function.update col p e u = 0 := by rw [Function.update_of_ne hu.ne']; exact hu0
    have hpos : 0 < inits (Function.update col p e) :=
      Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu0'⟩⟩
    refine ⟨4 * inits (Function.update col p e) + (R.length + 1) - 1, by omega,
      Or.inr (Or.inl ⟨p, t :: R, hb.push hp hpt he ht2 ht3, ?_, ?_, hu.symm, hu0', ?_⟩)⟩
    · rw [Function.update_self]; exact h3
    · rw [Function.update_self]; exact h2
    · show _ = 4 * inits (Function.update col p e) + _
      rw [List.length_cons]; omega
  by_cases hc : Cl G p (t :: R)
  · have ht2 := hcl' (hb.good.not_cl hG hpt hn hc)
    have h2 : (2 : Fin 4) ∈ M := (hM 2).2 ⟨t, hpt, ht2⟩
    have h3 : (3 : Fin 4) ∈ M := by
      obtain ⟨x, hx, hpx⟩ := hc
      exact (hM 3).2 ⟨x, hpx, hb.good.path_of_adj hG hpt hn hx hpx⟩
    by_cases h0 : (0 : Fin 4) ∈ M
    · have : ac4Rule (col p) M = (3, .move 0) := by simp [ac4Rule, hp, h2, h3, h0]
      rw [this]
      exact hon 3 (Or.inr rfl) h0 (fun _ => rfl) (fun h => (h hc).elim) (fun _ => ht2)
        (fun h => (h hc).elim)
    · have : ac4Rule (col p) M = (1, .move 2) := by simp [ac4Rule, hp, h2, h0]
      rw [this]
      exact .of_unique hpt ht2 (hb.nbr_cl hG hsub hb.good hpt hn) (hback h0)
  · by_cases hct : Cl G t R
    · have ht3 := hcl hct
      have h3 : (3 : Fin 4) ∈ M := (hM 3).2 ⟨t, hpt, ht3⟩
      have h2 : (2 : Fin 4) ∉ M := fun h => by
        obtain ⟨u, hu, hu2⟩ := (hM 2).1 h
        rw [hb.nbr_not_cl hsub hc u hu (Or.inl hu2), ht3] at hu2
        exact absurd hu2 (by decide)
      by_cases h0 : (0 : Fin 4) ∈ M
      · have : ac4Rule (col p) M = (2, .move 0) := by simp [ac4Rule, hp, h2, h3, h0]
        rw [this]
        exact hon 2 (Or.inl rfl) h0 (fun h => (hc h).elim) (fun _ => rfl) (fun h => (hc h).elim)
          (fun _ => ht3)
      · have : ac4Rule (col p) M = (1, .move 3) := by simp [ac4Rule, hp, h2, h3, h0]
        rw [this]
        exact .of_unique hpt ht3 (fun u hu hu3 => hb.nbr_not_cl hsub hc u hu (Or.inr hu3)) (hback h0)
    · have ht2 := hcl' hct
      have h2 : (2 : Fin 4) ∈ M := (hM 2).2 ⟨t, hpt, ht2⟩
      have h3 : (3 : Fin 4) ∉ M := fun h => by
        obtain ⟨u, hu, hu3⟩ := (hM 3).1 h
        rw [hb.nbr_not_cl hsub hc u hu (Or.inr hu3), ht2] at hu3
        exact absurd hu3 (by decide)
      have huniq : ∀ u, G.Adj p u → col u = 2 → u = t :=
        fun u hu hu2 => hb.nbr_not_cl hsub hc u hu (Or.inl hu2)
      by_cases h0 : (0 : Fin 4) ∈ M
      · have : ac4Rule (col p) M = (2, .move 2) := by simp [ac4Rule, hp, h2, h3, h0]
        rw [this]
        refine .of_unique hpt ht2 huniq ⟨_, ?_, Or.inr (Or.inr ⟨p, R, ?_, ?_, ?_, hct, hc, rfl⟩)⟩
        · have := hi 2 (by decide); omega
        · rw [Function.update_comm htp.symm]
          refine (hb.recolour (Or.inr rfl)).push ?_ hpt (Or.inl rfl) (fun h => (hc h).elim)
            fun _ => Function.update_self _ _ _
          rw [Function.update_of_ne htp.symm]; exact hp
        · rw [Function.update_of_ne htp]; exact ht2
        · exact Function.update_self _ _ _
      · have : ac4Rule (col p) M = (1, .move 2) := by simp [ac4Rule, hp, h2, h0]
        rw [this]
        exact .of_unique hpt ht2 huniq (hback h0)

/-- **One step keeps the invariant.** -/
theorem Inv.prog (hG : IsCactus G) (hcon : G.Connected) {p : V} {k : ℕ} (h : Inv G s p col k)
    (hM : ∀ i, i ∈ M ↔ ∃ u, G.Adj p u ∧ col u = i) : Prog G s p col k (ac4Rule (col p) M) := by
  rcases h with ⟨R, hb, hcl, hk⟩ | ⟨t, R, hb, h3, h2, hpt, hp, hk⟩ |
    ⟨u, R, hb, hp, hu, hcp, hcu, hk⟩
  · exact prog_top hG hcon hM hb hcl hk
  · exact prog_new hG hM hb h3 h2 hpt hp hk
  · have hup : G.Adj u p := hb.good.1
    have h2 : (2 : Fin 4) ∈ M := (hM 2).2 ⟨u, hup.symm, hu⟩
    have : ac4Rule (col p) M = (3, .move 2) := by simp [ac4Rule, hp, h2]
    rw [this]
    refine .of_unique hup.symm hu (fun v hv hv2 => ?_)
      ⟨4 * inits col + R.length + 1, by omega, Or.inl ⟨p :: R, hb, fun h => (hcu h).elim, ?_⟩⟩
    · have hv2' : Function.update col p 3 v = 2 := by rw [Function.update_of_ne hv.ne']; exact hv2
      rcases List.mem_cons.1 ((hb.mem v).2 (Or.inl hv2')) with h | h
      · exact h
      · rcases List.mem_cons.1 h with h | h
        · exact (hv.ne h.symm).elim
        · cases R with
          | nil => exact (List.not_mem_nil h).elim
          | cons w L =>
            rcases List.mem_cons.1 h with h | h
            · rw [h, hb.good.2.2.2.2.2.1 hcp] at hv2'; exact absurd hv2' (by decide)
            · exact (hcp ⟨v, h, hv⟩).elim
    · rw [inits_update_of_ne (by rw [hp]; decide) (by decide), List.length_cons]; omega

/-- the first use of the rule, when every node is `init` -/
theorem prog_start (hcon : G.Connected) (hM : ∀ i, i ∈ M ↔ ∃ u, G.Adj s u ∧ (0 : Fin 4) = i) :
    Prog G s s (fun _ => 0) (4 * (Fintype.card V - 1)) (ac4Rule 0 M) := by
  have h1 : (1 : Fin 4) ∉ M := fun h => by obtain ⟨_, -, h⟩ := (hM 1).1 h; exact absurd h (by decide)
  have h2 : (2 : Fin 4) ∉ M := fun h => by obtain ⟨_, -, h⟩ := (hM 2).1 h; exact absurd h (by decide)
  have h3 : (3 : Fin 4) ∉ M := fun h => by obtain ⟨_, -, h⟩ := (hM 3).1 h; exact absurd h (by decide)
  by_cases h0 : (0 : Fin 4) ∈ M
  · have : ac4Rule 0 M = (2, .move 0) := by simp [ac4Rule, h0, h1, h2, h3]
    rw [this]
    obtain ⟨u0, hu0⟩ := (hM 0).1 h0
    refine Or.inl ⟨0, rfl, ⟨u0, hu0⟩, fun u hu _ => ?_⟩
    have hcard : inits (fun _ : V => (0 : Fin 4)) = Fintype.card V := by simp [inits]
    have hi := inits_update (col := fun _ : V => (0 : Fin 4)) (p := s) (e := 2) rfl (by decide)
    rw [hcard] at hi
    have hnt : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨s, u, hu.ne⟩
    have hncl : ¬ Cl G s [] := fun ⟨x, hx, _⟩ => List.not_mem_nil hx
    refine ⟨4 * (Fintype.card V - 1) - 1, by omega, Or.inr (Or.inl ⟨s, [], ⟨rfl, List.nodup_singleton _,
      fun v => ?_, fun v x hv hvx => ?_⟩, fun h => (hncl h).elim, fun _ => Function.update_self _ _ _,
      hu.symm, Function.update_of_ne hu.ne' _ _, by simp only [List.length_nil]; omega⟩)⟩
    · by_cases hv : v = s
      · subst hv; simp
      · simp [hv]
    · by_cases hv' : v = s
      · subst hv'; rw [Function.update_self] at hv; exact absurd hv (by decide)
      · rw [Function.update_of_ne hv'] at hv; exact absurd hv (by decide)
  · have : ac4Rule 0 M = (1, .stop) := by simp [ac4Rule, h0, h2, h3]
    rw [this]
    refine Or.inr ⟨rfl, rfl, fun v => Or.inl ?_⟩
    by_contra hv
    have : Nontrivial V := ⟨v, s, hv⟩
    obtain ⟨u, hu⟩ := hcon.preconnected.exists_adj_of_nontrivial s
    exact h0 ((hM 0).2 ⟨u, hu, rfl⟩)

end Stack

/-- **[Hiraoka2026Block] Theorem 6, p. 10, on cacti**: Algorithm 2 explores every cactus from every
start, against every adversary, with four colours; every run has at most `4(n-1)` steps (the source:
`O(n)`; the constant is ours). -/
theorem ac4_solves (w : CactusWorld) :
    ac4.agent.ExploresReturn w.1 ∧ ac4.agent.RunsWithin w.1 (4 * (w.1.n - 1)) := by
  obtain ⟨w, hG⟩ := w
  show ac4.agent.ExploresReturn w ∧ ac4.agent.RunsWithin w (4 * (w.n - 1))
  -- `Prog` holds along every run
  have key : ∀ ρ T, ac4.agent.IsRun w ρ T → ∃ k, T + k ≤ 4 * (w.n - 1) ∧
      Prog w.G w.start (ρ T).pos (ρ T).col k (ac4.agent.act (ρ T)) := by
    intro ρ T
    induction T with
    | zero =>
      intro hr
      refine ⟨4 * (w.n - 1), by omega, ?_⟩
      rw [hr.1]
      have := prog_start (G := w.G) (s := w.start) (M := ViewAgent.nbrs (ac4.agent.start w)) w.conn
        fun i => ViewAgent.mem_nbrs
      rwa [Fintype.card_fin] at this
    | succ T ih =>
      intro hr
      obtain ⟨k, hk, hP⟩ := ih ⟨hr.1, fun t ht => hr.2 t (by omega)⟩
      have hs := hr.2 T (Nat.lt_succ_self T)
      generalize ρ (T + 1) = c' at hs
      cases hs with
      | stay h =>
        rcases hP with ⟨d, hd, -⟩ | ⟨hd, -⟩ <;> rw [h] at hd <;> cases hd
      | @move d u h hu hd =>
        rcases hP with ⟨d', hd', -, hall⟩ | ⟨hd', -⟩
        · rw [h] at hd'; cases hd'
          obtain ⟨k', hk', hI⟩ := hall u hu hd
          exact ⟨k', by omega, hI.prog hG w.conn fun i => ViewAgent.mem_nbrs
            (c := (⟨u, Function.update (ρ T).col (ρ T).pos (ac4.agent.act (ρ T)).1⟩ :
              ViewAgent.Conf (Fin 4) w))⟩
        · rw [h] at hd'; cases hd'
  have hB : ac4.agent.RunsWithin w (4 * (w.n - 1)) := fun ρ T hr => by
    obtain ⟨k, hk, -⟩ := key ρ T hr; omega
  refine ⟨⟨hB.no_infinite, fun ρ T hr hend => ?_⟩, hB⟩
  obtain ⟨k, -, ⟨d, hd, ⟨u, hu, hud⟩, -⟩ | ⟨h1, h2, h3⟩⟩ := key ρ T hr
  · exact (hend ⟨_, .move hd hu hud⟩).elim
  · refine ⟨h1, h2, fun v => ?_⟩
    rcases h3 v with rfl | hv
    · exact ⟨T, le_rfl, h2⟩
    · exact OnceTrees.visited_of_coloured hr v T le_rfl hv

/-- Some run of a solver has at least `n - 1` steps. -/
theorem size_le_of_run {a : BoundedViewAgent} {w : GraphWorld} (h : a.agent.ExploresReturn w) :
    ∃ T ∈ runLengths a.agent w, w.n ≤ T + 1 := by
  rcases a.agent.exists_maximal w with hinf | ⟨ρ, T, hr, hm⟩
  · exact (h.1 hinf).elim
  · refine ⟨T, ⟨ρ, hr⟩, ?_⟩
    have hv := (h.2 ρ T hr hm).2.2
    choose f hf hfv using hv
    have hinj : Function.Injective (fun v => (⟨f v, Nat.lt_succ_of_le (hf v)⟩ : Fin (T + 1))) := by
      intro u v huv
      have : f u = f v := congrArg Fin.val huv
      rw [← hfv u, ← hfv v, this]
    simpa using Fintype.card_le_of_injective _ hinj


/-- **Every solver with bounded time needs `n - 1` steps**, on every instance. -/
theorem size_le_time {a : BoundedViewAgent} {w : CactusWorld}
    (h : model_recolourable_cactus.Solves a w) (hb : model_recolourable_cactus.timeBounded a w) :
    w.1.n ≤ model_recolourable_cactus.time a w + 1 := by
  obtain ⟨T, hT, hn⟩ := size_le_of_run h
  obtain ⟨B, hB⟩ := hb
  have : T ≤ sSup (runLengths a.agent w.1) := le_csSup ⟨B, fun _ ⟨ρ, hr⟩ => hB ρ _ hr⟩ hT
  exact hn.trans (Nat.succ_le_succ this)

/-- the one-node graph -/
def oneNode : CactusWorld :=
  ⟨⟨1, ⊥, fun _ _ => .isFalse id, (SimpleGraph.IsTree.of_subsingleton).connected, 0⟩,
    isCactus_of_isAcyclic SimpleGraph.IsTree.of_subsingleton.2⟩

/-- the agent that stops at once -/
def stopper : BoundedViewAgent := ⟨1, ⟨0, fun c _ => (c, .stop)⟩⟩

/-- **An algorithm that fails**: stop at once.  It solves only the one-node graph. -/
theorem stopper_solves_iff (w : CactusWorld) :
    model_recolourable_cactus.Solves stopper w ↔ w.1.n = 1 := by
  have hno : ∀ c : ViewAgent.Conf (Fin 1) w.1, ¬ ∃ c', stopper.agent.Step c c' :=
    fun c => (ViewAgent.no_step_iff _ c).2 (Or.inl rfl)
  constructor
  · intro h
    obtain ⟨T, ⟨ρ, hr⟩, hT⟩ := size_le_of_run h
    have h0 : T = 0 := by
      by_contra hne
      exact hno _ ⟨_, hr.2 0 (Nat.pos_of_ne_zero hne)⟩
    have := w.1.start.pos
    omega
  · intro hn
    have : Subsingleton (Fin w.1.n) := by rw [hn]; infer_instance
    refine ⟨?_, fun ρ T _ _ => ⟨rfl, Subsingleton.elim _ _,
      fun v => ⟨0, Nat.zero_le _, Subsingleton.elim _ _⟩⟩⟩
    rintro ⟨ρ, hρ⟩
    exact hno _ ⟨_, (hρ 1).2 0 Nat.one_pos⟩

end RecolourableCactus

/-! ## The rows -/

/-- **The shape until 29 Dec 2026 of the row `lb_Hiraoka2026Block_recolourable_cactus_0`** (`Needs … 4`), with its statement
written out, **is false**: it is per instance, and the agent that stops at once solves the one-node
graph with one colour.  This does not touch Theorem 13, which is uniform. -/
theorem lb_Hiraoka2026Block_recolourable_cactus_0_false :
    ¬ ∀ (alg : BoundedViewAgent) (w : CactusWorld), model_recolourable_cactus.admits alg w →
      alg.palette < 4 → ¬ alg.agent.ExploresReturn w.1 :=
  fun h => h stopper oneNode trivial (show 1 < 4 by omega) ((stopper_solves_iff oneNode).2 rfl)

/-- **The row `lb_Bojko2022Dual_recolourable_cactus_1`**: time `Ω(n)`, since a solver visits every
node; the instances are the paths. -/
theorem lb_Bojko2022Dual_recolourable_cactus_1_at_model :
    Claims.exploration_recolourable.obligation_lb_Bojko2022Dual_recolourable_cactus_1
      model_recolourable_cactus model_recolourable_cactus_assumptions := by
  intro a hs
  refine ⟨1, one_pos, fun N => ⟨pathWorld N, trivial, Nat.le_succ N, ?_⟩⟩
  by_cases hb : model_recolourable_cactus.timeBounded a (pathWorld N)
  · right
    have := size_le_time (hs _ trivial) hb
    show (pathWorld N).1.n ≤ 1 * _ + 1
    rw [one_mul]; exact this
  · exact Or.inl hb

/-- the time of Algorithm 2 on a cactus with `n` nodes is at most `4(n-1)` -/
theorem RecolourableCactus.ac4_time (w : CactusWorld) :
    model_recolourable_cactus.time ac4 w ≤ 4 * (w.1.n - 1) :=
  csSup_le ⟨0, fun _ => ac4.agent.start w.1, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun _ ⟨ρ, hr⟩ => (ac4_solves w).2 ρ _ hr

/-- **The row `Hiraoka2026Block_recolourable_cactus_1`**: Theorem 6 on cacti, by Algorithm 2. -/
theorem Hiraoka2026Block_recolourable_cactus_1_at_model :
    Claims.exploration_recolourable.obligation_Hiraoka2026Block_recolourable_cactus_1
      model_recolourable_cactus model_recolourable_cactus_assumptions := by
  refine ⟨ac4, 4, ⟨oneNode, trivial, trivial⟩, fun _ _ => le_refl 4, fun _ _ => rfl,
    ⟨⟨4, fun w _ => ?_⟩, fun w _ => ⟨_, (ac4_solves w).2⟩⟩, fun w _ => (ac4_solves w).1⟩
  have h1 := ac4_time w
  show model_recolourable_cactus.time ac4 w ≤ 4 * w.1.n + 4
  omega

/-- **The row `optimal_memory_recolourable_cactus`**: zero bits, the same claim. -/
theorem optimal_memory_recolourable_cactus_at_model :
    Claims.exploration_recolourable.obligation_optimal_memory_recolourable_cactus
      model_recolourable_cactus model_recolourable_cactus_assumptions :=
  Hiraoka2026Block_recolourable_cactus_1_at_model

/-- **The row `optimal_time_recolourable_cactus`**: `Θ(n)`.  It does not need Theorem 13. -/
theorem optimal_time_recolourable_cactus_at_model :
    Claims.exploration_recolourable.obligation_optimal_time_recolourable_cactus
      model_recolourable_cactus model_recolourable_cactus_assumptions := by
  refine ⟨Hiraoka2026Block_recolourable_cactus_1_at_model, fun a hs => ?_⟩
  obtain ⟨c, hc, hN⟩ := lb_Bojko2022Dual_recolourable_cactus_1_at_model a fun w hw => hs w hw trivial
  exact ⟨c, hc, fun N => let ⟨w, h1, h2, h3⟩ := hN N; ⟨w, h1, trivial, h2, h3⟩⟩

/-- **The statement of the row `Takahashi2025Recolorable_recolourable_cactus_0`** (at most five
colours), **proved with Algorithm 2 of [Hiraoka2026Block]**, which has four: the palette bound is
monotone.  It is not the five-colour algorithm of [Takahashi2025Recolorable] (Theorem 3, p. 15), which
is not formalised here. -/
theorem five_colours_recolourable_cactus_at_model :
    Claims.exploration_recolourable.obligation_Takahashi2025Recolorable_recolourable_cactus_0
      model_recolourable_cactus model_recolourable_cactus_assumptions :=
  ⟨ac4, 0, ⟨oneNode, trivial, trivial⟩, fun _ _ => (by decide : 4 ≤ 5), fun _ _ => rfl, trivial,
    fun w _ => (ac4_solves w).1⟩

/-- **The generated open question, its statement written out, is false at this model**: it ranges
over the cacti, where four colours are enough.  The survey's question is about φ-free graphs and
graphs of maximum degree three; it stays open. -/
theorem open_recolourable_cactus_exploration_recolourable_0_false :
    ¬ Question model_recolourable_cactus Bound.finite (Bound.atMost (fun _ => 4)) Bound.finite
      Bound.finite :=
  fun hq => hq ⟨ac4, trivial, fun _ => le_refl 4, trivial, trivial, ⟨oneNode, trivial⟩,
    fun w _ => (ac4_solves w).1⟩

/-- **The row `optimal_colours_recolourable_cactus` follows from Theorem 13**, which is only stated. -/
theorem optimal_colours_recolourable_cactus_of_theorem13 (h' : Theorem13) :
    Claims.exploration_recolourable.obligation_optimal_colours_recolourable_cactus
      model_recolourable_cactus model_recolourable_cactus_assumptions := by
  refine ⟨⟨ac4, le_refl 4, ⟨oneNode, trivial⟩, fun w _ => (ac4_solves w).1⟩, fun a hs => ?_⟩
  by_contra hlt
  have h3 : a.palette ≤ 3 := Nat.lt_succ_iff.1 (not_le.1 hlt)
  refine h' ⟨a, 0, ⟨oneNode, ⟨trivial, trivial⟩, ?_, ?_⟩, fun _ _ => h3, trivial, trivial,
    fun w _ => hs w trivial⟩
  · rw [show oneNode.1.m = 0 from
      @GraphWorld.m_eq_zero oneNode.1 (inferInstanceAs (Subsingleton (Fin 1)))]
    exact Nat.zero_le _
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
    have := oneNode.1.G.degree_lt_card_verts v
    rw [Fintype.card_fin] at this
    exact this.le.trans (by decide)

end MobilityMatters.Survey.ExplorationRecolourable
