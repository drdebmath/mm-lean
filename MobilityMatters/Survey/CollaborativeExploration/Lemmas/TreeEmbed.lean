module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.TraversalTrace
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeAsyncGlobal
public import MobilityMatters.Assemble.CollaborativeExplorationCore
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Logic.Equiv.List

@[expose] public section

/-!
# A width-`w` layered instance as a tree instance of the model `tree_async_global` (hub task #1180, P4c)

Contract #1180, rulings (a), (c), (d), approved 7 Dec 2026. The instance of Cos25 v2 Lemma 5.2
(p.10, App. B.2 p.18) in the model: the tree `⋃_t T(L t)` (`LayeredTree.Instance.nodes`) plus one
**sentinel** leaf hung under a node `u*` of the final layer, on `Fin n` nodes, port bound `w + 2`
(at most `w` children, the parent, the sentinel), with the team `k` at the root.

`TreeEmb` is the graph data; `TreeEmb.inst` the instance of the model; `TreeEmb.Good` what the phase
run needs (admitted, `n ≤ L + 1`, depth `≤ D + 1`, the node map is injective and misses only the
sentinel, invalid ports lead back to the node, a valid port leads to a tree neighbour or, only at
`u*`, to the sentinel); `AgreeFamily` the indistinguishability input of ruling (c): at a node
**settled** at time `t` (in `T(L(≤ t))`, not at or below a node of `L t`) the degree, the arrival
ports, the node label and the neighbours (as nodes) depend only on the history `L(≤ t)`.
Suggested construction: port `0` of a non-root node to its parent, ports `1, 2, …` (from `0` at the
root) to its children in the order of their last coordinate, the sentinel on the last port of `u*`,
invalid ports to the node itself with `rev = id`, node labels `2 · encode u` (sentinel `1`).

| Lean | content | status |
|---|---|---|
| `TreeEmb`, `TreeEmb.inst` | the graph data, the instance (team `k`, all at `node []`, labels visible) | definition |
| `TreeEmb.Good`, `Settled`, `AgreeFamily` | the properties the phase run reads | definition |
| `exists_treeEmb` | a family of good, history-determined embeddings exists | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeEmbed

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.LayeredTree
open MobilityMatters.Survey.CollaborativeExploration.TraversalTrace

/-! ## Helpers: a parent function gives a tree; layers; the ports on codes -/


/-- The graph of a parent function. -/
def parentGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) (par : V → V) (h : V → ℕ) (hp : ∀ x, x ≠ r → h (par x) < h x) :
    SimpleGraph V where
  Adj x y := (x ≠ r ∧ par x = y) ∨ (y ≠ r ∧ par y = x)
  symm := ⟨fun _ _ hxy => Or.symm hxy⟩
  loopless := ⟨fun x hx => by
    rcases hx with ⟨hx, he⟩ | ⟨hx, he⟩ <;>
    · have := hp x hx
      rw [he] at this
      omega⟩

/-- A walk from `x` to the root `r` in the parent graph, following `par` at each non-root step. The hypothesis `hp` says the height `h` strictly decreases along a parent step, so induction on `h x` terminates; the walk has length at most `h x`. -/
theorem parentGraph_walk {V : Type*} [Fintype V] [DecidableEq V] (r : V) (par : V → V) (h : V → ℕ) (hp : ∀ x, x ≠ r → h (par x) < h x)
    (x : V) : ∃ q : (parentGraph r par h hp).Walk x r, q.length ≤ h x := by
  induction hx : h x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hxr : x = r
    · subst hxr; exact ⟨.nil, by simp⟩
    · have hlt := hp x hxr
      obtain ⟨q, hq⟩ := ih (h (par x)) (by omega) (par x) rfl
      have hadj : (parentGraph r par h hp).Adj x (par x) := Or.inl ⟨hxr, rfl⟩
      exact ⟨.cons hadj q, by simp; omega⟩

/-- The parent graph is a tree. Connectivity comes from `parentGraph_walk`: every vertex is joined to the root. The edge count is `Fintype.card V - 1`, via the bijection sending each non-root `x` to the edge `{x, par x}`; injectivity uses `hp`, so two distinct vertices cannot give the same undirected edge. -/
theorem parentGraph_isTree {V : Type*} [Fintype V] [DecidableEq V] (r : V) (par : V → V) (h : V → ℕ)
    (hp : ∀ x, x ≠ r → h (par x) < h x) : (parentGraph r par h hp).IsTree := by
  classical
  set G := parentGraph r par h hp
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun a b => ?_, ⟨r⟩⟩
    obtain ⟨qa, -⟩ := parentGraph_walk r par h hp a
    obtain ⟨qb, -⟩ := parentGraph_walk r par h hp b
    exact ⟨qa.append qb.reverse⟩
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩
  let f : {x : V // x ≠ r} → G.edgeSet := fun x =>
    ⟨s(x.1, par x.1), by
      rw [SimpleGraph.mem_edgeSet]; exact Or.inl ⟨x.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      simp only [f, Subtype.mk.injEq, Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have a1 := hp x hx
        have a2 := hp y hy
        rw [h2] at a1
        rw [← h1] at a2
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases he with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact ⟨⟨a, ha⟩, by simp [f, hb]⟩
        · refine ⟨⟨b, hb⟩, ?_⟩
          simp only [f, Subtype.mk.injEq, ha]
          exact Sym2.eq_swap
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
  omega

/-- The distance from the root `r` to `x` is at most the height `h x`: `parentGraph_walk` gives a walk of that length from `x` to `r`, and `SimpleGraph.dist_le` bounds distance by walk length (using `SimpleGraph.dist_comm`). -/
theorem parentGraph_dist {V : Type*} [Fintype V] [DecidableEq V] (r : V) (par : V → V) (h : V → ℕ)
    (hp : ∀ x, x ≠ r → h (par x) < h x) (x : V) : (parentGraph r par h hp).dist r x ≤ h x := by
  obtain ⟨q, hq⟩ := parentGraph_walk r par h hp x
  rw [SimpleGraph.dist_comm]
  exact (SimpleGraph.dist_le q).trans hq


/-! ## Layers -/

/-- Membership in `active L`, the union of the initial segments (`List.inits`) of the nodes of `L`: `u` is active for `L` exactly when `u` is a prefix (`<+:`) of some `ℓ ∈ L`. -/
theorem mem_active' {L : Finset Node} {u : Node} : u ∈ active L ↔ ∃ ℓ ∈ L, u <+: ℓ := by
  unfold active; simp [Finset.mem_biUnion, List.mem_inits]

/-- Membership in `I.nodes`, the union of `active (I.layer s)` over `s ≤ I.len`: `u` is a node of the instance exactly when it is active for some layer up to `I.len`. -/
theorem mem_nodes' {I : Instance} {u : Node} :
    u ∈ I.nodes ↔ ∃ s ≤ I.len, u ∈ active (I.layer s) := by
  unfold Instance.nodes
  simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

/-- `I.nodes` is prefix-closed: if `v ∈ I.nodes` and `u` is a prefix of `v`, then `u` is a prefix of the same layer node witnessing `v`, so `u ∈ I.nodes` by the same layer. -/
theorem nodes_prefix {I : Instance} {u v : Node} (hv : v ∈ I.nodes) (h : u <+: v) :
    u ∈ I.nodes := by
  obtain ⟨s, hs, hv⟩ := mem_nodes'.1 hv
  obtain ⟨ℓ, hℓ, hvℓ⟩ := mem_active'.1 hv
  exact mem_nodes'.2 ⟨s, hs, mem_active'.2 ⟨ℓ, hℓ, h.trans hvℓ⟩⟩

/-- Ancestors across layers: for `s ≤ s' ≤ I.len`, every `v` in the later layer `I.layer s'` has an ancestor in the earlier layer `I.layer s`. Proved by induction on `s'`, stepping down with `Instance.mono`, which says each layer is `LayerGe` the next. -/
theorem layer_anc (I : Instance) {s s' : ℕ} (hss : s ≤ s') (hs' : s' ≤ I.len) :
    ∀ v ∈ I.layer s', ∃ a ∈ I.layer s, a <+: v := by
  induction s', hss using Nat.le_induction with
  | base => exact fun v hv => ⟨v, hv, List.prefix_refl v⟩
  | succ s' hle ih =>
    intro v hv
    obtain ⟨a', ha', hav⟩ := I.mono s' (by omega) v hv
    obtain ⟨a, ha, haa⟩ := ih (by omega) a' ha'
    exact ⟨a, ha, haa.trans hav⟩

/-- The children of `u` in `N`, as last coordinates. -/
noncomputable def kids (N : Finset Node) (u : Node) : Finset ℕ :=
  N.preimage (fun p => u ++ [p]) (by intro a _ b _ h; simpa using h)

/-- Membership in the child set `kids N u`: a last coordinate `p` is a child of `u` in `N` exactly when the one-step extension `u ++ [p]` lies in `N`. This is `Finset.mem_preimage` for the defining preimage. -/
theorem mem_kids {N : Finset Node} {u : Node} {p : ℕ} : p ∈ kids N u ↔ u ++ [p] ∈ N := by
  unfold kids; exact Finset.mem_preimage

/-- The width bound on children: if every layer of `I` has at most `w` nodes (`hI : I.WidthLe w`), then `u` has at most `w` children in `I.nodes`. Distinct child extensions are injected into a single layer — the first layer after the last one containing an ancestor of `u` (or `u` itself) — whose cardinality is at most `w`. -/
theorem kids_card (I : Instance) (w : ℕ) (hI : I.WidthLe w) (u : Node) :
    (kids I.nodes u).card ≤ w := by
  classical
  let P : ℕ → Prop := fun s => ∃ ℓ ∈ I.layer s, ℓ <+: u
  have hP0 : P 0 := ⟨[], by rw [I.layer_zero]; simp, List.nil_prefix⟩
  set s0 := Nat.findGreatest P I.len with hs0
  have hPs : P s0 := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hs0le : s0 ≤ I.len := Nat.findGreatest_le _
  have key : ∀ p ∈ kids I.nodes u, s0 < I.len ∧ ∃ ℓ ∈ I.layer (s0 + 1), u ++ [p] <+: ℓ := by
    intro p hp
    rw [mem_kids] at hp
    obtain ⟨s, hs, hc⟩ := mem_nodes'.1 hp
    obtain ⟨ℓ, hℓ, hcℓ⟩ := mem_active'.1 hc
    by_cases hss : s ≤ s0
    · exfalso
      obtain ⟨ℓ', hℓ', hℓ'u⟩ := hPs
      obtain ⟨a, ha, haℓ'⟩ := layer_anc I hss hs0le ℓ' hℓ'
      have hup : u <+: u ++ [p] := List.prefix_append _ _
      have heq : a = ℓ := I.isLayer s hs a ha ℓ hℓ ((haℓ'.trans hℓ'u).trans (hup.trans hcℓ))
      subst heq
      have h1 := (haℓ'.trans hℓ'u).length_le
      have h2 := hcℓ.length_le
      simp at h2
      omega
    · refine ⟨by omega, ?_⟩
      obtain ⟨a, ha, haℓ⟩ := layer_anc I (show s0 + 1 ≤ s by omega) hs ℓ hℓ
      rcases List.prefix_or_prefix_of_prefix haℓ hcℓ with hac | hca
      · rw [List.prefix_concat_iff] at hac
        rcases hac with hac | hac
        · exact ⟨a, ha, hac ▸ List.prefix_refl _⟩
        · exfalso
          exact Nat.findGreatest_is_greatest (show s0 < s0 + 1 by omega) (by omega)
            ⟨a, ha, hac⟩
      · exact ⟨a, ha, hca⟩
  rcases (kids I.nodes u).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
  · rw [he]; simp
  have hlt := (key p0 hp0).1
  let f : ℕ → Node := fun p =>
    if hq : ∃ ℓ ∈ I.layer (s0 + 1), u ++ [p] <+: ℓ then Classical.choose hq else []
  have hfs : ∀ p ∈ kids I.nodes u, f p ∈ I.layer (s0 + 1) ∧ u ++ [p] <+: f p := by
    intro p hp
    have hq := (key p hp).2
    simp only [f, dite_cond_eq_true (eq_true hq)]
    exact Classical.choose_spec hq
  refine (Finset.card_le_card_of_injOn f ?_ ?_).trans (hI (s0 + 1) hlt)
  · intro p hp; exact (hfs p hp).1
  · intro p hp q hq hpq
    have h1 := (hfs p hp).2
    have h2 := (hfs q hq).2
    rw [hpq] at h1
    have : u ++ [p] = u ++ [q] := by
      rcases List.prefix_or_prefix_of_prefix h1 h2 with h | h
      · exact h.eq_of_length (by simp)
      · exact (h.eq_of_length (by simp)).symm
    simpa using this

/-! ## Settled nodes -/

/-! ## The ports, on codes `Option Node` (`none` is the sentinel) -/


/-- The child last-coordinates of `u` in `N` as a sorted list, in increasing order: `(kids N u).sort (· ≤ ·)`. Ports for children index into this list, so child order is by last coordinate. -/
noncomputable def K (N : Finset Node) (u : Node) : List ℕ := (kids N u).sort (· ≤ ·)

/-- The port offset at `u`: `0` at the root `[]`, where children start at port `0`, and `1` elsewhere, where port `0` is reserved for the parent. Child ports are `off u + i` for the `i`-th entry of `K N u`. -/
def off (u : Node) : ℕ := if u = [] then 0 else 1

/-- The target of port `p` at node `u`, with sentinel `us`: the outer `Option` is `none` for an invalid port, `some none` for the sentinel, and `some (some v)` for the node `v`. Port `0` at a non-root goes to the parent `u.dropLast`; the next `(K N u).length` ports go to children in `K` order; the port `off u + (K N u).length` goes to the sentinel only when `u = us`; anything else is `none`. -/
noncomputable def tgt (N : Finset Node) (us : Node) (u : Node) (p : ℕ) : Option (Option Node) :=
  if u ≠ [] ∧ p = 0 then some (some u.dropLast)
  else if h : p - off u < (K N u).length then some (some (u ++ [(K N u)[p - off u]]))
  else if p - off u = (K N u).length ∧ u = us then some none
  else none

/-- The degree of a code in the port scheme: the number of valid ports. The sentinel `none` has degree `1` (its only port, `0`, leads to `us`). For `some u`, the degree is the parent offset `off u` plus one port for each child in `K N u`, plus one more when `u = us`, for the port to the sentinel. -/
noncomputable def degC (N : Finset Node) (us : Node) : Option Node → ℕ
  | none => 1
  | some u => off u + (K N u).length + (if u = us then 1 else 0)

/-- The neighbour of a code along a port. From the sentinel `none`, port `0` leads to `some us` and every other port stays at `none`. From `some u`, this is `tgt N us u p`, defaulting to `some u` itself when `p` is an invalid port. -/
noncomputable def nbrC (N : Finset Node) (us : Node) : Option Node → ℕ → Option Node
  | none, p => if p = 0 then some us else none
  | some u, p => (tgt N us u p).getD (some u)

/-- The reverse port of a port, for returning along the same edge. From the sentinel `none`, port `0` maps to the sentinel port `off us + (K N us).length` of `us` and every other port maps to itself. From `some u`, an invalid port maps to itself; the sentinel port maps to `0`, the parent port of the sentinel; the parent port `0` of a non-root node maps to the child port of `u` in its parent; and every other valid port maps to `0`. -/
noncomputable def revC (N : Finset Node) (us : Node) : Option Node → ℕ → ℕ
  | none, p => if p = 0 then off us + (K N us).length else p
  | some u, p =>
    match tgt N us u p with
    | none => p
    | some none => 0
    | some (some _) => if u ≠ [] ∧ p = 0 then
        off u.dropLast + (K N u.dropLast).idxOf (u.getLast?.getD 0) else 0

/-- The parent code, ignoring whether the node lies in `N`. The sentinel `none` has parent `some us`; a node `some u` has parent `some u.dropLast` (the root `[]` is its own parent). -/
def parC (us : Node) : Option Node → Option Node
  | none => some us
  | some u => some u.dropLast

/-- A height used to order codes by distance from the root: the sentinel `none` has height `us.length + 1`, one below `us`, and a node `some u` has height `u.length`. -/
def hC (us : Node) : Option Node → ℕ
  | none => us.length + 1
  | some u => u.length

/-- Whether a code is good for the node set `N`: every node it names, if any, lies in `N`. The sentinel `none` is good for every `N`. -/
def GoodC (N : Finset Node) (o : Option Node) : Prop := ∀ u, o = some u → u ∈ N

/-- Membership in the sorted child list `K N u`: `c` occurs in `K N u` exactly when the one-step extension `u ++ [c]` lies in `N`. This is `mem_kids`, transported through `Finset.sort`. -/
theorem mem_K (N : Finset Node) {u : Node} {c : ℕ} : c ∈ K N u ↔ u ++ [c] ∈ N := by
  unfold K; rw [Finset.mem_sort, mem_kids]

/-- The sorted child list `K N u` has no duplicates, since it is the sort of the finset `kids N u`. -/
theorem K_nodup (N : Finset Node) (u : Node) : (K N u).Nodup := Finset.sort_nodup _ _

/-- The length of the sorted child list `K N u` is the cardinality of the child finset `kids N u`, since sorting does not change length. -/
theorem K_length (N : Finset Node) (u : Node) : (K N u).length = (kids N u).card := Finset.length_sort _

/-- The port offset `off u` does not exceed `p` whenever `p` is not the parent port `0` of a non-root node: at the root `off u = 0`, and at a non-root node the hypothesis forces `p ≠ 0`, so `p ≥ 1 = off u`. -/
theorem off_le {u : Node} {p : ℕ} (h : ¬ (u ≠ [] ∧ p = 0)) : off u ≤ p := by
  unfold off; split_ifs with hu
  · omega
  · have : p ≠ 0 := fun h0 => h ⟨hu, h0⟩
    omega

/-- At a non-root node `u ≠ []`, the port offset is `1`: port `0` is reserved for the parent and children start at port `1`. -/
theorem off_ne {u : Node} (hu : u ≠ []) : off u = 1 := by simp [off, hu]

/-- For a non-root node `u`, port `0` targets the parent node `u.dropLast`, returned as `some (some u.dropLast)`. -/
theorem tgt_parent (N : Finset Node) (us : Node) {u : Node} (hu : u ≠ []) : tgt N us u 0 = some (some u.dropLast) := by
  unfold tgt; rw [if_pos ⟨hu, rfl⟩]

/-- The `i`-th child port at `u`, namely `off u + i`, targets the `i`-th entry of the sorted child list `K N u`, returned as `some (some (u ++ [(K N u)[i]]))`. The hypothesis `hi` says that this entry exists. -/
theorem tgt_child (N : Finset Node) (us : Node) (u : Node) (i : ℕ) (hi : i < (K N u).length) :
    tgt N us u (off u + i) = some (some (u ++ [(K N u)[i]])) := by
  have h1 : ¬ (u ≠ [] ∧ off u + i = 0) := by
    rintro ⟨hu, h0⟩; rw [off_ne hu] at h0; omega
  have h2 : off u + i - off u = i := by omega
  unfold tgt
  rw [if_neg h1]
  simp only [h2, dif_pos hi]

/-- The sentinel port at the sentinel node `us`, namely `off us + (K N us).length`, targets the sentinel, returned as `some none`. -/
theorem tgt_sent (N : Finset Node) (us : Node) : tgt N us us (off us + (K N us).length) = some none := by
  have h1 : ¬ (us ≠ [] ∧ off us + (K N us).length = 0) := by
    rintro ⟨hu, h0⟩; rw [off_ne hu] at h0; omega
  have h2 : off us + (K N us).length - off us = (K N us).length := by omega
  unfold tgt
  rw [if_neg h1]
  simp [h2]

/-- Classification of a successful target: if `tgt N us u p` is `some o`, then either `p` is the parent port `0` of a non-root node and `o` is the parent `u.dropLast`, or `p` is a child port `off u + i` and `o` is the corresponding child `u ++ [(K N u)[i]]`, or `p` is the sentinel port at `us` and `o` is the sentinel `none`. -/
theorem tgt_cases (N : Finset Node) (us : Node) {u : Node} {p : ℕ} {o : Option Node} (h : tgt N us u p = some o) :
    (u ≠ [] ∧ p = 0 ∧ o = some u.dropLast) ∨
    (∃ i, ∃ hi : i < (K N u).length, p = off u + i ∧ o = some (u ++ [(K N u)[i]])) ∨
    (p = off u + (K N u).length ∧ u = us ∧ o = none) := by
  unfold tgt at h
  split_ifs at h with h1 h2 h3
  · exact Or.inl ⟨h1.1, h1.2, (Option.some.inj h).symm⟩
  · have := off_le h1
    exact Or.inr (Or.inl ⟨p - off u, h2, by omega, (Option.some.inj h).symm⟩)
  · have := off_le h1
    exact Or.inr (Or.inr ⟨by omega, h3.2, (Option.some.inj h).symm⟩)

/-- Port `p` at `u` has a target, i.e. `tgt N us u p` is `some o` for some `o`, exactly when `p` is below the degree `degC N us (some u)` of the code `some u`. -/
theorem tgt_some_iff (N : Finset Node) (us : Node) {u : Node} {p : ℕ} :
    (∃ o, tgt N us u p = some o) ↔ p < degC N us (some u) := by
  constructor
  · rintro ⟨o, h⟩
    rcases tgt_cases N us h with ⟨hu, rfl, -⟩ | ⟨i, hi, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · simp [degC, off, hu]
    · simp only [degC]; omega
    · simp [degC]
  · intro hp
    by_cases h1 : u ≠ [] ∧ p = 0
    · exact ⟨_, by rw [h1.2]; exact tgt_parent N us h1.1⟩
    have hoff := off_le h1
    by_cases h2 : p - off u < (K N u).length
    · exact ⟨_, by rw [show p = off u + (p - off u) by omega]; exact tgt_child N us u _ h2⟩
    · simp only [degC] at hp
      split_ifs at hp with hus
      · subst hus
        exact ⟨_, by rw [show p = off u + (K N u).length by omega]; exact tgt_sent N u⟩
      · omega

/-- Port `p` at `u` is invalid, i.e. `tgt N us u p = none`, exactly when `p` is at or above the degree `degC N us (some u)` of the code `some u`. -/
theorem tgt_none_iff (N : Finset Node) (us : Node) {u : Node} {p : ℕ} : tgt N us u p = none ↔ degC N us (some u) ≤ p := by
  rw [← not_lt, ← tgt_some_iff]
  constructor
  · rintro h ⟨o, ho⟩; rw [h] at ho; cases ho
  · intro h
    cases ht : tgt N us u p with
    | none => rfl
    | some o => exact absurd ⟨o, ht⟩ h


/-- Under ancestor-closedness of `N` (`hpre`) and `u ∈ N`, a successful target of a port at `u` that names a node names a node of `N`: a parent target uses `hpre`, a child target lies in `N` by `mem_K`. -/
theorem tgt_good {N : Finset Node} {us : Node} (hpre : ∀ v ∈ N, ∀ u, u <+: v → u ∈ N) {u : Node} (hu : u ∈ N) {p : ℕ}
    {v : Node} (h : tgt N us u p = some (some v)) : v ∈ N := by
  rcases tgt_cases N us h with ⟨-, -, ho⟩ | ⟨i, hi, -, ho⟩ | ⟨-, -, ho⟩
  · cases ho; exact hpre u hu _ (List.dropLast_prefix u)
  · cases ho; exact (mem_K N).1 (List.getElem_mem hi)
  · cases ho

/-- Stepping along any port preserves goodness: if the code `o` is good for `N` (`GoodC N o`) and, for the sentinel case, `us ∈ N`, then `nbrC N us o p` is good for `N`. An invalid port stays at the same code, and a valid port is handled by `tgt_good`. -/
theorem nbrC_good {N : Finset Node} {us : Node} (hpre : ∀ v ∈ N, ∀ u, u <+: v → u ∈ N) (hus : us ∈ N) {o : Option Node}
    (ho : GoodC N o) (p : ℕ) : GoodC N (nbrC N us o p) := by
  intro v hv
  cases o with
  | none =>
    simp only [nbrC] at hv
    split_ifs at hv
    · cases hv; exact hus
  | some u =>
    have hu := ho u rfl
    simp only [nbrC] at hv
    cases ht : tgt N us u p with
    | none => rw [ht] at hv; cases hv; exact hu
    | some a =>
      rw [ht] at hv
      cases hv
      exact tgt_good hpre hu ht

/-- The parent code preserves goodness: if `o` is good for `N` and `us ∈ N`, then `parC us o` is good for `N`, using ancestor-closedness (`hpre`) for a named node and `us ∈ N` for the sentinel. -/
theorem parC_good {N : Finset Node} {us : Node} (hpre : ∀ v ∈ N, ∀ u, u <+: v → u ∈ N) (hus : us ∈ N) {o : Option Node}
    (ho : GoodC N o) : GoodC N (parC us o) := by
  intro v hv
  cases o with
  | none => cases hv; exact hus
  | some u => cases hv; exact hpre u (ho u rfl) _ (List.dropLast_prefix u)

/-- Distinct valid ports from the same code lead to distinct neighbours: if `p` and `q` are both below `degC N us o` and their neighbours agree, then `p = q`. For the sentinel the degree is `1`, forcing both ports to be `0`. -/
theorem nbrC_inj {N : Finset Node} {us : Node} {o : Option Node} {p q : ℕ} (hp : p < degC N us o) (hq : q < degC N us o)
    (h : nbrC N us o p = nbrC N us o q) : p = q := by
  cases o with
  | none => simp only [degC] at hp hq; omega
  | some u =>
    obtain ⟨a, ha⟩ := (tgt_some_iff N us).2 hp
    obtain ⟨b, hb⟩ := (tgt_some_iff N us).2 hq
    simp only [nbrC, ha, hb, Option.getD_some] at h
    subst h
    rcases tgt_cases N us ha with ⟨hu, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨rfl, -, rfl⟩ <;>
    rcases tgt_cases N us hb with ⟨hu', rfl, he⟩ | ⟨j, hj, rfl, he⟩ | ⟨rfl, -, he⟩
    · rfl
    · exfalso
      have := congrArg (fun o => (o.getD []).length) he
      simp at this
    · cases he
    · exfalso
      have := congrArg (fun o => (o.getD []).length) he
      simp at this; omega
    · simp only [Option.some.injEq, List.append_cancel_left_eq, List.cons.injEq, and_true] at he
      have := (List.Nodup.getElem_inj_iff (K_nodup N u)).1 he
      omega
    · cases he
    · cases he
    · cases he
    · rfl

/-- The reverse port undoes a valid step: if `o` is good for `N` and `p` is below `degC N us o`, then `revC N us o p` is a valid port at the neighbour `nbrC N us o p` and stepping along it from there returns to `o`. -/
theorem revC_spec {N : Finset Node} {us : Node} (_hpre : ∀ v ∈ N, ∀ u, u <+: v → u ∈ N) {o : Option Node} (ho : GoodC N o)
    {p : ℕ} (hp : p < degC N us o) :
    revC N us o p < degC N us (nbrC N us o p) ∧ nbrC N us (nbrC N us o p) (revC N us o p) = o := by
  cases o with
  | none =>
    simp only [degC] at hp
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [nbrC, revC, if_true, degC]
    refine ⟨by simp, ?_⟩
    rw [tgt_sent]; rfl
  | some u =>
    have hu := ho u rfl
    obtain ⟨a, ha⟩ := (tgt_some_iff N us).2 hp
    rcases tgt_cases N us ha with ⟨hu0, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨rfl, hus', rfl⟩
    · obtain ⟨v, c, rfl⟩ : ∃ v c, u = v ++ [c] :=
        ⟨u.dropLast, u.getLast hu0, (List.dropLast_append_getLast hu0).symm⟩
      have hc : c ∈ K N v := (mem_K N).2 hu
      have hidx : (K N v).idxOf c < (K N v).length := List.idxOf_lt_length_of_mem hc
      have hrev : revC N us (some (v ++ [c])) 0 = off v + (K N v).idxOf c := by
        simp [revC, ha]
      have hnb : nbrC N us (some (v ++ [c])) 0 = some v := by
        simp [nbrC, ha]
      rw [hrev, hnb]
      refine ⟨by simp only [degC]; omega, ?_⟩
      simp only [nbrC]
      rw [tgt_child N us v _ hidx]
      simp [List.getElem_idxOf]
    · have hrev : revC N us (some u) (off u + i) = 0 := by
        simp only [revC, ha]
        rw [if_neg]
        rintro ⟨hu0, h0⟩; rw [off_ne hu0] at h0; omega
      have hnb : nbrC N us (some u) (off u + i) = some (u ++ [(K N u)[i]]) := by
        simp [nbrC, ha]
      rw [hrev, hnb]
      refine ⟨by simp [degC, off], ?_⟩
      simp only [nbrC]
      rw [tgt_parent N us (by simp)]
      simp
    · have hrev : revC N us (some u) (off u + (K N u).length) = 0 := by
        simp only [revC, ha]
      have hnb : nbrC N us (some u) (off u + (K N u).length) = none := by
        simp [nbrC, ha]
      rw [hrev, hnb]
      exact ⟨by simp [degC], by simp [nbrC, hus']⟩

/-- An invalid port is a self-loop and is its own reverse: if `p` is at or above the degree `degC N us o`, then `nbrC N us o p = o` and `revC N us o p = p`. -/
theorem nbrC_invalid {N : Finset Node} {us : Node} {o : Option Node} {p : ℕ} (hp : degC N us o ≤ p) :
    nbrC N us o p = o ∧ revC N us o p = p := by
  cases o with
  | none =>
    simp only [degC] at hp
    have : p ≠ 0 := by omega
    simp [nbrC, revC, this]
  | some u =>
    have ht := (tgt_none_iff N us).2 hp
    simp [nbrC, revC, ht]

/-- Adjacency of codes is the parent relation: for good codes `o1` and `o2`, there is a valid port from `o1` to `o2` exactly when one is the parent of the other, with the named node being a non-root (`≠ some []`) in the direction taken. -/
theorem adj_code {N : Finset Node} {us : Node} (_hpre : ∀ v ∈ N, ∀ u, u <+: v → u ∈ N) (_hus : us ∈ N) {o1 o2 : Option Node}
    (h1 : GoodC N o1) (h2 : GoodC N o2) :
    (∃ p, p < degC N us o1 ∧ nbrC N us o1 p = o2) ↔
      (o1 ≠ some [] ∧ parC us o1 = o2) ∨ (o2 ≠ some [] ∧ parC us o2 = o1) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    cases o1 with
    | none =>
      simp only [degC] at hp
      have hp0 : p = 0 := by omega
      subst hp0
      left; simp [nbrC, parC]
    | some u =>
      obtain ⟨a, ha⟩ := (tgt_some_iff N us).2 hp
      have hn : nbrC N us (some u) p = a := by simp [nbrC, ha]
      rw [hn]
      rcases tgt_cases N us ha with ⟨hu0, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨rfl, hus', rfl⟩
      · left; simp [parC, hu0]
      · right; simp [parC]
      · right; simp [parC, hus']
  · rintro (⟨hne, rfl⟩ | ⟨hne, rfl⟩)
    · cases o1 with
      | none => exact ⟨0, by simp [degC], by simp [nbrC, parC]⟩
      | some u =>
        have hu0 : u ≠ [] := fun h => hne (by rw [h])
        have ht := tgt_parent N us hu0
        exact ⟨0, (tgt_some_iff N us).1 ⟨_, ht⟩, by simp [nbrC, parC, ht]⟩
    · cases o2 with
      | none =>
        have ht := tgt_sent N us
        exact ⟨_, (tgt_some_iff N us).1 ⟨_, ht⟩, by simp [nbrC, parC, ht]⟩
      | some y =>
        have hy := h2 y rfl
        have hy0 : y ≠ [] := fun h => hne (by rw [h])
        obtain ⟨v, c, rfl⟩ : ∃ v c, y = v ++ [c] :=
          ⟨y.dropLast, y.getLast hy0, (List.dropLast_append_getLast hy0).symm⟩
        have hc : c ∈ K N v := (mem_K N).2 hy
        have hidx : (K N v).idxOf c < (K N v).length := List.idxOf_lt_length_of_mem hc
        have ht := tgt_child N us v _ hidx
        have hdl : (v ++ [c]).dropLast = v := by simp
        simp only [parC, hdl]
        refine ⟨_, (tgt_some_iff N us).1 ⟨_, ht⟩, ?_⟩
        simp [nbrC, ht, List.getElem_idxOf]


/-- The **graph data** of a tree instance for the layered instance `I`, port bound `w + 2`: the
port graph on `Fin n`, the simple graph, the node labels, the node of each node of `I`, the
sentinel. -/
structure TreeEmb (w : ℕ) (I : Instance) where
  n : ℕ
  G : PortGraph (Fin n) (w + 2)
  H : SimpleGraph (Fin n)
  hAdj : DecidableRel H.Adj
  compat : ∀ v x, H.Adj v x ↔ ∃ p : Fin (w + 2), p.val < G.degree v ∧ G.nbr v p = x
  nodeLabel : Fin n ↪ ℕ
  node : Node → Fin n
  sentinel : Fin n

/-- The **instance of the model**: team `k`, every robot at `node []` (the root), robot labels
`0, …, k-1`, node labels visible. -/
def TreeEmb.inst {w : ℕ} {I : Instance} (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) :
    GraphAgentInstance where
  n := E.n
  D := w + 2
  G := E.G
  H := E.H
  hAdj := E.hAdj
  compat := E.compat
  team := k
  hteam := hk
  start := fun _ => E.node []
  labels := fun i => i.val
  blackHole := E.node []
  goodCount := k
  hgoodCount := le_refl k
  weights := fun _ => 0
  treasure := E.node []
  labelBound := 0
  nodeLabel := E.nodeLabel
  labelsVisible := true

/-- The tree instance is **good** for `I` and the team `k`. -/
def TreeEmb.Good {w : ℕ} {I : Instance} (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) : Prop :=
  (∀ a : model_tree_async_global.Algo, model_tree_async_global.admits a (E.inst k hk)) ∧
  E.n ≤ I.length + 1 ∧
  MobilityMatters.Assemble.CollaborativeExploration.depth (E.inst k hk) ≤ I.depth + 1 ∧
  (∀ u ∈ I.nodes, ∀ v ∈ I.nodes, E.node u = E.node v → u = v) ∧
  (∀ u ∈ I.nodes, E.node u ≠ E.sentinel) ∧
  (∀ x : Fin E.n, x = E.sentinel ∨ ∃ u ∈ I.nodes, E.node u = x) ∧
  (∀ (x : Fin E.n) (p : Fin (w + 2)), E.G.degree x ≤ p.val → E.G.nbr x p = x) ∧
  (∃ ustar ∈ I.layer I.len, ∀ u ∈ I.nodes, ∀ p : Fin (w + 2), p.val < E.G.degree (E.node u) →
    (E.G.nbr (E.node u) p = E.sentinel ∧ u = ustar) ∨
      ∃ v ∈ I.nodes, E.G.nbr (E.node u) p = E.node v ∧ AdjNode u v)

/-- The node `u` is **settled** at time `t`: it lies in `T(L(≤ t))` and not at or below a node of
`L t`. -/
def Settled (I : Instance) (t : ℕ) (u : Node) : Prop :=
  (∃ s ≤ t, u ∈ active (I.layer s)) ∧ ∀ ℓ ∈ I.layer t, ¬ ℓ <+: u

/-- **Ruling (c)**: at a node settled at time `t`, the local data of the tree instances of two
instances with the same history `L(≤ t)` agree: degree, arrival ports, node label, and the
neighbour through every port (as a node of both instances). -/
def AgreeFamily (w : ℕ) (E : ∀ I : Instance, I.WidthLe w → TreeEmb w I) : Prop :=
  ∀ (I J : Instance) (hI : I.WidthLe w) (hJ : J.WidthLe w) (t : ℕ), t ≤ I.len → t ≤ J.len →
    I.hist t = J.hist t → ∀ u, Settled I t u →
      (E J hJ).G.degree ((E J hJ).node u) = (E I hI).G.degree ((E I hI).node u) ∧
      (E J hJ).G.rev ((E J hJ).node u) = (E I hI).G.rev ((E I hI).node u) ∧
      (E J hJ).nodeLabel ((E J hJ).node u) = (E I hI).nodeLabel ((E I hI).node u) ∧
      ∀ p : Fin (w + 2), ∃ v, v ∈ I.nodes ∧ v ∈ J.nodes ∧
        (E I hI).G.nbr ((E I hI).node u) p = (E I hI).node v ∧
        (E J hJ).G.nbr ((E J hJ).node u) p = (E J hJ).node v

/-! ## Helpers: settled nodes -/

/-- If `u` is settled at time `t` (`hu : Settled I t u`) and `p` is a child last coordinate with `hc : u ++ [p] ∈ I.nodes`, then the child `u ++ [p]` is already active for some layer `I.layer s` with `s ≤ t`. Thus a child of a settled node is witnessed no later than `t`, rather than only by some later layer. -/
theorem settled_kid {I : Instance} {t : ℕ} {u : Node} (hu : Settled I t u)
    {p : ℕ} (hc : u ++ [p] ∈ I.nodes) : ∃ s ≤ t, u ++ [p] ∈ active (I.layer s) := by
  obtain ⟨s, hs, hcs⟩ := mem_nodes'.1 hc
  by_cases hst : s ≤ t
  · exact ⟨s, hst, hcs⟩
  obtain ⟨ℓ, hℓ, hcℓ⟩ := mem_active'.1 hcs
  obtain ⟨a, ha, haℓ⟩ := layer_anc I (show t ≤ s by omega) hs ℓ hℓ
  refine ⟨t, le_rfl, mem_active'.2 ?_⟩
  rcases List.prefix_or_prefix_of_prefix haℓ hcℓ with hac | hca
  · rw [List.prefix_concat_iff] at hac
    rcases hac with hac | hac
    · exact ⟨a, ha, hac ▸ List.prefix_refl _⟩
    · exact absurd hac (hu.2 a ha)
  · exact ⟨a, ha, hca⟩

/-- The parent `u.dropLast` of a node `u` settled at time `t` (`hu : Settled I t u`) is itself settled at time `t`. The same layer `s ≤ t` witnessing `u ∈ active (I.layer s)` witnesses `u.dropLast`, since `u.dropLast` is a prefix of `u`; and `u.dropLast` is not at or below any node of `I.layer t`, since any such prefix would extend to `u`. -/
theorem settled_parent {I : Instance} {t : ℕ} {u : Node} (hu : Settled I t u) :
    Settled I t u.dropLast := by
  obtain ⟨⟨s, hs, hus⟩, h2⟩ := hu
  obtain ⟨ℓ, hℓ, huℓ⟩ := mem_active'.1 hus
  exact ⟨⟨s, hs, mem_active'.2 ⟨ℓ, hℓ, (List.dropLast_prefix u).trans huℓ⟩⟩,
    fun a ha h => h2 a ha (h.trans (List.dropLast_prefix u))⟩

/-- A node `u` settled at time `t` (`hu : Settled I t u`) belongs to `I.nodes` when `t ≤ I.len` (`ht`). The first component of `Settled` gives `s ≤ t` with `u ∈ active (I.layer s)`, and `ht` gives `s ≤ I.len`, which is exactly the membership criterion for `I.nodes`. -/
theorem settled_mem {I : Instance} {t : ℕ} (ht : t ≤ I.len) {u : Node} (hu : Settled I t u) :
    u ∈ I.nodes := by
  obtain ⟨⟨s, hs, hus⟩, -⟩ := hu
  exact mem_nodes'.2 ⟨s, by omega, hus⟩

/-- A node `u` settled at time `t` (`hu : Settled I t u`) is different from a node `us ∈ I.layer I.len` (`hus`), when `t ≤ I.len` (`ht`). If `u = us`, then `layer_anc` would give an ancestor of `u` in `I.layer t`, contradicting the second component of `Settled`. -/
theorem settled_ne {I : Instance} {t : ℕ} (ht : t ≤ I.len) {u us : Node} (hu : Settled I t u)
    (hus : us ∈ I.layer I.len) : u ≠ us := by
  rintro rfl
  obtain ⟨a, ha, hau⟩ := layer_anc I ht le_rfl u hus
  exact hu.2 a ha hau

/-- Equality of histories `h : I.hist t = J.hist t` implies equality of layers up to `t`: for every `s ≤ t`, `I.layer s = J.layer s`. The history is the list of the layers up to `t`, so equality of the lists gives equality at each index `s ≤ t`. -/
theorem hist_layer {I J : Instance} {t : ℕ} (h : I.hist t = J.hist t) :
    ∀ s ≤ t, I.layer s = J.layer s := by
  intro s hs
  unfold Instance.hist at h
  exact List.map_inj_left.1 h s (List.mem_range.2 (by omega))

/-- Settledness transfers across instances whose layers agree up to `t`: if `h : ∀ s ≤ t, I.layer s = J.layer s` and `u` is settled at time `t` in `I` (`hu : Settled I t u`), then `u` is settled at time `t` in `J`. Both components of `Settled` are stated through `I.layer s` and `I.layer t`, so rewriting those layers by `h` gives the statement for `J`. -/
theorem settled_transfer {I J : Instance} {t : ℕ} (h : ∀ s ≤ t, I.layer s = J.layer s) {u : Node}
    (hu : Settled I t u) : Settled J t u := by
  obtain ⟨⟨s, hs, hus⟩, h2⟩ := hu
  refine ⟨⟨s, hs, by rw [← h s hs]; exact hus⟩, ?_⟩
  rw [← h t le_rfl]; exact h2

/-- The child last-coordinates of a settled node do not depend on the instance, as long as the layers agree up to `t`: with `hI : t ≤ I.len`, `hJ : t ≤ J.len`, `h : ∀ s ≤ t, I.layer s = J.layer s` and `hu : Settled I t u`, one has `kids I.nodes u = kids J.nodes u`. A child `p` lies in one of the two child sets exactly when `u ++ [p]` lies in the corresponding `nodes`; `settled_kid` (in `I`, and in `J` by `settled_transfer`) witnesses that membership by a layer `s ≤ t`, where `h` identifies the two layers. -/
theorem kids_eq_of_settled {I J : Instance} {t : ℕ} (hI : t ≤ I.len) (hJ : t ≤ J.len)
    (h : ∀ s ≤ t, I.layer s = J.layer s) {u : Node} (hu : Settled I t u) :
    kids I.nodes u = kids J.nodes u := by
  have hu' := settled_transfer h hu
  ext p
  rw [mem_kids, mem_kids]
  constructor
  · intro hc
    obtain ⟨s, hs, hcs⟩ := settled_kid hu hc
    exact mem_nodes'.2 ⟨s, by omega, by rw [← h s hs]; exact hcs⟩
  · intro hc
    obtain ⟨s, hs, hcs⟩ := settled_kid hu' hc
    exact mem_nodes'.2 ⟨s, by omega, by rw [h s hs]; exact hcs⟩

/-- Every node `u ∈ I.nodes` (`hu`) has length at most `I.depth`: `u` is active for some layer `I.layer s` with `s ≤ I.len`, hence a prefix of some `ℓ ∈ I.layer s`, so `u.length ≤ ℓ.length ≤ I.depth`, where `I.depth` bounds the lengths occurring in every layer. -/
theorem length_le_depth {I : Instance} {u : Node} (hu : u ∈ I.nodes) : u.length ≤ I.depth := by
  obtain ⟨s, hs, hus⟩ := mem_nodes'.1 hu
  obtain ⟨ℓ, hℓ, huℓ⟩ := mem_active'.1 hus
  have h1 : ℓ.length ≤ (I.layer s).sup List.length := Finset.le_sup (f := List.length) hℓ
  have h2 : (I.layer s).sup List.length ≤ I.depth :=
    Finset.le_sup (f := fun t => (I.layer t).sup List.length) (Finset.mem_range.2 (by omega))
  have := huℓ.length_le
  omega

/-! ## Helpers: the nodes on `Fin (|N| + 1)` (the last one is the sentinel) -/


/-- The vertex of a node of `N` (the sentinel `Fin.last` for other nodes). -/
noncomputable def nd (N : Finset Node) (u : Node) : Fin (N.card + 1) :=
  if h : u ∈ N then (N.equivFin ⟨u, h⟩).castSucc else Fin.last _

/-- The code of a vertex: its node, or `none` for the sentinel. -/
noncomputable def dec (N : Finset Node) (x : Fin (N.card + 1)) : Option Node :=
  if h : x.val < N.card then some (N.equivFin.symm ⟨x.val, h⟩).1 else none

/-- The vertex of a code. -/
noncomputable def emb (N : Finset Node) : Option Node → Fin (N.card + 1)
  | none => Fin.last _
  | some u => nd N u

/-- Decoding the vertex of a node of `N` recovers the node: for `u ∈ N` (`hu`), `dec N (nd N u) = some u`. Here `nd N u` is the `castSucc` of `N.equivFin ⟨u, hu⟩`, and `dec` applies the inverse equivalence to that index. -/
theorem dec_nd (N : Finset Node) {u : Node} (hu : u ∈ N) : dec N (nd N u) = some u := by
  have h : (nd N u).val < N.card := by simp [nd, hu]
  have h2 : (⟨(nd N u).val, h⟩ : Fin N.card) = N.equivFin ⟨u, hu⟩ := Fin.ext (by simp [nd, hu])
  unfold dec
  rw [dif_pos h, h2, Equiv.symm_apply_apply]

/-- The last vertex `Fin.last _` decodes to the sentinel: `dec N (Fin.last _) = none`. Its value is `N.card`, which is not `< N.card`, so `dec` takes the `else` branch. -/
theorem dec_last (N : Finset Node) : dec N (Fin.last _) = none := by simp [dec]

/-- `emb N` is a left inverse of `dec N` on all of `Fin (N.card + 1)`: `emb N (dec N x) = x`. If `x.val < N.card`, then `dec N x` names the node corresponding to `x` under `N.equivFin`, and `nd N` sends that node back to `x`; otherwise `dec N x = none`, `emb N none = Fin.last _`, and `x` is itself the last vertex. -/
theorem emb_dec (N : Finset Node) (x : Fin (N.card + 1)) : emb N (dec N x) = x := by
  unfold dec
  split_ifs with h
  · simp only [emb, nd, dif_pos (N.equivFin.symm ⟨x.val, h⟩).2]
    apply Fin.ext
    simp
  · simp only [emb]
    apply Fin.ext
    have := x.2
    simp only [Fin.val_last]
    omega

/-- Every decoded code is good for `N`: `GoodC N (dec N x)` for every `x : Fin (N.card + 1)`. If `dec N x = some u`, then `u` comes from `N.equivFin.symm`, so `u ∈ N` by the subtype property; the case `dec N x = none` is vacuous for `GoodC`. -/
theorem dec_good (N : Finset Node) (x : Fin (N.card + 1)) : GoodC N (dec N x) := by
  intro u hu
  unfold dec at hu
  split_ifs at hu
  cases hu
  exact Subtype.property _

theorem dec_emb (N : Finset Node) {o : Option Node} (ho : GoodC N o) : dec N (emb N o) = o := by
  cases o with
  | none => exact dec_last N
  | some u => exact dec_nd N (ho u rfl)

theorem emb_eq_iff (N : Finset Node) {o : Option Node} (ho : GoodC N o) {x : Fin (N.card + 1)} :
    emb N o = x ↔ o = dec N x :=
  ⟨fun h => h ▸ (dec_emb N ho).symm, fun h => h ▸ emb_dec N x⟩

/-- A port of `Fin (w + 2)`, clamped. -/
def clampF (w r : ℕ) : Fin (w + 2) := ⟨min r (w + 1), by omega⟩

theorem clampF_val {w r : ℕ} (h : r ≤ w + 1) : (clampF w r).val = r := by
  simp [clampF]; omega


theorem degC_le (N : Finset Node) (w : ℕ) (us : Node) (hkids : ∀ u, (kids N u).card ≤ w) (o : Option Node) : degC N us o ≤ w + 2 := by
  cases o with
  | none => simp [degC]
  | some u =>
    simp only [degC]
    have := hkids u
    rw [K_length]
    unfold off
    split_ifs <;> omega


/-- The **port graph**: parent on port `0`, children in increasing order, the sentinel last. -/
noncomputable def portG (N : Finset Node) (w : ℕ) (us : Node) (hpre : ∀ v ∈ N, ∀ u, u <+: v → u ∈ N) (hus : us ∈ N)
    (hkids : ∀ u, (kids N u).card ≤ w) : PortGraph (Fin (N.card + 1)) (w + 2) where
  degree x := degC N us (dec N x)
  degree_le x := degC_le N w us hkids _
  nbr x p := emb N (nbrC N us (dec N x) p.val)
  nbr_inj x p q hp hq hpq h := hpq (Fin.ext (nbrC_inj hp hq (by
      have := congrArg (dec N) h
      rwa [dec_emb N (nbrC_good hpre hus (dec_good N x) _),
        dec_emb N (nbrC_good hpre hus (dec_good N x) _)] at this)))
  rev x p := clampF w (revC N us (dec N x) p.val)
  rev_valid x p hp := by
    have hs := revC_spec hpre (dec_good N x) hp
    have hle := degC_le N w us hkids (nbrC N us (dec N x) p.val)
    show (clampF w _).val < degC N us (dec N (emb N (nbrC N us (dec N x) p.val)))
    rw [dec_emb N (nbrC_good hpre hus (dec_good N x) _), clampF_val (by omega)]
    exact hs.1
  rev_spec x p hp := by
    have hs := revC_spec hpre (dec_good N x) hp
    have hle := degC_le N w us hkids (nbrC N us (dec N x) p.val)
    show emb N (nbrC N us (dec N (emb N (nbrC N us (dec N x) p.val))) (clampF w _).val) = x
    rw [dec_emb N (nbrC_good hpre hus (dec_good N x) _), clampF_val (by omega), hs.2, emb_dec]

theorem par_lt (N : Finset Node) (us : Node) (hpre : ∀ v ∈ N, ∀ u, u <+: v → u ∈ N) (hus : us ∈ N) (_hroot : [] ∈ N) (x : Fin (N.card + 1)) (hx : x ≠ nd N []) :
    hC us (dec N (emb N (parC us (dec N x)))) < hC us (dec N x) := by
  rw [dec_emb N (parC_good hpre hus (dec_good N x))]
  cases h : dec N x with
  | none => simp [parC, hC]
  | some u =>
    have hu0 : u ≠ [] := by
      rintro rfl; apply hx; rw [← emb_dec N x, h]; rfl
    have := List.length_pos_of_ne_nil hu0
    simp only [parC, hC, List.length_dropLast]
    omega

/-- The **tree**: every vertex joined to its parent. -/
noncomputable def treeH (N : Finset Node) (us : Node) (hpre : ∀ v ∈ N, ∀ u, u <+: v → u ∈ N) (hus : us ∈ N) (hroot : [] ∈ N) : SimpleGraph (Fin (N.card + 1)) :=
  parentGraph (nd N []) (fun x => emb N (parC us (dec N x))) (fun x => hC us (dec N x))
    (par_lt N us hpre hus hroot)

theorem compat_aux (N : Finset Node) (w : ℕ) (us : Node) (hpre : ∀ v ∈ N, ∀ u, u <+: v → u ∈ N) (hus : us ∈ N)
    (hkids : ∀ u, (kids N u).card ≤ w) (hroot : [] ∈ N) (v x : Fin (N.card + 1)) :
    (treeH N us hpre hus hroot).Adj v x ↔
      ∃ p : Fin (w + 2), p.val < degC N us (dec N v) ∧ emb N (nbrC N us (dec N v) p.val) = x := by
  have hv := dec_good N v
  have hx := dec_good N x
  have key := adj_code hpre hus hv hx
  have hr : ∀ y, y ≠ nd N [] ↔ dec N y ≠ some [] := by
    intro y
    rw [show nd N [] = emb N (some []) from rfl, Ne, Ne, eq_comm,
      emb_eq_iff N (o := some []) (by rintro u ⟨⟩; exact hroot)]
    exact not_congr eq_comm
  constructor
  · intro hadj
    obtain ⟨p, hp, he⟩ := key.2 (by
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨(hr v).1 h1, (emb_eq_iff N (parC_good hpre hus hv)).1 h2⟩
      · right; exact ⟨(hr x).1 h1, (emb_eq_iff N (parC_good hpre hus hx)).1 h2⟩)
    have : p < w + 2 := lt_of_lt_of_le hp (degC_le N w us hkids _)
    exact ⟨⟨p, this⟩, hp, by rw [he]; exact emb_dec N x⟩
  · rintro ⟨p, hp, he⟩
    have he' : nbrC N us (dec N v) p.val = dec N x :=
      (emb_eq_iff N (nbrC_good hpre hus hv _)).1 he
    rcases key.1 ⟨p.val, hp, he'⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨(hr v).2 h1, (emb_eq_iff N (parC_good hpre hus hv)).2 h2⟩
    · right; exact ⟨(hr x).2 h1, (emb_eq_iff N (parC_good hpre hus hx)).2 h2⟩

/-- The **node labels**: `2 · encode u`, the sentinel `1`. -/
noncomputable def labelF (N : Finset Node) (x : Fin (N.card + 1)) : ℕ :=
  match dec N x with
  | none => 1
  | some u => 2 * Encodable.encode u

theorem labelF_inj (N : Finset Node) : Function.Injective (labelF N) := by
  intro x y h
  rw [← emb_dec N x, ← emb_dec N y]
  congr 1
  cases hx : dec N x <;> cases hy : dec N y <;> simp only [labelF, hx, hy] at h
  · rfl
  · omega
  · omega
  · rename_i a b
    have : Encodable.encode a = Encodable.encode b := by omega
    rw [Encodable.encode_injective this]


/-! ## Helpers: the embedding of an instance -/

/-- The node `u*` of the last layer under which the sentinel hangs. -/
noncomputable def ustarOf (I : Instance) : Node := (I.nonempty I.len le_rfl).choose

theorem ustarOf_mem (I : Instance) : ustarOf I ∈ I.layer I.len :=
  (I.nonempty I.len le_rfl).choose_spec

theorem root_mem (I : Instance) : [] ∈ I.nodes :=
  mem_nodes'.2 ⟨0, Nat.zero_le _, mem_active'.2 ⟨[], by rw [I.layer_zero]; simp,
    List.prefix_refl _⟩⟩

theorem ustarOf_mem_nodes (I : Instance) : ustarOf I ∈ I.nodes :=
  mem_nodes'.2 ⟨I.len, le_rfl, mem_active'.2 ⟨_, ustarOf_mem I, List.prefix_refl _⟩⟩

theorem nodes_pre (I : Instance) : ∀ v ∈ I.nodes, ∀ u, u <+: v → u ∈ I.nodes :=
  fun _ hv _ h => nodes_prefix hv h

/-- **The tree instance** of a width-`w` layered instance. -/
noncomputable def mkEmb (w : ℕ) (I : Instance) (hI : I.WidthLe w) : TreeEmb w I where
  n := I.nodes.card + 1
  G := portG I.nodes w (ustarOf I) (nodes_pre I) (ustarOf_mem_nodes I) (kids_card I w hI)
  H := treeH I.nodes (ustarOf I) (nodes_pre I) (ustarOf_mem_nodes I) (root_mem I)
  hAdj := Classical.decRel _
  compat := compat_aux I.nodes w (ustarOf I) (nodes_pre I) (ustarOf_mem_nodes I)
    (kids_card I w hI) (root_mem I)
  nodeLabel := ⟨labelF I.nodes, labelF_inj I.nodes⟩
  node := nd I.nodes
  sentinel := Fin.last _

theorem mkEmb_good (w k : ℕ) (hk : 1 ≤ k) (I : Instance) (hI : I.WidthLe w) :
    (mkEmb w I hI).Good k hk := by
  have hpre := nodes_pre I
  have hus := ustarOf_mem_nodes I
  have hroot := root_mem I
  have htree : (treeH I.nodes (ustarOf I) hpre hus hroot).IsTree := parentGraph_isTree _ _ _ _
  refine ⟨?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine (MobilityMatters.Assemble.GraphAgents.Compose.composeU_admits axes_tree_async_global
      familyGoal true parts_tree_async_global a _).2 ?_
    unfold MobilityMatters.Assemble.GraphAgents.Compose.Parts.instanceOk
    exact ⟨hk, fun i j h => Fin.ext h, fun i => Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _),
      ⟨hk, le_rfl, fun _ => rfl⟩, fun _ _ => rfl, htree, fun _ => htree.connected,
      fun _ _ _ h => h.symm, hk, (show Countable (Fin _) from inferInstance), rfl, trivial⟩
  · unfold MobilityMatters.Assemble.CollaborativeExploration.depth
    refine Finset.sup_le fun v _ => ?_
    show (treeH I.nodes (ustarOf I) hpre hus hroot).dist (nd I.nodes []) v ≤ I.depth + 1
    unfold treeH
    refine (parentGraph_dist _ _ _ _ v).trans ?_
    show hC (ustarOf I) (dec I.nodes v) ≤ I.depth + 1
    have hv := dec_good I.nodes v
    cases h : dec I.nodes v with
    | none => have := length_le_depth hus; simp only [hC]; omega
    | some u => have := length_le_depth (hv u h); simp only [hC]; omega
  · intro u hu v hv h
    have := congrArg (dec I.nodes) h
    simp only [mkEmb, dec_nd _ hu, dec_nd _ hv, Option.some.injEq] at this
    exact this
  · intro u hu h
    have := congrArg (dec I.nodes) h
    simp only [mkEmb, dec_nd _ hu, dec_last] at this
    cases this
  · intro x
    have hx := dec_good I.nodes x
    cases h : dec I.nodes x with
    | none => left; rw [← emb_dec I.nodes x, h]; rfl
    | some u => right; exact ⟨u, hx u h, by rw [← emb_dec I.nodes x, h]; rfl⟩
  · intro x p hp
    show emb I.nodes (nbrC I.nodes (ustarOf I) (dec I.nodes x) p.val) = x
    have h1 := (nbrC_invalid (N := I.nodes) (us := ustarOf I) (o := dec I.nodes x) hp).1
    rw [h1]
    exact emb_dec I.nodes x
  · refine ⟨ustarOf I, ustarOf_mem I, fun u hu p hp => ?_⟩
    change p.val < degC I.nodes (ustarOf I) (dec I.nodes (nd I.nodes u)) at hp
    show (emb I.nodes (nbrC I.nodes (ustarOf I) (dec I.nodes (nd I.nodes u)) p.val) = Fin.last _
      ∧ u = ustarOf I) ∨ ∃ v ∈ I.nodes,
        emb I.nodes (nbrC I.nodes (ustarOf I) (dec I.nodes (nd I.nodes u)) p.val) = nd I.nodes v
        ∧ AdjNode u v
    rw [dec_nd _ hu] at hp ⊢
    obtain ⟨a, ha⟩ := (tgt_some_iff I.nodes (ustarOf I)).2 hp
    have hn : nbrC I.nodes (ustarOf I) (some u) p.val = a := by simp [nbrC, ha]
    rw [hn]
    rcases tgt_cases I.nodes (ustarOf I) ha with ⟨hu0, -, rfl⟩ | ⟨i, hi, -, rfl⟩ | ⟨-, hus', rfl⟩
    · right
      exact ⟨u.dropLast, hpre u hu _ (List.dropLast_prefix u), rfl,
        Or.inr ⟨u.getLast hu0, (List.dropLast_append_getLast hu0).symm⟩⟩
    · right
      exact ⟨_, (mem_K I.nodes).1 (List.getElem_mem hi), rfl, Or.inl ⟨_, rfl⟩⟩
    · left; exact ⟨rfl, hus'⟩

theorem mkEmb_agree (w : ℕ) : AgreeFamily w (mkEmb w) := by
  intro I J hI hJ t htI htJ hh u hu
  have hl := hist_layer hh
  have hu' := settled_transfer hl hu
  have huI := settled_mem htI hu
  have huJ := settled_mem htJ hu'
  have hneI := settled_ne htI hu (ustarOf_mem I)
  have hneJ := settled_ne htJ hu' (ustarOf_mem J)
  have hk := kids_eq_of_settled htI htJ hl hu
  have hkp := kids_eq_of_settled htI htJ hl (settled_parent hu)
  have htgt : ∀ p, tgt J.nodes (ustarOf J) u p = tgt I.nodes (ustarOf I) u p := by
    intro p
    simp only [tgt, K, ← hk, hneI, hneJ, and_false]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show degC J.nodes (ustarOf J) (dec J.nodes (nd J.nodes u)) =
      degC I.nodes (ustarOf I) (dec I.nodes (nd I.nodes u))
    rw [dec_nd _ huJ, dec_nd _ huI]
    simp only [degC, K, ← hk, hneI, hneJ, if_false]
  · funext p
    show clampF w (revC J.nodes (ustarOf J) (dec J.nodes (nd J.nodes u)) p.val) =
      clampF w (revC I.nodes (ustarOf I) (dec I.nodes (nd I.nodes u)) p.val)
    rw [dec_nd _ huJ, dec_nd _ huI]
    simp only [revC, htgt p, K, ← hkp]
  · show labelF J.nodes (nd J.nodes u) = labelF I.nodes (nd I.nodes u)
    simp only [labelF, dec_nd _ huJ, dec_nd _ huI]
  · intro p
    show ∃ v, v ∈ I.nodes ∧ v ∈ J.nodes ∧
      emb I.nodes (nbrC I.nodes (ustarOf I) (dec I.nodes (nd I.nodes u)) p.val) = nd I.nodes v ∧
      emb J.nodes (nbrC J.nodes (ustarOf J) (dec J.nodes (nd J.nodes u)) p.val) = nd J.nodes v
    rw [dec_nd _ huJ, dec_nd _ huI]
    simp only [nbrC, htgt p]
    cases ht : tgt I.nodes (ustarOf I) u p.val with
    | none => exact ⟨u, huI, huJ, rfl, rfl⟩
    | some a =>
      cases a with
      | none =>
        exfalso
        rcases tgt_cases I.nodes (ustarOf I) ht with ⟨-, -, h⟩ | ⟨i, hi, -, h⟩ | ⟨-, h, -⟩ <;>
        first | exact hneI h | cases h
      | some v =>
        exact ⟨v, tgt_good (nodes_pre I) huI ht,
          tgt_good (nodes_pre J) huJ (by rw [htgt]; exact ht), rfl, rfl⟩

/-- **The tree instances exist** (rulings (a), (c), (d) of contract #1180). -/
theorem exists_treeEmb (w k : ℕ) (hw : 1 ≤ w) (hk : 1 ≤ k) :
    ∃ E : ∀ I : Instance, I.WidthLe w → TreeEmb w I,
      (∀ I hI, (E I hI).Good k hk) ∧ AgreeFamily w E := by
  exact ⟨mkEmb w, fun I hI => mkEmb_good w k hk I hI, mkEmb_agree w⟩

end MobilityMatters.Survey.CollaborativeExploration.TreeEmbed
