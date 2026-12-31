module

public import MobilityMatters.Graphs.SpanningTreeDegree

@[expose] public section

/-!
# Removing a set of high-degree nodes from a tree leaves many components (hub task 901)

Counting step of the lower bound `Ω(n ∆*)` of [Czyzowicz2017Collisionfree, Theorem 3.4]
(variant `map-graphs`), by the witness sets of Fürer and Raghavachari (1994, Theorem 2.2)
instead of the linear program of the paper.

| statement | Lean | status |
|---|---|---|
| a tree without the edges at the nodes of `W` | `offW` | DEFINED |
| if every node of `W ≠ ∅` has degree at least `d` in the tree `T`, the nodes outside `W` lie in at least `(d - 2)|W| + 2` components of `T - W` | `card_components_offW` | PROVED |
| adjacency in `offW` | `offW_adj` | PROVED |
| a finite graph has at least `n - e` components (helper) | `card_le_card_cc_add_ncard_edgeSet` | PROVED |
| a tree has at most `|W| - 1` edges inside a nonempty `W` (helper) | `card_inner_edges_lt` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Separator

/-- The graph `T` without the edges that have an end in `W` (the nodes of `W` become isolated). -/
def offW {V : Type*} (T : SimpleGraph V) (W : Finset V) : SimpleGraph V :=
  T.deleteEdges {e | ∃ w ∈ W, w ∈ e}

/-- A walk in `G` either stays reachable in `G` minus the edge `s(u, v)`, or both of its ends reach
an end of that edge there. -/
theorem reach_deleteEdge_or {V : Type*} (G : SimpleGraph V) (u v : V) {x y : V} (p : G.Walk x y) :
    (G.deleteEdges {s(u, v)}).Reachable x y ∨
      (((G.deleteEdges {s(u, v)}).Reachable x u ∨ (G.deleteEdges {s(u, v)}).Reachable x v) ∧
        ((G.deleteEdges {s(u, v)}).Reachable y u ∨ (G.deleteEdges {s(u, v)}).Reachable y v)) := by
  induction p with
  | nil => exact Or.inl SimpleGraph.Reachable.rfl
  | @cons x z y h p ih =>
    by_cases hxz : s(x, z) = s(u, v)
    · have hx : x = u ∨ x = v := by
        have : x ∈ s(u, v) := hxz ▸ Sym2.mem_mk_left x z
        simpa using this
      have hz : z = u ∨ z = v := by
        have : z ∈ s(u, v) := hxz ▸ Sym2.mem_mk_right x z
        simpa using this
      right
      refine ⟨?_, ?_⟩
      · rcases hx with rfl | rfl
        · exact Or.inl SimpleGraph.Reachable.rfl
        · exact Or.inr SimpleGraph.Reachable.rfl
      · rcases ih with h1 | ⟨_, h2⟩
        · rcases hz with rfl | rfl
          · exact Or.inl h1.symm
          · exact Or.inr h1.symm
        · exact h2
    · have hadj : (G.deleteEdges {s(u, v)}).Adj x z := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨h, by simpa using hxz⟩
      rcases ih with h1 | ⟨h1, h2⟩
      · exact Or.inl (hadj.reachable.trans h1)
      · right
        refine ⟨?_, h2⟩
        rcases h1 with h1 | h1
        · exact Or.inl (hadj.reachable.trans h1)
        · exact Or.inr (hadj.reachable.trans h1)

/-- Deleting one edge adds at most one connected component. -/
theorem card_cc_deleteEdge_le {V : Type*} [Finite V] (G : SimpleGraph V) (u v : V) :
    Nat.card (G.deleteEdges {s(u, v)}).ConnectedComponent ≤ Nat.card G.ConnectedComponent + 1 := by
  classical
  have := Fintype.ofFinite V
  set G' := G.deleteEdges {s(u, v)}
  have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
  let f : G'.ConnectedComponent → G.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hinj : Set.InjOn f ((Finset.univ.erase (G'.connectedComponentMk v) : Finset _) : Set _) := by
    intro c1 hc1 c2 hc2 hf
    induction c1 using SimpleGraph.ConnectedComponent.ind with | h x => ?_
    induction c2 using SimpleGraph.ConnectedComponent.ind with | h y => ?_
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and, SimpleGraph.ConnectedComponent.eq] at hc1 hc2
    simp only [f, SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.Hom.coe_ofLE, id] at hf
    rw [SimpleGraph.ConnectedComponent.eq]
    obtain ⟨p⟩ := hf
    rcases reach_deleteEdge_or G u v p with h | ⟨hx, hy⟩
    · exact h
    · have hx' : G'.Reachable x u := hx.resolve_right hc1
      have hy' : G'.Reachable y u := hy.resolve_right hc2
      exact hx'.trans hy'.symm
  have h1 := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_erase_add_one (Finset.mem_univ (G'.connectedComponentMk v)), ← Finset.card_univ]
  omega

/-- Every finite graph has at least `n - e` connected components. -/
theorem card_le_card_cc_add_ncard_edgeSet {V : Type*} [Fintype V] :
    ∀ (k : ℕ) (G : SimpleGraph V), G.edgeSet.ncard = k →
      Fintype.card V ≤ Nat.card G.ConnectedComponent + G.edgeSet.ncard := by
  intro k
  induction k with
  | zero =>
    intro G hk
    have hfin : G.edgeSet.Finite := Set.toFinite _
    have hG : G = ⊥ := SimpleGraph.edgeSet_eq_empty.mp ((Set.ncard_eq_zero hfin).mp hk)
    subst hG
    rw [hk, ← Nat.card_eq_fintype_card]
    have hinj : Function.Injective (⊥ : SimpleGraph V).connectedComponentMk := by
      intro a b hab
      exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.eq.mp hab)
    have := Nat.card_le_card_of_injective _ hinj
    omega
  | succ k ih =>
    intro G hk
    have hfin : G.edgeSet.Finite := Set.toFinite _
    obtain ⟨e, he⟩ : G.edgeSet.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      rw [h, Set.ncard_empty] at hk
      omega
    induction e using Sym2.ind with | h u v => ?_
    have hk' : (G.deleteEdges {s(u, v)}).edgeSet.ncard = k := by
      rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he, hk]
      rfl
    have h1 := ih _ hk'
    have h2 := card_cc_deleteEdge_le G u v
    omega

open Classical in
/-- The degree sum over `W` is at most the number of edges with an end in `W` plus the number of
edges with both ends in `W`. -/
theorem sum_degree_le {V : Type*} [Fintype V] (T : SimpleGraph V) (W : Finset V) :
    ∑ w ∈ W, T.degree w ≤
      (T.edgeFinset.filter (fun e => ∃ w ∈ W, w ∈ e)).card +
        (T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card := by
  have h1 : ∀ w ∈ W, T.degree w = ∑ e ∈ T.edgeFinset, if w ∈ e then 1 else 0 := by
    intro w _
    rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter,
      Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  induction e using Sym2.ind with | h a b => ?_
  have hab : a ≠ b := (SimpleGraph.mem_edgeFinset.mp he).ne
  rw [← Finset.card_filter]
  have hsub : W.filter (fun w => w ∈ s(a, b)) ⊆ (W.filter (· = a)) ∪ (W.filter (· = b)) := by
    intro w hw
    simp only [Finset.mem_filter, Sym2.mem_iff] at hw
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have ha : (W.filter (· = a)).card = if a ∈ W then 1 else 0 := by
    split_ifs with h
    · rw [Finset.card_eq_one]; exact ⟨a, by ext; simp; rintro rfl; exact h⟩
    · rw [Finset.card_eq_zero]; ext; simp; rintro h' rfl; exact h h'
  have hb : (W.filter (· = b)).card = if b ∈ W then 1 else 0 := by
    split_ifs with h
    · rw [Finset.card_eq_one]; exact ⟨b, by ext; simp; rintro rfl; exact h⟩
    · rw [Finset.card_eq_zero]; ext; simp; rintro h' rfl; exact h h'
  have hex : (∃ w ∈ W, w ∈ s(a, b)) ↔ a ∈ W ∨ b ∈ W := by
    constructor
    · rintro ⟨w, hw, hwe⟩
      rw [Sym2.mem_iff] at hwe
      rcases hwe with rfl | rfl
      · exact Or.inl hw
      · exact Or.inr hw
    · rintro (h | h)
      · exact ⟨a, h, Sym2.mem_mk_left _ _⟩
      · exact ⟨b, h, Sym2.mem_mk_right _ _⟩
  have hall : (∀ x ∈ s(a, b), x ∈ W) ↔ a ∈ W ∧ b ∈ W := by
    simp [Sym2.mem_iff]
  rw [ha, hb, if_congr hex rfl rfl, if_congr hall rfl rfl]
  by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W <;> simp [haW, hbW]

open Classical in
/-- In a tree, the edges with both ends in a nonempty `W` number at most `|W| - 1`. -/
theorem card_inner_edges_lt {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (W : Finset V) (hW : W.Nonempty) :
    (T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card + 1 ≤ W.card := by
  set H := T.induce (W : Set V)
  have hH : H.IsAcyclic := hT.isAcyclic.induce _
  have hne : Nonempty (W : Set V) := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  have htop : (⊤ : SimpleGraph (W : Set V)).Connected := SimpleGraph.connected_top_iff.mpr hne
  obtain ⟨F, hHF, -, hF⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hH
  have hcard := hF.card_edgeFinset
  have hcW : Fintype.card (W : Set V) = W.card := by simp
  have hHF' : H.edgeFinset.card ≤ F.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hHF)
  have hsub : T.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W) ⊆
      H.edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    induction e using Sym2.ind with | h a b => ?_
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff] at he
    obtain ⟨hab, hW'⟩ := he
    have ha : a ∈ W := hW' a (Or.inl rfl)
    have hb : b ∈ W := hW' b (Or.inr rfl)
    rw [Finset.mem_image]
    refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hab
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

theorem offW_adj {V : Type*} (T : SimpleGraph V) (W : Finset V) (u v : V) :
    (offW T W).Adj u v ↔ T.Adj u v ∧ u ∉ W ∧ v ∉ W := by
  simp only [offW, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq, Sym2.mem_iff, not_exists,
    not_and, not_or]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, fun hu => (h' u hu).1 rfl, fun hv => (h' v hv).2 rfl⟩
  · rintro ⟨h, hu, hv⟩
    exact ⟨h, fun w hw => ⟨fun e => hu (e ▸ hw), fun e => hv (e ▸ hw)⟩⟩

open Classical in
/-- **Components after removing high-degree nodes of a tree.**  `T` a tree, `W` a nonempty set of
nodes of degree at least `d` in `T`: the nodes outside `W` meet at least `(d - 2)|W| + 2`
components of `T - W`. -/
theorem card_components_offW {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (W : Finset V) (hW : W.Nonempty) (d : ℕ) (hd : ∀ w ∈ W, d ≤ T.degree w) :
    d * W.card + 2 ≤
      ((Finset.univ.filter (fun v => v ∉ W)).image (offW T W).connectedComponentMk).card +
        2 * W.card := by
  set G := offW T W
  set E := T.edgeFinset
  set D := E.filter (fun e => ∃ w ∈ W, w ∈ e)
  set Din := E.filter (fun e => ∀ x ∈ e, x ∈ W)
  -- edges of `G`
  have hGE : G.edgeSet = ((E.filter (fun e => ¬ ∃ w ∈ W, w ∈ e) : Finset _) : Set (Sym2 V)) := by
    ext e
    simp [G, E, offW, SimpleGraph.edgeSet_deleteEdges]
  have hGcard : G.edgeSet.ncard + D.card = E.card := by
    rw [hGE, Set.ncard_coe_finset, add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have hA := card_le_card_cc_add_ncard_edgeSet _ G rfl
  have hE : E.card + 1 = Fintype.card V := hT.card_edgeFinset
  -- components meeting `W` are the singletons of `W`
  have hC : Nat.card G.ConnectedComponent ≤
      ((Finset.univ.filter (fun v => v ∉ W)).image G.connectedComponentMk).card + W.card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hsub : (Finset.univ : Finset G.ConnectedComponent) ⊆
        (Finset.univ.filter (fun v => v ∉ W)).image G.connectedComponentMk ∪
          W.image G.connectedComponentMk := by
      intro c _
      induction c using SimpleGraph.ConnectedComponent.ind with | h x => ?_
      by_cases hx : x ∈ W
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [hx]))
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  have hB : ∑ w ∈ W, T.degree w ≤ D.card + Din.card := sum_degree_le T W
  have hIn : Din.card + 1 ≤ W.card := card_inner_edges_lt T hT W hW
  have hdeg : d * W.card ≤ ∑ w ∈ W, T.degree w := by
    calc d * W.card = ∑ _w ∈ W, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ W, T.degree w := Finset.sum_le_sum hd
  omega

end MobilityMatters.Survey.CollisionFreeExploration.Separator
