module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.SeparatorCount

@[expose] public section

/-!
# Swapping one edge of a tree (hub task 1864)

Part of the existence half of Fürer and Raghavachari, "Approximating the minimum-degree Steiner tree to within one of optimal" (J. Algorithms 17, 1994), Theorem 2.2 / Section 3, used for `exists_blocking_tree` (SeparatorTree.lean) and the lower bound of [Czyzowicz2017Collisionfree, Theorem 3.4] (variant `map-graphs`).

| statement | Lean | status |
|---|---|---|
| swap connectivity in any graph | `reachable_swap` | PROVED |
| T - ab + uv is a tree when ab separates u, v | `swap_isTree` | PROVED |
| degrees after a swap | `degree_swap` | PROVED |
| an edge of a path in an acyclic graph separates its ends | `not_reachable_deleteEdge_of_mem_edges` | PROVED |
| an inner node of a path has a path edge | `exists_adj_mem_edges_of_mem_support` | PROVED |
| indicator identity (helper) | `ind_aux` | PROVED |
| edge indicator sum (helper) | `sum_ind_edge` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Separator

/-- **Swap connectivity.**  In any graph `H`, if `u` and `v` are not joined in `H - ab` but `u`
reaches `v`, `x` and `y` in `H`, then `x` and `y` are joined in `H - ab + uv`. -/
theorem reachable_swap {V : Type*} (H : SimpleGraph V) (a b u v x y : V)
    (hsep : ¬ (H.deleteEdges {s(a, b)}).Reachable u v) (hv : H.Reachable u v)
    (hx : H.Reachable u x) (hy : H.Reachable u y) :
    (H.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge u v).Reachable x y := by
  set H' := H.deleteEdges {s(a, b)} with hH'
  set G := H' ⊔ SimpleGraph.edge u v with hG
  have hle : H' ≤ G := le_sup_left
  have huv : u ≠ v := by
    rintro rfl
    exact hsep SimpleGraph.Reachable.rfl
  have hadj : G.Adj u v := by
    rw [hG, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
  obtain ⟨pv⟩ := hv
  have hab : G.Reachable u a ∧ G.Reachable u b := by
    rcases reach_deleteEdge_or H a b pv with h | ⟨h1, h2⟩
    · exact absurd h hsep
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hsep
      · exact ⟨h1.mono hle, hadj.reachable.trans (h2.mono hle)⟩
      · exact ⟨hadj.reachable.trans (h2.mono hle), h1.mono hle⟩
      · exact absurd (h1.trans h2.symm) hsep
  have key : ∀ z, H.Reachable u z → G.Reachable u z := by
    rintro z ⟨p⟩
    rcases reach_deleteEdge_or H a b p with h | ⟨-, h2⟩
    · exact h.mono hle
    · rcases h2 with h2 | h2
      · exact hab.1.trans (h2.mono hle).symm
      · exact hab.2.trans (h2.mono hle).symm
  exact (key x hx).symm.trans (key y hy)

/-- **Swap lemma.**  `T` a tree, `ab` an edge of `T` whose removal separates `u` from `v`: then
`T - ab + uv` is a tree. -/
theorem swap_isTree {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree) (a b u v : V)
    (hab : T.Adj a b) (hsep : ¬ (T.deleteEdges {s(a, b)}).Reachable u v) :
    (T.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge u v).IsTree := by
  have huv : u ≠ v := by
    rintro rfl
    exact hsep SimpleGraph.Reachable.rfl
  have hc := hT.connected
  rw [SimpleGraph.isTree_iff_connected_and_card] at hT ⊢
  refine ⟨?_, ?_⟩
  · have : Nonempty V := hc.nonempty
    refine SimpleGraph.Connected.mk (fun x y => ?_)
    exact reachable_swap T a b u v x y hsep (hc.preconnected u v) (hc.preconnected u x)
      (hc.preconnected u y)
  · have hE : (T.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge u v).edgeSet =
        insert s(u, v) (T.edgeSet \ {s(a, b)}) := by
      ext e
      induction e using Sym2.ind with | h x y => ?_
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
        SimpleGraph.edge_adj, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        Sym2.eq_iff]
      constructor
      · rintro (h | ⟨h, hne⟩)
        · exact Or.inr ⟨h.1, h.2⟩
        · exact Or.inl h
      · rintro (h | h)
        · refine Or.inr ⟨h, ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm
        · exact Or.inl ⟨h.1, h.2⟩
    have hnot : s(u, v) ∉ T.edgeSet \ {s(a, b)} := by
      intro h
      apply hsep
      have : (T.deleteEdges {s(a, b)}).Adj u v := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨h.1, h.2⟩
      exact this.reachable
    have hmem : s(a, b) ∈ T.edgeSet := hab
    have hpos : 0 < T.edgeSet.ncard := (Set.ncard_pos).mpr ⟨_, hmem⟩
    obtain ⟨_, hT2⟩ := hT
    rw [Nat.card_coe_set_eq] at hT2 ⊢
    rw [hE, Set.ncard_insert_of_notMem hnot, Set.ncard_sdiff_singleton_of_mem hmem]
    omega

/-- Helper: one indicator identity. -/
theorem ind_aux (G T P Q R : Prop) [Decidable G] [Decidable T] [Decidable P] [Decidable Q]
    (hG : G ↔ (T ∧ ¬ P) ∨ (Q ∧ R)) (hPT : P → T) (hQT : Q → ¬ T) (hQR : Q → R) :
    (if G then 1 else 0) + (if P then 1 else 0) = (if T then 1 else 0) + (if Q then (1 : ℕ) else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hT : T <;> simp_all

open Classical in
/-- Helper: the edge indicator of `s(a, b)` sums to the incidence indicator. -/
theorem sum_ind_edge {V : Type*} [Fintype V] (a b x : V) (hne : a ≠ b) :
    (∑ y, if (x = a ∧ y = b ∨ x = b ∧ y = a) then 1 else 0) = if x = a ∨ x = b then (1 : ℕ) else 0 := by
  by_cases hxa : x = a
  · subst hxa
    simp [hne]
  · by_cases hxb : x = b
    · subst hxb
      simp [hne.symm]
    · simp [hxa, hxb]

open Classical in
/-- **Degrees after a swap.**  Removing the edge `ab` and adding the new edge `uv`. -/
theorem degree_swap {V : Type*} [Fintype V] (T : SimpleGraph V) (a b u v : V) (hab : T.Adj a b)
    (huv : u ≠ v) (hnuv : ¬ T.Adj u v) (x : V) :
    (T.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge u v).degree x + (if x = a ∨ x = b then 1 else 0) =
      T.degree x + (if x = u ∨ x = v then 1 else 0) := by
  have key : ∀ (G : SimpleGraph V), G.degree x = ∑ y, if G.Adj x y then 1 else 0 := by
    intro G
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
  have e1 : (T.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge u v).degree x =
      ∑ y, if (T.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge u v).Adj x y then 1 else 0 := by
    convert key (T.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge u v)
  rw [e1, key T, ← sum_ind_edge a b x hab.ne, ← sum_ind_edge u v x huv, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  apply ind_aux _ _ _ _ (x ≠ y)
  · simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj,
      Set.mem_singleton_iff, Sym2.eq_iff]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hab
    · exact hab.symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h
    · exact hnuv h
    · exact hnuv h.symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact huv
    · exact huv.symm

/-- **An edge of a path in a tree separates its ends.** -/
theorem not_reachable_deleteEdge_of_mem_edges {V : Type*} (T : SimpleGraph V) (hT : T.IsAcyclic)
    {u v : V} (p : T.Walk u v) (hp : p.IsPath) (e : Sym2 V) (he : e ∈ p.edges) :
    ¬ (T.deleteEdges {e}).Reachable u v := by
  classical
  rintro ⟨q⟩
  have hle : T.deleteEdges {e} ≤ T := SimpleGraph.deleteEdges_le _
  let q' := q.mapLe hle
  have h0 := (hT.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q'.bypass, q'.bypass_isPath⟩
  have hp' : p = q'.bypass := congrArg Subtype.val h0
  have h1 : e ∈ q.edges := by
    rw [← SimpleGraph.Walk.edges_mapLe_eq_edges hle]
    exact SimpleGraph.Walk.edges_bypass_subset_edges _ (hp' ▸ he)
  have h2 := q.edges_subset_edgeSet h1
  simp [SimpleGraph.edgeSet_deleteEdges] at h2

/-- **Every inner node of a path has an edge of the path.** -/
theorem exists_adj_mem_edges_of_mem_support {V : Type*} (T : SimpleGraph V) {u v : V}
    (p : T.Walk u v) {x : V} (hx : x ∈ p.support) (hxv : x ≠ v) :
    ∃ c, T.Adj x c ∧ s(x, c) ∈ p.edges := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact absurd hx hxv
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨b, h, by simp⟩
    · obtain ⟨d, hd, hd'⟩ := ih hx hxv
      exact ⟨d, hd, by simp [hd']⟩

end MobilityMatters.Survey.CollisionFreeExploration.Separator
