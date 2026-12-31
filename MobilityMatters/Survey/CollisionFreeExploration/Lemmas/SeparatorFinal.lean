module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.SeparatorCombine

@[expose] public section

/-!
# The final swap (hub task 1864)

Part of the existence half of Fürer and Raghavachari, "Approximating the minimum-degree Steiner tree to within one of optimal" (J. Algorithms 17, 1994), Theorem 2.2 / Section 3, used for `exists_blocking_tree` (SeparatorTree.lean) and the lower bound of [Czyzowicz2017Collisionfree, Theorem 3.4] (variant `map-graphs`).

| statement | Lean | status |
|---|---|---|
| an S-node on the path of a bad edge gives fewer nodes of degree k | `flex_final` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Separator

open Classical in
/-- **The final swap** (Fürer-Raghavachari 1994, Section 3).  If an edge `uv` of `G` joins two
components of `T - W` and the `T`-path from `u` to `v` passes a node `s` of degree `k`, then some
spanning tree of `G` has all degrees at most `k` and fewer nodes of degree `k` than `T`. -/
theorem flex_final {V : Type*} [Fintype V] (G T : SimpleGraph V) (hTG : T ≤ G) (hT : T.IsTree)
    (k : ℕ) (hdeg : ∀ v, T.degree v ≤ k) (W : Finset V)
    (hWS : ∀ v, T.degree v = k → v ∈ W)
    (hflex : Flex G T k W) (u v : V) (huv : G.Adj u v) (hu : u ∉ W) (hv : v ∉ W)
    (hsep : ¬ (offW T W).Reachable u v) (p : T.Walk u v) (hp : p.IsPath) (s : V)
    (hs : s ∈ p.support) (hsk : T.degree s = k) :
    ∃ T'' : SimpleGraph V, T'' ≤ G ∧ T''.IsTree ∧ (∀ y, T''.degree y ≤ k) ∧
      (Finset.univ.filter (fun y => T''.degree y = k)).card <
        (Finset.univ.filter (fun y => T.degree y = k)).card := by
  have hsW : s ∈ W := hWS s hsk
  have hsv : s ≠ v := fun h => hv (h ▸ hsW)
  obtain ⟨c, hsc, he⟩ := exists_adj_mem_edges_of_mem_support T p hs hsv
  have hacyclic : T.IsAcyclic := hT.isAcyclic
  have hcut := not_reachable_deleteEdge_of_mem_edges T hacyclic p hp s(s, c) he
  obtain ⟨T'', hG, ht, -, hD, hsD, hO, -⟩ :=
    flex_combine G T hTG hT k W hflex u v s c huv hu hv hsep hsW hsc hcut
  have hle : ∀ y, T''.degree y ≤ k := by
    intro y
    by_cases hy : y ∈ compOf T W u ∪ compOf T W v
    · have := hD y hy
      omega
    · exact (hO y hy).trans (hdeg y)
  refine ⟨T'', hG, ht, hle, Finset.card_lt_card ?_⟩
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsk
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    by_cases hyK : y ∈ compOf T W u ∪ compOf T W v
    · have := hD y hyK
      omega
    · have h1 := hO y hyK
      have h2 := hdeg y
      omega

end MobilityMatters.Survey.CollisionFreeExploration.Separator
