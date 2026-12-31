module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.SeparatorCount
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.SeparatorStep
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.SeparatorFinal

@[expose] public section

/-!
# A spanning tree with a blocking set of high-degree nodes (hub task 901)

The existence half of Fürer and Raghavachari, "Approximating the minimum-degree Steiner tree to
within one of optimal" (J. Algorithms 17, 1994), Theorem 2.2 and Section 3: a connected graph has
a spanning tree `T` of maximum degree `k` and a nonempty set `W` of nodes of degree `k` or
`k - 1` in `T` such that no edge of the graph joins two different components of `T - W`.  Used
for the lower bound `Ω(n ∆*)` of [Czyzowicz2017Collisionfree, Theorem 3.4] (variant `map-graphs`).

| statement | Lean | status |
|---|---|---|
| a spanning tree with a blocking set | `exists_blocking_tree` | PROVED |
| a walk of `T` avoiding `W` is a walk of `T - W` (helper) | `offW_reachable_of_walk` | PROVED |
| a component of `T - W` avoids `W` (helper) | `not_mem_of_offW_reachable` | PROVED |
| a component of `T - W` is connected inside itself (helper) | `inside_reachable_of_offW` | PROVED |
| base of the invariant (helper) | `flex_base` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Separator

/-- A walk of `T` that avoids `W` is a walk of `T - W`. -/
theorem offW_reachable_of_walk {V : Type*} (T : SimpleGraph V) (W : Finset V) {x y : V}
    (p : T.Walk x y) (hp : ∀ z ∈ p.support, z ∉ W) : (offW T W).Reachable x y := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b c h p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, forall_eq_or_imp] at hp
    have hb : b ∉ W := hp.2 b p.start_mem_support
    exact ((offW_adj T W a b).2 ⟨h, hp.1, hb⟩).reachable.trans (ih hp.2)

/-- The component of a node outside `W` in `T - W` avoids `W`. -/
theorem not_mem_of_offW_reachable {V : Type*} (T : SimpleGraph V) (W : Finset V) {x y : V}
    (h : (offW T W).Reachable x y) (hx : x ∉ W) : y ∉ W := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons h p ih => exact ih ((offW_adj T W _ _).1 h).2.2

/-- A component of `T - W` is connected inside itself. -/
theorem inside_reachable_of_offW {V : Type*} (T : SimpleGraph V) (W : Finset V) (x : V) {y z : V}
    (hy : (offW T W).Reachable x y) (h : (offW T W).Reachable y z) :
    (inside T (compOf T W x)).Reachable y z := by
  obtain ⟨p⟩ := h
  revert hy
  induction p with
  | nil => intro _; exact SimpleGraph.Reachable.rfl
  | @cons a b c hab p ih =>
    intro hy
    have hb : (offW T W).Reachable x b := hy.trans hab.reachable
    refine SimpleGraph.Adj.reachable ?_ |>.trans (ih hb)
    rw [inside, SimpleGraph.deleteEdges_adj]
    refine ⟨((offW_adj T W a b).1 hab).1, ?_⟩
    rintro ⟨w, hw, hwK⟩
    rw [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact hwK hy
    · exact hwK hb

open Classical in
/-- **Base of the invariant**: if every node outside `W` has degree at most `k - 2`, `T` itself
witnesses `Flex`. -/
theorem flex_base {V : Type*} [Fintype V] (G T : SimpleGraph V) (hTG : T ≤ G) (hT : T.IsTree)
    (k : ℕ) (W : Finset V) (hW : ∀ v, v ∉ W → T.degree v + 2 ≤ k) : Flex G T k W := by
  intro x hx
  refine ⟨T, hTG, hT, fun _ _ _ => Iff.rfl, ?_, hW x hx, ?_⟩
  · intro y hy
    have := hW y (not_mem_of_offW_reachable T W hy hx)
    omega
  · intro y hy z hz
    exact inside_reachable_of_offW T W x hy (hy.symm.trans hz)

open Classical in
/-- **A spanning tree with a blocking set** (Fürer-Raghavachari).  `k` bounds the degrees of `T`,
every node of `W` has degree at least `k - 1` in `T`, and the two ends of an edge of `G` outside
`W` are joined in `T` without the edges at `W`. -/
theorem exists_blocking_tree {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    ∃ (T : SimpleGraph V) (W : Finset V) (k : ℕ), T ≤ G ∧ T.IsTree ∧ W.Nonempty ∧
      (∀ v, T.degree v ≤ k) ∧ (∀ w ∈ W, k ≤ T.degree w + 1) ∧
      ∀ u v, G.Adj u v → u ∉ W → v ∉ W → (offW T W).Reachable u v := by
  have hne : Nonempty V := hG.nonempty
  set k := Graphs.minSpanningTreeDegree G with hkdef
  have hex : ∃ N, ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ (∀ v, T.degree v ≤ k) ∧
      (Finset.univ.filter (fun y => T.degree y = k)).card = N := by
    obtain ⟨T, h1, h2, h3⟩ := Graphs.exists_isTree_degree_le_minSpanningTreeDegree hG
    exact ⟨_, T, h1, h2, h3, rfl⟩
  obtain ⟨T, hTG, hT, hdeg, hN⟩ := Nat.find_spec hex
  have hmin : ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree → (∀ v, T'.degree v ≤ k) →
      ¬ (Finset.univ.filter (fun y => T'.degree y = k)).card < Nat.find hex := by
    intro T' h1 h2 h3 hlt
    exact Nat.find_min hex hlt ⟨T', h1, h2, h3, rfl⟩
  have hS : ∃ s, T.degree s = k := by
    by_contra hno
    push Not at hno
    obtain ⟨x⟩ := hne
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact hno x (by have := hdeg x; omega)
    · have : k ≤ k - 1 := Graphs.minSpanningTreeDegree_le hTG hT
        (fun v => by have := hdeg v; have := hno v; omega)
      omega
  have key : ∀ n, ∀ W : Finset V, W.card = n → (∀ v, T.degree v = k → v ∈ W) →
      (∀ w ∈ W, k ≤ T.degree w + 1) → Flex G T k W →
      ∃ W' : Finset V, (∀ v, T.degree v = k → v ∈ W') ∧ (∀ w ∈ W', k ≤ T.degree w + 1) ∧
        ∀ u v, G.Adj u v → u ∉ W' → v ∉ W' → (offW T W').Reachable u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro W hWn hWS hWB hflex
    by_cases hgood : ∀ u v, G.Adj u v → u ∉ W → v ∉ W → (offW T W).Reachable u v
    · exact ⟨W, hWS, hWB, hgood⟩
    push Not at hgood
    obtain ⟨u, v, huv, hu, hv, hsep⟩ := hgood
    by_cases hpath : ∀ p : T.Walk u v, p.IsPath → ∀ y ∈ p.support, T.degree y < k
    · obtain ⟨W', hstep, hmem⟩ : ∃ W' : Finset V, Flex G T k W' ∧
          ∀ w, w ∈ W' ↔ (w ∈ W ∧ ¬ ∃ p : T.Walk u v, p.IsPath ∧ w ∈ p.support) :=
        ⟨_, flex_step G T hTG hT k hdeg W hWS hWB hflex u v huv hu hv hsep hpath,
          fun w => Finset.mem_filter⟩
      obtain ⟨p, hp⟩ : ∃ p : T.Walk u v, p.IsPath :=
        ⟨_, (hT.connected.preconnected u v).some.bypass_isPath⟩
      have hlt : W'.card < W.card := by
        apply Finset.card_lt_card
        refine ⟨fun w hw => ((hmem w).1 hw).1, ?_⟩
        intro hsub
        apply hsep
        apply offW_reachable_of_walk T W p
        intro z hz hzW
        exact ((hmem z).1 (hsub hzW)).2 ⟨p, hp, hz⟩
      exact ih _ (hWn ▸ hlt) W' rfl
        (fun v' hv' => (hmem v').2 ⟨hWS v' hv', fun ⟨q, hq, hvq⟩ => by
          have := hpath q hq v' hvq; omega⟩)
        (fun w hw => hWB w ((hmem w).1 hw).1) hstep
    · push Not at hpath
      obtain ⟨p, hp, s, hs, hsk⟩ := hpath
      have hsk' : T.degree s = k := le_antisymm (hdeg s) hsk
      obtain ⟨T'', h1, h2, h3, h4⟩ :=
        flex_final G T hTG hT k hdeg W hWS hflex u v huv hu hv hsep p hp s hs hsk'
      exact absurd (lt_of_lt_of_eq h4 hN) (hmin T'' h1 h2 h3)
  obtain ⟨W', hWS', hWB', hgood⟩ :=
    key _ (Finset.univ.filter (fun v => k ≤ T.degree v + 1)) rfl
      (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
      (fun w hw => (Finset.mem_filter.1 hw).2)
      (flex_base G T hTG hT k _ (fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
        omega))
  obtain ⟨s, hs⟩ := hS
  exact ⟨T, W', k, hTG, hT, ⟨s, hWS' s hs⟩, hdeg, hWB', hgood⟩

end MobilityMatters.Survey.CollisionFreeExploration.Separator
