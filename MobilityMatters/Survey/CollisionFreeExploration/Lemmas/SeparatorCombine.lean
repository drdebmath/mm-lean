module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.SeparatorSwap
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.SeparatorSplice

@[expose] public section

/-!
# Improving a tree on two components of T - W (hub task 1864)

Part of the existence half of Fürer and Raghavachari, "Approximating the minimum-degree Steiner tree to within one of optimal" (J. Algorithms 17, 1994), Theorem 2.2 / Section 3, used for `exists_blocking_tree` (SeparatorTree.lean) and the lower bound of [Czyzowicz2017Collisionfree, Theorem 3.4] (variant `map-graphs`).

| statement | Lean | status |
|---|---|---|
| combined improvement on two components | `flex_combine` | PROVED |
| reachability lifts along edges (helper) | `fc_lift_reach` | PROVED |
| adjacency in `inside` (helper) | `fc_inside_adj` | PROVED |
| equal neighbourhoods give equal degrees (helper) | `fc_degree_congr` | PROVED |
| a component of `T - W` avoids `W` (helper) | `fc_not_mem_W` | PROVED |
| adjacency in a splice (helpers) | `fc_splice_in`, `fc_splice_out` | PROVED |
| indicator arithmetic (helpers) | `fc_ite_le`, `fc_ite_le'`, `fc_ite_eq` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Separator

/-- Helper: if every edge of `H1` has its ends joined in `H2`, reachability in `H1` lifts to
`H2`. -/
theorem fc_lift_reach {V : Type*} (H1 H2 : SimpleGraph V)
    (h : ∀ x y, H1.Adj x y → H2.Reachable x y) {x y : V} (hr : H1.Reachable x y) :
    H2.Reachable x y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- Helper: the edges of `inside H K`. -/
theorem fc_inside_adj {V : Type*} (H : SimpleGraph V) (K : Set V) (x y : V) :
    (inside H K).Adj x y ↔ H.Adj x y ∧ x ∈ K ∧ y ∈ K := by
  simp only [inside, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq, Sym2.mem_iff,
    exists_eq_or_imp, exists_eq_left]
  tauto

/-- Helper: two graphs with the same neighbours at `x` have the same degree at `x`. -/
theorem fc_degree_congr {V : Type*} (G1 G2 : SimpleGraph V) {x : V}
    [Fintype (G1.neighborSet x)] [Fintype (G2.neighborSet x)]
    (h : ∀ z, G1.Adj x z ↔ G2.Adj x z) : G1.degree x = G2.degree x := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (Equiv.subtypeEquivRight h)

/-- Helper: the component of a node outside `W` in `T - W` avoids `W`. -/
theorem fc_not_mem_W {V : Type*} (T : SimpleGraph V) (W : Finset V) {x y : V} (hx : x ∉ W)
    (hy : y ∈ compOf T W x) : y ∉ W := by
  intro hyW
  obtain ⟨p⟩ := (show (offW T W).Reachable x y from hy).symm
  cases p with
  | nil => exact hx hyW
  | cons h _ => exact ((offW_adj T W _ _).1 h).2.1 hyW

/-- Helper: inside `K` a splice has the edges of `T1`. -/
theorem fc_splice_in {V : Type*} (T1 T2 : SimpleGraph V) (K : Set V) {x y : V} (hx : x ∈ K)
    (hy : y ∈ K) : (splice T1 T2 K).Adj x y ↔ T1.Adj x y := by
  simp only [splice, SimpleGraph.sup_adj, fc_inside_adj, SimpleGraph.deleteEdges_adj,
    Set.mem_ofPred_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  tauto

/-- Helper: off `K × K` a splice has the edges of `T2`. -/
theorem fc_splice_out {V : Type*} (T1 T2 : SimpleGraph V) (K : Set V) {x y : V}
    (hxy : ¬ (x ∈ K ∧ y ∈ K)) : (splice T1 T2 K).Adj x y ↔ T2.Adj x y := by
  simp only [splice, SimpleGraph.sup_adj, fc_inside_adj, SimpleGraph.deleteEdges_adj,
    Set.mem_ofPred_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  tauto

/-- Helper: indicator arithmetic. -/
theorem fc_ite_le (n m : ℕ) (P Q : Prop) [Decidable P] [Decidable Q]
    (h : n + (if P then 1 else 0) = m + (if Q then 1 else 0)) : n ≤ m + 1 := by
  split_ifs at h <;> omega

/-- Helper: indicator arithmetic. -/
theorem fc_ite_le' (n m : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] (hQ : ¬ Q)
    (h : n + (if P then 1 else 0) = m + (if Q then 1 else 0)) : n ≤ m := by
  split_ifs at h <;> first | contradiction | omega

/-- Helper: indicator arithmetic. -/
theorem fc_ite_eq (n m : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] (hP : P) (hQ : ¬ Q)
    (h : n + (if P then 1 else 0) = m + (if Q then 1 else 0)) : n + 1 = m := by
  split_ifs at h
  omega

open Classical in
/-- **Combined improvement** (Fürer-Raghavachari 1994, Section 3).  Let `u v` be an edge of `G`
between two different components `K_u`, `K_v` of `T - W`, and `ac` an edge of `T` at `a ∈ W`
that separates `u` from `v` in `T`.  Using the invariant `Flex` at `u` and at `v`, replace `T`
inside `K_u` and inside `K_v`, then add `uv` and remove `ac`.  The result differs from `T` only
inside `K_u ∪ K_v ∪ {a, c}`, has degree at most `k - 1` on `K_u ∪ K_v`, one less at `a`, no more
than `T` elsewhere, and stays connected inside every set `K ⊇ K_u ∪ K_v ∪ {a, c}` on which `T` is
connected. -/
theorem flex_combine {V : Type*} [Fintype V] (G T : SimpleGraph V) (hTG : T ≤ G) (hT : T.IsTree)
    (k : ℕ) (W : Finset V) (hflex : Flex G T k W) (u v a c : V) (huv : G.Adj u v)
    (hu : u ∉ W) (hv : v ∉ W) (hsep : ¬ (offW T W).Reachable u v)
    (ha : a ∈ W) (hac : T.Adj a c) (hcut : ¬ (T.deleteEdges {s(a, c)}).Reachable u v) :
    ∃ T'' : SimpleGraph V, T'' ≤ G ∧ T''.IsTree ∧
      AgreeOff T T'' (compOf T W u ∪ compOf T W v ∪ {a, c}) ∧
      (∀ y ∈ compOf T W u ∪ compOf T W v, T''.degree y + 1 ≤ k) ∧
      T''.degree a + 1 = T.degree a ∧
      (∀ y, y ∉ compOf T W u ∪ compOf T W v → T''.degree y ≤ T.degree y) ∧
      ∀ K : Set V, compOf T W u ∪ compOf T W v ∪ {a, c} ⊆ K →
        (∀ y ∈ K, ∀ z ∈ K, (inside T K).Reachable y z) →
        ∀ y ∈ K, ∀ z ∈ K, (inside T'' K).Reachable y z := by
  obtain ⟨Tu, hTuG, hTu, hTuA, hTuD, hTuu, hTuC⟩ := hflex u hu
  obtain ⟨Tv, hTvG, hTv, hTvA, hTvD, hTvv, hTvC⟩ := hflex v hv
  set Ku := compOf T W u with hKu
  set Kv := compOf T W v with hKv
  -- basic facts on the two components
  have huKu : u ∈ Ku := SimpleGraph.Reachable.refl _
  have hvKv : v ∈ Kv := SimpleGraph.Reachable.refl _
  have hdis : ∀ y, y ∈ Ku → y ∉ Kv := fun y h1 h2 =>
    hsep ((show (offW T W).Reachable u y from h1).trans
      (show (offW T W).Reachable v y from h2).symm)
  have haKu : a ∉ Ku := fun h => fc_not_mem_W T W hu h ha
  have haKv : a ∉ Kv := fun h => fc_not_mem_W T W hv h ha
  have hvKu : v ∉ Ku := fun h => hdis v h hvKv
  have hune : u ≠ v := huv.ne
  have hau : a ≠ u := fun h => hu (h ▸ ha)
  have hav : a ≠ v := fun h => hv (h ▸ ha)
  have hKuK0 : ∀ z, z ∈ Ku → z ∈ Ku ∪ Kv ∪ {a, c} := fun z hz =>
    Set.mem_union_left _ (Set.mem_union_left _ hz)
  have hKvK0 : ∀ z, z ∈ Kv → z ∈ Ku ∪ Kv ∪ {a, c} := fun z hz =>
    Set.mem_union_left _ (Set.mem_union_right _ hz)
  -- the splice
  obtain ⟨Tc, hTc⟩ : ∃ Tc, Tc = splice Tu Tv Ku := ⟨_, rfl⟩
  have hTcin : ∀ x y, x ∈ Ku → y ∈ Ku → (Tc.Adj x y ↔ Tu.Adj x y) := by
    intro x y hx hy
    rw [hTc]
    exact fc_splice_in Tu Tv Ku hx hy
  have hTcout : ∀ x y, ¬ (x ∈ Ku ∧ y ∈ Ku) → (Tc.Adj x y ↔ Tv.Adj x y) := by
    intro x y hxy
    rw [hTc]
    exact fc_splice_out Tu Tv Ku hxy
  have hTcv : ∀ x y, x ∈ Kv → y ∈ Kv → (Tc.Adj x y ↔ Tv.Adj x y) := fun x y hx _ =>
    hTcout x y (fun h => hdis x h.1 hx)
  have hTcT : ∀ x y, ¬ (x ∈ Ku ∧ y ∈ Ku) → ¬ (x ∈ Kv ∧ y ∈ Kv) → (Tc.Adj x y ↔ T.Adj x y) :=
    fun x y h1 h2 => (hTcout x y h1).trans (hTvA x y h2)
  have hTct : Tc.IsTree := by
    rw [hTc]
    exact splice_isTree T Tu Tv Ku hT hTu hTv hTuA hTuC
      (fun x y hx _ => hTvA x y (fun h => hdis x hx h.1))
  have hTcG : Tc ≤ G := by
    intro x y h
    by_cases hxy : x ∈ Ku ∧ y ∈ Ku
    · exact hTuG ((hTcin x y hxy.1 hxy.2).1 h)
    · exact hTvG ((hTcout x y hxy).1 h)
  have hTcac : Tc.Adj a c := (hTcT a c (fun h => haKu h.1) (fun h => haKv h.1)).2 hac
  -- `Tc - ac` does not join `u` and `v`
  have hoff : ∀ x y, (offW T W).Adj x y → (T.deleteEdges {s(a, c)}).Reachable x y := by
    intro x y h
    obtain ⟨hT', hx, hy⟩ := (offW_adj T W x y).1 h
    refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hT', ?_⟩
    rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact hx (h1 ▸ ha)
    · exact hy (h2 ▸ ha)
  have hcut' : ¬ (Tc.deleteEdges {s(a, c)}).Reachable u v := by
    intro h
    apply hcut
    refine fc_lift_reach _ _ ?_ h
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
    obtain ⟨hxy, hne⟩ := hxy
    by_cases h1 : x ∈ Ku ∧ y ∈ Ku
    · exact fc_lift_reach _ _ hoff
        ((show (offW T W).Reachable u x from h1.1).symm.trans
          (show (offW T W).Reachable u y from h1.2))
    by_cases h2 : x ∈ Kv ∧ y ∈ Kv
    · exact fc_lift_reach _ _ hoff
        ((show (offW T W).Reachable v x from h2.1).symm.trans
          (show (offW T W).Reachable v y from h2.2))
    refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨(hTcT x y h1 h2).1 hxy, hne⟩
  have hnuv : ¬ Tc.Adj u v := by
    intro h
    apply hcut'
    refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨h, ?_⟩
    rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact hau h1.symm
    · exact hav h2.symm
  -- the swap
  obtain ⟨T'', hT''⟩ : ∃ T'', T'' = Tc.deleteEdges {s(a, c)} ⊔ SimpleGraph.edge u v :=
    ⟨_, rfl⟩
  have hT''adj : ∀ x y, T''.Adj x y ↔
      (Tc.Adj x y ∧ ¬ s(x, y) = s(a, c)) ∨ ((x = u ∧ y = v ∨ x = v ∧ y = u) ∧ x ≠ y) := by
    intro x y
    rw [hT'', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      SimpleGraph.edge_adj]
  have hT''tree : T''.IsTree := by
    rw [hT'']
    exact swap_isTree Tc hTct a c u v hTcac hcut'
  have hT''G : T'' ≤ G := by
    intro x y h
    rcases (hT''adj x y).1 h with ⟨h1, -⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩
    · exact hTcG h1
    · rw [h1, h2]; exact huv
    · rw [h1, h2]; exact huv.symm
  have hds : ∀ y, T''.degree y + (if y = a ∨ y = c then 1 else 0) =
      Tc.degree y + (if y = u ∨ y = v then 1 else 0) := by
    intro y
    subst hT''
    convert degree_swap Tc a c u v hTcac hune hnuv y
  -- degrees of the splice
  have hdegU : ∀ y, y ∈ Ku → Tc.degree y = Tu.degree y := by
    intro y hy
    apply fc_degree_congr
    intro z
    by_cases hz : z ∈ Ku
    · exact hTcin y z hy hz
    · have h1 : ¬ (y ∈ Ku ∧ z ∈ Ku) := fun h => hz h.2
      exact (hTcout y z h1).trans ((hTvA y z (fun h => hdis y hy h.1)).trans (hTuA y z h1).symm)
  have hdegV : ∀ y, y ∈ Kv → Tc.degree y = Tv.degree y := by
    intro y hy
    apply fc_degree_congr
    intro z
    exact hTcout y z (fun h => hdis y h.1 hy)
  have hdegT : ∀ y, y ∉ Ku → y ∉ Kv → Tc.degree y = T.degree y := by
    intro y h1 h2
    apply fc_degree_congr
    intro z
    exact (hTcout y z (fun h => h1 h.1)).trans (hTvA y z (fun h => h2 h.1))
  -- degree bounds
  have hKdeg : ∀ y ∈ Ku ∪ Kv, T''.degree y + 1 ≤ k := by
    intro y hy
    rcases hy with hy | hy
    · have e := hdegU y hy
      have d1 := hTuD y hy
      by_cases hyu : y = u
      · rw [hyu] at e ⊢
        have := fc_ite_le _ _ _ _ (hds u)
        omega
      · have hyv : y ≠ v := fun h => hvKu (by rw [← h]; exact hy)
        have := fc_ite_le' _ _ _ _ (by rintro (h | h) <;> contradiction) (hds y)
        omega
    · have e := hdegV y hy
      have d1 := hTvD y hy
      by_cases hyv : y = v
      · rw [hyv] at e ⊢
        have := fc_ite_le _ _ _ _ (hds v)
        omega
      · have hyu : y ≠ u := fun h => hdis u huKu (by rw [← h]; exact hy)
        have := fc_ite_le' _ _ _ _ (by rintro (h | h) <;> contradiction) (hds y)
        omega
  have hadeg : T''.degree a + 1 = T.degree a := by
    rw [← hdegT a haKu haKv]
    exact fc_ite_eq _ _ _ _ (Or.inl rfl) (by rintro (h | h) <;> contradiction) (hds a)
  have hodeg : ∀ y, y ∉ Ku ∪ Kv → T''.degree y ≤ T.degree y := by
    intro y hy
    have h1 : y ∉ Ku := fun h => hy (Set.mem_union_left _ h)
    have h2 : y ∉ Kv := fun h => hy (Set.mem_union_right _ h)
    rw [← hdegT y h1 h2]
    refine fc_ite_le' _ _ _ _ ?_ (hds y)
    rintro (h | h)
    · exact h1 (by rw [h]; exact huKu)
    · exact h2 (by rw [h]; exact hvKv)
  -- agreement off the changed set
  have hS : ∀ z, z = a ∨ z = c ∨ z = u ∨ z = v → z ∈ Ku ∪ Kv ∪ {a, c} := by
    intro z hz
    rcases hz with h | h | h | h <;> rw [h]
    · exact Set.mem_union_right _ (Set.mem_insert _ _)
    · exact Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_singleton c))
    · exact hKuK0 u huKu
    · exact hKvK0 v hvKv
  have hAg : AgreeOff T T'' (Ku ∪ Kv ∪ {a, c}) := by
    intro x y hxy
    have n1 : ¬ s(x, y) = s(a, c) := by
      rw [Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hxy ⟨hS x (Or.inl h1), hS y (Or.inr (Or.inl h2))⟩
      · exact hxy ⟨hS x (Or.inr (Or.inl h1)), hS y (Or.inl h2)⟩
    have n2 : ¬ (x = u ∧ y = v ∨ x = v ∧ y = u) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hxy ⟨hS x (Or.inr (Or.inr (Or.inl h1))), hS y (Or.inr (Or.inr (Or.inr h2)))⟩
      · exact hxy ⟨hS x (Or.inr (Or.inr (Or.inr h1))), hS y (Or.inr (Or.inr (Or.inl h2)))⟩
    have n3 : ¬ (x ∈ Ku ∧ y ∈ Ku) := fun h => hxy ⟨hKuK0 x h.1, hKuK0 y h.2⟩
    have n4 : ¬ (x ∈ Kv ∧ y ∈ Kv) := fun h => hxy ⟨hKvK0 x h.1, hKvK0 y h.2⟩
    rw [hT''adj, ← hTcT x y n3 n4]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h n2
    · intro h
      exact Or.inl ⟨h, n1⟩
  -- connectivity inside every K
  have hconn : ∀ K : Set V, Ku ∪ Kv ∪ {a, c} ⊆ K →
      (∀ y ∈ K, ∀ z ∈ K, (inside T K).Reachable y z) →
      ∀ y ∈ K, ∀ z ∈ K, (inside T'' K).Reachable y z := by
    intro K hK hTK
    have hKuK : ∀ z, z ∈ Ku → z ∈ K := fun z hz => hK (hKuK0 z hz)
    have hKvK : ∀ z, z ∈ Kv → z ∈ K := fun z hz => hK (hKvK0 z hz)
    have huK : u ∈ K := hKuK u huKu
    have hvK : v ∈ K := hKvK v hvKv
    have hH : ∀ y ∈ K, ∀ z ∈ K, (inside Tc K).Reachable y z := by
      intro y hy z hz
      refine fc_lift_reach _ _ ?_ (hTK y hy z hz)
      intro p q hpq
      rw [fc_inside_adj] at hpq
      obtain ⟨hpq, hp, hq⟩ := hpq
      by_cases h1 : p ∈ Ku ∧ q ∈ Ku
      · refine fc_lift_reach _ _ ?_ (hTuC p h1.1 q h1.2)
        intro x w hxw
        rw [fc_inside_adj] at hxw
        obtain ⟨hxw, hx, hw⟩ := hxw
        exact SimpleGraph.Adj.reachable
          ((fc_inside_adj _ _ _ _).2 ⟨(hTcin x w hx hw).2 hxw, hKuK x hx, hKuK w hw⟩)
      by_cases h2 : p ∈ Kv ∧ q ∈ Kv
      · refine fc_lift_reach _ _ ?_ (hTvC p h2.1 q h2.2)
        intro x w hxw
        rw [fc_inside_adj] at hxw
        obtain ⟨hxw, hx, hw⟩ := hxw
        exact SimpleGraph.Adj.reachable
          ((fc_inside_adj _ _ _ _).2 ⟨(hTcv x w hx hw).2 hxw, hKvK x hx, hKvK w hw⟩)
      exact SimpleGraph.Adj.reachable
        ((fc_inside_adj _ _ _ _).2 ⟨(hTcT p q h1 h2).2 hpq, hp, hq⟩)
    have hHcut : ¬ ((inside Tc K).deleteEdges {s(a, c)}).Reachable u v := by
      intro h
      apply hcut'
      refine fc_lift_reach _ _ ?_ h
      intro x w hxw
      rw [SimpleGraph.deleteEdges_adj, fc_inside_adj] at hxw
      refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hxw.1.1, hxw.2⟩
    intro y hy z hz
    have hsw := reachable_swap (inside Tc K) a c u v y z hHcut (hH u huK v hvK) (hH u huK y hy)
      (hH u huK z hz)
    refine fc_lift_reach _ _ ?_ hsw
    intro x w hxw
    refine SimpleGraph.Adj.reachable ?_
    rw [fc_inside_adj, hT''adj]
    rw [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, fc_inside_adj, Set.mem_singleton_iff,
      SimpleGraph.edge_adj] at hxw
    rcases hxw with ⟨⟨h1, hx, hw⟩, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl ⟨h1, h2⟩, hx, hw⟩
    · refine ⟨Or.inr ⟨h1, h2⟩, ?_, ?_⟩
      · rcases h1 with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] <;> assumption
      · rcases h1 with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] <;> assumption
  exact ⟨T'', hT''G, hT''tree, hAg, hKdeg, hadeg, hodeg, hconn⟩

end MobilityMatters.Survey.CollisionFreeExploration.Separator
