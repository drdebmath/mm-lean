module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.SeparatorCount

@[expose] public section

/-!
# The Fürer-Raghavachari invariant and splicing trees (hub task 1864)

Part of the existence half of Fürer and Raghavachari, "Approximating the minimum-degree Steiner tree to within one of optimal" (J. Algorithms 17, 1994), Theorem 2.2 / Section 3, used for `exists_blocking_tree` (SeparatorTree.lean) and the lower bound of [Czyzowicz2017Collisionfree, Theorem 3.4] (variant `map-graphs`). Defines `AgreeOff`, `inside`, `compOf`, `Flex` and `splice` (DEFINED).

| statement | Lean | status |
|---|---|---|
| splicing two trees along a set gives a tree | `splice_isTree` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Separator

/-- `T'` has the same edges as `T` except possibly edges with both ends in `K`. -/
def AgreeOff {V : Type*} (T T' : SimpleGraph V) (K : Set V) : Prop :=
  ∀ x y, ¬ (x ∈ K ∧ y ∈ K) → (T'.Adj x y ↔ T.Adj x y)

/-- The edges of `H` with both ends in `K`. -/
def inside {V : Type*} (H : SimpleGraph V) (K : Set V) : SimpleGraph V :=
  H.deleteEdges {e | ∃ x ∈ e, x ∉ K}

/-- The component of `x` in `T - W`, as a set of nodes. -/
def compOf {V : Type*} (T : SimpleGraph V) (W : Finset V) (x : V) : Set V :=
  {y | (offW T W).Reachable x y}

open Classical in
/-- **The Fürer-Raghavachari invariant** for the spanning tree `T` of `G`, the degree bound `k`
and the marked set `W`: for every node `x` outside `W`, with `K` its component in `T - W`, some
spanning tree `T'` of `G` differs from `T` only in edges inside `K`, is connected inside `K`, has
degree at most `k - 1` on `K` and degree at most `k - 2` at `x`. -/
def Flex {V : Type*} [Fintype V] (G T : SimpleGraph V) (k : ℕ) (W : Finset V) : Prop :=
  ∀ x, x ∉ W → ∃ T' : SimpleGraph V, T' ≤ G ∧ T'.IsTree ∧ AgreeOff T T' (compOf T W x) ∧
    (∀ y ∈ compOf T W x, T'.degree y + 1 ≤ k) ∧ T'.degree x + 2 ≤ k ∧
    ∀ y ∈ compOf T W x, ∀ z ∈ compOf T W x, (inside T' (compOf T W x)).Reachable y z

/-- `T1` inside `K`, `T2` elsewhere. -/
def splice {V : Type*} (T1 T2 : SimpleGraph V) (K : Set V) : SimpleGraph V :=
  inside T1 K ⊔ T2.deleteEdges {e | ∀ x ∈ e, x ∈ K}

/-- Helper: in a splice, the ends of every edge of `T2` are joined. -/
theorem splice_reachable_of_adj {V : Type*} (T1 T2 : SimpleGraph V) (K : Set V)
    (hK1 : ∀ y ∈ K, ∀ z ∈ K, (inside T1 K).Reachable y z) {x y : V} (h : T2.Adj x y) :
    (splice T1 T2 K).Reachable x y := by
  by_cases hxy : x ∈ K ∧ y ∈ K
  · exact (hK1 x hxy.1 y hxy.2).mono le_sup_left
  · refine SimpleGraph.Adj.reachable ?_
    refine Or.inr ?_
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨h, ?_⟩
    intro hS
    exact hxy ⟨hS x (Sym2.mem_mk_left x y), hS y (Sym2.mem_mk_right x y)⟩

/-- Helper: a walk of `T2` lifts to reachability in the splice. -/
theorem splice_reachable_of_walk {V : Type*} (T1 T2 : SimpleGraph V) (K : Set V)
    (hK1 : ∀ y ∈ K, ∀ z ∈ K, (inside T1 K).Reachable y z) {x y : V} (p : T2.Walk x y) :
    (splice T1 T2 K).Reachable x y := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (splice_reachable_of_adj T1 T2 K hK1 h).trans ih

/-- **Splicing trees.**  `T1` differs from the tree `T` only inside `K` and is connected inside
`K`; `T2` is a tree with the same edges as `T` inside `K`.  Replacing the edges of `T2` inside `K`
by those of `T1` gives a tree. -/
theorem splice_isTree {V : Type*} [Finite V] (T T1 T2 : SimpleGraph V) (K : Set V)
    (hT : T.IsTree) (hT1 : T1.IsTree) (hT2 : T2.IsTree) (h1 : AgreeOff T T1 K)
    (hK1 : ∀ y ∈ K, ∀ z ∈ K, (inside T1 K).Reachable y z)
    (h2 : ∀ x y, x ∈ K → y ∈ K → (T2.Adj x y ↔ T.Adj x y)) :
    (splice T1 T2 K).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card] at hT hT1 hT2 ⊢
  refine ⟨?_, ?_⟩
  · have : Nonempty V := hT2.1.nonempty
    refine SimpleGraph.Connected.mk (fun x y => ?_)
    obtain ⟨p⟩ := hT2.1.preconnected x y
    exact splice_reachable_of_walk T1 T2 K hK1 p
  · let D : Set (Sym2 V) := {e | ∃ x ∈ e, x ∉ K}
    have hsp : (splice T1 T2 K).edgeSet = (T1.edgeSet \ D) ∪ (T2.edgeSet ∩ D) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [splice, inside, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges,
          Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, D,
          Sym2.mem_iff, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
        tauto
    have ha : T1.edgeSet ∩ D = T.edgeSet ∩ D := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_inter_iff, SimpleGraph.mem_edgeSet, Set.mem_ofPred_eq, D,
          Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
        constructor
        · rintro ⟨hA, hD⟩
          exact ⟨(h1 x y (by tauto)).1 hA, hD⟩
        · rintro ⟨hA, hD⟩
          exact ⟨(h1 x y (by tauto)).2 hA, hD⟩
    have hb : T2.edgeSet \ D = T.edgeSet \ D := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_sdiff, SimpleGraph.mem_edgeSet, Set.mem_ofPred_eq, D,
          Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, not_or, not_not]
        constructor
        · rintro ⟨hA, hx, hy⟩
          exact ⟨(h2 x y hx hy).1 hA, hx, hy⟩
        · rintro ⟨hA, hx, hy⟩
          exact ⟨(h2 x y hx hy).2 hA, hx, hy⟩
    have hdisj : Disjoint (T1.edgeSet \ D) (T2.edgeSet ∩ D) := by
      rw [Set.disjoint_left]
      rintro e ⟨_, he⟩ ⟨_, he'⟩
      exact he he'
    have e1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard T1.edgeSet D
    have e2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard T2.edgeSet D
    have e3 := Set.ncard_inter_add_ncard_sdiff_eq_ncard T.edgeSet D
    have c1 := hT1.2
    have c2 := hT2.2
    have c3 := hT.2
    rw [Nat.card_coe_set_eq] at c1 c2 c3 ⊢
    rw [hsp, Set.ncard_union_eq hdisj]
    rw [ha] at e1
    rw [hb] at e2
    omega

end MobilityMatters.Survey.CollisionFreeExploration.Separator
