module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# Rooted spanning trees for Explore insertion

The newly traversed edges in Bouchard2023Almost, Algorithm 8, can contain a cycle.
A connected traversal admits a spanning subtree that preserves distances from the
call's root. Its edges are all traversed edges, so normalizing the insertion
does not introduce new edges into the accounting of Claim 5.5.
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open scoped Sym2

/-- In a connected graph, every node `v` other than `root` has a neighbour `u` one step closer to `root`. -/
theorem explore_predecessor {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (root v : V) (hne : v ≠ root) :
    ∃ u, G.Adj v u ∧ G.dist root u + 1 = G.dist root v := by
  obtain ⟨walk, hlen⟩ := hG.exists_walk_length_eq_dist v root
  cases walk with
  | nil => exact (hne rfl).elim
  | @cons _ u _ hadj rest =>
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm (u := v) (v := root)] at hlen
      have hup := G.dist_le rest.reverse
      rw [SimpleGraph.Walk.length_reverse] at hup
      have hdown := hadj.diff_dist_adj (u := root)
      exact ⟨u, hadj, by omega⟩

/-- Normalize a connected raw Explore component by keeping a shortest-path
predecessor edge for each vertex other than the root. -/
theorem explore_rooted_spanning_tree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (root : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, T.dist root v = G.dist root v := by
  classical
  let _ := Fintype.ofFinite V
  choose parent hAdj hDepth using
    fun v : {v : V // v ≠ root} => explore_predecessor hG root v.val v.property
  let edge (v : {v : V // v ≠ root}) : Sym2 V := s(v.val, parent v)
  let T := SimpleGraph.fromEdgeSet (Set.range edge)
  have hedges : T.edgeSet = Set.range edge := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    constructor
    · exact fun h => h.1
    · rintro ⟨v, rfl⟩
      exact ⟨⟨v, rfl⟩, by simpa [edge] using (hAdj v).ne⟩
  have hle : T ≤ G := by
    apply SimpleGraph.edgeSet_subset_edgeSet.mp
    rw [hedges]
    rintro _ ⟨v, rfl⟩
    exact hAdj v
  have hwalk : ∀ n v, G.dist root v = n → ∃ p : T.Walk v root, p.length = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases hr : v = root
      · subst v
        exact ⟨.nil, by simpa using hv⟩
      · let w : {v : V // v ≠ root} := ⟨v, hr⟩
        have hd := hDepth w
        have hlt : G.dist root (parent w) < n := by change _ + 1 = G.dist root v at hd; omega
        obtain ⟨p, hp⟩ := ih _ hlt (parent w) rfl
        have he : s(v, parent w) ∈ T.edgeSet := by
          rw [hedges]
          exact ⟨w, rfl⟩
        refine ⟨.cons (show T.Adj v (parent w) from he) p, ?_⟩
        change G.dist root (parent w) + 1 = G.dist root v at hd
        rw [SimpleGraph.Walk.length_cons, hp, hd, hv]
  have hconn : T.Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable T).mpr
    exact ⟨root, fun v => let ⟨p, _⟩ := hwalk _ v rfl; p.reverse.reachable⟩
  let f (v : {v : V // v ≠ root}) : T.edgeSet := ⟨edge v, hedges.symm ▸ ⟨v, rfl⟩⟩
  have hs : Function.Surjective f := by
    intro e
    have he : (e : Sym2 V) ∈ Set.range edge := (le_of_eq hedges) e.property
    obtain ⟨v, hv⟩ := he
    exact ⟨v, Subtype.ext hv⟩
  have hcard := Nat.card_le_card_of_surjective f hs
  rw [Nat.card_eq_fintype_card (α := {v : V // v ≠ root}), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card] at hcard
  have hmin := hconn.card_vert_le_card_edgeSet_add_one
  have hroot : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨⟨root⟩, inferInstance⟩
  have hTree : T.IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by omega⟩
  refine ⟨T, hle, hTree, fun v => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := hwalk _ v rfl
    simpa only [SimpleGraph.Walk.length_reverse, hp] using T.dist_le p.reverse
  · exact (hconn root v).dist_anti hle

/-- A normalized tree has at least one fewer edge than the number of
distinct vertices on any original recursion branch, even when normalizing
the tree shortens all root distances. -/
theorem explore_charge_of_branch {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (branch : List V) (hbranch : branch.Nodup) :
    branch.length ≤ Nat.card T.edgeSet + 1 := by
  have hsize := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  rw [hsize, Nat.card_eq_fintype_card]
  exact hbranch.length_le_card

/-- The simple graph of observed darts on the recorded labels. Orientation
and repeated occurrences do not change its adjacency relation. -/
def exploreDartGraph (labels : Finset ℕ) (darts : List (ℕ × ℕ × ℕ × ℕ)) :
    SimpleGraph labels where
  Adj u v := u ≠ v ∧ ∃ e ∈ darts, (e.1 = u.val ∧ e.2.2.1 = v.val) ∨
    (e.1 = v.val ∧ e.2.2.1 = u.val)
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ => ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- At round zero only the root has been reached. Each subsequent round
assigns an unseen vertex its first neighbor in the preceding round. -/
def exploreParents {V : Type*} [DecidableEq V] (vs : List V) (adj : V → V → Bool)
    (root : V) : ℕ → V → Option V
  | 0 => fun v => if v = root then some root else none
  | n + 1 =>
    let prev := exploreParents vs adj root n
    fun v => (prev v).orElse fun _ => vs.find? fun u => adj v u && (prev u).isSome

/-- Specification of `exploreParents` on a connected graph whose adjacency is decided by `adj` and whose node list `vs` contains every node. After `n` rounds a node has a parent exactly when its distance from `root` is at most `n`, and any parent `u` of a non-root node `v` is adjacent to `v` and one step closer to `root`. -/
theorem exploreParents_spec {V : Type*} [DecidableEq V] (vs : List V)
    (hall : ∀ v, v ∈ vs) {G : SimpleGraph V} (adj : V → V → Bool)
    (ha : ∀ x y, adj x y = true ↔ G.Adj x y) (hg : G.Connected) (root : V) (n : ℕ) :
    ∀ v, let p := exploreParents vs adj root n v
         (p.isSome = true ↔ G.dist root v ≤ n) ∧
         (∀ u, p = some u → v ≠ root → G.Adj v u ∧ G.dist root u + 1 = G.dist root v) := by
  induction n with
  | zero =>
    intro v
    by_cases hv : v = root
    · subst v
      simp [exploreParents]
    · have hd := hg.pos_dist_of_ne (Ne.symm hv)
      simp [exploreParents, hv, show ¬ G.dist root v ≤ 0 by omega]
  | succ n ih =>
    intro v
    dsimp only
    let prev := exploreParents vs adj root n
    let test := fun u => adj v u && (prev u).isSome
    change (((prev v).orElse fun _ => vs.find? test).isSome = true ↔ _) ∧
      (∀ u, (prev v).orElse (fun _ => vs.find? test) = some u → _)
    cases hp : prev v with
    | some old =>
      have hdist := (ih v).1.mp (by change (prev v).isSome = true; simp [hp])
      simp only [Option.orElse_some]
      refine ⟨iff_of_true rfl (by omega), ?_⟩
      intro u hu hne
      exact (ih v).2 u (hp.trans hu) hne
    | none =>
      have hfar : ¬ G.dist root v ≤ n := fun h => by
        have hh := (ih v).1.mpr h
        change (prev v).isSome = true at hh
        simp [hp] at hh
      have hv : v ≠ root := by rintro rfl; simp at hfar
      simp only [Option.orElse_none]
      have good (u : V) (hu : test u = true) :
          G.Adj v u ∧ G.dist root u + 1 = G.dist root v := by
        obtain ⟨he, hd⟩ := Bool.and_eq_true_iff.mp hu
        have he' := (ha v u).mp he
        have hd' := (ih u).1.mp hd
        have hdiff := he'.diff_dist_adj (u := root)
        exact ⟨he', by omega⟩
      constructor
      · constructor
        · intro h
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
          have ht := List.find?_some hu
          have hgood := (good u ht).2
          have hd := (ih u).1.mp (Bool.and_eq_true_iff.mp ht).2
          omega
        · intro hd
          obtain ⟨u, he, hu⟩ := explore_predecessor hg root v hv
          have ht : test u = true := Bool.and_eq_true_iff.mpr
            ⟨(ha v u).mpr he, (ih u).1.mpr (by omega)⟩
          simpa [List.isSome_find?] using (List.any_eq_true.mpr ⟨u, hall u, ht⟩ : vs.any test = true)
      · intro u hu _
        exact good u (List.find?_some hu)

/-- Adjacency test using either orientation of an observed port-labelled dart. -/
def exploreObservedAdj (raw : List (ℕ × ℕ × ℕ × ℕ)) (x y : ℕ) : Bool :=
  x != y && raw.any fun e =>
    (e.1 == x && e.2.2.1 == y) || (e.1 == y && e.2.2.1 == x)

/-- The Boolean test `exploreObservedAdj` on two recorded labels holds exactly when they are adjacent in `exploreDartGraph labels raw`. -/
theorem exploreObservedAdj_spec (labels : Finset ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ))
    (x y : labels) : exploreObservedAdj raw x y = true ↔ (exploreDartGraph labels raw).Adj x y := by
  simp only [exploreObservedAdj, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq, exploreDartGraph]
  exact and_congr_left' (not_congr Subtype.ext_iff.symm)

/-- Compute the parent assigned by the depth-bounded Explore search, using
the order of labels in the CDFS output to break ties. -/
def exploreObservedParent (labels : List ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ))
    (root : labels.toFinset) (depth : ℕ) : labels.toFinset → Option labels.toFinset :=
  let vs : List labels.toFinset := labels.attach.map fun x => ⟨x.val, List.mem_toFinset.mpr x.property⟩
  exploreParents vs (fun x y => exploreObservedAdj raw x y) root depth

/-- If the observed dart graph is connected and a non-root label `v` lies within `depth` of `root`, then `exploreObservedParent` assigns it a parent `u` that is adjacent to `v` and one step closer to `root`. -/
theorem exploreObservedParent_spec (labels : List ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ))
    (root v : labels.toFinset) (depth : ℕ) (hg : (exploreDartGraph labels.toFinset raw).Connected)
    (hd : (exploreDartGraph labels.toFinset raw).dist root v ≤ depth) (hv : v ≠ root) :
    ∃ u, exploreObservedParent labels raw root depth v = some u ∧
      (exploreDartGraph labels.toFinset raw).Adj v u ∧
      (exploreDartGraph labels.toFinset raw).dist root u + 1 =
        (exploreDartGraph labels.toFinset raw).dist root v := by
  let vs : List labels.toFinset := labels.attach.map fun x => ⟨x.val, List.mem_toFinset.mpr x.property⟩
  have hall (x : labels.toFinset) : x ∈ vs := List.mem_map.mpr
    ⟨⟨x.val, List.mem_toFinset.mp x.property⟩, List.mem_attach _ _, rfl⟩
  have h := exploreParents_spec vs hall _ (exploreObservedAdj_spec _ raw) hg root depth v
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (h.1.mpr hd)
  exact ⟨u, hu, h.2 _ hu hv⟩

/-- Retain original darts with a parent-child endpoint pair. The guard also
gives a total result for a malformed observation with a missing root. -/
def exploreNormalize (labels : List ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ)) (root depth : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  if hr : root ∈ labels.toFinset then
    let parent := exploreObservedParent labels raw ⟨root, hr⟩ depth
    raw.filter fun e =>
      if hx : e.1 ∈ labels.toFinset then
        if hy : e.2.2.1 ∈ labels.toFinset then
          let x : labels.toFinset := ⟨e.1, hx⟩
          let y : labels.toFinset := ⟨e.2.2.1, hy⟩
          x != y && (parent x == some y || parent y == some x)
        else false
      else false
  else []

/-- The normalized dart list is a sublist of the raw list, so normalization introduces no new darts and preserves their relative order. -/
theorem exploreNormalize_sublist (labels : List ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ)) (root depth : ℕ) :
    (exploreNormalize labels raw root depth).Sublist raw := by
  unfold exploreNormalize
  split
  · exact List.filter_sublist
  · exact List.nil_sublist _

#print axioms exploreObservedParent_spec
#print axioms exploreNormalize_sublist

/-- Keep precisely those original darts whose unordered endpoints are adjacent
in the chosen subgraph. The port labels and relative order are preserved. -/
theorem explore_restrict_darts (labels : Finset ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ))
    (T : SimpleGraph labels) (hT : T ≤ exploreDartGraph labels raw) :
    ∃ darts : List (ℕ × ℕ × ℕ × ℕ), darts.Sublist raw ∧ exploreDartGraph labels darts = T := by
  classical
  let keep (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
    ∃ h₁ : e.1 ∈ labels, ∃ h₂ : e.2.2.1 ∈ labels, T.Adj ⟨e.1, h₁⟩ ⟨e.2.2.1, h₂⟩
  let darts := raw.filter fun e => decide (keep e)
  refine ⟨darts, List.filter_sublist, ?_⟩
  ext u v
  constructor
  · rintro ⟨_, e, he, h⟩
    have hk : keep e := of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨h₁, h₂, ha⟩ := hk
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hu' : (⟨e.1, h₁⟩ : labels) = u := Subtype.ext hu
      have hv' : (⟨e.2.2.1, h₂⟩ : labels) = v := Subtype.ext hv
      simpa only [hu', hv'] using ha
    · have hu' : (⟨e.2.2.1, h₂⟩ : labels) = u := Subtype.ext hu
      have hv' : (⟨e.1, h₁⟩ : labels) = v := Subtype.ext hv
      simpa only [hu', hv'] using ha.symm
  · intro h
    obtain ⟨hne, e, he, heq⟩ := hT h
    have hk : keep e := by
      rcases heq with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · refine ⟨hu.symm ▸ u.property, hv.symm ▸ v.property, ?_⟩
        convert h using 1 <;> apply Subtype.ext <;> assumption
      · refine ⟨hv.symm ▸ v.property, hu.symm ▸ u.property, ?_⟩
        convert h.symm using 1 <;> apply Subtype.ext <;> assumption
    exact ⟨hne, e, List.mem_filter.mpr ⟨he, decide_eq_true hk⟩, heq⟩

/-- Explore can retain the entire vertex set and normalize only the original
dart list, while keeping all shortest path lengths from its starting vertex. -/
theorem explore_normalized_darts (labels : Finset ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ))
    (hG : (exploreDartGraph labels raw).Connected) (root : labels) :
    ∃ darts : List (ℕ × ℕ × ℕ × ℕ), darts.Sublist raw ∧
      (exploreDartGraph labels darts).IsTree ∧
      ∀ v, (exploreDartGraph labels darts).dist root v = (exploreDartGraph labels raw).dist root v := by
  obtain ⟨T, hle, hT, hdist⟩ := explore_rooted_spanning_tree hG root
  obtain ⟨darts, hsub, heq⟩ := explore_restrict_darts labels raw T hle
  exact ⟨darts, hsub, heq.symm ▸ hT, fun v => by rw [heq, hdist]⟩

#print axioms explore_normalized_darts
#print axioms explore_rooted_spanning_tree
#print axioms explore_charge_of_branch

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
