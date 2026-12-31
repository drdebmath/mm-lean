module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostDefs

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: Prune: sizes and goodness of the pruned pieces (Claim 5.6)

Piece of hub task 2411 (`geTwo_cost`, [Bouchard2023Almost] Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`,
Claims 5.3, 5.5-5.7, PDF p.13-16 and p.19-24), about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| Prune: sizes and goodness of the pruned pieces (Claim 5.6) | `geTwo_prune_spec` | PROVED |

Method: on a good tree, `trBall`/`trDist` agree with the graph distance of `exploreDartGraph`
(`prune_ball`, `prune_trDist`). The rest and each cut subtree contain every label on a shortest path
from their root to each of their labels, so they span good subtrees (`prune_restrict_good`). Two cut
roots at the same depth have disjoint subtrees by path uniqueness in a tree (`prune_tree_unique`), so
each dart is counted in at most one piece (`prune_sum_filter`).
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The simple graph of a tree of the tree set. -/
abbrev trG (T : Tr) : SimpleGraph T.1.toFinset := exploreDartGraph T.1.toFinset T.2

/-- In a connected graph, every node `v` other than `root` has a neighbour `u` that is one step closer to `root`: `G.Adj v u` and `G.dist root u + 1 = G.dist root v`. -/
theorem prune_pred {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (root v : V) (hne : v ≠ root) :
    ∃ u, G.Adj v u ∧ G.dist root u + 1 = G.dist root v :=
  explore_predecessor hG root v hne

/-- If the predicate `p` holds exactly from `k` onwards (`p n = true ↔ k ≤ n`), then for every `N > k` the first element of `List.range N` satisfying `p` is `k`. -/
theorem prune_find_range (p : ℕ → Bool) (k : ℕ) (hp : ∀ n, p n = true ↔ k ≤ n) :
    ∀ N, k < N → (List.range N).find? p = some k := by
  have h0 : ∀ N, N ≤ k → (List.range N).find? p = none := by
    intro N hN
    rw [List.find?_eq_none]
    intro n hn h
    rw [List.mem_range] at hn
    have := (hp n).1 h
    omega
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro hN
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_ge k N with h | h
    · rw [ih h]; rfl
    · have hk : N = k := by omega
      subst hk
      rw [h0 N le_rfl]
      simp [(hp N).2 le_rfl]

/-- In a connected tree graph `trG T`, if the labels `y` and `x` are joined by a dart of `T.2` (in either direction), then the distance from `a` to `x` is at most the distance from `a` to `y` plus one. -/
theorem prune_dist_succ (T : Tr) (hc : (trG T).Connected) {a y x : ℕ} (ha : a ∈ T.1.toFinset)
    (hy : y ∈ T.1.toFinset) (hx : x ∈ T.1.toFinset)
    (h : ∃ e ∈ T.2, (e.1 = y ∧ e.2.2.1 = x) ∨ (e.1 = x ∧ e.2.2.1 = y)) :
    (trG T).dist ⟨a, ha⟩ ⟨x, hx⟩ ≤ (trG T).dist ⟨a, ha⟩ ⟨y, hy⟩ + 1 := by
  by_cases hxy : (⟨y, hy⟩ : T.1.toFinset) = ⟨x, hx⟩
  · rw [hxy]; omega
  · have hadj : (trG T).Adj ⟨y, hy⟩ ⟨x, hx⟩ := ⟨hxy, h⟩
    have h1 := hc.dist_triangle (u := ⟨a, ha⟩) (v := ⟨y, hy⟩) (w := ⟨x, hx⟩)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj] at h1
    exact h1

/-- On a tree whose darts have both ends among its labels and whose graph is connected, `trBall T a n` is the set of labels at graph distance at most `n` from `a`: `x ∈ trBall T a n` iff `x` is a label of `T` with `(trG T).dist a x ≤ n`. -/
theorem prune_ball (T : Tr) (hE : ∀ e ∈ T.2, e.1 ∈ T.1 ∧ e.2.2.1 ∈ T.1)
    (hc : (trG T).Connected) (a : ℕ) (ha : a ∈ T.1.toFinset) :
    ∀ n x, x ∈ trBall T a n ↔ ∃ hx : x ∈ T.1.toFinset, (trG T).dist ⟨a, ha⟩ ⟨x, hx⟩ ≤ n := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [trBall, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨ha, by simp⟩
    · rintro ⟨hx, h⟩
      have h0 : (trG T).dist ⟨a, ha⟩ ⟨x, hx⟩ = 0 := by omega
      rw [(hc.preconnected _ _).dist_eq_zero_iff] at h0
      exact (congrArg Subtype.val h0).symm
  | succ n ih =>
    intro x
    have hmem : x ∈ trBall T a (n+1) ↔ x ∈ trBall T a n ∨
        ∃ e ∈ T.2, (e.1 ∈ trBall T a n ∧ e.2.2.1 = x) ∨ (e.2.2.1 ∈ trBall T a n ∧ e.1 = x) := by
      simp only [trBall, trDarts, List.mem_append, List.mem_map, List.mem_filter,
        List.contains_iff_mem]
      constructor
      · rintro (h | ⟨e, ⟨he | ⟨e', he', rfl⟩, h1⟩, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, he, Or.inl ⟨h1, h2⟩⟩
        · exact Or.inr ⟨e', he', Or.inr ⟨h1, h2⟩⟩
      · rintro (h | ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, ⟨Or.inl he, h1⟩, h2⟩
        · exact Or.inr ⟨_, ⟨Or.inr ⟨e, he, rfl⟩, h1⟩, h2⟩
    rw [hmem]
    constructor
    · rintro (h | ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · obtain ⟨hx, hd⟩ := (ih x).1 h
        exact ⟨hx, by omega⟩
      · obtain ⟨hy, hd⟩ := (ih _).1 h1
        have hx : x ∈ T.1.toFinset := by rw [← h2]; exact List.mem_toFinset.2 (hE e he).2
        have := prune_dist_succ T hc ha hy hx ⟨e, he, Or.inl ⟨rfl, h2⟩⟩
        exact ⟨hx, by omega⟩
      · obtain ⟨hy, hd⟩ := (ih _).1 h1
        have hx : x ∈ T.1.toFinset := by rw [← h2]; exact List.mem_toFinset.2 (hE e he).1
        have := prune_dist_succ T hc ha hy hx ⟨e, he, Or.inr ⟨h2, rfl⟩⟩
        exact ⟨hx, by omega⟩
    · rintro ⟨hx, hd⟩
      rcases Nat.lt_or_ge ((trG T).dist ⟨a, ha⟩ ⟨x, hx⟩) (n + 1) with h | h
      · exact Or.inl ((ih x).2 ⟨hx, by omega⟩)
      · have hne : (⟨x, hx⟩ : T.1.toFinset) ≠ ⟨a, ha⟩ := by
          intro he; rw [he, SimpleGraph.dist_self] at h; omega
        obtain ⟨⟨y, hy⟩, hadj, hdy⟩ := prune_pred hc _ _ hne
        obtain ⟨_, e, he, h'⟩ := hadj
        have hyB : y ∈ trBall T a n := (ih y).2 ⟨hy, by omega⟩
        right
        rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨e, he, Or.inr ⟨h2 ▸ hyB, h1⟩⟩
        · exact ⟨e, he, Or.inl ⟨h1 ▸ hyB, h2⟩⟩

/-- In a connected tree graph, every distance between two labels is smaller than the number of labels of the tree. -/
theorem prune_card_lt (T : Tr) (hc : (trG T).Connected) (a x : T.1.toFinset) :
    (trG T).dist a x < T.1.toFinset.card := by
  obtain ⟨p, hp, hl⟩ := hc.exists_path_of_dist a x
  have := hp.length_lt
  simp only [Fintype.card_coe] at this
  omega

/-- On a tree whose darts have both ends among its labels and whose graph is connected, `trDist T a x` equals the graph distance in `trG T` between the labels `a` and `x`. -/
theorem prune_trDist (T : Tr) (hE : ∀ e ∈ T.2, e.1 ∈ T.1 ∧ e.2.2.1 ∈ T.1)
    (hc : (trG T).Connected) {a x : ℕ} (ha : a ∈ T.1.toFinset) (hx : x ∈ T.1.toFinset) :
    trDist T a x = (trG T).dist ⟨a, ha⟩ ⟨x, hx⟩ := by
  unfold trDist
  have hlt := prune_card_lt T hc ⟨a, ha⟩ ⟨x, hx⟩
  have hlen : T.1.toFinset.card ≤ T.1.length := List.toFinset_card_le _
  rw [prune_find_range _ ((trG T).dist ⟨a, ha⟩ ⟨x, hx⟩) ?_ _ (by omega)]
  · rfl
  · intro n
    rw [List.contains_iff_mem, prune_ball T hE hc a ha n x]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩

theorem prune_trDist_card (P : Tr) (hP : TrGood P) {a x : ℕ} (ha : a ∈ P.1) (hx : x ∈ P.1) :
    trDist P a x + 1 ≤ P.1.toFinset.card := by
  rw [prune_trDist P hP.1 hP.2.connected (List.mem_toFinset.2 ha) (List.mem_toFinset.2 hx)]
  have := prune_card_lt P hP.2.connected ⟨a, List.mem_toFinset.2 ha⟩ ⟨x, List.mem_toFinset.2 hx⟩
  omega

theorem prune_restrict_mem (T : Tr) (S : List ℕ) (x : ℕ) :
    x ∈ (trRestrict T S).1 ↔ x ∈ T.1 ∧ x ∈ S := by
  simp [trRestrict, List.mem_filter]

theorem prune_restrict_dart (T : Tr) (S : List ℕ) (e : ℕ × ℕ × ℕ × ℕ) :
    e ∈ (trRestrict T S).2 ↔ e ∈ T.2 ∧ e.1 ∈ S ∧ e.2.2.1 ∈ S := by
  simp [trRestrict, List.mem_filter]

/-- A set of labels of a good tree that contains `a` and every label on a shortest path from `a`
to each of its labels spans a good subtree. -/
theorem prune_restrict_good (T : Tr) (hT : TrGood T) (S : List ℕ) (a : ℕ) (ha : a ∈ T.1.toFinset)
    (haS : a ∈ S)
    (hS : ∀ x (hx : x ∈ T.1.toFinset), x ∈ S → ∀ y (hy : y ∈ T.1.toFinset),
      (trG T).dist ⟨a, ha⟩ ⟨y, hy⟩ + (trG T).dist ⟨y, hy⟩ ⟨x, hx⟩ =
        (trG T).dist ⟨a, ha⟩ ⟨x, hx⟩ → y ∈ S) :
    TrGood (trRestrict T S) := by
  have hc : (trG T).Connected := hT.2.connected
  have hRT : ∀ x, x ∈ (trRestrict T S).1.toFinset → x ∈ T.1.toFinset := by
    intro x hx
    rw [List.mem_toFinset, prune_restrict_mem] at hx
    exact List.mem_toFinset.2 hx.1
  refine ⟨?_, ?_⟩
  · intro e he
    rw [prune_restrict_dart] at he
    obtain ⟨h1, h2⟩ := hT.1 e he.1
    exact ⟨(prune_restrict_mem T S _).2 ⟨h1, he.2.1⟩, (prune_restrict_mem T S _).2 ⟨h2, he.2.2⟩⟩
  · have haR : a ∈ (trRestrict T S).1.toFinset := by
      rw [List.mem_toFinset, prune_restrict_mem]
      exact ⟨List.mem_toFinset.1 ha, haS⟩
    let f : trG (trRestrict T S) →g trG T :=
      { toFun := fun x => ⟨x.1, hRT x.1 x.2⟩
        map_rel' := by
          rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨hne, e, he, h⟩
          refine ⟨fun h' => hne (Subtype.ext (by have := congrArg Subtype.val h'; exact this)), e, ?_, h⟩
          rw [prune_restrict_dart] at he
          exact he.1 }
    have hinj : Function.Injective f := by
      intro x y h
      have := congrArg Subtype.val h
      exact Subtype.ext this
    have hreach : ∀ n x (hx : x ∈ (trRestrict T S).1.toFinset),
        (trG T).dist ⟨a, ha⟩ ⟨x, hRT x hx⟩ = n →
          (trG (trRestrict T S)).Reachable ⟨a, haR⟩ ⟨x, hx⟩ := by
      intro n
      induction n with
      | zero =>
        intro x hx h0
        rw [(hc.preconnected _ _).dist_eq_zero_iff] at h0
        have : (⟨x, hx⟩ : (trRestrict T S).1.toFinset) = ⟨a, haR⟩ :=
          Subtype.ext (congrArg Subtype.val h0).symm
        rw [this]
      | succ n ih =>
        intro x hx hd
        have hne : (⟨x, hRT x hx⟩ : T.1.toFinset) ≠ ⟨a, ha⟩ := by
          intro he; rw [he, SimpleGraph.dist_self] at hd; omega
        obtain ⟨⟨y, hy⟩, hadj, hdy⟩ := prune_pred hc _ _ hne
        have hxS : x ∈ S := ((prune_restrict_mem T S x).1 (List.mem_toFinset.1 hx)).2
        have hy1 : (trG T).dist ⟨y, hy⟩ ⟨x, hRT x hx⟩ = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm
        have hyS : y ∈ S := hS x (hRT x hx) hxS y hy (by omega)
        have hyR : y ∈ (trRestrict T S).1.toFinset := by
          rw [List.mem_toFinset, prune_restrict_mem]
          exact ⟨List.mem_toFinset.1 hy, hyS⟩
        have h1 := ih y hyR (by omega)
        obtain ⟨hne', e, he, h'⟩ := hadj
        have hadjR : (trG (trRestrict T S)).Adj ⟨y, hyR⟩ ⟨x, hx⟩ := by
          refine ⟨fun h'' => hne' (Subtype.ext (congrArg Subtype.val h'').symm), e, ?_, ?_⟩
          · rw [prune_restrict_dart]
            rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨he, h1 ▸ hxS, h2 ▸ hyS⟩
            · exact ⟨he, h1 ▸ hyS, h2 ▸ hxS⟩
          · exact h'.symm
        exact h1.trans hadjR.reachable
    have hconn : (trG (trRestrict T S)).Connected := by
      have : Nonempty (trRestrict T S).1.toFinset := ⟨⟨a, haR⟩⟩
      refine SimpleGraph.Connected.mk ?_
      intro x y
      exact (hreach _ x.1 x.2 rfl).symm.trans (hreach _ y.1 y.2 rfl)
    exact ⟨hconn, hT.2.isAcyclic.comap f hinj⟩

theorem prune_levels {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (r : V) :
    ∀ n x, G.dist r x = n → ∀ k ≤ n, ∃ y, G.dist r y = k := by
  intro n
  induction n with
  | zero => intro x hx k hk; exact ⟨x, by omega⟩
  | succ n ih =>
    intro x hx k hk
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · have hne : x ≠ r := by intro he; rw [he, SimpleGraph.dist_self] at hx; omega
      obtain ⟨y, _, hy⟩ := prune_pred hG r x hne
      exact ih y (by omega) k (by omega)
    · exact ⟨x, by omega⟩

theorem prune_tree_unique {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (u c c' x : V)
    (h : G.dist u c = G.dist u c') (h1 : G.dist u x = G.dist u c + G.dist c x)
    (h2 : G.dist u x = G.dist u c' + G.dist c' x) : c = c' := by
  have hc := hG.connected
  obtain ⟨p, -, hp⟩ := hc.exists_path_of_dist u c
  obtain ⟨q, -, hq⟩ := hc.exists_path_of_dist c x
  obtain ⟨p', -, hp'⟩ := hc.exists_path_of_dist u c'
  obtain ⟨q', -, hq'⟩ := hc.exists_path_of_dist c' x
  have hw : (p.append q).IsPath :=
    (p.append q).isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_append]; omega)
  have hw' : (p'.append q').IsPath :=
    (p'.append q').isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_append]; omega)
  have heq := (hG.isAcyclic.subsingleton_path u x).elim ⟨_, hw⟩ ⟨_, hw'⟩
  have hv := congrArg (fun r : G.Path u x => r.1.getVert (G.dist u c)) heq
  simp only [SimpleGraph.Walk.getVert_append, hp, hp', h, lt_irrefl, ↓reduceIte,
    Nat.sub_self, SimpleGraph.Walk.getVert_zero] at hv
  exact hv

theorem prune_foldr_max (f : ℕ → ℕ) (L : List ℕ) (k : ℕ) (hk : k ≤ (L.map f).foldr max 0) :
    k = 0 ∨ ∃ x ∈ L, k ≤ f x := by
  induction L with
  | nil => left; simpa using hk
  | cons y L ih =>
    simp only [List.map_cons, List.foldr_cons, le_max_iff] at hk
    rcases hk with hk | hk
    · exact Or.inr ⟨y, List.mem_cons_self .., hk⟩
    · rcases ih hk with h | ⟨x, hx, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem prune_sum_filter {α : Type*} (ps : List (α → Bool))
    (hps : ps.Pairwise fun p q => ∀ a, ¬ (p a = true ∧ q a = true)) :
    ∀ L : List α, (ps.map fun p => (L.filter p).length).sum ≤ L.length := by
  induction ps with
  | nil => intro L; simp
  | cons p ps ih =>
    intro L
    rw [List.pairwise_cons] at hps
    have hrw : (ps.map fun q => (L.filter q).length) =
        ps.map fun q => ((L.filter fun a => !p a).filter q).length := by
      apply List.map_congr_left
      intro q hq
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro a _
      by_cases hqa : q a = true
      · have := hps.1 q hq a
        simp_all
      · simp_all
    have h1 := ih hps.2 (L.filter fun a => !p a)
    have h2 := List.length_eq_length_filter_add (l := L) p
    simp only [List.map_cons, List.sum_cons]
    rw [hrw]
    omega

/-- A root of a cut subtree of Algorithm 7. -/
def pruneRoot (l : ℕ) (T : Tr) (u c : ℕ) : Prop :=
  c ∈ T.1 ∧ trDist T u c = pruneDepth l ∧ l / 4 - 1 ≤ trEcc (trRestrict T (trSubtree T u c)) c

theorem prune_cut_mem (l : ℕ) (T : Tr) (u : ℕ) (P : Tr) :
    P ∈ pruneCut l T u ↔ ∃ c, pruneRoot l T u c ∧ P = trRestrict T (trSubtree T u c) := by
  simp only [pruneCut, List.mem_map, List.mem_filter, List.mem_dedup, beq_iff_eq,
    decide_eq_true_eq, pruneRoot]
  constructor
  · rintro ⟨c, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨c, ⟨h1, h2, h3⟩, rfl⟩
  · rintro ⟨c, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨c, ⟨⟨h1, h2⟩, h3⟩, rfl⟩

theorem prune_subtree_mem (T : Tr) (u c x : ℕ) :
    x ∈ trSubtree T u c ↔ x ∈ T.1 ∧ trDist T u x = trDist T u c + trDist T c x := by
  simp [trSubtree]

theorem prune_rest_set_mem (l : ℕ) (T : Tr) (u x : ℕ) :
    x ∈ T.1.filter (fun x => !((pruneCut l T u).any fun P => P.1.contains x)) ↔
      x ∈ T.1 ∧ ∀ c, pruneRoot l T u c → x ∉ trSubtree T u c := by
  rw [List.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun c hc hxc => ?_⟩
    have hP : trRestrict T (trSubtree T u c) ∈ pruneCut l T u := (prune_cut_mem l T u _).2 ⟨c, hc, rfl⟩
    have : ((pruneCut l T u).any fun P => P.1.contains x) = true :=
      List.any_eq_true.2 ⟨_, hP, by rw [List.contains_iff_mem, prune_restrict_mem]; exact ⟨hx, hxc⟩⟩
    rw [this] at h
    exact absurd h (by decide)
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hany
    obtain ⟨P, hP, hxP⟩ := List.any_eq_true.1 hany
    obtain ⟨c, hc, rfl⟩ := (prune_cut_mem l T u P).1 hP
    rw [List.contains_iff_mem, prune_restrict_mem] at hxP
    exact h c hc hxP.2

theorem geTwo_prune_spec (l : ℕ) (T : Tr) (u : ℕ) (hT : TrGood T) (hu : u ∈ T.1) :
    TrGood (pruneRest l T u) ∧ u ∈ (pruneRest l T u).1 ∧
    (TrBig l T → TrBig l (pruneRest l T u)) ∧
    (∀ P ∈ pruneCut l T u, TrGood P ∧ TrBig l P) ∧
    tsSize (pruneCut l T u) + trSize (pruneRest l T u) ≤ trSize T ∧
    (∀ e ∈ (pruneRest l T u).2, e ∈ T.2) ∧ (∀ P ∈ pruneCut l T u, ∀ e ∈ P.2, e ∈ T.2) ∧
    (∀ x ∈ (pruneRest l T u).1, x ∈ T.1) ∧ (∀ P ∈ pruneCut l T u, ∀ x ∈ P.1, x ∈ T.1) := by
  classical
  have hc : (trG T).Connected := hT.2.connected
  have hE := hT.1
  have huF : u ∈ T.1.toFinset := List.mem_toFinset.2 hu
  have hD : ∀ {a x : ℕ} (ha : a ∈ T.1) (hx : x ∈ T.1), trDist T a x =
      (trG T).dist ⟨a, List.mem_toFinset.2 ha⟩ ⟨x, List.mem_toFinset.2 hx⟩ :=
    fun ha hx => prune_trDist T hE hc _ _
  have htri : ∀ {a b x : ℕ} (ha : a ∈ T.1) (hb : b ∈ T.1) (hx : x ∈ T.1),
      trDist T a x ≤ trDist T a b + trDist T b x := by
    intro a b x ha hb hx; rw [hD ha hx, hD ha hb, hD hb hx]; exact hc.dist_triangle
  have hself : ∀ {a : ℕ} (ha : a ∈ T.1), trDist T a a = 0 := by
    intro a ha; rw [hD ha ha]; exact SimpleGraph.dist_self
  have hd1 : 1 ≤ pruneDepth l := le_max_left _ _
  have hdl : l / 8 + 1 ≤ pruneDepth l := by
    have := le_max_left 1 (l / 4); have := le_max_right 1 (l / 4)
    simp only [pruneDepth]; omega
  have hdeep : ∀ c y, pruneRoot l T u c → y ∈ trSubtree T u c → pruneDepth l ≤ trDist T u y := by
    intro c y hc' hy
    have := ((prune_subtree_mem T u c y).1 hy).2
    rw [hc'.2.1] at this; omega
  set SR := T.1.filter (fun x => !((pruneCut l T u).any fun P => P.1.contains x)) with hSRdef
  have hrestEq : pruneRest l T u = trRestrict T SR := rfl
  have hSR := prune_rest_set_mem l T u
  have hrest : ∀ x, x ∈ (pruneRest l T u).1 ↔ x ∈ T.1 ∧ ∀ c, pruneRoot l T u c →
      x ∉ trSubtree T u c := by
    intro x; rw [hrestEq, prune_restrict_mem, hSR]; tauto
  have huS : u ∈ SR := by
    rw [hSR]
    exact ⟨hu, fun c hc' huc => by have := hdeep c u hc' huc; rw [hself hu] at this; omega⟩
  -- the rest is good
  have hRgood : TrGood (pruneRest l T u) := by
    rw [hrestEq]
    refine prune_restrict_good T hT SR u huF huS ?_
    intro x hx hxS y hy hdist
    have hxT := List.mem_toFinset.1 hx
    have hyT := List.mem_toFinset.1 hy
    have hd' : trDist T u y + trDist T y x = trDist T u x := by
      rw [hD hu hyT, hD hyT hxT, hD hu hxT]; exact hdist
    rw [hSR] at hxS ⊢
    refine ⟨hyT, fun c hc' hyc => hxS.2 c hc' ?_⟩
    obtain ⟨-, hyc⟩ := (prune_subtree_mem T u c y).1 hyc
    have h1 := htri hu hc'.1 hxT
    have h2 := htri hc'.1 hyT hxT
    exact (prune_subtree_mem T u c x).2 ⟨hxT, by omega⟩
  -- the cut pieces
  have hcut : ∀ P ∈ pruneCut l T u, TrGood P ∧ TrBig l P := by
    intro P hP
    obtain ⟨c, hc', rfl⟩ := (prune_cut_mem l T u P).1 hP
    have hcT := hc'.1
    have hcS : c ∈ trSubtree T u c := (prune_subtree_mem T u c c).2 ⟨hcT, by rw [hself hcT]; omega⟩
    have hgood : TrGood (trRestrict T (trSubtree T u c)) := by
      refine prune_restrict_good T hT _ c (List.mem_toFinset.2 hcT) hcS ?_
      intro x hx hxS y hy hdist
      have hxT := List.mem_toFinset.1 hx
      have hyT := List.mem_toFinset.1 hy
      have hd' : trDist T c y + trDist T y x = trDist T c x := by
        rw [hD hcT hyT, hD hyT hxT, hD hcT hxT]; exact hdist
      obtain ⟨-, hxc⟩ := (prune_subtree_mem T u c x).1 hxS
      have h1 := htri hu hcT hyT
      have h2 := htri hu hyT hxT
      exact (prune_subtree_mem T u c y).2 ⟨hyT, by omega⟩
    have hcP : c ∈ (trRestrict T (trSubtree T u c)).1 := (prune_restrict_mem T _ c).2 ⟨hcT, hcS⟩
    refine ⟨hgood, ?_⟩
    unfold TrBig
    by_cases h8 : l / 8 = 0
    · rw [h8]
      exact Finset.card_pos.2 ⟨c, List.mem_toFinset.2 hcP⟩
    · have hecc := hc'.2.2
      unfold trEcc at hecc
      rcases prune_foldr_max _ _ _ hecc with h0 | ⟨x, hx, hle⟩
      · omega
      · have := prune_trDist_card _ hgood hcP hx
        omega
  refine ⟨hRgood, (hrest u).2 ⟨hu, ?_⟩, ?_, hcut, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc' huc
    have := hdeep c u hc' huc; rw [hself hu] at this; omega
  · -- the rest is big
    intro hbig
    unfold TrBig at hbig ⊢
    by_cases hex : ∃ c, pruneRoot l T u c
    · obtain ⟨c, hc'⟩ := hex
      have hcF : c ∈ T.1.toFinset := List.mem_toFinset.2 hc'.1
      have hlev := prune_levels hc ⟨u, huF⟩ (pruneDepth l) ⟨c, hcF⟩
        ((hD hu hc'.1).symm.trans hc'.2.1)
      have hk : ∀ k, ∃ y : T.1.toFinset, k < pruneDepth l → (trG T).dist ⟨u, huF⟩ y = k := by
        intro k
        by_cases hk : k < pruneDepth l
        · obtain ⟨y, hy⟩ := hlev k hk.le
          exact ⟨y, fun _ => hy⟩
        · exact ⟨⟨u, huF⟩, fun h => absurd h hk⟩
      choose f hf using hk
      have hcard : pruneDepth l ≤ (pruneRest l T u).1.toFinset.card := by
        refine Finset.le_card_of_inj_on_range (fun k => (f k).1) ?_ ?_
        · intro i hi
          have hfiT : (f i).1 ∈ T.1 := List.mem_toFinset.1 (f i).2
          rw [List.mem_toFinset, hrest]
          refine ⟨hfiT, fun c' hc'' hsc => ?_⟩
          have h1 := hdeep c' _ hc'' hsc
          rw [hD hu hfiT] at h1
          have h2 := hf i hi
          change (trG T).dist ⟨u, huF⟩ ⟨(f i).1, (f i).2⟩ = i at h2
          omega
        · intro i hi j hj h
          have hij : f i = f j := Subtype.ext h
          have h1 := hf i hi
          have h2 := hf j hj
          rw [hij] at h1
          omega
      omega
    · push Not at hex
      refine le_trans hbig (Finset.card_le_card ?_)
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact (hrest x).2 ⟨hx, fun c hc' => absurd hc' (hex c)⟩
  · -- sizes
    let L := (T.1.dedup.filter fun c => trDist T u c == pruneDepth l).filter fun c =>
      decide (l / 4 - 1 ≤ trEcc (trRestrict T (trSubtree T u c)) c)
    have hL : ∀ c ∈ L, pruneRoot l T u c := by
      intro c hcL
      simp only [L, List.mem_filter, List.mem_dedup, beq_iff_eq, decide_eq_true_eq] at hcL
      exact ⟨hcL.1.1, hcL.1.2, hcL.2⟩
    have hLnd : L.Nodup := ((List.nodup_dedup T.1).filter _).filter _
    let pc : ℕ → (ℕ × ℕ × ℕ × ℕ) → Bool := fun c e =>
      (trSubtree T u c).contains e.1 && (trSubtree T u c).contains e.2.2.1
    let pR : (ℕ × ℕ × ℕ × ℕ) → Bool := fun e => SR.contains e.1 && SR.contains e.2.2.1
    have hpw : (pR :: L.map pc).Pairwise fun p q => ∀ a, ¬ (p a = true ∧ q a = true) := by
      rw [List.pairwise_cons]
      constructor
      · intro q hq e ⟨h1, h2⟩
        obtain ⟨c, hcL, rfl⟩ := List.mem_map.1 hq
        simp only [pR, pc, Bool.and_eq_true, List.contains_iff_mem] at h1 h2
        exact ((hSR e.1).1 h1.1).2 c (hL c hcL) h2.1
      · rw [List.pairwise_map]
        refine hLnd.imp_of_mem ?_
        intro c c' hcL hcL' hne e ⟨h1, h2⟩
        simp only [pc, Bool.and_eq_true, List.contains_iff_mem] at h1 h2
        have hr := hL c hcL
        have hr' := hL c' hcL'
        obtain ⟨hxT, hx1⟩ := (prune_subtree_mem T u c e.1).1 h1.1
        obtain ⟨-, hx2⟩ := (prune_subtree_mem T u c' e.1).1 h2.1
        have hr2 := hr.2.1
        have hr2' := hr'.2.1
        rw [hD hu hxT, hD hu hr.1, hD hr.1 hxT] at hx1
        rw [hD hu hxT, hD hu hr'.1, hD hr'.1 hxT] at hx2
        rw [hD hu hr.1] at hr2
        rw [hD hu hr'.1] at hr2'
        have := prune_tree_unique hT.2 _ _ _ _ (hr2.trans hr2'.symm) hx1 hx2
        exact hne (congrArg Subtype.val this)
    have key : (T.2.filter pR).length + (L.map fun c => (T.2.filter (pc c)).length).sum ≤
        T.2.length := by
      have := prune_sum_filter _ hpw T.2
      simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] using this
    have e1 : tsSize (pruneCut l T u) = (L.map fun c => (T.2.filter (pc c)).length).sum := by
      simp only [tsSize, pruneCut, List.map_map]; rfl
    have e2 : trSize (pruneRest l T u) = (T.2.filter pR).length := rfl
    rw [e1, e2]
    show _ ≤ T.2.length
    omega
  · intro e he; exact ((prune_restrict_dart _ _ _).1 he).1
  · intro P hP e he
    obtain ⟨c, -, rfl⟩ := (prune_cut_mem l T u P).1 hP
    exact ((prune_restrict_dart _ _ _).1 he).1
  · intro x hx; exact ((prune_restrict_mem _ _ _).1 hx).1
  · intro P hP x hx
    obtain ⟨c, -, rfl⟩ := (prune_cut_mem l T u P).1 hP
    exact ((prune_restrict_mem _ _ _).1 hx).1

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
