module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostDefs

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: keep-incomplete and merge preserve good trees (lines 9-12 of Alg. 6)

Piece of hub task 2411 (`geTwo_cost`, [Bouchard2023Almost] Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`,
Claims 5.3, 5.5-5.7, PDF p.13-16 and p.19-24), about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| keep-incomplete and merge preserve good trees (lines 9-12 of Alg. 6) | `geTwo_merge_spec` | PROVED |
| the BFS darts of a connected union span a tree on its labels | `exploreNormalize_isTree` | PROVED |
| two good trees sharing a label: the union is good, its darts are input darts, no more darts | `trUnion_good`, `trUnion_darts`, `trUnion_size` | PROVED |
| one merge step and the merge loop invariant | `trMergeStep_cases`, `trMergeInv_iter` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The root keeps itself as its parent at every round. -/
theorem exploreParents_self {V : Type*} [DecidableEq V] (vs : List V) (adj : V → V → Bool)
    (root : V) : ∀ n, exploreParents vs adj root n root = some root
  | 0 => by simp [exploreParents]
  | n + 1 => by simp [exploreParents, exploreParents_self vs adj root n]

/-- Membership in the normalized dart list. -/
theorem mem_exploreNormalize (labels : List ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ)) (root depth : ℕ)
    (hr : root ∈ labels.toFinset) (e : ℕ × ℕ × ℕ × ℕ) :
    e ∈ exploreNormalize labels raw root depth ↔ e ∈ raw ∧
      ∃ (hx : e.1 ∈ labels.toFinset) (hy : e.2.2.1 ∈ labels.toFinset), e.1 ≠ e.2.2.1 ∧
        (exploreObservedParent labels raw ⟨root, hr⟩ depth ⟨e.1, hx⟩ = some ⟨e.2.2.1, hy⟩ ∨
         exploreObservedParent labels raw ⟨root, hr⟩ depth ⟨e.2.2.1, hy⟩ = some ⟨e.1, hx⟩) := by
  unfold exploreNormalize
  simp only [hr, ↓reduceDIte]
  rw [List.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h
    by_cases hx : e.1 ∈ labels.toFinset
    · by_cases hy : e.2.2.1 ∈ labels.toFinset
      · simp only [hx, hy, ↓reduceDIte] at h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at h
        refine ⟨hx, hy, fun h' => h.1 (Subtype.ext h'), h.2⟩
      · simp [hx, hy] at h
    · simp [hx] at h
  · rintro ⟨hx, hy, hne, hp⟩
    simp only [hx, hy, ↓reduceDIte]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq]
    exact ⟨fun h' => hne (congrArg Subtype.val h'), hp⟩

/-- On a connected dart graph whose depth bound is the label count, the normalized darts span a
tree on the labels. -/
theorem exploreNormalize_isTree (labels : List ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ)) (root : ℕ)
    (hr : root ∈ labels.toFinset) (hG : (exploreDartGraph labels.toFinset raw).Connected) :
    (exploreDartGraph labels.toFinset
      (exploreNormalize labels raw root labels.length)).IsTree := by
  classical
  set G := exploreDartGraph labels.toFinset raw with hGdef
  set H := exploreDartGraph labels.toFinset (exploreNormalize labels raw root labels.length)
    with hHdef
  set r : labels.toFinset := ⟨root, hr⟩ with hrdef
  set parent := exploreObservedParent labels raw r labels.length with hpdef
  have hdist : ∀ v, G.dist r v ≤ labels.length := by
    intro v
    obtain ⟨p, hp, hlen⟩ := (hG.preconnected r v).exists_path_of_dist
    have h1 := hp.length_lt
    rw [Fintype.card_coe] at h1
    have h2 := List.toFinset_card_le labels
    omega
  have hspec : ∀ v, v ≠ r → ∃ u, parent v = some u ∧ G.Adj v u ∧ G.dist r u + 1 = G.dist r v :=
    fun v hv => exploreObservedParent_spec labels raw r v _ hG (hdist v) hv
  have hroot : parent r = some r := exploreParents_self _ _ _ _
  have hadjpar : ∀ u v, H.Adj u v → parent u = some v ∨ parent v = some u := by
    rintro u v ⟨_, e, he, h⟩
    obtain ⟨_, hx, hy, _, hp⟩ := (mem_exploreNormalize labels raw root _ hr e).mp he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show (⟨e.1, hx⟩ : labels.toFinset) = u from Subtype.ext h1,
        show (⟨e.2.2.1, hy⟩ : labels.toFinset) = v from Subtype.ext h2] at hp
      exact hp
    · rw [show (⟨e.1, hx⟩ : labels.toFinset) = v from Subtype.ext h1,
        show (⟨e.2.2.1, hy⟩ : labels.toFinset) = u from Subtype.ext h2] at hp
      exact hp.symm
  have hadjchild : ∀ v u, parent v = some u → v ≠ r → H.Adj v u := by
    intro v u hvu hv
    obtain ⟨u', hu', ⟨hne, e, he, h⟩, _⟩ := hspec v hv
    rw [hvu] at hu'
    cases hu'
    refine ⟨hne, e, ?_, h⟩
    rw [mem_exploreNormalize labels raw root _ hr e]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx : e.1 ∈ labels.toFinset := h1 ▸ v.2
      have hy : e.2.2.1 ∈ labels.toFinset := h2 ▸ u.2
      refine ⟨he, hx, hy, fun h' => hne (Subtype.ext (h1 ▸ h2 ▸ h')), Or.inl ?_⟩
      rw [show (⟨e.1, hx⟩ : labels.toFinset) = v from Subtype.ext h1,
        show (⟨e.2.2.1, hy⟩ : labels.toFinset) = u from Subtype.ext h2]
      exact hvu
    · have hx : e.1 ∈ labels.toFinset := h1 ▸ u.2
      have hy : e.2.2.1 ∈ labels.toFinset := h2 ▸ v.2
      refine ⟨he, hx, hy, fun h' => hne (Subtype.ext (h1 ▸ h2 ▸ h'.symm)), Or.inr ?_⟩
      rw [show (⟨e.1, hx⟩ : labels.toFinset) = u from Subtype.ext h1,
        show (⟨e.2.2.1, hy⟩ : labels.toFinset) = v from Subtype.ext h2]
      exact hvu
  have hreach : ∀ n, ∀ v, G.dist r v = n → H.Reachable r v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hvn
      by_cases hv : v = r
      · rw [hv]
      · obtain ⟨u, hu, _, hd⟩ := hspec v hv
        exact (ih _ (by omega) u rfl).trans (hadjchild v u hu hv).symm.reachable
  have : Nonempty labels.toFinset := ⟨r⟩
  have hHc : H.Connected := ⟨fun u v => (hreach _ u rfl).symm.trans (hreach _ v rfl)⟩
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hHc, ?_⟩
  have hlow := hHc.card_vert_le_card_edgeSet_add_one
  let g : {v : labels.toFinset // v ≠ r} → H.edgeSet := fun v =>
    ⟨s(v.1, (parent v.1).getD v.1), by
      obtain ⟨u, hu, _⟩ := hspec v.1 v.2
      rw [SimpleGraph.mem_edgeSet, hu]
      exact hadjchild v.1 u hu v.2⟩
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    induction x using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet] at hx
      rcases hadjpar a b hx with h | h
      · have ha : a ≠ r := by
          intro har
          rw [har, hroot] at h
          cases h
          rw [har] at hx
          exact H.loopless.irrefl _ hx
        refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
        show s(a, (parent a).getD a) = s(a, b)
        rw [h]; rfl
      · have hb : b ≠ r := by
          intro hbr
          rw [hbr, hroot] at h
          cases h
          rw [hbr] at hx
          exact H.loopless.irrefl _ hx
        refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
        show s(b, (parent b).getD b) = s(a, b)
        rw [h, Sym2.eq_swap]; rfl
  have hup := Nat.card_le_card_of_surjective g hg
  have hsub : Nat.card {v : labels.toFinset // v ≠ r} + 1 = Nat.card labels.toFinset := by
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 0 < Fintype.card labels.toFinset := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  omega

/-- The dart graph grows with its labels and darts. -/
def exploreDartGraphHom (L L' : Finset ℕ) (d d' : List (ℕ × ℕ × ℕ × ℕ)) (hL : L ⊆ L')
    (hd : ∀ e ∈ d, e ∈ d') : exploreDartGraph L d →g exploreDartGraph L' d' where
  toFun x := ⟨x.1, hL x.2⟩
  map_rel' := fun ⟨hne, e, he, h⟩ =>
    ⟨fun h' => hne (Subtype.ext (congrArg Subtype.val h' :)), e, hd e he, h⟩

/-- Two good trees sharing a label have a connected union. -/
theorem trUnion_raw_connected (A B : Tr) (hA : TrGood A) (hB : TrGood B) (c : ℕ)
    (hcA : c ∈ A.1) (hcB : c ∈ B.1) :
    (exploreDartGraph (A.1 ++ B.1).toFinset (A.2 ++ B.2)).Connected := by
  classical
  set G := exploreDartGraph (A.1 ++ B.1).toFinset (A.2 ++ B.2)
  have hc : c ∈ (A.1 ++ B.1).toFinset := List.mem_toFinset.mpr (List.mem_append_left _ hcA)
  have hAc := (SimpleGraph.isTree_iff_connected_and_card.mp hA.2).1
  have hBc := (SimpleGraph.isTree_iff_connected_and_card.mp hB.2).1
  have hreach : ∀ x (hx : x ∈ (A.1 ++ B.1).toFinset), G.Reachable ⟨x, hx⟩ ⟨c, hc⟩ := by
    intro x hx
    rcases List.mem_append.mp (List.mem_toFinset.mp hx) with h | h
    · exact (hAc.preconnected ⟨x, List.mem_toFinset.mpr h⟩
        ⟨c, List.mem_toFinset.mpr hcA⟩).map (exploreDartGraphHom A.1.toFinset _ A.2 (A.2 ++ B.2)
          (fun x hx => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))
          (fun e he => List.mem_append_left _ he))
    · exact (hBc.preconnected ⟨x, List.mem_toFinset.mpr h⟩
        ⟨c, List.mem_toFinset.mpr hcB⟩).map (exploreDartGraphHom B.1.toFinset _ B.2 (A.2 ++ B.2)
          (fun x hx => List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hx)))
          (fun e he => List.mem_append_right _ he))
  have : Nonempty (A.1 ++ B.1).toFinset := ⟨⟨c, hc⟩⟩
  exact ⟨fun u v => (hreach u.1 u.2).trans (hreach v.1 v.2).symm⟩

/-- The union of two good trees sharing a label is a good tree. -/
theorem trUnion_good (A B : Tr) (hA : TrGood A) (hB : TrGood B)
    (hshare : A.1.any (fun x => B.1.contains x) = true) : TrGood (trUnion A B) := by
  classical
  obtain ⟨c, hcA, hcB⟩ : ∃ c ∈ A.1, c ∈ B.1 := by simpa using hshare
  have hroot : (A.1 ++ B.1).min?.getD 0 ∈ (A.1 ++ B.1).toFinset := by
    cases hm : (A.1 ++ B.1).min? with
    | none =>
        have := List.min?_eq_none_iff.mp hm
        exact absurd (List.mem_append_left B.1 hcA) (by rw [this]; simp)
    | some a => exact List.mem_toFinset.mpr (List.min?_mem hm)
  show TrGood (A.1 ++ B.1, exploreNormalize (A.1 ++ B.1) (A.2 ++ B.2)
    ((A.1 ++ B.1).min?.getD 0) (A.1 ++ B.1).length)
  refine ⟨fun e he => ?_, exploreNormalize_isTree _ _ _ hroot
    (trUnion_raw_connected A B hA hB c hcA hcB)⟩
  rcases List.mem_append.mp ((exploreNormalize_sublist _ _ _ _).subset he) with h | h
  · exact ⟨List.mem_append_left _ (hA.1 e h).1, List.mem_append_left _ (hA.1 e h).2⟩
  · exact ⟨List.mem_append_right _ (hB.1 e h).1, List.mem_append_right _ (hB.1 e h).2⟩

/-- Every dart of the union tree `trUnion A B` is a dart of `A` or of `B`: the union keeps a sublist of
the concatenated dart lists. Used in `trMergeInv_step` to show merged darts stay darts of the kept trees. -/
theorem trUnion_darts (A B : Tr) : ∀ e ∈ (trUnion A B).2, e ∈ A.2 ∨ e ∈ B.2 := fun _ he =>
  List.mem_append.mp ((exploreNormalize_sublist _ _ _ _).subset he)

/-- The union tree `trUnion A B` has at most `trSize A + trSize B` darts, since its darts are a sublist
of the concatenation. Used in `trMergeStep_cases` to show a merge step does not increase `tsSize`. -/
theorem trUnion_size (A B : Tr) : trSize (trUnion A B) ≤ trSize A + trSize B := by
  have := (exploreNormalize_sublist (A.1 ++ B.1) (A.2 ++ B.2)
    ((A.1 ++ B.1).min?.getD 0) (A.1 ++ B.1).length).length_le
  simp only [trSize, trUnion, List.length_append] at this ⊢
  exact this

/-- One merge step keeps the trees or replaces two trees sharing a label by their union, and it
does not add darts. -/
theorem trMergeStep_cases : ∀ L : List Tr,
    (∀ T ∈ trMergeStep L, T ∈ L ∨ ∃ A ∈ L, ∃ B ∈ L,
      A.1.any (fun x => B.1.contains x) = true ∧ T = trUnion A B) ∧
    tsSize (trMergeStep L) ≤ tsSize L
  | [] => by simp [trMergeStep]
  | T :: Ts => by
    obtain ⟨ih1, ih2⟩ := trMergeStep_cases Ts
    simp only [trMergeStep]
    split
    · refine ⟨fun X hX => ?_, ?_⟩
      · rcases List.mem_cons.mp hX with h | h
        · exact Or.inl (h ▸ List.mem_cons_self)
        · rcases ih1 X h with h' | ⟨A, hA, B, hB, hs, he⟩
          · exact Or.inl (List.mem_cons_of_mem _ h')
          · exact Or.inr ⟨A, List.mem_cons_of_mem _ hA, B, List.mem_cons_of_mem _ hB, hs, he⟩
      · simp only [tsSize, List.map_cons, List.sum_cons] at ih2 ⊢
        omega
    · next T' h =>
      have hT' := List.mem_of_find?_eq_some h
      have hp := List.find?_some h
      refine ⟨fun X hX => ?_, ?_⟩
      · rcases List.mem_cons.mp hX with h | h
        · exact Or.inr ⟨T, List.mem_cons_self, T', List.mem_cons_of_mem _ hT', hp, h⟩
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_of_mem_erase h))
      · have hperm := (List.perm_cons_erase hT').map trSize
        have hs : tsSize Ts = trSize T' + tsSize (Ts.erase T') := by
          simp only [tsSize]; rw [hperm.sum_eq]; simp
        have hu := trUnion_size T T'
        simp only [tsSize, List.map_cons, List.sum_cons] at hs ⊢
        omega

/-- The invariant of the merge loop over the kept trees `L0`. -/
def TrMergeInv (f : ℕ → Bool) (L0 L : List Tr) : Prop :=
  (∀ T ∈ L, TrGood T ∧ T.1.any f = true ∧
    (∃ S : List Tr, S ≠ [] ∧ (∀ T0 ∈ S, T0 ∈ L0) ∧ T.1.toFinset = (S.flatMap (·.1)).toFinset) ∧
    ∀ e ∈ T.2, ∃ T0 ∈ L0, e ∈ T0.2) ∧ tsSize L ≤ tsSize L0

/-- One merge step `trMergeStep` preserves the invariant `TrMergeInv f L0`: merged trees are good (`trUnion_good`),
keep an `f`-label, have label set the union of two label families of kept trees, and use only
darts of `L0` (`trUnion_darts`); the total size does not grow (`trMergeStep_cases`). -/
theorem trMergeInv_step (f : ℕ → Bool) (L0 L : List Tr) (h : TrMergeInv f L0 L) :
    TrMergeInv f L0 (trMergeStep L) := by
  obtain ⟨hc, hs⟩ := trMergeStep_cases L
  refine ⟨fun T hT => ?_, hs.trans h.2⟩
  rcases hc T hT with hm | ⟨A, hA, B, hB, hshare, rfl⟩
  · exact h.1 T hm
  · obtain ⟨gA, fA, ⟨SA, SAne, SAsub, SAeq⟩, dA⟩ := h.1 A hA
    obtain ⟨gB, _, ⟨SB, _, SBsub, SBeq⟩, dB⟩ := h.1 B hB
    refine ⟨trUnion_good A B gA gB hshare, ?_, ⟨SA ++ SB, by simp [SAne], ?_, ?_⟩, ?_⟩
    · show (A.1 ++ B.1).any f = true
      rw [List.any_append, fA]; rfl
    · intro T0 hT0
      rcases List.mem_append.mp hT0 with h | h
      · exact SAsub T0 h
      · exact SBsub T0 h
    · show (A.1 ++ B.1).toFinset = ((SA ++ SB).flatMap (·.1)).toFinset
      rw [List.flatMap_append, List.toFinset_append, List.toFinset_append, SAeq, SBeq]
    · intro e he
      rcases trUnion_darts A B e he with h | h
      · exact dA e h
      · exact dB e h

/-- The invariant `TrMergeInv f L0` holds after any number `n` of merge steps, by induction on `n` using
`trMergeInv_step`. Used in `geTwo_merge_spec` for the merge loop. -/
theorem trMergeInv_iter (f : ℕ → Bool) (L0 : List Tr) :
    ∀ n L, TrMergeInv f L0 L → TrMergeInv f L0 (trMergeStep^[n] L)
  | 0, _, h => h
  | n + 1, L, h => by
    rw [Function.iterate_succ_apply]
    exact trMergeInv_iter f L0 n _ (trMergeInv_step f L0 L h)

/-- **Lines 9-12 of Algorithm 6**: keeping the trees with an incomplete label and merging the trees
that share a label (the BFS spanning tree of the union, a sublist of the union's darts) gives good
trees, each with an incomplete label, whose label set is the union of the label sets of a nonempty
family of kept trees, whose darts are darts of the input trees, and with no more darts in total. -/
theorem geTwo_merge_spec (M : Map) (Ts : List Tr) (hTs : ∀ T ∈ Ts, TrGood T) :
    (∀ T ∈ trMerge (trKeepIncomplete M Ts), TrGood T ∧ T.1.any M.incompleteAt = true ∧
      ∃ S : List Tr, S ≠ [] ∧ (∀ T0 ∈ S, T0 ∈ trKeepIncomplete M Ts) ∧
        T.1.toFinset = (S.flatMap (·.1)).toFinset) ∧
    tsSize (trMerge (trKeepIncomplete M Ts)) ≤ tsSize (trKeepIncomplete M Ts) ∧
    (∀ T ∈ trMerge (trKeepIncomplete M Ts), ∀ e ∈ T.2, ∃ T0 ∈ Ts, e ∈ T0.2) := by
  have hK : ∀ T ∈ trKeepIncomplete M Ts, T ∈ Ts ∧ T.1.any M.incompleteAt = true :=
    fun T hT => List.mem_filter.mp hT
  have h0 : TrMergeInv M.incompleteAt (trKeepIncomplete M Ts) (trKeepIncomplete M Ts) :=
    ⟨fun T hT => ⟨hTs T (hK T hT).1, (hK T hT).2, ⟨[T], by simp, by simp [hT], by simp⟩,
      fun e he => ⟨T, hT, he⟩⟩, le_rfl⟩
  obtain ⟨h1, h2⟩ := trMergeInv_iter _ _ _ _ h0
  refine ⟨fun T hT => ?_, h2, fun T hT e he => ?_⟩
  · obtain ⟨a, b, c, _⟩ := h1 T hT
    exact ⟨a, b, c⟩
  · obtain ⟨T0, hT0, he0⟩ := (h1 T hT).2.2.2 e he
    exact ⟨T0, (hK T0 hT0).1, he0⟩


end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
