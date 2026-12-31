module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompDefs

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), answer true: Prune and keep/merge keep the labels of incomplete tree nodes

Piece of hub task 2413 ([Bouchard2023Almost], Lemma 5.3, Claims 5.2 and 5.4, PDF p.19-24): invariants for `geTwo_true`.

| source | Lean | status |
|---|---|---|
| Prune and keep/merge keep the labels of incomplete tree nodes | `geTwo_pruneAt_labels` | PROVED |
| Prune and keep/merge keep the labels of incomplete tree nodes | `geTwo_keepMerge_labels` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- Membership in `treeLabels`: a label `x` is a label of the tree list `Ts` exactly when it is
a label (`T.1`) of some tree `T ∈ Ts`. `treeLabels` is a `flatMap` of the label lists, so this is
`List.mem_flatMap`; the lemmas below use it to move between the flattened list and a single tree. -/
theorem geTwo_mem_treeLabels_iff {x : ℕ} {Ts : List Tr} :
    x ∈ treeLabels Ts ↔ ∃ T ∈ Ts, x ∈ T.1 := by
  simp [treeLabels, List.mem_flatMap]

/-- The labels of the union `trUnion T T'` are the labels of `T` followed by those of `T'`
(definitionally; only the darts are recomputed by the BFS normalisation). Used to show that
merging two trees in `trMergeStep` loses no label. -/
theorem geTwo_trUnion_fst (T T' : Tr) : (trUnion T T').1 = T.1 ++ T'.1 := rfl

/-- Prune (Algorithm 7) keeps every label: if `x` is a label of a tree of `Ts`, it is a label of a
tree of the new tree list `(pruneAt l Ts u).1`. If no tree contains `u` the list is unchanged;
otherwise the tree `T` containing `u` is replaced by its cut pieces `pruneCut l T u` and the rest
`pruneRest l T u`, and a label of `T` lies in a cut piece or, if in none, survives the filter of
`pruneRest`; labels of the other trees stay in `Ts.erase T`. In `CompLoop` this carries the tree
part of `TreeCover` across the Prune step of LocalExpansion. -/
theorem geTwo_pruneAt_labels (l : ℕ) (Ts : List Tr) (u : ℕ) :
    ∀ x ∈ treeLabels Ts, x ∈ treeLabels (pruneAt l Ts u).1 := by
  intro x hx
  obtain ⟨T', hT', hxT'⟩ := geTwo_mem_treeLabels_iff.1 hx
  unfold pruneAt
  split
  · exact hx
  · rename_i T _
    rw [geTwo_mem_treeLabels_iff]
    by_cases hne : T' = T
    · subst hne
      by_cases hc : ((pruneCut l T' u).any fun P => P.1.contains x) = true
      · obtain ⟨P, hP, hPx⟩ := List.any_eq_true.1 hc
        exact ⟨P, List.mem_append_left _ (List.mem_append_right _ hP), by simpa using hPx⟩
      · refine ⟨pruneRest l T' u, by simp, ?_⟩
        simp only [Bool.not_eq_true] at hc
        simp only [pruneRest, trRestrict, List.mem_filter, List.contains_iff_mem, hxT',
          true_and, hc, Bool.not_false]
    · exact ⟨T', List.mem_append_left _ (List.mem_append_left _ ((List.mem_erase_of_ne hne).2 hT')),
        hxT'⟩

/-- One merge step keeps every label: a label of a tree of `Ts` is a label of a tree of
`trMergeStep Ts`. By induction on the list: if the head tree `T` meets no later tree, the head is
kept and the tail is handled by induction; otherwise `T` and the first later tree `T'` sharing a
label are replaced by `trUnion T T'` (whose labels are those of both, `geTwo_trUnion_fst`) and the
other trees stay in `Ts.erase T'`. -/
theorem geTwo_trMergeStep_labels : ∀ (Ts : List Tr), ∀ x ∈ treeLabels Ts,
    x ∈ treeLabels (trMergeStep Ts)
  | [] => fun _ hx => hx
  | T :: Ts => by
    intro x hx
    obtain ⟨T'', hT'', hx''⟩ := geTwo_mem_treeLabels_iff.1 hx
    unfold trMergeStep
    split
    · rcases List.mem_cons.1 hT'' with rfl | h
      · exact geTwo_mem_treeLabels_iff.2 ⟨_, List.mem_cons_self .., hx''⟩
      · obtain ⟨S, hS, hxS⟩ := geTwo_mem_treeLabels_iff.1
          (geTwo_trMergeStep_labels Ts x (geTwo_mem_treeLabels_iff.2 ⟨_, h, hx''⟩))
        exact geTwo_mem_treeLabels_iff.2 ⟨S, List.mem_cons_of_mem _ hS, hxS⟩
    · rename_i T' hf
      have hT' := List.mem_of_find?_eq_some hf
      rw [geTwo_mem_treeLabels_iff]
      rcases List.mem_cons.1 hT'' with rfl | h
      · exact ⟨trUnion T'' T', List.mem_cons_self ..,
          by rw [geTwo_trUnion_fst]; exact List.mem_append_left _ hx''⟩
      · by_cases hne : T'' = T'
        · subst hne
          exact ⟨trUnion T T'', List.mem_cons_self ..,
            by rw [geTwo_trUnion_fst]; exact List.mem_append_right _ hx''⟩
        · exact ⟨T'', List.mem_cons_of_mem _ ((List.mem_erase_of_ne hne).2 h), hx''⟩

/-- Any number `n` of merge steps keeps every label: iterating `geTwo_trMergeStep_labels`, a label
of a tree of `Ts` is a label of a tree of `trMergeStep^[n] Ts`. `trMerge` is such an iterate. -/
theorem geTwo_trMergeStep_iter_labels (n : ℕ) : ∀ (Ts : List Tr), ∀ x ∈ treeLabels Ts,
    x ∈ treeLabels (trMergeStep^[n] Ts) := by
  induction n with
  | zero => intro Ts x hx; exact hx
  | succ n ih =>
    intro Ts x hx
    rw [Function.iterate_succ_apply]
    exact ih _ x (geTwo_trMergeStep_labels Ts x hx)

/-- Keep and merge (lines 9-12 of Algorithm 6) keep the label of an incomplete node: if `x` is a
label of a tree of `Ts` and `M.incompleteAt x = true`, then `x` is a label of a tree of
`trMerge (trKeepIncomplete M Ts)`. The tree holding `x` has the incomplete label `x`, so it passes
the filter of `trKeepIncomplete`; the merges keep it by `geTwo_trMergeStep_iter_labels`. Labels of
complete nodes may be dropped, which `TreeCover` allows since it only concerns incomplete nodes;
`CompLoop` uses this lemma to carry `TreeCover` across this step. -/
theorem geTwo_keepMerge_labels (M : Map) (Ts : List Tr) (x : ℕ) (hx : x ∈ treeLabels Ts)
    (hinc : M.incompleteAt x = true) :
    x ∈ treeLabels (trMerge (trKeepIncomplete M Ts)) := by
  have hk : x ∈ treeLabels (trKeepIncomplete M Ts) := by
    obtain ⟨T, hT, hxT⟩ := geTwo_mem_treeLabels_iff.1 hx
    exact geTwo_mem_treeLabels_iff.2
      ⟨T, List.mem_filter.2 ⟨hT, List.any_eq_true.2 ⟨x, hxT, hinc⟩⟩, hxT⟩
  unfold trMerge
  exact geTwo_trMergeStep_iter_labels _ _ x hk

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
