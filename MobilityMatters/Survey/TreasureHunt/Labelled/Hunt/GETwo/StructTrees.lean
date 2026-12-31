module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l ≥ 2) structure, Prune and merge keep darts

Piece of hub task 2410 ([Bouchard2023Almost], Lemma 5.3, PDF p.19-24): invariants for `geTwo_structure`.

| source | Lean | status |
|---|---|---|
| Prune and the merge only use darts of the input trees | `geTwo_pruneAt_darts`, `geTwo_trMerge_darts` | PROVED |

Helpers: `geTwo_trRestrict_darts` (a restriction keeps a sublist of darts), `geTwo_trMergeStep_darts`
(one merge step), `geTwo_trMergeStep_iter_darts` (any number of steps).
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- A restriction only keeps darts of the tree. -/
theorem geTwo_trRestrict_darts (T : Tr) (S : List ℕ) : ∀ e ∈ (trRestrict T S).2, e ∈ T.2 := by
  intro e he
  unfold trRestrict at he
  exact (List.mem_filter.mp he).1

/-- Prune only redistributes darts of the input trees. -/
theorem geTwo_pruneAt_darts (l : ℕ) (Ts : List Tr) (u : ℕ) :
    (∀ T ∈ (pruneAt l Ts u).1, ∀ e ∈ T.2, ∃ T0 ∈ Ts, e ∈ T0.2) ∧
    (∀ e ∈ (pruneAt l Ts u).2.2, ∃ T0 ∈ Ts, e ∈ T0.2) := by
  unfold pruneAt
  split
  · refine ⟨fun T hT e he => ⟨T, hT, he⟩, ?_⟩
    intro e he
    simp at he
  · next T h =>
    have hT : T ∈ Ts := List.mem_of_find?_eq_some h
    refine ⟨?_, ?_⟩
    · intro P hP e he
      simp only [List.mem_append, List.mem_singleton] at hP
      rcases hP with (hP | hP) | hP
      · exact ⟨P, List.mem_of_mem_erase hP, he⟩
      · unfold pruneCut at hP
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hP
        exact ⟨T, hT, geTwo_trRestrict_darts _ _ e he⟩
      · subst hP
        unfold pruneRest at he
        exact ⟨T, hT, geTwo_trRestrict_darts _ _ e he⟩
    · intro e he
      unfold pruneRest at he
      exact ⟨T, hT, geTwo_trRestrict_darts _ _ e he⟩

/-- One merge step only uses darts of the input trees. -/
theorem geTwo_trMergeStep_darts :
    ∀ (Ts : List Tr), ∀ T ∈ trMergeStep Ts, ∀ e ∈ T.2, ∃ T0 ∈ Ts, e ∈ T0.2
  | [] => by
    intro T hT
    simp [trMergeStep] at hT
  | T :: Ts => by
    intro P hP e he
    simp only [trMergeStep] at hP
    split at hP
    · rcases List.mem_cons.mp hP with rfl | hP
      · exact ⟨P, List.mem_cons_self .., he⟩
      · obtain ⟨T0, hT0, he0⟩ := geTwo_trMergeStep_darts Ts P hP e he
        exact ⟨T0, List.mem_cons_of_mem _ hT0, he0⟩
    · next T' h =>
      rcases List.mem_cons.mp hP with rfl | hP
      · have h1 := (exploreNormalize_sublist _ _ _ _).subset
          (show e ∈ exploreNormalize _ (T.2 ++ T'.2) _ _ from he)
        rcases List.mem_append.mp h1 with h1 | h1
        · exact ⟨T, List.mem_cons_self .., h1⟩
        · exact ⟨T', List.mem_cons_of_mem _ (List.mem_of_find?_eq_some h), h1⟩
      · exact ⟨P, List.mem_cons_of_mem _ (List.mem_of_mem_erase hP), he⟩

/-- Any number of merge steps only uses darts of the input trees. -/
theorem geTwo_trMergeStep_iter_darts (n : ℕ) :
    ∀ (Ts : List Tr), ∀ T ∈ trMergeStep^[n] Ts, ∀ e ∈ T.2, ∃ T0 ∈ Ts, e ∈ T0.2 := by
  induction n with
  | zero => intro Ts T hT e he; exact ⟨T, hT, he⟩
  | succ n ih =>
    intro Ts T hT e he
    rw [Function.iterate_succ_apply'] at hT
    obtain ⟨T1, hT1, he1⟩ := geTwo_trMergeStep_darts _ T hT e he
    exact ih Ts T1 hT1 e he1

/-- Merging only uses darts of the input trees. -/
theorem geTwo_trMerge_darts (Ts : List Tr) :
    ∀ T ∈ trMerge Ts, ∀ e ∈ T.2, ∃ T0 ∈ Ts, e ∈ T0.2 := by
  exact geTwo_trMergeStep_iter_darts Ts.length Ts

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
