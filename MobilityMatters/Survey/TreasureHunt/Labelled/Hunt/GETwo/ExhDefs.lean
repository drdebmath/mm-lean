module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructInv

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), exhausted bound: definitions

Piece of hub task 2412 ([Bouchard2023Almost], Lemma 5.3, Claim 5.3, PDF p.19-24): invariants for `geTwo_false`.

| source | Lean | status |
|---|---|---|
| invariant of the exhausted-bound proof | `TreesClosed`, `ExhInv`, `geTwo_exhInv_init` | DEFINED / PROVED |
| trees stay label-closed | `geTwo_treesClosed_pruneAt`, `_merge`, `_explore`, `_single` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- Every dart of every tree has both endpoint labels among the tree's labels. -/
def TreesClosed (Ts : List Tr) : Prop := ∀ T ∈ Ts, ∀ e ∈ T.2, e.1 ∈ T.1 ∧ e.2.2.1 ∈ T.1

/-- The invariant for Claim 5.3: the LocalExpansion invariant, label-closed trees, and the new
edges `E` (fresh with respect to the start map `M0`, all in `B_{f+2l-1}`) pay for the bound. -/
structure ExhInv (w : GraphAgentInstance) (f l : ℕ) (M0 : Map) (m0 : ℕ) (s : LEState) : Prop where
  le : LEInv w M0 s
  closed : TreesClosed s.2.2
  expl : ∃ E : List (Fin w.n × Fin w.D), EGood w E M0 s.2.1 ∧
    (∀ e ∈ E, InBall w (f + 2 * l - 1) e.1 e.2) ∧ s.1 = (m0 : ℤ) - E.length

/-- The invariant `ExhInv` holds at the start state `(m0, M, [])` when `M` represents the instance up to radius `f`: the LocalExpansion invariant holds initially, the empty list of trees is label-closed, and the empty edge list `E` witnesses the bound. -/
theorem geTwo_exhInv_init (w : GraphAgentInstance) (f l m0 : ℕ) (M : Map)
    (hM : Represents w M f) : ExhInv w f l M m0 ((m0 : ℤ), M, []) :=
  ⟨geTwo_leInv_init w M f hM _, by simp [TreesClosed], ⟨[], EGood.nil w M, by simp, by simp⟩⟩

/-- Every dart produced by `exploreNormalize labels raw r d` has both endpoint labels in `labels`, because the normalisation filters out darts whose endpoints are not in `labels`. -/
theorem exploreNormalize_closed (labels : List ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ)) (r d : ℕ)
    (e : ℕ × ℕ × ℕ × ℕ) (he : e ∈ exploreNormalize labels raw r d) :
    e.1 ∈ labels ∧ e.2.2.1 ∈ labels := by
  unfold exploreNormalize at he
  split at he
  · rw [List.mem_filter] at he
    obtain ⟨-, h⟩ := he
    by_cases hx : e.1 ∈ labels.toFinset
    · by_cases hy : e.2.2.1 ∈ labels.toFinset
      · exact ⟨List.mem_toFinset.mp hx, List.mem_toFinset.mp hy⟩
      · simp [hx, hy] at h
    · simp [hx] at h
  · simp at he

/-- Restricting a label-closed tree `T` to a label list `S` keeps it label-closed: each remaining dart is a dart of `T` whose endpoint labels lie in `T.1` and in `S`, so they lie in the restricted label set. -/
theorem trRestrict_closed (T : Tr) (S : List ℕ) (h : ∀ e ∈ T.2, e.1 ∈ T.1 ∧ e.2.2.1 ∈ T.1) :
    ∀ e ∈ (trRestrict T S).2, e.1 ∈ (trRestrict T S).1 ∧ e.2.2.1 ∈ (trRestrict T S).1 := by
  intro e he
  simp only [trRestrict, List.mem_filter, Bool.and_eq_true] at he ⊢
  exact ⟨⟨(h e he.1).1, he.2.1⟩, ⟨(h e he.1).2, he.2.2⟩⟩

/-- `TreesClosed` passes to any family `Ts'` all of whose trees belong to a label-closed family `Ts`. -/
theorem TreesClosed.of_subset {Ts Ts' : List Tr} (h : TreesClosed Ts) (hs : ∀ T ∈ Ts', T ∈ Ts) :
    TreesClosed Ts' := fun T hT => h T (hs T hT)

/-- The union `trUnion T T'` of two trees is label-closed, with no hypothesis, since its darts come from `exploreNormalize` over its own label list. -/
theorem trUnion_closed (T T' : Tr) :
    ∀ e ∈ (trUnion T T').2, e.1 ∈ (trUnion T T').1 ∧ e.2.2.1 ∈ (trUnion T T').1 := by
  intro e he
  exact exploreNormalize_closed _ _ _ _ e he

theorem trMergeStep_closed : ∀ (Ts : List Tr), TreesClosed Ts → TreesClosed (trMergeStep Ts)
  | [], h => by simpa [trMergeStep] using h
  | T :: Ts, h => by
      unfold trMergeStep
      split
      · intro T₁ hT₁
        rcases List.mem_cons.mp hT₁ with rfl | hT₁
        · exact h _ List.mem_cons_self
        · exact trMergeStep_closed Ts (fun T₂ hT₂ => h T₂ (List.mem_cons_of_mem _ hT₂)) T₁ hT₁
      · intro T₁ hT₁
        rcases List.mem_cons.mp hT₁ with rfl | hT₁
        · exact trUnion_closed _ _
        · exact h T₁ (List.mem_cons_of_mem _ ((List.erase_subset) hT₁))

theorem geTwo_treesClosed_pruneAt (l : ℕ) (Ts : List Tr) (u : ℕ) (h : TreesClosed Ts) :
    TreesClosed (pruneAt l Ts u).1 := by
  unfold pruneAt
  split
  · exact h
  · rename_i T hT
    have hTm : T ∈ Ts := List.mem_of_find?_eq_some hT
    have hc := h T hTm
    intro T₁ hT₁
    simp only [List.mem_append, List.mem_singleton] at hT₁
    rcases hT₁ with (hT₁ | hT₁) | rfl
    · exact h T₁ (List.erase_subset hT₁)
    · simp only [pruneCut, List.mem_map] at hT₁
      obtain ⟨v, -, rfl⟩ := hT₁
      exact trRestrict_closed T _ hc
    · exact trRestrict_closed T _ hc

theorem geTwo_treesClosed_merge (M : Map) (Ts : List Tr) (h : TreesClosed Ts) :
    TreesClosed (trMerge (trKeepIncomplete M Ts)) := by
  have h0 : TreesClosed (trKeepIncomplete M Ts) :=
    h.of_subset fun T hT => (List.mem_filter.mp hT).1
  unfold trMerge
  generalize (trKeepIncomplete M Ts).length = n
  induction n with
  | zero => exact h0
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact trMergeStep_closed _ ih

theorem geTwo_treesClosed_explore (Ts : List Tr) (labels : List ℕ)
    (raw : List (ℕ × ℕ × ℕ × ℕ)) (r d : ℕ) (h : TreesClosed Ts) :
    TreesClosed (Ts ++ [(labels, exploreNormalize labels raw r d)]) := by
  intro T hT
  rcases List.mem_append.mp hT with hT | hT
  · exact h T hT
  · rw [List.mem_singleton] at hT
    subst hT
    exact exploreNormalize_closed labels raw r d

theorem geTwo_treesClosed_single (Ts : List Tr) (x : ℕ) (h : TreesClosed Ts) :
    TreesClosed (Ts ++ [([x], [])]) := by
  intro T hT
  rcases List.mem_append.mp hT with hT | hT
  · exact h T hT
  · rw [List.mem_singleton] at hT
    subst hT
    simp

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
