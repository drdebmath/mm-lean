module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-!
# Shared helper: the path graph is a tree

Hub task 7760 deduplicates `pathGraph_isTree`, proved identically in
`OnceTrees.lean`, `RecolourableCactus.lean` and `RecolourableTrees.lean`
(the three files import none of each other).  The old public names are now
one-line applications of the lemma below.  No survey claim.

| source | Lean name | status |
| --- | --- | --- |
| the path on `n + 1` nodes is a tree | `pathGraph_isTree` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationRecolourable.Shared

/-- The path on `n + 1` nodes is a tree. -/
theorem pathGraph_isTree (n : ℕ) : (SimpleGraph.pathGraph (n + 1)).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.pathGraph_connected n, ?_⟩
  have hinj : Function.Injective (fun i : Fin n => s(i.castSucc, i.succ)) := fun a b h => by
    simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
    exact Fin.ext (by omega)
  have : (SimpleGraph.pathGraph (n + 1)).edgeFinset =
      (Finset.univ : Finset (Fin n)).image (fun i => s(i.castSucc, i.succ)) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
        Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Sym2.eq_iff, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]
      constructor
      · rintro (h | h)
        · exact ⟨⟨a.val, by omega⟩, Or.inl ⟨rfl, by omega⟩⟩
        · exact ⟨⟨b.val, by omega⟩, Or.inr ⟨rfl, by simp; omega⟩⟩
      · rintro ⟨i, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;> omega
  rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, this,
    Finset.card_image_of_injective _ hinj]
  simp

end MobilityMatters.Survey.ExplorationRecolourable.Shared
