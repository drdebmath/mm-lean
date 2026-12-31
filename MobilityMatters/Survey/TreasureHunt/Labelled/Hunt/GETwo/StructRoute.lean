module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructInv

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l ≥ 2) structure, routes found by leTarget

Piece of hub task 2410 ([Bouchard2023Almost], Lemma 5.3, PDF p.19-24): invariants for `geTwo_structure`.

| source | Lean | status |
|---|---|---|
| a route found by `leTarget` is a recorded route; its end is a known node | `geTwo_leTarget_route`, `geTwo_route_node` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- A route found by `geTwo_findRoute` towards any label is a recorded route from the start. -/
theorem geTwo_findRoute_route (w : GraphAgentInstance) (M : Map) (hM : MapSub w M) (x : ℕ) :
    ∀ fuel (u : Fin w.n) es, geTwo_findRoute M x fuel (w.nodeLabel u) = some es →
      ∃ v, GeTwoRoute w M u v es := by
  intro fuel
  induction fuel with
  | zero =>
      intro u es h
      by_cases hl : w.nodeLabel u = x
      · have he : [] = es := by simpa [geTwo_findRoute, hl] using h
        subst es
        exact ⟨u, .nil _⟩
      · simp [geTwo_findRoute, hl] at h
  | succ fuel ih =>
      intro u es h
      by_cases hl : w.nodeLabel u = x
      · have he : [] = es := by simpa [geTwo_findRoute, hl] using h
        subst es
        exact ⟨u, .nil _⟩
      · simp only [geTwo_findRoute, hl, ↓reduceIte] at h
        obtain ⟨e, he, hf⟩ := List.exists_of_findSome?_eq_some h
        split at hf
        next hs =>
          obtain ⟨y, p, hp, rfl⟩ := hM.dart e he
          have hy : y = u := w.nodeLabel.injective hs
          subst y
          change (geTwo_findRoute M x fuel (w.nodeLabel (w.G.nbr u p))).map _ = some es at hf
          cases htail : geTwo_findRoute M x fuel (w.nodeLabel (w.G.nbr u p)) with
          | none => simp [htail] at hf
          | some ds =>
              have hes : dartCode w u p :: ds = es := by simpa [htail] using hf
              subst es
              obtain ⟨v, hr⟩ := ih _ _ htail
              exact ⟨v, .cons hp he hr⟩
        next => simp at hf

/-- A route found by `leTarget` in a map `M ⊆ G` is a recorded route from the current node. -/
theorem geTwo_leTarget_route (w : GraphAgentInstance) (l : ℕ) (M : Map) (hM : MapSub w M)
    (Ts : List Tr) (u : Fin w.n) (route : List (ℕ × ℕ × ℕ × ℕ))
    (h : leTarget l M Ts (w.nodeLabel u) = some route) :
    ∃ v, GeTwoRoute w M u v route := by
  unfold leTarget at h
  split at h
  · simp at h
  · rename_i x _
    unfold geTwo_shortRoute at h
    obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some h
    exact geTwo_findRoute_route w M hM x n u route hn

/-- The end of a recorded route has its node entry in a closed map. -/
theorem geTwo_route_node (w : GraphAgentInstance) (M : Map) (hM : MapSub w M)
    (hc : NodeClosed w M) {u v : Fin w.n} {es : List (ℕ × ℕ × ℕ × ℕ)}
    (h : GeTwoRoute w M u v es) (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) :
    (w.nodeLabel v, w.G.degree v) ∈ M.nodes := by
  induction h with
  | nil _ => exact hu
  | @cons u v p es hp he ht ih =>
      exact ih (hc _ _ (hM.symm u p he))

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
