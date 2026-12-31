module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompDefs

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), answer true: leTarget: its route ends at an incomplete node; it finds every incomplete tree node within l

Piece of hub task 2413 ([Bouchard2023Almost], Lemma 5.3, Claims 5.2 and 5.4, PDF p.19-24): invariants for `geTwo_true`.

| source | Lean | status |
|---|---|---|
| leTarget: its route ends at an incomplete node; it finds every incomplete tree node within l | `geTwo_incompleteAt_iff` | PROVED |
| leTarget: its route ends at an incomplete node; it finds every incomplete tree node within l | `geTwo_leTarget_some` | PROVED |
| leTarget: its route ends at an incomplete node; it finds every incomplete tree node within l | `geTwo_leTarget_ne_none` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- In a map below `G`, the degree recorded for the label of a known node is its real degree. -/
theorem geTwo_compRoute_degOf (w : GraphAgentInstance) (M : Map) (hM : MapSub w M)
    (v : Fin w.n) (hv : (w.nodeLabel v, w.G.degree v) ∈ M.nodes) :
    M.degOf (w.nodeLabel v) = w.G.degree v := by
  unfold Map.degOf
  cases hf : M.nodes.find? (fun y => y.1 == w.nodeLabel v) with
  | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp) (hf _ hv)
  | some y =>
      have hy := List.mem_of_find?_eq_some hf
      have hy1 := List.find?_some hf
      obtain ⟨x, rfl⟩ := hM.node y hy
      have hx : x = v := w.nodeLabel.injective (by simpa using hy1)
      subst hx
      rfl

/-- A route found to the label `dest` is a recorded route to the node labelled `dest`. -/
theorem geTwo_compRoute_found (w : GraphAgentInstance) (M : Map) (hM : MapSub w M) (dest : ℕ) :
    ∀ fuel (u : Fin w.n) es, geTwo_findRoute M dest fuel (w.nodeLabel u) = some es →
      ∃ v, w.nodeLabel v = dest ∧ GeTwoRoute w M u v es := by
  intro fuel
  induction fuel with
  | zero =>
      intro u es h
      by_cases hd : w.nodeLabel u = dest
      · have he : [] = es := by simpa [geTwo_findRoute, hd] using h
        subst es
        exact ⟨u, hd, .nil _⟩
      · simp [geTwo_findRoute, hd] at h
  | succ fuel ih =>
      intro u es h
      by_cases hd : w.nodeLabel u = dest
      · have he : [] = es := by simpa [geTwo_findRoute, hd] using h
        subst es
        exact ⟨u, hd, .nil _⟩
      · simp only [geTwo_findRoute, hd, ↓reduceIte] at h
        obtain ⟨e, he, hf⟩ := List.exists_of_findSome?_eq_some h
        split at hf
        next hs =>
          obtain ⟨x, p, hp, rfl⟩ := hM.dart e he
          have hx : x = u := w.nodeLabel.injective hs
          subst x
          change (geTwo_findRoute M dest fuel (w.nodeLabel (w.G.nbr u p))).map _ =
            some es at hf
          cases htail : geTwo_findRoute M dest fuel (w.nodeLabel (w.G.nbr u p)) with
          | none => simp [htail] at hf
          | some ds =>
              have hes : dartCode w u p :: ds = es := by simpa [htail] using hf
              subst es
              obtain ⟨v, hv, hr⟩ := ih _ _ htail
              exact ⟨v, hv, .cons hp he hr⟩
        next => simp at hf

/-- The end of a recorded route has its node entry in a closed map. -/
theorem geTwo_compRoute_node (w : GraphAgentInstance) (M : Map) (hM : MapSub w M)
    (hc : NodeClosed w M) {u v : Fin w.n} {es : List (ℕ × ℕ × ℕ × ℕ)}
    (h : GeTwoRoute w M u v es) (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) :
    (w.nodeLabel v, w.G.degree v) ∈ M.nodes := by
  induction h with
  | nil _ => exact hu
  | @cons u v p es hp he ht ih =>
      exact ih (hc _ _ (hM.symm u p he))

/-- For a node `v` whose entry is in a map `M` below `w`, the map calls the label of `v` incomplete exactly
when the map still has a free port at `v` (computed with the real degree of `v`). -/
theorem geTwo_incompleteAt_iff (w : GraphAgentInstance) (M : Map) (hM : MapSub w M)
    (v : Fin w.n) (hv : (w.nodeLabel v, w.G.degree v) ∈ M.nodes) :
    M.incompleteAt (w.nodeLabel v) = true ↔ M.freePort (w.nodeLabel v) (w.G.degree v) ≠ none := by
  unfold Map.incompleteAt
  rw [geTwo_compRoute_degOf w M hM v hv, Option.isSome_iff_ne_none]

/-- If `leTarget` returns a route from a known node `u` in a closed map below `w`, then that route is a
recorded route to some node `v` whose entry is in `M` and which still has a free port in `M`. -/
theorem geTwo_leTarget_some (w : GraphAgentInstance) (l : ℕ) (M : Map) (hM : MapSub w M)
    (hc : NodeClosed w M) (Ts : List Tr) (u : Fin w.n)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) (route : List (ℕ × ℕ × ℕ × ℕ))
    (h : leTarget l M Ts (w.nodeLabel u) = some route) :
    ∃ v, GeTwoRoute w M u v route ∧ (w.nodeLabel v, w.G.degree v) ∈ M.nodes ∧
      M.freePort (w.nodeLabel v) (w.G.degree v) ≠ none := by
  unfold leTarget at h
  split at h
  · simp at h
  · rename_i m hm
    have hmem := List.min?_mem hm
    rw [List.mem_filter] at hmem
    have hinc : M.incompleteAt m = true := by
      simp only [Bool.and_eq_true] at hmem
      exact hmem.2.1
    unfold geTwo_shortRoute at h
    obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨v, rfl, hr⟩ := geTwo_compRoute_found w M hM _ n u route hn
    have hvM := geTwo_compRoute_node w M hM hc hr hu
    exact ⟨v, hr, hvM, (geTwo_incompleteAt_iff w M hM v hvM).1 hinc⟩

/-- `leTarget` finds a route whenever a tree node `v` with a free port in `M` is reachable from `u` by a
recorded route of length at most `l`: the result is then not `none`. -/
theorem geTwo_leTarget_ne_none (w : GraphAgentInstance) (l : ℕ) (M : Map) (hM : MapSub w M)
    (Ts : List Tr) (u v : Fin w.n) (es : List (ℕ × ℕ × ℕ × ℕ)) (hr : GeTwoRoute w M u v es)
    (hlen : es.length ≤ l) (hv : w.nodeLabel v ∈ treeLabels Ts)
    (hvM : (w.nodeLabel v, w.G.degree v) ∈ M.nodes)
    (hinc : M.freePort (w.nodeLabel v) (w.G.degree v) ≠ none) :
    leTarget l M Ts (w.nodeLabel u) ≠ none := by
  have hsome : ∀ x, (∃ n ∈ List.range (l + 1), geTwo_findRoute M x n (w.nodeLabel u) ≠ none) →
      geTwo_shortRoute M x l (w.nodeLabel u) ≠ none := by
    intro x ⟨n, hn, hne⟩ h0
    unfold geTwo_shortRoute at h0
    rw [List.findSome?_eq_none_iff] at h0
    exact hne (h0 n hn)
  obtain ⟨ds, hds⟩ := geTwo_findRoute_complete hr es.length le_rfl
  have hshort : geTwo_shortRoute M (w.nodeLabel v) l (w.nodeLabel u) ≠ none :=
    hsome _ ⟨es.length, List.mem_range.mpr (by omega), by simp [hds]⟩
  have hin : w.nodeLabel v ∈ (Ts.flatMap (·.1)).filter fun x =>
      M.incompleteAt x && (geTwo_shortRoute M x l (w.nodeLabel u)).isSome := by
    rw [List.mem_filter]
    refine ⟨hv, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨(geTwo_incompleteAt_iff w M hM v hvM).2 hinc, Option.isSome_iff_ne_none.mpr hshort⟩
  unfold leTarget
  split
  · rename_i hm
    rw [List.min?_eq_none_iff] at hm
    simp [hm] at hin
  · rename_i m hm
    have hmem := List.min?_mem hm
    rw [List.mem_filter] at hmem
    simp only [Bool.and_eq_true] at hmem
    exact Option.isSome_iff_ne_none.mp hmem.2.2

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
