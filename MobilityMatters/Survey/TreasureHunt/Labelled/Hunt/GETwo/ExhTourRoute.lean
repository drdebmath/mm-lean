module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), exhausted bound: DFS tour routes

Piece of hub task 2412 ([Bouchard2023Almost], Lemma 5.3, Claim 5.3, PDF p.19-24): invariants for `geTwo_false`.

| source | Lean | status |
|---|---|---|
| the Explore tour stays in the pruned tree | `geTwo_dfsTour_route` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The DFS through darts of `N` out of `x` returns to `x`, and every node it visits has a recorded
route from `v` when `x` has one. -/
theorem geTwo_dfsChildren_route (w : GraphAgentInstance) (N : Map)
    (hN : ∀ e ∈ N.edges, ∃ v p, p.val < w.G.degree v ∧ e = dartCode w v p) (v : Fin w.n)
    (rec : List ℕ → ℕ → List TourItem × List ℕ)
    (hrec : ∀ vis (y : Fin w.n), (tourWalk w (rec vis (w.nodeLabel y)).1 y).2.2 = y ∧
      ∀ es0, GeTwoRoute w N v y es0 →
        ∀ u ∈ (tourWalk w (rec vis (w.nodeLabel y)).1 y).1, ∃ es, GeTwoRoute w N v u es)
    (x : Fin w.n) :
    ∀ (ds : List (ℕ × ℕ × ℕ × ℕ)) (vis : List ℕ),
      (∀ e ∈ ds, e ∈ N.edges ∧ e.1 = w.nodeLabel x) →
      (tourWalk w (dfsChildren rec ds vis).1 x).2.2 = x ∧
      ∀ es0, GeTwoRoute w N v x es0 →
        ∀ u ∈ (tourWalk w (dfsChildren rec ds vis).1 x).1, ∃ es, GeTwoRoute w N v u es := by
  intro ds
  induction ds with
  | nil =>
    intro vis _
    simp [dfsChildren, tourWalk]
  | cons e ds ih =>
    intro vis hds
    obtain ⟨he, hex⟩ := hds e List.mem_cons_self
    have hds' : ∀ e ∈ ds, e ∈ N.edges ∧ e.1 = w.nodeLabel x :=
      fun e he => hds e (List.mem_cons_of_mem _ he)
    obtain ⟨y, p, hp, rfl⟩ := hN e he
    have hyx : y = x := w.nodeLabel.injective (by simpa [dartCode] using hex)
    subst hyx
    by_cases hc : w.nodeLabel (w.G.nbr y p) ∈ vis
    · have hdef : dfsChildren rec (dartCode w y p :: ds) vis = dfsChildren rec ds vis := by
        simp [dfsChildren, dartCode, hc]
      rw [hdef]
      exact ih vis hds'
    · have hdef : dfsChildren rec (dartCode w y p :: ds) vis =
          (TourItem.go p.val :: ((rec vis (w.nodeLabel (w.G.nbr y p))).1 ++
            TourItem.go (w.G.rev y p).val ::
              (dfsChildren rec ds (rec vis (w.nodeLabel (w.G.nbr y p))).2).1),
           (dfsChildren rec ds (rec vis (w.nodeLabel (w.G.nbr y p))).2).2) := by
        simp [dfsChildren, dartCode, hc]
      rw [hdef]
      obtain ⟨g1, g2⟩ := hrec vis (w.G.nbr y p)
      set r1 := rec vis (w.nodeLabel (w.G.nbr y p)) with hr1
      obtain ⟨k1, k2⟩ := ih r1.2 hds'
      set r2 := dfsChildren rec ds r1.2 with hr2
      have hrev : w.G.nbr (w.G.nbr y p) (w.G.rev y p) = y := w.G.rev_spec y p hp
      have hW : tourWalk w (TourItem.go p.val :: (r1.1 ++ TourItem.go (w.G.rev y p).val :: r2.1)) y
          = ((tourWalk w r1.1 (w.G.nbr y p)).1 ++ (tourWalk w r2.1 y).1,
             w.G.nbr y p :: ((tourWalk w r1.1 (w.G.nbr y p)).2.1 ++ y :: (tourWalk w r2.1 y).2.1),
             (tourWalk w r2.1 y).2.2) := by
        simp [tourWalk, tourWalk_append, g1, hrev]
      rw [hW]
      refine ⟨k1, ?_⟩
      intro es0 hx u hu
      have hnbr : GeTwoRoute w N v (w.G.nbr y p) (es0 ++ [dartCode w y p]) :=
        hx.append (.cons hp he (.nil _))
      rcases List.mem_append.mp hu with hu | hu
      · exact g2 _ hnbr u hu
      · exact k2 es0 hx u hu

/-- The DFS of a map of real darts from the node `y` returns to `y`, and every node it visits has
a recorded route from `v` when `y` has one. -/
theorem geTwo_dfsTour_route_gen (w : GraphAgentInstance) (N : Map)
    (hN : ∀ e ∈ N.edges, ∃ v p, p.val < w.G.degree v ∧ e = dartCode w v p) (v : Fin w.n) :
    ∀ k vis (y : Fin w.n), (tourWalk w (dfsTour N k vis (w.nodeLabel y)).1 y).2.2 = y ∧
      ∀ es0, GeTwoRoute w N v y es0 →
        ∀ u ∈ (tourWalk w (dfsTour N k vis (w.nodeLabel y)).1 y).1,
          ∃ es, GeTwoRoute w N v u es := by
  intro k
  induction k with
  | zero =>
    intro vis y
    simp only [dfsTour, tourWalk]
    simp
    exact fun es0 h => ⟨es0, h⟩
  | succ k ih =>
    intro vis y
    have hds : ∀ e ∈ N.edges.filter (fun e => e.1 == w.nodeLabel y),
        e ∈ N.edges ∧ e.1 = w.nodeLabel y := by
      intro e he
      obtain ⟨he, hey⟩ := List.mem_filter.mp he
      exact ⟨he, by simpa using hey⟩
    have hdef : dfsTour N (k + 1) vis (w.nodeLabel y) =
        (TourItem.visit :: (dfsChildren (dfsTour N k)
          (N.edges.filter fun e => e.1 == w.nodeLabel y) (w.nodeLabel y :: vis)).1,
         (dfsChildren (dfsTour N k)
          (N.edges.filter fun e => e.1 == w.nodeLabel y) (w.nodeLabel y :: vis)).2) := rfl
    obtain ⟨hend, h2⟩ := geTwo_dfsChildren_route w N hN v (dfsTour N k) ih y
      (N.edges.filter fun e => e.1 == w.nodeLabel y) (w.nodeLabel y :: vis) hds
    rw [hdef]
    simp only [tourWalk]
    refine ⟨hend, ?_⟩
    intro es0 hy u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨es0, hy⟩
    · exact h2 es0 hy u hu

/-- Every node visited by the DFS traversal of a map of real darts is reached from the root by a
recorded route. -/
theorem geTwo_dfsTour_route (w : GraphAgentInstance) (N : Map)
    (hN : ∀ e ∈ N.edges, ∃ v p, p.val < w.G.degree v ∧ e = dartCode w v p)
    (v : Fin w.n) (hv : N.root = w.nodeLabel v) :
    ∀ u ∈ (tourWalk w (dfsTour N (N.edges.length + 1) [] N.root).1 v).1,
      ∃ es, GeTwoRoute w N v u es := by
  rw [hv]
  exact (geTwo_dfsTour_route_gen w N hN v _ [] v).2 [] (.nil v)

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
