module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l ≥ 2) structure, the DFS walk of a map of real darts

Piece of hub task 2410 ([Bouchard2023Almost], Lemma 5.3, PDF p.19-24): invariants for `geTwo_structure`.

| source | Lean | status |
|---|---|---|
| the DFS of a map of real darts returns to its root and visits only heads of its darts | `geTwo_dfsTour_walk` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The DFS through darts of `N` out of `x` returns to `x` and visits only heads of darts of `N`. -/
theorem geTwo_dfsChildren_walk (w : GraphAgentInstance) (N : Map)
    (hN : ∀ e ∈ N.edges, ∃ v p, p.val < w.G.degree v ∧ e = dartCode w v p)
    (rec : List ℕ → ℕ → List TourItem × List ℕ)
    (hrec : ∀ vis (y : Fin w.n), (tourWalk w (rec vis (w.nodeLabel y)).1 y).2.2 = y ∧
      ∀ u ∈ (tourWalk w (rec vis (w.nodeLabel y)).1 y).1,
        u = y ∨ ∃ z p, dartCode w z p ∈ N.edges ∧ u = w.G.nbr z p)
    (x : Fin w.n) :
    ∀ (ds : List (ℕ × ℕ × ℕ × ℕ)) (vis : List ℕ),
      (∀ e ∈ ds, e ∈ N.edges ∧ e.1 = w.nodeLabel x) →
      (tourWalk w (dfsChildren rec ds vis).1 x).2.2 = x ∧
      ∀ u ∈ (tourWalk w (dfsChildren rec ds vis).1 x).1,
        ∃ z p, dartCode w z p ∈ N.edges ∧ u = w.G.nbr z p := by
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
    obtain ⟨v, p, hp, rfl⟩ := hN e he
    have hvx : v = x := w.nodeLabel.injective (by simpa [dartCode] using hex)
    subst hvx
    by_cases hc : w.nodeLabel (w.G.nbr v p) ∈ vis
    · have hdef : dfsChildren rec (dartCode w v p :: ds) vis = dfsChildren rec ds vis := by
        simp [dfsChildren, dartCode, hc]
      rw [hdef]
      exact ih vis hds'
    · have hdef : dfsChildren rec (dartCode w v p :: ds) vis =
          (TourItem.go p.val :: ((rec vis (w.nodeLabel (w.G.nbr v p))).1 ++
            TourItem.go (w.G.rev v p).val ::
              (dfsChildren rec ds (rec vis (w.nodeLabel (w.G.nbr v p))).2).1),
           (dfsChildren rec ds (rec vis (w.nodeLabel (w.G.nbr v p))).2).2) := by
        simp [dfsChildren, dartCode, hc]
      rw [hdef]
      obtain ⟨g1, g2⟩ := hrec vis (w.G.nbr v p)
      set r1 := rec vis (w.nodeLabel (w.G.nbr v p)) with hr1
      obtain ⟨k1, k2⟩ := ih r1.2 hds'
      set r2 := dfsChildren rec ds r1.2 with hr2
      have hrev : w.G.nbr (w.G.nbr v p) (w.G.rev v p) = v := w.G.rev_spec v p hp
      have hW : tourWalk w (TourItem.go p.val :: (r1.1 ++ TourItem.go (w.G.rev v p).val :: r2.1)) v
          = ((tourWalk w r1.1 (w.G.nbr v p)).1 ++ (tourWalk w r2.1 v).1,
             w.G.nbr v p :: ((tourWalk w r1.1 (w.G.nbr v p)).2.1 ++ v :: (tourWalk w r2.1 v).2.1),
             (tourWalk w r2.1 v).2.2) := by
        simp [tourWalk, tourWalk_append, g1, hrev]
      rw [hW]
      refine ⟨k1, ?_⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · rcases g2 u hu with rfl | hg
        · exact ⟨v, p, he, rfl⟩
        · exact hg
      · exact k2 u hu

/-- The DFS of a map of real darts from the node `y` returns to `y` and visits only `y` and heads
of darts of the map. -/
theorem geTwo_dfsTour_walk_gen (w : GraphAgentInstance) (N : Map)
    (hN : ∀ e ∈ N.edges, ∃ v p, p.val < w.G.degree v ∧ e = dartCode w v p) :
    ∀ k vis (y : Fin w.n), (tourWalk w (dfsTour N k vis (w.nodeLabel y)).1 y).2.2 = y ∧
      ∀ u ∈ (tourWalk w (dfsTour N k vis (w.nodeLabel y)).1 y).1,
        u = y ∨ ∃ z p, dartCode w z p ∈ N.edges ∧ u = w.G.nbr z p := by
  intro k
  induction k with
  | zero =>
    intro vis y
    simp [dfsTour, tourWalk]
  | succ k ih =>
    intro vis y
    have hds : ∀ e ∈ N.edges.filter (fun e => e.1 == w.nodeLabel y),
        e ∈ N.edges ∧ e.1 = w.nodeLabel y := by
      intro e he
      obtain ⟨he, hey⟩ := List.mem_filter.mp he
      exact ⟨he, by simpa using hey⟩
    obtain ⟨h1, h2⟩ := geTwo_dfsChildren_walk w N hN (dfsTour N k) ih y
      (N.edges.filter fun e => e.1 == w.nodeLabel y) (w.nodeLabel y :: vis) hds
    set r := dfsChildren (dfsTour N k) (N.edges.filter fun e => e.1 == w.nodeLabel y)
      (w.nodeLabel y :: vis) with hr
    have hdef : dfsTour N (k + 1) vis (w.nodeLabel y) = (TourItem.visit :: r.1, r.2) := rfl
    rw [hdef]
    simp only [tourWalk]
    refine ⟨h1, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Or.inl rfl
    · exact Or.inr (h2 u hu)

/-- The DFS traversal of a map of real darts, started at the node labelled by its root, ends at
that node and visits only it and the heads of recorded darts. -/
theorem geTwo_dfsTour_walk (w : GraphAgentInstance) (N : Map)
    (hN : ∀ e ∈ N.edges, ∃ v p, p.val < w.G.degree v ∧ e = dartCode w v p)
    (v : Fin w.n) (hv : N.root = w.nodeLabel v) :
    (tourWalk w (dfsTour N (N.edges.length + 1) [] N.root).1 v).2.2 = v ∧
    ∀ u ∈ (tourWalk w (dfsTour N (N.edges.length + 1) [] N.root).1 v).1,
      u = v ∨ ∃ y p, dartCode w y p ∈ N.edges ∧ u = w.G.nbr y p := by
  rw [hv]
  exact geTwo_dfsTour_walk_gen w N hN _ [] v

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
