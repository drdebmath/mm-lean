module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l ≥ 2) structure, tours keep an invariant

Piece of hub task 2410 ([Bouchard2023Almost], Lemma 5.3, PDF p.19-24): invariants for `geTwo_structure`.

| source | Lean | status |
|---|---|---|
| the end node of a bind is the end node of the continuation | `geTwo_endAt_bind` | PROVED |
| a tour keeps an invariant of its actions and ends where its walk ends | `geTwo_tour_inv` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The run of `bind x g` ends where the continuation, started where `x` ends, ends. -/
theorem geTwo_endAt_bind {α β : Type} (w : GraphAgentInstance) (x : Prog w.D α)
    (g : α → Prog w.D β) (v : Fin w.n) :
    (Prog.bind x g).endAt w v = (g (x.run w v).1).endAt w (x.endAt w v) := by
  simp only [Prog.endAt, Prog.run_bind, getLast?_append_getD]

/-- A tour preserves an invariant and ends where its walk ends, when every action at a visited
node satisfying `Q` returns to that node and preserves the invariant. -/
theorem geTwo_tour_inv {σ : Type} (w : GraphAgentInstance) (act : σ → Obs → Prog w.D σ)
    (stop : σ → Bool) (I : σ → Prop) (Q : Fin w.n → Prop)
    (hact : ∀ u s, Q u → I s → stop s = false →
      (act s (obsAt w u)).endAt w u = u ∧ I ((act s (obsAt w u)).run w u).1) :
    ∀ (is : List TourItem) (v : Fin w.n) (s : σ), I s → (∀ u ∈ (tourWalk w is v).1, Q u) →
      I ((runTour act stop is (obsAt w v) s).run w v).1 ∧
      (runTour act stop is (obsAt w v) s).endAt w v = (tourWalk w is v).2.2 := by
  intro is
  induction is with
  | nil =>
    intro v s hs _
    exact ⟨hs, rfl⟩
  | cons it is ih =>
    cases it with
    | visit =>
      intro v s hs hQ
      have hQ' : ∀ u ∈ (tourWalk w is v).1, Q u := fun u hu => hQ u (by simp [tourWalk, hu])
      have hv : Q v := hQ v (by simp [tourWalk])
      have hx : (if stop s then Prog.ret s else act s (obsAt w v)).endAt w v = v ∧
          I ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).1 := by
        cases h : stop s
        · simpa using hact v s hv hs h
        · exact ⟨rfl, hs⟩
      have hR : runTour act stop (.visit :: is) (obsAt w v) s =
          Prog.bind (if stop s then Prog.ret s else act s (obsAt w v))
            (fun s' => runTour act stop is (obsAt w v) s') := rfl
      have hW : (tourWalk w (.visit :: is) v).2.2 = (tourWalk w is v).2.2 := rfl
      obtain ⟨h1, h2⟩ :=
        ih v ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).1 hx.2 hQ'
      rw [hR, hW, geTwo_endAt_bind, hx.1, Prog.run_bind, hx.1]
      exact ⟨h1, h2⟩
    | go p =>
      intro v s hs hQ
      by_cases hp : p < w.D
      · have hR : runTour act stop (.go p :: is) (obsAt w v) s =
            Prog.move ⟨p, hp⟩ (fun o' => runTour act stop is o' s) := by
          simp [runTour, hp]
        have hW : tourWalk w (.go p :: is) v =
            ((tourWalk w is (w.G.nbr v ⟨p, hp⟩)).1,
              w.G.nbr v ⟨p, hp⟩ :: (tourWalk w is (w.G.nbr v ⟨p, hp⟩)).2.1,
              (tourWalk w is (w.G.nbr v ⟨p, hp⟩)).2.2) := by
          simp [tourWalk, hp]
        rw [hW] at hQ
        obtain ⟨h1, h2⟩ := ih (w.G.nbr v ⟨p, hp⟩) s hs hQ
        rw [hR, hW]
        refine ⟨h1, ?_⟩
        have h3 : (Prog.move ⟨p, hp⟩ (fun o' => runTour act stop is o' s)).endAt w v =
            (runTour act stop is (obsAt w (w.G.nbr v ⟨p, hp⟩)) s).endAt w (w.G.nbr v ⟨p, hp⟩) := by
          simp only [Prog.endAt, Prog.run, getLast?_cons_getD]
        rw [h3]
        exact h2
      · have hR : runTour act stop (.go p :: is) (obsAt w v) s =
            runTour act stop is (obsAt w v) s := by
          simp [runTour, hp]
        have hW : tourWalk w (.go p :: is) v = tourWalk w is v := by
          simp [tourWalk, hp]
        rw [hW] at hQ
        rw [hR, hW]
        exact ih v s hs hQ

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
