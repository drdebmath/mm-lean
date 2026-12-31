module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), answer true: a tour keeps an invariant, a progress relation and a per-node done predicate

Piece of hub task 2413 ([Bouchard2023Almost], Lemma 5.3, Claims 5.2 and 5.4, PDF p.19-24): invariants for `geTwo_true`.

| source | Lean | status |
|---|---|---|
| a tour keeps an invariant, a progress relation and a per-node done predicate | `geTwo_tour_progress` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The run of `bind x g` ends where the continuation, started where `x` ends, ends. -/
private theorem compTour_endAt_bind {α β : Type} (w : GraphAgentInstance) (x : Prog w.D α)
    (g : α → Prog w.D β) (v : Fin w.n) :
    (Prog.bind x g).endAt w v = (g (x.run w v).1).endAt w (x.endAt w v) := by
  simp only [Prog.endAt, Prog.run_bind, getLast?_append_getD]

theorem geTwo_tour_progress {σ : Type} (w : GraphAgentInstance) (act : σ → Obs → Prog w.D σ)
    (stop : σ → Bool) (I : σ → Prop) (Q : Fin w.n → Prop)
    (Rel : σ → σ → List (Fin w.n) → Prop) (Done : Fin w.n → σ → Prop)
    (hrefl : ∀ s, Rel s s [])
    (htrans : ∀ s1 s2 s3 t1 t2, Rel s1 s2 t1 → Rel s2 s3 t2 → Rel s1 s3 (t1 ++ t2))
    (hwk : ∀ s1 s2 t t', Rel s1 s2 t → (∀ x ∈ t, x ∈ t') → Rel s1 s2 t')
    (hstop : ∀ u s, I s → stop s = true → Done u s)
    (hkeep : ∀ u s s' t, I s → Done u s → Rel s s' t → Done u s')
    (hact : ∀ u s, Q u → I s → stop s = false →
      (act s (obsAt w u)).endAt w u = u ∧ I ((act s (obsAt w u)).run w u).1 ∧
      Rel s ((act s (obsAt w u)).run w u).1 ((act s (obsAt w u)).run w u).2 ∧
      Done u ((act s (obsAt w u)).run w u).1) :
    ∀ (is : List TourItem) (v : Fin w.n) (s : σ), I s → (∀ u ∈ (tourWalk w is v).1, Q u) →
      (runTour act stop is (obsAt w v) s).endAt w v = (tourWalk w is v).2.2 ∧
      I ((runTour act stop is (obsAt w v) s).run w v).1 ∧
      Rel s ((runTour act stop is (obsAt w v) s).run w v).1
        ((runTour act stop is (obsAt w v) s).run w v).2 ∧
      ∀ u ∈ (tourWalk w is v).1, Done u ((runTour act stop is (obsAt w v) s).run w v).1 := by
  intro is
  induction is with
  | nil =>
    intro v s hs _
    refine ⟨rfl, hs, hrefl s, ?_⟩
    intro u hu
    simp [tourWalk] at hu
  | cons it is ih =>
    cases it with
    | visit =>
      intro v s hs hQ
      have hQ' : ∀ u ∈ (tourWalk w is v).1, Q u := fun u hu => hQ u (by simp [tourWalk, hu])
      have hv : Q v := hQ v (by simp [tourWalk])
      have hx : (if stop s then Prog.ret s else act s (obsAt w v)).endAt w v = v ∧
          I ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).1 ∧
          Rel s ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).1
            ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).2 ∧
          Done v ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).1 := by
        cases h : stop s
        · simpa using hact v s hv hs h
        · simpa [Prog.run, Prog.endAt] using ⟨hs, hrefl s, hstop v s hs h⟩
      have hR : runTour act stop (.visit :: is) (obsAt w v) s =
          Prog.bind (if stop s then Prog.ret s else act s (obsAt w v))
            (fun s' => runTour act stop is (obsAt w v) s') := rfl
      have hW : tourWalk w (.visit :: is) v =
          (v :: (tourWalk w is v).1, (tourWalk w is v).2.1, (tourWalk w is v).2.2) := rfl
      obtain ⟨h1, h2, h3, h4⟩ :=
        ih v ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).1 hx.2.1 hQ'
      rw [hR, hW, compTour_endAt_bind, hx.1, Prog.run_bind, hx.1]
      refine ⟨h1, h2, htrans _ _ _ _ _ hx.2.2.1 h3, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hkeep u _ _ _ hx.2.1 hx.2.2.2 h3
      · exact h4 u hu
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
        obtain ⟨h1, h2, h3, h4⟩ := ih (w.G.nbr v ⟨p, hp⟩) s hs hQ
        have hE : (Prog.move ⟨p, hp⟩ (fun o' => runTour act stop is o' s)).endAt w v =
            (runTour act stop is (obsAt w (w.G.nbr v ⟨p, hp⟩)) s).endAt w
              (w.G.nbr v ⟨p, hp⟩) := by
          simp only [Prog.endAt, Prog.run, getLast?_cons_getD]
        have hRun : (Prog.move ⟨p, hp⟩ (fun o' => runTour act stop is o' s)).run w v =
            (((runTour act stop is (obsAt w (w.G.nbr v ⟨p, hp⟩)) s).run w
                (w.G.nbr v ⟨p, hp⟩)).1,
              w.G.nbr v ⟨p, hp⟩ :: ((runTour act stop is (obsAt w (w.G.nbr v ⟨p, hp⟩)) s).run w
                (w.G.nbr v ⟨p, hp⟩)).2) := rfl
        rw [hR, hW, hE, hRun]
        refine ⟨h1, h2, hwk _ _ _ _ h3 (fun x hx => List.mem_cons_of_mem _ hx), h4⟩
      · have hR : runTour act stop (.go p :: is) (obsAt w v) s =
            runTour act stop is (obsAt w v) s := by
          simp [runTour, hp]
        have hW : tourWalk w (.go p :: is) v = tourWalk w is v := by
          simp [tourWalk, hp]
        rw [hW] at hQ
        rw [hR, hW]
        exact ih v s hs hQ

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
