module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Tour

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: Claim 5.1 with an invariant and a potential

Piece of hub task 2411 (`geTwo_cost`, [Bouchard2023Almost] Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`,
Claims 5.3, 5.5-5.7, PDF p.13-16 and p.19-24), about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| Claim 5.1 with an invariant and a potential | `geTwo_tour_potential` | PROVED |
| the action guarded by the invariant | `potAct`, `potAct_endAt` | DEFINED, PROVED |
| the guarded actions keep `Inv` and are paid by `Φ` | `potAct_actFold` | PROVED |
| the tour runs the same with the guarded actions | `potAct_runTour` | PROVED |

Proof: `potAct` runs `act` only at states satisfying `Inv` that do not stop, so `tour_spec` applies
to it at every state; along the visited nodes (all in `B_f`) the states keep `Inv`, so the tour of
`act` and the tour of `potAct` have the same run, and the potential pays every action's moves.
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

open Classical in
/-- The action `act`, run only at states satisfying `Inv` that do not stop (otherwise return). -/
noncomputable def potAct {σ : Type} {D : ℕ} (Inv : σ → Prop) (stop : σ → Bool)
    (act : σ → Obs → Prog D σ) (s : σ) (o : Obs) : Prog D σ :=
  if Inv s ∧ stop s = false then act s o else .ret s

/-- On a state satisfying `Inv` that does not stop, the guarded action `potAct` agrees with `act`. Used to transfer the hypotheses on `act` to `potAct`. -/
theorem potAct_of {σ : Type} {D : ℕ} (Inv : σ → Prop) (stop : σ → Bool)
    (act : σ → Obs → Prog D σ) {s : σ} (o : Obs) (h : Inv s) (hs : stop s = false) :
    potAct Inv stop act s o = act s o := by
  unfold potAct; simp [h, hs]

/-- The guarded action `potAct` returns to the node it started from, at every node of `B_f`, provided `act` does so from states satisfying `Inv` that do not stop. Outside that case `potAct` just returns the state without moving. This is the hypothesis `tour_spec` needs for `potAct`. -/
theorem potAct_endAt {σ : Type} (w : GraphAgentInstance) (act : σ → Obs → Prog w.D σ)
    (stop : σ → Bool) (f : ℕ) (Inv : σ → Prop)
    (hact : ∀ s v, Inv s → stop s = false → BallNode w f v → (act s (obsAt w v)).endAt w v = v)
    (s : σ) (v : Fin w.n) (hv : BallNode w f v) :
    (potAct Inv stop act s (obsAt w v)).endAt w v = v := by
  by_cases h : Inv s ∧ stop s = false
  · rw [potAct_of Inv stop act _ h.1 h.2]; exact hact s v h.1 h.2 hv
  · unfold potAct; simp only [h, ↓reduceIte]; simp [Prog.endAt, Prog.run]

/-- Folding the guarded action `potAct` along a list of nodes of `B_f` keeps `Inv` and its moves are paid by the potential: moves + `Φ` of the final state is at most `Φ` of the initial state. Proved by induction on the list; a stopped state is passed through unchanged. -/
theorem potAct_actFold {σ : Type} (w : GraphAgentInstance) (act : σ → Obs → Prog w.D σ)
    (stop : σ → Bool) (f : ℕ) (Inv : σ → Prop) (Φ : σ → ℤ)
    (hact : ∀ s v, Inv s → stop s = false → BallNode w f v →
      (act s (obsAt w v)).endAt w v = v ∧ Inv ((act s (obsAt w v)).run w v).1 ∧
      (((act s (obsAt w v)).run w v).2.length : ℤ) + Φ ((act s (obsAt w v)).run w v).1 ≤ Φ s) :
    ∀ (L : List (Fin w.n)) (s : σ), (∀ v ∈ L, BallNode w f v) → Inv s →
      Inv (actFold w (potAct Inv stop act) stop L s).1 ∧
      ((actFold w (potAct Inv stop act) stop L s).2.1 : ℤ) +
        Φ (actFold w (potAct Inv stop act) stop L s).1 ≤ Φ s := by
  intro L
  induction L with
  | nil => intro s _ h; simp [actFold, h]
  | cons v L ih =>
    intro s hL hs
    have hL' : ∀ u ∈ L, BallNode w f u := fun u hu => hL u (List.mem_cons_of_mem _ hu)
    cases hst : stop s
    · have hv := hL v List.mem_cons_self
      obtain ⟨_, h2, h3⟩ := hact s v hs hst hv
      have hdef : actFold w (potAct Inv stop act) stop (v :: L) s =
          ((actFold w (potAct Inv stop act) stop L ((act s (obsAt w v)).run w v).1).1,
            ((act s (obsAt w v)).run w v).2.length +
              (actFold w (potAct Inv stop act) stop L ((act s (obsAt w v)).run w v).1).2.1,
            ((act s (obsAt w v)).run w v).2 ++
              (actFold w (potAct Inv stop act) stop L ((act s (obsAt w v)).run w v).1).2.2) := by
        simp only [actFold, hst, potAct_of Inv stop act _ hs hst]
        rfl
      obtain ⟨i1, i2⟩ := ih _ hL' h2
      rw [hdef]
      refine ⟨i1, ?_⟩
      push_cast
      omega
    · have hdef : actFold w (potAct Inv stop act) stop (v :: L) s =
          actFold w (potAct Inv stop act) stop L s := by
        simp [actFold, hst]
      rw [hdef]
      exact ih s hL' hs

/-- The tour of `act` and the tour of the guarded action `potAct` have the same run, when the visited nodes lie in `B_f` and the state satisfies `Inv`. Induction on the tour items, keeping `Inv` after each visit via `hact`. It lets `tour_spec` for `potAct` describe the tour of `act`. -/
theorem potAct_runTour {σ : Type} (w : GraphAgentInstance) (act : σ → Obs → Prog w.D σ)
    (stop : σ → Bool) (f : ℕ) (Inv : σ → Prop) (Φ : σ → ℤ)
    (hact : ∀ s v, Inv s → stop s = false → BallNode w f v →
      (act s (obsAt w v)).endAt w v = v ∧ Inv ((act s (obsAt w v)).run w v).1 ∧
      (((act s (obsAt w v)).run w v).2.length : ℤ) + Φ ((act s (obsAt w v)).run w v).1 ≤ Φ s) :
    ∀ (is : List TourItem) (v : Fin w.n) (s : σ), Inv s →
      (∀ u ∈ (tourWalk w is v).1, BallNode w f u) →
      (runTour act stop is (obsAt w v) s).run w v =
        (runTour (potAct Inv stop act) stop is (obsAt w v) s).run w v := by
  intro is
  induction is with
  | nil => intro v s _ _; rfl
  | cons it is ih =>
    cases it with
    | visit =>
      intro v s hs hball
      have hv : BallNode w f v := hball v (by simp [tourWalk])
      have hball' : ∀ u ∈ (tourWalk w is v).1, BallNode w f u :=
        fun u hu => hball u (by simp [tourWalk, hu])
      have hx : (if stop s then Prog.ret s else potAct Inv stop act s (obsAt w v)) =
          (if stop s then Prog.ret s else act s (obsAt w v)) := by
        cases hst : stop s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact potAct_of Inv stop act _ hs hst
        · rfl
      have hR : runTour act stop (.visit :: is) (obsAt w v) s =
          Prog.bind (if stop s then Prog.ret s else act s (obsAt w v))
            (fun s' => runTour act stop is (obsAt w v) s') := rfl
      have hR' : runTour (potAct Inv stop act) stop (.visit :: is) (obsAt w v) s =
          Prog.bind (if stop s then Prog.ret s else act s (obsAt w v))
            (fun s' => runTour (potAct Inv stop act) stop is (obsAt w v) s') := by
        rw [← hx]; rfl
      have hend : (if stop s then Prog.ret s else act s (obsAt w v)).endAt w v = v ∧
          Inv ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).1 := by
        cases hst : stop s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨(hact s v hs hst hv).1, (hact s v hs hst hv).2.1⟩
        · simp [Prog.endAt, Prog.run, hs]
      rw [hR, hR', Prog.run_bind, Prog.run_bind, hend.1,
        ih v _ hend.2 hball']
    | go p =>
      intro v s hs hball
      by_cases hp : p < w.D
      · have hR : ∀ a : σ → Obs → Prog w.D σ, runTour a stop (.go p :: is) (obsAt w v) s =
            Prog.move ⟨p, hp⟩ (fun o' => runTour a stop is o' s) := by
          intro a; simp [runTour, hp]
        have hW : (tourWalk w (.go p :: is) v).1 = (tourWalk w is (w.G.nbr v ⟨p, hp⟩)).1 := by
          simp [tourWalk, hp]
        rw [hW] at hball
        rw [hR, hR]
        simp only [Prog.run]
        rw [ih _ s hs hball]
      · have hR : ∀ a : σ → Obs → Prog w.D σ, runTour a stop (.go p :: is) (obsAt w v) s =
            runTour a stop is (obsAt w v) s := by
          intro a; simp [runTour, hp]
        have hW : tourWalk w (.go p :: is) v = tourWalk w is v := by
          simp [tourWalk, hp]
        rw [hW] at hball
        rw [hR, hR]
        exact ih v s hs hball

/-- **Claim 5.1 with an invariant and a potential**: if, from every state satisfying `Inv` that does
not stop, the action at a node of `B_f` returns to that node, keeps `Inv`, and pays its moves out of
the potential `Φ`, then the DFS traversal of `M = B_f(G, s)` keeps `Inv` and costs at most
`2 e(f)` moves besides the potential it consumes. -/
theorem geTwo_tour_potential {σ : Type} (w : GraphAgentInstance) (act : σ → Obs → Prog w.D σ)
    (stop : σ → Bool) (M : Map) (f : ℕ) (hM : Represents w M f) (Inv : σ → Prop) (Φ : σ → ℤ)
    (hact : ∀ s v, Inv s → stop s = false → BallNode w f v →
      (act s (obsAt w v)).endAt w v = v ∧ Inv ((act s (obsAt w v)).run w v).1 ∧
      (((act s (obsAt w v)).run w v).2.length : ℤ) + Φ ((act s (obsAt w v)).run w v).1 ≤ Φ s)
    (s0 : σ) (h0 : Inv s0) :
    Inv ((tour act stop M (obsAt w (src w)) s0).run w (src w)).1 ∧
    (((tour act stop M (obsAt w (src w)) s0).run w (src w)).2.length : ℤ) +
      Φ ((tour act stop M (obsAt w (src w)) s0).run w (src w)).1 ≤
        2 * (ballEdges w f : ℤ) + Φ s0 := by
  classical
  -- the tour of `act` runs as the tour of the guarded action `potAct`
  have heq : (tour act stop M (obsAt w (src w)) s0).run w (src w) =
      (tour (potAct Inv stop act) stop M (obsAt w (src w)) s0).run w (src w) := by
    obtain ⟨N, _, hN⟩ := tour_pigeon w M f hM
    obtain ⟨_, _, _, h4, _⟩ :=
      tour_dfs w M f hM N hN (M.edges.length + 1) [] (src w) List.nodup_nil (by simp)
        (Or.inl rfl) (by simp) (by simp only [List.length_nil]; omega)
    simp only [tour, hM.root]
    exact potAct_runTour w act stop f Inv Φ hact _ (src w) s0 h0 h4
  obtain ⟨L, _, hL, _, hrun, hlen, _⟩ := tour_spec w (potAct Inv stop act) stop M f hM
    (potAct_endAt w act stop f Inv (fun s v hs hst hv => (hact s v hs hst hv).1)) s0
  obtain ⟨i1, i2⟩ := potAct_actFold w act stop f Inv Φ hact L s0 (fun v hv => (hL v).1 hv) h0
  rw [heq, hrun]
  refine ⟨i1, ?_⟩
  have hlen' : ((((tour (potAct Inv stop act) stop M (obsAt w (src w)) s0).run w (src w)).2.length
      : ℕ) : ℤ) ≤ 2 * (ballEdges w f : ℤ) + ((actFold w (potAct Inv stop act) stop L s0).2.1 : ℤ) := by
    exact_mod_cast hlen
  omega

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
