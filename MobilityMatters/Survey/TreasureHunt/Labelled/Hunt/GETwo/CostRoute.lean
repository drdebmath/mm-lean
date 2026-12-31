module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: route lengths of MoveTo and its return

Piece of hub task 2411 (`geTwo_cost`, [Bouchard2023Almost] Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`,
Claims 5.3, 5.5-5.7, PDF p.13-16 and p.19-24), about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| route lengths of MoveTo and its return | `geTwo_followRoute_cost` | PROVED |
| route lengths of MoveTo and its return | `geTwo_returnRoute_length` | PROVED |
| route lengths of MoveTo and its return | `geTwo_shortRoute_length` | PROVED |
| route lengths of MoveTo and its return | `geTwo_leTarget_length` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- Following a route makes at most one move per dart of the route (model-free). -/
theorem geTwo_followRoute_cost (w : GraphAgentInstance) :
    ∀ (es : List (ℕ × ℕ × ℕ × ℕ)) (o : Obs) (u : Fin w.n),
      ((geTwo_followRoute (D := w.D) es o).run w u).2.length ≤ es.length := by
  intro es
  induction es with
  | nil => intro o u; simp [geTwo_followRoute, Prog.run]
  | cons e es ih =>
      intro o u
      by_cases hp : e.2.1 < w.D
      · simp only [geTwo_followRoute, hp, dite_true, Prog.run, List.length_cons]
        exact Nat.succ_le_succ (ih _ _)
      · simp [geTwo_followRoute, hp, Prog.run]

/-- The reversed route has the length of the route. -/
theorem geTwo_returnRoute_length (es : List (ℕ × ℕ × ℕ × ℕ)) :
    (geTwo_returnRoute es).length = es.length := by
  simp [geTwo_returnRoute]

/-- The output of `geTwo_findRoute` has length at most its fuel (no map hypothesis). -/
theorem geTwo_findRoute_length (M : Map) (dest : ℕ) :
    ∀ (fuel start : ℕ) (es : List (ℕ × ℕ × ℕ × ℕ)),
      geTwo_findRoute M dest fuel start = some es → es.length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro start es h
      by_cases hs : start = dest
      · simp [geTwo_findRoute, hs] at h; subst h; simp
      · simp [geTwo_findRoute, hs] at h
  | succ fuel ih =>
      intro start es h
      by_cases hs : start = dest
      · simp [geTwo_findRoute, hs] at h; subst h; simp
      · simp only [geTwo_findRoute, hs, ↓reduceIte] at h
        obtain ⟨e, _, hf⟩ := List.exists_of_findSome?_eq_some h
        split at hf
        next =>
          cases ht : geTwo_findRoute M dest fuel e.2.2.1 with
          | none => simp [ht] at hf
          | some ds =>
              have hes : e :: ds = es := by simpa [ht] using hf
              subst es
              simpa using Nat.succ_le_succ (ih _ _ ht)
        next => simp at hf

/-- `MoveTo` searches routes of length at most `l`. -/
theorem geTwo_shortRoute_length (M : Map) (dest l start : ℕ) (es : List (ℕ × ℕ × ℕ × ℕ))
    (h : geTwo_shortRoute M dest l start = some es) : es.length ≤ l := by
  obtain ⟨n, hn, hf⟩ := List.exists_of_findSome?_eq_some h
  have hnl : n < l + 1 := List.mem_range.mp hn
  have := geTwo_findRoute_length M dest n start es hf
  omega

/-- The route of line 5 of Algorithm 6 has length at most `l`. -/
theorem geTwo_leTarget_length (l : ℕ) (M : Map) (Ts : List Tr) (v : ℕ)
    (es : List (ℕ × ℕ × ℕ × ℕ)) (h : leTarget l M Ts v = some es) : es.length ≤ l := by
  unfold leTarget at h
  split at h
  · simp at h
  · exact geTwo_shortRoute_length M _ l v es h

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
