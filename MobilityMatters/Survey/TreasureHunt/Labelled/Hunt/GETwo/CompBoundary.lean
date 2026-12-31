module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), answer true: a node beyond distance f has a shortest path through a node at distance f

Piece of hub task 2413 ([Bouchard2023Almost], Lemma 5.3, Claims 5.2 and 5.4, PDF p.19-24): invariants for `geTwo_true`.

| source | Lean | status |
|---|---|---|
| a node beyond distance f has a shortest path through a node at distance f | `geTwo_exists_boundary` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- A walk splits at any index into two walks of complementary lengths. -/
theorem geTwo_walk_split {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (q : G.Walk a b) (n : ℕ), n ≤ q.length →
      ∃ v, (∃ q₁ : G.Walk a v, q₁.length = n) ∧ ∃ q₂ : G.Walk v b, q₂.length = q.length - n
  | a, _, q, 0, _ => ⟨a, ⟨.nil, rfl⟩, q, by simp⟩
  | _, _, .nil, n + 1, h => by simp at h
  | a, b, .cons hadj q, n + 1, h => by
      simp only [SimpleGraph.Walk.length_cons] at h
      obtain ⟨v, ⟨q₁, hq₁⟩, q₂, hq₂⟩ := geTwo_walk_split q n (by omega)
      exact ⟨v, ⟨.cons hadj q₁, by simp [hq₁]⟩, q₂, by simp [hq₂]⟩

theorem geTwo_exists_boundary (w : GraphAgentInstance) (f : ℕ) (x : Fin w.n)
    (hx : w.H.Reachable (src w) x) (hfx : f ≤ w.H.dist (src w) x) :
    ∃ v, BallNode w f v ∧ w.H.Reachable (src w) v ∧ w.H.dist (src w) v = f ∧
      w.H.Reachable v x ∧ f + w.H.dist v x = w.H.dist (src w) x := by
  obtain ⟨q, hq⟩ := hx.exists_walk_length_eq_dist
  obtain ⟨v, ⟨q₁, hq₁⟩, q₂, hq₂⟩ := geTwo_walk_split q f (by omega)
  have h1 : w.H.dist (src w) v ≤ f := hq₁ ▸ w.H.dist_le q₁
  have h2 : w.H.dist v x ≤ w.H.dist (src w) x - f := by
    have := w.H.dist_le q₂
    omega
  have hrv : w.H.Reachable (src w) v := ⟨q₁⟩
  have hvx : w.H.Reachable v x := ⟨q₂⟩
  obtain ⟨r₁, hr₁⟩ := hrv.exists_walk_length_eq_dist
  obtain ⟨r₂, hr₂⟩ := hvx.exists_walk_length_eq_dist
  have htri : w.H.dist (src w) x ≤ w.H.dist (src w) v + w.H.dist v x := by
    have := w.H.dist_le (r₁.append r₂)
    rw [SimpleGraph.Walk.length_append, hr₁, hr₂] at this
    exact this
  have hdv : w.H.dist (src w) v = f := by omega
  refine ⟨v, ?_, hrv, hdv, hvx, by omega⟩
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    left
    cases q₁ with
    | nil => rfl
    | cons _ _ => simp at hq₁
  · right
    obtain ⟨u, ⟨p₁, hp₁⟩, p₂, hp₂⟩ := geTwo_walk_split q₁ (f - 1) (by omega)
    have hlen : p₂.length = 1 := by omega
    have hadj : w.H.Adj u v := by
      cases p₂ with
      | nil => simp at hlen
      | cons h t =>
          cases t with
          | nil => exact h
          | cons _ _ => simp at hlen
    obtain ⟨p, hp, hpv⟩ := (w.compat v u).1 hadj.symm
    have hdu : w.H.dist (src w) u < f := by
      have := w.H.dist_le p₁
      omega
    exact ⟨p, hp, hrv, Or.inr (hpv ▸ hdu)⟩

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
