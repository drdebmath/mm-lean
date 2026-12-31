module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Trim
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Structure
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Cost
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Exhaust
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Complete

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2` (Lemma 5.3)

Piece of hub task 1876 ([Bouchard2023Almost], Algorithms 4, 6, 7, 8, PDF p.13-16; proof of the case
`m ≠ ⊥`, `l ≥ 2`, Claims 5.2-5.7, PDF p.19-24). The returned map is not trimmed (task 1876 trims it):
it is `⊆ G`, contains `B_f`, and contains `B_{f+l}` when the answer is `true`.

| source | Lean | status |
|---|---|---|
| Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥` | `exists_geTwo` | PROVED (from the accepted pieces Structure #2410, Cost #2411, Exhaust #2412, Complete #2413) |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- **[Bouchard2023Almost], Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`** (untrimmed map). -/
theorem exists_geTwo :
    ∃ (g : (D : ℕ) → Obs → ℕ → ℕ → Map → Prog D (Bool × Map)) (c : ℕ),
      ∀ (w : GraphAgentInstance) (f l m0 : ℕ) (M : Map),
        Represents w M f → 2 ≤ l → 1 ≤ m0 →
        (g w.D (obsAt w (src w)) l m0 M).endAt w (src w) = src w ∧
        MapSub w ((g w.D (obsAt w (src w)) l m0 M).run w (src w)).1.2 ∧
        MapContains w ((g w.D (obsAt w (src w)) l m0 M).run w (src w)).1.2 f ∧
        ((g w.D (obsAt w (src w)) l m0 M).run w (src w)).2.length ≤ c * (ballEdges w f + m0 + 1) ∧
        (((g w.D (obsAt w (src w)) l m0 M).run w (src w)).1.1 = false →
          ballEdges w f + m0 < ballEdges w (f + 2 * l - 1)) ∧
        (((g w.D (obsAt w (src w)) l m0 M).run w (src w)).1.1 = true →
          MapContains w ((g w.D (obsAt w (src w)) l m0 M).run w (src w)).1.2 (f + l) ∧
          ∀ v, BallNode w (f + l) v → BallNode w f v ∨ v ∈ ((g w.D (obsAt w (src w)) l m0 M).run w (src w)).2) := by
  refine ⟨geTwoProg, geTwoC, fun w f l m0 M hM hl hm => ?_⟩
  obtain ⟨h1, h2, h3⟩ := geTwo_structure w f l m0 M hM hl hm
  exact ⟨h1, h2, h3, geTwo_cost w f l m0 M hM hl hm, geTwo_false w f l m0 M hM hl hm,
    geTwo_true w f l m0 M hM hl hm⟩

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
