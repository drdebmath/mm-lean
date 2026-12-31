module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostTour
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostLeAct

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: cost

Piece of hub task 1892 ([Bouchard2023Almost], Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`, PDF p.19-24),
about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| Lemma 5.3 cost `O(e(f) + m)` (Claims 5.3, 5.5-5.7) | `geTwo_cost` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- **Cost** of GlobalExpansion(l, m) (Claims 5.3, 5.5-5.7): the tour of `B_f` costs `2e(f)`, each
CDFS call twice its new edges, and the MoveTo/Explore navigation of a completed iteration is charged
to the pruned tree it retires (`≥ ⌊l/8⌋` edges, or the singleton start node); the last iteration
costs `O(e(f) + m)`. -/
theorem geTwo_cost (w : GraphAgentInstance) (f l m0 : ℕ) (M : Map)
    (hM : Represents w M f) (hl : 2 ≤ l) (hm : 1 ≤ m0) :
    ((geTwoProg w.D (obsAt w (src w)) l m0 M).run w (src w)).2.length ≤ geTwoC * (ballEdges w f + m0 + 1) := by
  obtain ⟨Inv, h0, hstep⟩ := geTwo_leAct_potential w f l m0 M hM hl hm
  obtain ⟨_, hcost⟩ := geTwo_tour_potential w (leAct (D := w.D) l M) exploreStop M f hM Inv
    (geTwoPot m0) hstep ((m0 : ℤ), M, []) h0
  have hnonneg (s : LEState) : 0 ≤ geTwoPot m0 s := by
    unfold geTwoPot
    split <;> omega
  have hfinal := hnonneg
    ((tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w)) ((m0 : ℤ), M, [])).run w
      (src w)).1
  have hstart : geTwoPot m0 ((m0 : ℤ), M, []) = 40 * (m0 : ℤ) + 100 * ((m0 : ℤ) + 1) := by
    simp [geTwoPot, tsSize]
  rw [hstart] at hcost
  have hrun : ((geTwoProg w.D (obsAt w (src w)) l m0 M).run w (src w)).2.length =
      ((tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w)) ((m0 : ℤ), M, [])).run w
        (src w)).2.length := by
    simp [geTwoProg, Prog.run_bind, Prog.run]
  rw [hrun, geTwoC]
  omega

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
