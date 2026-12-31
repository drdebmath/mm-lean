module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# Collision-free exploration: a result row without help gives the colour row `0`

Hub task 456 (follow-up of #408).  The one copy of `colourComplexity_zero_of_claimT`, shared by
the "no pebbles" colour-optimality rows (`NoPebbleColourRows`, `Rows/MapGraphs.lean`), which may
not import each other.  No new mathematics: the model (`Assemble/CollisionFree.lean`,
`Admissible`) requires `alg.colours = 0` of every admissible algorithm when the variant gives no
help (`help := .none`), so the witness of a result row with no team bound (`Bound.finite`) is
an algorithm with `0` colours; its admitted instance and its correctness carry over.  The lower
half `0 ≤ colours` is trivial.

| Source | Lean name | Status |
|---|---|---|
| (helper, no survey row) model fact: no help forces `0` colours | `ColourZero.colourComplexity_zero_of_claimT` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ColourZero

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree

/-- **From a result row to the colour-optimality row**: the witness of a claim with no team
bound (`Bound.finite`) has `0` colours when the variant gives no help; its admitted instance
and its correctness carry over. -/
theorem colourComplexity_zero_of_claimT (axes : CFAxes) (goal : CFGoal)
    (hhelp : axes.help = .none) {c b t : Bound (assemble axes goal).World}
    (h : ClaimT (assemble axes goal) Bound.finite c b t) :
    ColourComplexityIs (assemble axes goal) 0 := by
  obtain ⟨alg, C, ⟨w, hw⟩, _, _, _, hs⟩ := h
  refine ⟨⟨alg, (alg.2.2 hhelp).le, ⟨w, hw.1⟩, fun w hw' => ?_⟩, fun _ _ => Nat.zero_le _⟩
  exact hs w ((MobilityMatters.Formalization.Covers_finite _ C alg w).2 hw')

end MobilityMatters.Survey.CollisionFreeExploration.ColourZero
