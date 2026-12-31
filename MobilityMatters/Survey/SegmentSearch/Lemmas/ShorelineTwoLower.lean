module

public import MobilityMatters.Assemble.SegmentSearch.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# The two-robot shoreline lower bound at a known distance, as a named statement (task #6824)

[Kranakis2026Segment] Theorem 2.4 (p. 6) is cited there, without proof, from [Dobrev2020Shoreline]
Theorem 3 (p. 89): two robots of speed one that search from `O` for a line at known distance `d`
have a direction `u` whose line `⟪u, x⟫ = d` neither robot touches before time
`(1 + √3 + π/6) d` (up to `ε`). A line that is never touched counts as touched at time `+∞`.
The statement concerns lines and single robots only, not segments between robots.

| Source | Lean name | Status |
|---|---|---|
| [Kranakis2026Segment] Thm 2.4 (p. 6) = [Dobrev2020Shoreline] Thm 3 (p. 89), lower bound | `ShorelineTwoLower` | STATED ONLY (a named hypothesis, used by `Rows/TwoUnknownLower.lean`) |
-/

namespace MobilityMatters.Assemble.SegmentSearch
open scoped RealInnerProductSpace

/-- STATED ONLY. [Kranakis2026Segment] Theorem 2.4 (p. 6), cited there from [Dobrev2020Shoreline]
Theorem 3 (p. 89): for every pair of paths and every `ε > 0` some line at distance `d` from the
origin is touched by neither robot before time `(1 + √3 + π/6 - ε) d`. -/
def ShorelineTwoLower : Prop :=
  ∀ d : ℝ, 0 < d → ∀ a b : Traj, ∀ ε : ℝ, 0 < ε → ∃ u : P, ‖u‖ = 1 ∧
    ∀ t : ℝ, 0 ≤ t → (⟪u, a.pos t⟫ = d ∨ ⟪u, b.pos t⟫ = d) →
      1 + Real.sqrt 3 + Real.pi / 6 - ε ≤ t / d

end MobilityMatters.Assemble.SegmentSearch
