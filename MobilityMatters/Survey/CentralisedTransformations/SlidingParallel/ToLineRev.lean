module

public import MobilityMatters.Survey.CentralisedTransformations.LadderLower
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Pipeline

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: every connected shape into a line in O(n) undoable parallel steps

Hub task #1719 split (part D). [Michail2019Transformation] Theorem 19 (p. 32), shape to line, with every move undoable in the shape after its step; #1719 reverses the run (part A) and places it (parts B, C) to get the line-to-shape direction.

## The argument (hub task #1737)

The run is a schedule `x k t` (cell of module `k` at time `t`) of good steps (`GoodStep`,
SlidingParallel/Schedule.lean, #1751): movers rotate or slide using only modules that stay put in
that step, swept areas disjoint, static modules connected. `pipeline_schedule`
(SlidingParallel/Pipeline.lean, #1752) gives such a schedule from `F` to a placed line in `K n + K`
steps, and `goodStep_valid` (#1751) turns each good step into a valid parallel step whose moves are
undoable.

The theorem states the shape-to-line half of Theorem 19; the proof is **not** the paper's. The first
half of the schedule (`compact_skyline`, #1765: shape to skyline) is our own, not the pipelined
perimeter walk of Theorem 19: it moves modules as holes inside a thick body, an idea from Akitaya et
al., *Sliding Squares in Parallel*, arXiv 2412.05523v2. The second half (`skyline_drain`, #1764:
skyline to line) generalises the pipelining of [Michail2019Transformation] Proposition 14 (p. 32)
from the ladder to skylines. That every move is undoable is an addition of ours, needed to reverse
the run (#1719).

| Source | Lean name | Status |
|---|---|---|
| [Michail2019Transformation] Thm 19 p. 32 (shape to placed line, `O(n)` valid parallel steps), with undoable moves added; own schedule, not the paper's perimeter walk | `toLine_reversible` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- **[Michail2019Transformation] Theorem 19 (p. 32), with undoable steps**: every connected finite
shape of `n` modules becomes a placed line of `n` modules within `K n + K` valid parallel steps of
rotations and slidings, and every move of every step can be undone in the shape after the step
(its pivot or sliding line did not move in that step). -/
theorem toLine_reversible : ∃ K : ℕ, ∀ F : Set Cell, ConnectedShape F → F.Finite →
    ∃ (c : ℕ → Set Cell) (P : ℕ → Finset Cell) (f : ℕ → Cell → Cell) (T : ℕ),
      c 0 = F ∧ Placed (LadderLower.line F.ncard) (c T) ∧ T ≤ K * F.ncard + K ∧
      ∀ t < T, ValidParallelStep Problems.RotationOrSlidingMove (c t) (c (t + 1)) (P t) (f t) ∧
        ∀ p ∈ P t, Problems.RotationOrSlidingMove (c (t + 1)) (f t p) p := by
  obtain ⟨K, hK⟩ := pipeline_schedule
  refine ⟨K, fun F hF hfin => ?_⟩
  obtain ⟨x, T, h0, hT, hle, hg⟩ := hK F hF hfin
  have h' : ∀ t, ∃ (P : Finset Cell) (f : Cell → Cell), t < T →
      ValidParallelStep Problems.RotationOrSlidingMove (shapeAt F.ncard x t)
        (shapeAt F.ncard x (t + 1)) P f ∧
      ∀ p ∈ P, Problems.RotationOrSlidingMove (shapeAt F.ncard x (t + 1)) (f p) p := by
    intro t
    by_cases ht : t < T
    · obtain ⟨P, f, h⟩ := goodStep_valid (hg t ht)
      exact ⟨P, f, fun _ => h⟩
    · exact ⟨∅, id, fun h => absurd h ht⟩
  choose P f hPf using h'
  exact ⟨shapeAt F.ncard x, P, f, T, h0, hT, hle, fun t ht => hPf t ht⟩

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
