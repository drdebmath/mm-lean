module

public import MobilityMatters.Survey.CentralisedTransformations.LadderLower
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.ToLineRev

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: every connected shape into a line in O(n) parallel steps

Hub task #150 split (part A).  [Michail2019Transformation] Theorem 19 (p. 32): any connected
shape of `n` modules is transformed into any other of the same order by rotations and slidings,
connectivity preserved, in `O(n)` parallel time.  The steps are the engine's valid parallel steps
(`Assemble.Matter.Centralised.Parallel.ValidParallelStep`: allowed moves read in the shape before
the step, distinct movers and empty destinations, pairwise disjoint swept areas (§2 fn. 1 p. 6),
connected shape after the step (§5.1 p. 32)); the line is `LadderLower.line`, reached **placed**
(`Placed`: a quarter turn and a translation), as the model's goal reads it.

## The argument (hub task #1718)

`toLine` is the statement of `toLine_reversible` (ToLineRev.lean, hub task #1737) without its
last conjunct (every move undoable in the shape after its step): the same run, the same constant.
The statement is the shape-to-line half of Theorem 19; the proof is **not** the paper's pipelined
perimeter walk. As ToLineRev.lean explains, the run first turns the shape into a skyline by a
schedule of our own (`compact_skyline`, #1765: modules move as holes inside a thick body, an idea
from Akitaya et al., *Sliding Squares in Parallel*, arXiv 2412.05523v2), then drains the skyline
into the line (`skyline_drain`, #1764), which generalises the pipelining of Proposition 14 (p. 32).

## Table

| Source | Lean name | Status |
|---|---|---|
| [Michail2019Transformation] Thm 19 p. 32 (shape to placed line, `O(n)` valid parallel steps); own schedule, not the paper's perimeter walk | `toLine` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- **[Michail2019Transformation] Theorem 19 (p. 32), shape to line**: a connected finite shape
`S` of `n` modules becomes a line of `n` modules, placed anywhere, within `K n + K` valid parallel
steps of rotations and slidings, for one constant `K`. -/
theorem toLine : ∃ K : ℕ, ∀ S : Set Cell, ConnectedShape S → S.Finite →
    ∃ (c : ℕ → Set Cell) (P : ℕ → Finset Cell) (f : ℕ → Cell → Cell) (T : ℕ),
      c 0 = S ∧ Placed (LadderLower.line S.ncard) (c T) ∧ T ≤ K * S.ncard + K ∧
      ∀ t < T, ValidParallelStep Problems.RotationOrSlidingMove (c t) (c (t + 1)) (P t) (f t) := by
  obtain ⟨K, hK⟩ := toLine_reversible
  refine ⟨K, fun S hS hfin => ?_⟩
  obtain ⟨c, P, f, T, h0, hT, hle, hstep⟩ := hK S hS hfin
  exact ⟨c, P, f, T, h0, hT, hle, fun t ht => (hstep t ht).1⟩

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
