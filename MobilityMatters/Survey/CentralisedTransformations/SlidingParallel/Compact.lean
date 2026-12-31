module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Runs
import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoMain
import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoFlow
import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoEvent
import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoGrow
import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoEnd

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: every connected shape into a skyline

Hub task #1765 (#1752 split, geometric core). Every connected finite shape of `n` modules reaches a
skyline (`Skyline`, Runs.lean) of `n` modules by a good run (`GoodRun`, Runs.lean: good steps,
`GoodStep` of Schedule.lean) of at most `K n + K` steps.

**PROVED by our own schedule** (second design, `CompactDesign.Two.Plan`: `TwoMain`, `TwoFlow`,
`TwoEvent`, `TwoGrow`, `TwoEnd`), using the idea of moving modules as holes inside a thick body
from Akitaya, Fekete, Kramer, Molaei, Rieck, Stock, Wallner, *Sliding Squares in Parallel*,
arXiv 2412.05523v2 — **not** the pipelined perimeter walk of [Michail2019Transformation]
Theorem 19 (p. 32).

| Source | Lean name | Status |
|---|---|---|
| own schedule (idea of holes from Akitaya et al., arXiv 2412.05523v2; not the pipelined perimeter walk of [Michail2019Transformation] Thm 19 p. 32), shape to skyline in `O(n)` good steps | `compact_skyline` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- **Compaction**: a connected finite shape `F` reaches a skyline of `|F|` modules by a good run
of at most `K |F| + K` steps, for one constant `K`. -/
theorem compact_skyline : ∃ K : ℕ, ∀ F : Set Cell, ConnectedShape F → F.Finite →
    ∃ (x : ℕ → ℕ → Cell) (T : ℕ) (G : Set Cell), GoodRun F.ncard x T F G ∧ Skyline G ∧
      T ≤ K * F.ncard + K := by
  exact CompactDesign.Two.Plan.compactSkyline_of_four
    CompactDesign.Two.Plan.flowStmt
    CompactDesign.Two.Plan.eventStmt
    CompactDesign.Two.Plan.growStmt
    CompactDesign.Two.Plan.endStmt

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
