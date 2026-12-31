module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoSeed
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoDock
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoStart
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoRest
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoCorner
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoJoin
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoTour

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: the assembly

Hub task #7141. **Our own schedule, not the printed one** of [Michail2019Transformation] Theorem 19
(p. 32). The idea of moving modules as holes inside a thick body is that of Akitaya, Fekete, Kramer,
Molaei, Rieck, Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2.

This file only puts proved obligations together. The birth of the first three thick blocks (`BirthStmt`)
holds without hypotheses. The statement of hub task #1765 (`CompactSkyline`: every finite connected shape
reaches a skyline in `O(n)` good steps) follows from the four obligations of TwoPlan.lean that this file
keeps as hypotheses; each of the four is now proved in its own file (table below).

## Status

| source | Lean name | status |
|---|---|---|
| obligation B of #7018 (own) | `birthStmt` : `BirthStmt` | PROVED (from `pushStmt`, `soakStmt`, `seedStmt`, `walkStmt`, `dockStmt`) |
| statement of hub task #1765, for [Michail2019Transformation] Thm 19 p. 32 | `compactSkyline_of_four` | PROVED (CONDITIONAL: `FlowStmt`, `EventStmt`, `GrowStmt`, `EndStmt`, each proved in its file below); the unconditional `compact_skyline` follows, #1765 (Compact.lean has `sorry`) |

The four hypotheses of `compactSkyline_of_four`; none is proved in this file, each is proved in its own file:

| hypothesis | what it says | hub task | proved in |
|---|---|---|---|
| **M** `FlowStmt` | the macro round of the holes costs `O(1)` | #7137 | `flowStmt`, TwoFlow.lean |
| **V** `EventStmt` | the head enters a half emptied leaf | #7138 | `eventStmt`, TwoEvent.lean |
| **G** `GrowStmt` | one more piece dies while the body is small | #7139 | `growStmt`, TwoGrow.lean |
| **E** `EndStmt` | from a state without living cells to a chain | #7140 | `endStmt`, TwoEnd.lean |

`CompactSkyline` itself is not proved unconditionally here: with these four proved it follows from
`compactSkyline_of_four`, and the unconditional `compact_skyline` follows, #1765 (Compact.lean has `sorry`).
No row of the survey is booked.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan

/-- **B** (birth): every large connected shape reaches a start of the rule in `O(n)` steps. -/
theorem birthStmt : BirthStmt :=
  Birth.birthStmt_of_two Birth.walkStmt Birth.dockStmt

/-- The statement of hub task #1765 (every finite connected shape reaches a skyline in `O(n)` good steps)
from the four obligations of the plan (each proved in its file): the macro round (`FlowStmt`), the half
emptied leaf (`EventStmt`), the growth of the body (`GrowStmt`) and the end (`EndStmt`). -/
theorem compactSkyline_of_four (hF : FlowStmt) (hV : EventStmt) (hG : GrowStmt) (hE : EndStmt) :
    CompactSkyline :=
  compactSkyline_of_plan birthStmt smallStmt finishStmt startStmt restStmt cornerStmt hF joinStmt hV hG
    tourStmt hE

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan
