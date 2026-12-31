module

public import MobilityMatters.Survey.BlackHoleSearch.Models.Common

@[expose] public section

/-!
# Shared model assembly for black-hole search

Survey linkage (audit of hub task 333, 22 Nov 2026): class (b), a supporting file: `ofAxes` is used by `Variants/BlackHoleSearch/AsyncWhiteboards.lean`. It proves no survey row.

The generated family models use the family's own assembler, `Assemble/BlackHole.lean`
(since 4 Nov 2026): the papers' asynchronous whiteboard model, whose goal is that a
surviving agent knows where the black hole is (`Papers.BlackHoleModel.Solved`). This file
keeps that family-level assembly in one place; the variant modules supply the generated
axes and record their assumptions checks.
-/

namespace MobilityMatters.Variants.BlackHoleSearch

open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Formalization
open MobilityMatters.Survey.BlackHoleSearch.Models

/-- Assemble a black-hole-search variant from its generated axes and the
family's shared goal. -/
noncomputable def ofAxes (axes : BlackHoleAxes) : Model :=
  MobilityMatters.Assemble.BlackHole.assemble axes familyGoal

end MobilityMatters.Variants.BlackHoleSearch
