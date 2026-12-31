module

public import MobilityMatters.Survey.Separation.Opaque.Stages

@[expose] public section

/-!
# `StageProps revStep c` is false once one of its fields is

Hub task #6915.  Three files refute `Stages.StageProps revStep c` for every
`c`, each from a different field: `KeepsDistinct` in `Opaque/KeepsDistinct.lean`,
`Lemma5` in `Opaque/StageSectors.lean` and `Lemma1` in `Opaque/StageStart.lean`.
The step from a refuted field to the whole structure is the same one-liner, and
it is proved here once, abstractly over the field.  The files keep their own
names as thin applications of it, so every statement and every credit is
unchanged.  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| a field of `StageProps revStep c` is false | `not_stageProps_of_field` | PROVED |
-/

namespace MobilityMatters.Survey.Separation.Shared

open MobilityMatters.Survey.Separation.Opaque.Stages

/-- If a field of `StageProps revStep c` is false, the whole structure is false:
`hfield` extracts the field from any putative `StageProps`, and `hnot` refutes it. -/
theorem not_stageProps_of_field {c : ℕ} {P : Prop}
    (hfield : ∀ _h : StageProps revStep c, P) (hnot : ¬ P) : ¬ StageProps revStep c :=
  fun h => hnot (hfield h)

end MobilityMatters.Survey.Separation.Shared
