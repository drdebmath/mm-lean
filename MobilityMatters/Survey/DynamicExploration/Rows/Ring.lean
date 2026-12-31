module

public import MobilityMatters.Formalization.Bound.DynamicExploration.Ring
public import MobilityMatters.Survey.DynamicExploration.RingLabelled.Das
public import MobilityMatters.Survey.DynamicExploration.RingLabelled.Mandal

@[expose] public section

/-!
# dynamic-exploration / ring: two audited rows at the model (hub task #6077)

Three agents with `k`-bit labels explore a ring of unknown size `m`, in which at most one edge is
missing in each round, and terminate explicitly.

| source | Lean name | status |
|---|---|---|
| [Das2022Landmark] Thm 5 pp. 21-22 and the extensions after it: `k² · 2 ^ (k + ⌈log₂ m⌉ + 4) + 23 m` rounds, `k > 1` | `obligation_Das2022Landmark_ring_2_at_model` | PROVED |
| [Mandal2023Live] Thm IV.8 (arXiv pp. 8-9): `7 m + m · 2 ^ k` rounds | `obligation_Mandal2023Live_ring_1_at_model` | PROVED |

Declared deviations: both rows assert the existence of a protocol for three agents, and the
protocols proved correct here (`RingLabelled/Das.lean`, `RingLabelled/Mandal.lean`) differ from the
algorithms of the papers.  The statements are the generated ones, unchanged.  The other rows of the
variant are not treated in this file.
-/

namespace MobilityMatters.Survey.DynamicExploration.RowsRing

open MobilityMatters.Survey.DynamicExploration

/-- **[Das2022Landmark]** three labelled agents, no crossing detection, over `model_ring`. -/
theorem obligation_Das2022Landmark_ring_2_at_model :
    Claims.dynamic_exploration.obligation_Das2022Landmark_ring_2_at_model :=
  RingLabelled.Das.das_row

/-- **[Mandal2023Live]** Theorem IV.8, three labelled agents, over `model_ring`. -/
theorem obligation_Mandal2023Live_ring_1_at_model :
    Claims.dynamic_exploration.obligation_Mandal2023Live_ring_1_at_model :=
  RingLabelled.Mandal.mandal_row

end MobilityMatters.Survey.DynamicExploration.RowsRing
