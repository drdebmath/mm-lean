module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Strategy
public import MobilityMatters.Survey.TreasureHunt.Labelled.Bridge

@[expose] public section

/-!
# Treasure hunt with labelled nodes: the outstanding rows of the variant `labelled` (hub task 913)

The row `obligation_Bouchard2023Almost_labelled_0` ([Bouchard2023Almost], Theorem 5.1, PDF p.28:
one agent, treasure at distance at most `d`, `1 < d ≤ r`, cost `O(e(d) log d)`), at its bound
model `model_labelled_firstHit_ballEdgesLog` (`Formalization/Bound/TreasureHunt/Labelled.lean`):
the first-hit sibling of `model_labelled`, a declared stopgap until engine task #1364 (hub task
320), so the row is booked as stated over the sibling. The class is `2 ≤ srcRadius w`; the cost
is read in rounds with `d = max 2 (dist s treasure)`.

The proof is assembled from two modules: `Labelled/Strategy.lean` (the hunter as a walk strategy
and Theorem 5.1 for the walk, `exists_good`) and `Labelled/Bridge.lean` (a good strategy run by
one agent of the engine gives the row, `row_of_good`; the class is inhabited, `row_inhabited`).
Both modules are proved (hub tasks 1867, 1868, accepted with their trees), so the theorems below
are complete.

| source | Lean | status |
|---|---|---|
| [Bouchard2023Almost] Theorem 5.1 (PDF p.28) | `obligation_Bouchard2023Almost_labelled_0_at_model_proved` | PROVED at the bound model (the first-hit sibling `model_labelled_firstHit_ballEdgesLog`, interim until #1364) |
| the class `2 ≤ srcRadius w` is inhabited | `obligation_Bouchard2023Almost_labelled_0_at_model_inhabited_proved` | PROVED |
| survey optimality of `memory` (`obligation_optimal_memory_labelled`) | none | NOT STATED (hub task 320: help-only tightness, withdrawn) |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledRemaining

open MobilityMatters.Survey.TreasureHunt.LabelledStrategy
open MobilityMatters.Survey.TreasureHunt.LabelledBridge

/-- **[Bouchard2023Almost], Theorem 5.1**, the row at its bound model. -/
theorem obligation_Bouchard2023Almost_labelled_0_at_model_proved :
    Claims.treasure_hunt.obligation_Bouchard2023Almost_labelled_0_at_model := by
  obtain ⟨S, C, h⟩ := exists_good
  exact row_of_good S C h

/-- The class of the row has a member the model admits for some program. -/
theorem obligation_Bouchard2023Almost_labelled_0_at_model_inhabited_proved :
    Claims.treasure_hunt.obligation_Bouchard2023Almost_labelled_0_at_model_inhabited :=
  row_inhabited

end MobilityMatters.Survey.TreasureHunt.LabelledRemaining
