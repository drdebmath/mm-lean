module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape

@[expose] public section

/-!
# Programmable matter: shape `any`

| Source | Lean declaration | Status |
|---|---|---|
| [Navarra2025Scattering], §4.1.2, p. 6 | `meaning` | DEFINED |
| Implication from a connected initial placement | `ofConnected` | PROVED |
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Any

open MobilityMatters.Assemble.Matter

/-- No shape condition on the initial placement. -/
def meaning : Shape.Meaning where
  holds _ := True

theorem ofConnected : meaning.OfConnected := fun _ _ => trivial

end MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Any
