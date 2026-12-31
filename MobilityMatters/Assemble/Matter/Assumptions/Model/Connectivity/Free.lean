module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity

@[expose] public section

/-!
# Programmable matter: connectivity `free`

| Source | Lean declaration | Status |
|---|---|---|
| [Navarra2025Scattering], Def. 4, p. 2 and §4.1.2, p. 6 | `meaning` | DEFINED |
| Implication from continuous connectivity | `ofStays` | PROVED |
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Free

open MobilityMatters.Assemble.Matter

/-- No connectivity condition on the run. -/
def meaning : Connectivity.Meaning where
  holds _ _ := True

theorem ofStays : meaning.OfStays := fun _ _ _ => trivial

end MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Free
