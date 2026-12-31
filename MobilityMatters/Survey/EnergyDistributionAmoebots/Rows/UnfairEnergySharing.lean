module

public import MobilityMatters.Formalization.Bound.EnergyDistributionAmoebots.Unfair
public import MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharingTime

@[expose] public section

/-!
# energy-distribution-amoebots / unfair: the row of [Daymude2021Energy] Theorem 8, bound to the energy layer

The binding of 25 Dec 2026 (generator 2b for hub tasks #7068 and #7088).  Pages are PDF pages of [Daymude2021Energy].

| source | Lean name | status |
|---|---|---|
| Theorem 8 (p. 12), row `obligation_Daymude2021Energy_unfair_0` | `obligation_Daymude2021Energy_unfair_0_at_model_proved` | PROVED, one class of instances for each `(κ, α)` with `0 < α ≤ κ` |
| the classes have admitted instances | `obligation_Daymude2021Energy_unfair_0_at_model_inhabited` | PROVED |

The row lets the algorithm and the constant depend on `(κ, α)`.  The proof uses one algorithm, Energy-Sharing, for all
(`EnergySharing.daymudeTheorem8`); only the constant `2 ⌈κ/α⌉ + 4` depends on them.
-/

namespace MobilityMatters.Survey.EnergyDistributionAmoebots.RowsUnfairEnergySharing

open MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing

/-- **Row `obligation_Daymude2021Energy_unfair_0`**: [Daymude2021Energy] Theorem 8 (p. 12). -/
theorem obligation_Daymude2021Energy_unfair_0_at_model_proved :
    Claims.energy_distribution_amoebots.obligation_Daymude2021Energy_unfair_0_at_model :=
  daymudeTheorem8Indexed

/-- The class of `κ = α = 1` has an admitted instance (every class has one, `indexed_class_inhabited`). -/
theorem obligation_Daymude2021Energy_unfair_0_at_model_inhabited :
    Claims.energy_distribution_amoebots.obligation_Daymude2021Energy_unfair_0_at_model_inhabited :=
  ⟨⟨(1, 1), one_pos, le_rfl⟩, energySharing, indexed_class_inhabited _⟩

end MobilityMatters.Survey.EnergyDistributionAmoebots.RowsUnfairEnergySharing
