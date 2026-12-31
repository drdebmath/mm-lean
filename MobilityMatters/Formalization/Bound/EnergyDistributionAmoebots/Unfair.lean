module

public import MobilityMatters.Survey.EnergyDistributionAmoebots.Models.Assumptions.Unfair
public import MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharingModel

@[expose] public section

/-!
# The rows of the variant `unfair` of the family `energy-distribution-amoebots`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.energy_distribution_amoebots

open MobilityMatters.Formalization
open MobilityMatters.Survey.EnergyDistributionAmoebots.Models

/-- `obligation_Daymude2021Energy_unfair_0` at the reviewed model `MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.model_energySharing`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Daymude2021Energy_unfair_0_at_model : Prop :=
  obligation_Daymude2021Energy_unfair_0 (M := MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.model_energySharing) (hassumptions := MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.model_energySharing_assumptions)
    (ι := {p : ℝ × ℝ // 0 < p.2 ∧ p.2 ≤ p.1})
    (instances := MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.InClass)

theorem obligation_Daymude2021Energy_unfair_0_at_model_iff : obligation_Daymude2021Energy_unfair_0_at_model ↔
    obligation_Daymude2021Energy_unfair_0 (M := MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.model_energySharing) (hassumptions := MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.model_energySharing_assumptions)
    (ι := {p : ℝ × ℝ // 0 < p.2 ∧ p.2 ≤ p.1})
    (instances := MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.InClass) :=
  Iff.rfl

/-- The class of instances of `obligation_Daymude2021Energy_unfair_0_at_model` has a member that `MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.model_energySharing` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Daymude2021Energy_unfair_0_at_model_inhabited : Prop :=
  ∃ i : {p : ℝ × ℝ // 0 < p.2 ∧ p.2 ≤ p.1}, ∃ alg : MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.model_energySharing.Algo, ∃ w : MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.model_energySharing.World, MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.model_energySharing.admits alg w ∧ (MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing.InClass) i w

/-- `obligation_Weber2023Energy_unfair_1` at the variant's model `model_unfair`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Weber2023Energy_unfair_1_at_model : Prop :=
  obligation_Weber2023Energy_unfair_1 (M := model_unfair) (hassumptions := model_unfair_assumptions)

theorem obligation_Weber2023Energy_unfair_1_at_model_iff : obligation_Weber2023Energy_unfair_1_at_model ↔
    obligation_Weber2023Energy_unfair_1 (M := model_unfair) (hassumptions := model_unfair_assumptions) :=
  Iff.rfl

end Claims.energy_distribution_amoebots
