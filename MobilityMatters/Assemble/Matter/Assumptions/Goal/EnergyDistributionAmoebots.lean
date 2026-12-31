module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal
public import MobilityMatters.Survey.EnergyDistributionAmoebots.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the family `energy-distribution-amoebots`

The family's task (the branch `.energyDistribution` of the old engine's `MatterTask` and `MatterTaskAt`) and its
input condition (the branch of the old `familyInput`).  `Assemble/Matter/SplitCheck.lean` proves
that they are the old engine's.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.EnergyDistributionAmoebots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis
open MobilityMatters.Assemble.Matter

/-- The goal of the family `energy-distribution-amoebots`: the energy is distributed among the particles ([Daymude2021Energy]). -/
def meaning : Goal.Meaning where
  task p w e := Survey.EnergyDistributionAmoebots.ExecGoal e (↑w.sources) w.cost
      (fun _ s => p.battery s) (fun t i => p.harvest (e.conf t i).2)
  taskAt p w e T := by
    classical
    exact (∀ t ≥ T, ∀ i, i ∈ e.sched t → w.cost ≤ p.battery (e.conf t i).2) ∧
      (∀ t ≥ T, ∀ i, i ∉ (↑w.sources : Set (Fin w.n)) → p.harvest (e.conf t i).2 = 0) ∧
      (∀ t ≥ T, ∑ i, p.battery (e.conf (t + 1) i).2 +
        w.cost * (Finset.univ.filter (fun i => i ∈ e.sched t)).card ≤
        ∑ i, p.battery (e.conf t i).2 + ∑ i, p.harvest (e.conf t i).2) ∧
      ∀ i t, T ≤ t → ∃ t' ≥ t, i ∈ e.sched t'
  input w := True

end MobilityMatters.Assemble.Matter.Assumptions.Goal.EnergyDistributionAmoebots
