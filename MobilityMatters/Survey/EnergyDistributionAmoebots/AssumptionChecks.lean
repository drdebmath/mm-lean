module

public import MobilityMatters.Survey.EnergyDistributionAmoebots.Goal
public import MobilityMatters.Formalization.Claims.EnergyDistributionAmoebots.Unfair

@[expose] public section

/-!
# The assumption checks of the family `EnergyDistributionAmoebots`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.EnergyDistributionAmoebots.Goal`
namespace MobilityMatters.Survey.EnergyDistributionAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Schedule
open MobilityMatters.Specs
variable {ι : Type*}

/-- The assumptions this file records for the variant `unfair` are the ones the
survey records, that is, the ones of the generated file
`Claims.energy_distribution_amoebots`. -/
theorem surveyAssumptions_agree :
    surveyAssumptions "unfair" =
      Claims.energy_distribution_amoebots.assumptions_unfair := rfl

end MobilityMatters.Survey.EnergyDistributionAmoebots
