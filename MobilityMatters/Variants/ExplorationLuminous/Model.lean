module

public import MobilityMatters.Survey.ExplorationLuminous.Models.RingFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingFsyncPerpetual

@[expose] public section

/-!
# Shared model references for luminous exploration

The model assembler and the generated assumptions are defined in
`Survey.ExplorationLuminous.Models`. This module re-exports the ring variants used by the paper
formalizations so their variant modules share the exact survey model definitions.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(b) a supporting file**. It re-exports the generated models
`ringFsyncPerpetual`, `ringFsyncStop` and proves that their assumptions are the survey records
(`Claims.exploration_luminous.assumptions_ring_fsync_perpetual`, `..._ring_fsync_stop`). Its user is
`Variants/ExplorationLuminous/RingFsyncPerpetual.lean` (`assumptions_match_survey`). It proves no
obligation itself; reachable from the root and from that module.
-/

namespace MobilityMatters.Variants.ExplorationLuminous.Model

/-- Survey model for FSYNC perpetual exploration on a ring with `φ = 1`. -/
noncomputable abbrev ringFsyncPerpetual :=
  MobilityMatters.Survey.ExplorationLuminous.Models.model_ring_fsync_perpetual

/-- Survey model for FSYNC terminating exploration on a ring with `φ = 1`. -/
noncomputable abbrev ringFsyncStop :=
  MobilityMatters.Survey.ExplorationLuminous.Models.model_ring_fsync_stop

theorem ringFsyncPerpetual_assumptions_are_survey_record :
    ringFsyncPerpetual.assumptions =
      Claims.exploration_luminous.assumptions_ring_fsync_perpetual :=
  MobilityMatters.Survey.ExplorationLuminous.Models.model_ring_fsync_perpetual_assumptions

theorem ringFsyncStop_assumptions_are_survey_record :
    ringFsyncStop.assumptions =
      Claims.exploration_luminous.assumptions_ring_fsync_stop :=
  MobilityMatters.Survey.ExplorationLuminous.Models.model_ring_fsync_stop_assumptions

end MobilityMatters.Variants.ExplorationLuminous.Model
