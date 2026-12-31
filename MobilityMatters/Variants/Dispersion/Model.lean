module

public import MobilityMatters.Survey.Dispersion.Proofs
public import MobilityMatters.Survey.Dispersion.Models.Ring

@[expose] public section

/-!
# Shared models for dispersion variants

Survey linkage (audit of hub task 333, 22 Nov 2026): class (b), a supporting file: used by `Variants/Dispersion/Ring.lean` (`rootedRingModel`, `surveyRingModel_assumptions`). It proves no survey row.

The survey model is assembled in `Survey.Dispersion.Models`; this module gives
the variant modules one shared name for it and exposes the faithful paper model
used by the ring lower-bound proofs. The latter is intentionally distinct: it
uses port-labelled cycle graphs and a rooted start, as in the cited lower-bound
arguments. No bridge between the two models is proved here: `surveyRingModel_assumptions`
only says that the generated model records the survey's list of assumptions (an equality of
assumption lists), and `rootedRingModel` is a separate model.
-/

namespace MobilityMatters.Variants.Dispersion

/-- The survey's generated model for the `dispersion/ring` variant. -/
noncomputable abbrev surveyRingModel :=
  MobilityMatters.Survey.Dispersion.Models.model_ring

/-- The generated ring model records exactly the survey's ring assumptions. -/
theorem surveyRingModel_assumptions :
    surveyRingModel.assumptions =
      Claims.dispersion.assumptions_ring :=
  MobilityMatters.Survey.Dispersion.Models.model_ring_assumptions

/-- A port-labelled ring instance in the faithful local-communication model
used for the lower bounds in Augustine and Moses and in Kshemkalyani and Ali. -/
abbrev RingInstance := MobilityMatters.Survey.Dispersion.Proofs.RingInst

/-- The algorithm type and rooted-ring model used by the cited proofs. -/
abbrev RingAlgorithm := MobilityMatters.Survey.Dispersion.Proofs.PaperAlgo

/-- The paper-specific rooted-ring model; `Fam` selects the family of ring
instances being considered. -/
noncomputable abbrev rootedRingModel
    (assumptions : MobilityMatters.Formalization.Assumptions)
    (Fam : RingInstance → Prop) :=
  MobilityMatters.Survey.Dispersion.Proofs.paperRingModel assumptions Fam

end MobilityMatters.Variants.Dispersion
