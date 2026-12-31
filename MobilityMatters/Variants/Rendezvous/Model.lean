module

public import MobilityMatters.Papers.RendezvousModel
public import MobilityMatters.Survey.Rendezvous.Models.Labelled
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Labelled

@[expose] public section

/-!
# Shared labelled rendezvous model references

The generated model of each rendezvous variant records its axes. The generated labelled model
`Survey.Rendezvous.Models.model_labelled` passes arbitrary distinct positive labels and wake-up
delays, but its runs are those of the graph-agents engine. Paper results are stated in the
explicit deterministic model `Papers.RendezvousModel`, which includes the agents' labels,
their independent startup times, local ports, entry ports, synchronous moves, and meeting cost.

The aliases here keep variants in this family on the same paper model without copying its
definitions. The survey model remains available for checking that its recorded assumptions are
unchanged; no unproved bridge between the two semantics is asserted.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(b) supporting file**. User: `Variants/Rendezvous/Labelled.lean`. It bears on no
row itself; `labelled_assumptions_are_survey_record` checks the recorded axes of
`rendezvous/labelled` against `Claims.rendezvous.assumptions_labelled`.
-/

namespace MobilityMatters.Variants.Rendezvous.Model

/-- The assembled model with the labelled variant's recorded survey assumptions. -/
noncomputable abbrev labelledSurvey :=
  MobilityMatters.Survey.Rendezvous.Models.model_labelled

/-- A deterministic rendezvous program in the paper's labelled-agent model. -/
abbrev Algorithm (Mem : Type) := MobilityMatters.Papers.RendezvousModel.Algo Mem

/-- An adversarial rendezvous instance in the paper's model. -/
abbrev Instance (V : Type) (D : ℕ) :=
  MobilityMatters.Papers.RendezvousModel.Instance V D

/-- Admissible labelled-agent instances in the paper's model. -/
abbrev Admissible {V : Type} {D : ℕ} (I : Instance V D) :=
  MobilityMatters.Papers.RendezvousModel.Admissible I

theorem labelled_assumptions_are_survey_record :
    labelledSurvey.assumptions = Claims.rendezvous.assumptions_labelled :=
  MobilityMatters.Survey.Rendezvous.Models.model_labelled_assumptions

end MobilityMatters.Variants.Rendezvous.Model
