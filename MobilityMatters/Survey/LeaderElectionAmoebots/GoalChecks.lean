module

public import MobilityMatters.Survey.LeaderElectionAmoebots.Goal
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.Asynchronous
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.ChiralityNoHoles
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.DeterministicChirality
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.DeterministicNone
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.ObliviousDirection
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.RandomizedChirality
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.SelfStabilising
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.SequentialStationary
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.Silbot
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.SilbotHoles
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.StationaryChirality
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.StationaryDirection

@[expose] public section

/-!
# The claims-reading checks of `Goal.lean`

Moved on 13 Nov 2026 from `MobilityMatters/Survey/LeaderElectionAmoebots/Goal.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `Goal.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots

open Classical
open MobilityMatters.Common (System Algorithm Execution)
open MobilityMatters.Goals
open MobilityMatters.Specs
open MobilityMatters.Formalization (Assumptions)
variable {ι : Type*}

/-- The assumptions the survey records for a variant of the family, read off the
generated `Claims.leader_election_amoebots`. -/
def Variant.assumptions : Variant → Assumptions
  | .deterministicChirality =>
      Claims.leader_election_amoebots.assumptions_deterministic_chirality
  | .randomizedChirality =>
      Claims.leader_election_amoebots.assumptions_randomized_chirality
  | .deterministicNone =>
      Claims.leader_election_amoebots.assumptions_deterministic_none
  | .silbot => Claims.leader_election_amoebots.assumptions_silbot
  | .silbotHoles => Claims.leader_election_amoebots.assumptions_silbot_holes
  | .chiralityNoHoles => Claims.leader_election_amoebots.assumptions_chirality_no_holes
  | .stationaryChirality => Claims.leader_election_amoebots.assumptions_stationary_chirality
  | .stationaryDirection => Claims.leader_election_amoebots.assumptions_stationary_direction
  | .asynchronous => Claims.leader_election_amoebots.assumptions_asynchronous
  | .obliviousDirection => Claims.leader_election_amoebots.assumptions_oblivious_direction
  | .sequentialStationary => Claims.leader_election_amoebots.assumptions_sequential_stationary
  | .selfStabilising => Claims.leader_election_amoebots.assumptions_self_stabilising

/-- The **standard values** of the family: the assumptions the survey records for the
standard variant `deterministic-chirality` -- `connectivity = may-disconnect`,
`memory = constant`, `movement = moving`, `orientation = chirality`,
`scheduler = strong` -- together with the defaults of the two axes that this variant
does not record. -/
def standardAssumptions : Assumptions :=
  Claims.leader_election_amoebots.assumptions_deterministic_chirality ++ defaults

/-- The standard values of the family are the ones the survey records for the standard
variant, together with the defaults of the axes it does not record. -/
theorem standardAssumptions_eq :
    standardAssumptions =
      [("connectivity", "may-disconnect"), ("memory", "constant"), ("movement", "moving"),
        ("orientation", "chirality"), ("scheduler", "strong"),
        ("algorithm", "deterministic"), ("shape", "holes")] := rfl

/-- The **standard assumptions** of the family contain the assumptions the survey
records for the standard variant `deterministic-chirality`. -/
theorem standardAssumptions_agrees :
    ∀ p ∈ Claims.leader_election_amoebots.assumptions_deterministic_chirality,
      p ∈ standardAssumptions := by
  intro p hp
  simp only [Claims.leader_election_amoebots.assumptions_deterministic_chirality,
    List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [standardAssumptions, defaults,
      Claims.leader_election_amoebots.assumptions_deterministic_chirality]

/-- The assumptions the survey records for the twelve variants of the family. -/
def variantAssumptions : List Assumptions :=
  [Variant.deterministicChirality.assumptions, Variant.randomizedChirality.assumptions,
    Variant.deterministicNone.assumptions, Variant.silbot.assumptions,
    Variant.silbotHoles.assumptions, Variant.chiralityNoHoles.assumptions,
    Variant.stationaryChirality.assumptions, Variant.stationaryDirection.assumptions,
    Variant.asynchronous.assumptions, Variant.obliviousDirection.assumptions,
    Variant.sequentialStationary.assumptions, Variant.selfStabilising.assumptions]

/-- The assumptions of the family are the ones the survey records, that is, the ones
of the generated file `Claims.leader_election_amoebots`. -/
theorem variantAssumptions_agree :
    variantAssumptions =
      [Claims.leader_election_amoebots.assumptions_deterministic_chirality,
        Claims.leader_election_amoebots.assumptions_randomized_chirality,
        Claims.leader_election_amoebots.assumptions_deterministic_none,
        Claims.leader_election_amoebots.assumptions_silbot,
        Claims.leader_election_amoebots.assumptions_silbot_holes,
        Claims.leader_election_amoebots.assumptions_chirality_no_holes,
        Claims.leader_election_amoebots.assumptions_stationary_chirality,
        Claims.leader_election_amoebots.assumptions_stationary_direction,
        Claims.leader_election_amoebots.assumptions_asynchronous,
        Claims.leader_election_amoebots.assumptions_oblivious_direction,
        Claims.leader_election_amoebots.assumptions_sequential_stationary,
        Claims.leader_election_amoebots.assumptions_self_stabilising] := by
  rfl

end MobilityMatters.Survey.LeaderElectionAmoebots
