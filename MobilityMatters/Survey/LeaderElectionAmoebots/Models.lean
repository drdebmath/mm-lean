module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.DeterministicChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.RandomizedChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.DeterministicNone
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Silbot
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.SilbotHoles
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.ChiralityNoHoles
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.StationaryChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.StationaryDirection
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Asynchronous
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.ObliviousDirection
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.SequentialStationary
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.RandomizedStationary
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.SelfStabilising
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.DeterministicChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.RandomizedChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.DeterministicNone
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.Silbot
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.SilbotHoles
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.ChiralityNoHoles
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.StationaryChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.StationaryDirection
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.Asynchronous
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.ObliviousDirection
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.SequentialStationary
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.RandomizedStationary
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.SelfStabilising

@[expose] public section


/-!
# The models of the variants of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.leader_election_amoebots.assumptions_<variant>`).

The goal of the family is the particles elect a leader
([Derakhshandeh2015Leader]), scored by the number of **rounds**. The assembler
of the model `MobilityMatters.Assemble.Matter` reads it from
`MobilityMatters/Survey/LeaderElectionAmoebots/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `deterministic-chirality` | `model_deterministic_chirality` |
| `randomized-chirality` | `model_randomized_chirality` |
| `deterministic-none` | `model_deterministic_none` |
| `silbot` | `model_silbot` |
| `silbot-holes` | `model_silbot_holes` |
| `chirality-no-holes` | `model_chirality_no_holes` |
| `stationary-chirality` | `model_stationary_chirality` |
| `stationary-direction` | `model_stationary_direction` |
| `asynchronous` | `model_asynchronous` |
| `oblivious-direction` | `model_oblivious_direction` |
| `sequential-stationary` | `model_sequential_stationary` |
| `randomized-stationary` | `model_randomized_stationary` |
| `self-stabilising` | `model_self_stabilising` |
| `circuits` | **none**: the assembler has no axis `communication`; the assembler has no value `synchronous` for the axis `scheduler` |

The variants with **no** model, and why:

* `circuits`: the assembler has no axis `communication`; the assembler has
no value `synchronous` for the axis `scheduler`.

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
