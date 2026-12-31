module

public import MobilityMatters.Assemble.DecidingAgents
public import MobilityMatters.Formalization.Claims.DecidingAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.DecidingAgents.Models.Common
public import MobilityMatters.Survey.DecidingAgents.Models.Base
public import MobilityMatters.Survey.DecidingAgents.Models.KnownTeam
public import MobilityMatters.Survey.DecidingAgents.Models.Single
public import MobilityMatters.Survey.DecidingAgents.Models.SingleSize
public import MobilityMatters.Survey.DecidingAgents.Models.SingleMap
public import MobilityMatters.Survey.DecidingAgents.Models.Assumptions.Base
public import MobilityMatters.Survey.DecidingAgents.Models.Assumptions.KnownTeam
public import MobilityMatters.Survey.DecidingAgents.Models.Assumptions.Single
public import MobilityMatters.Survey.DecidingAgents.Models.Assumptions.SingleSize
public import MobilityMatters.Survey.DecidingAgents.Models.Assumptions.SingleMap

@[expose] public section


/-!
# The models of the variants of the family `deciding-agents`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.deciding_agents.assumptions_<variant>`).

The goal of the family is every agent decides; on a yes-instance all say yes,
on a no-instance some agent says no, for every assignment of identifiers
([Fraigniaud2017Decidability]). The assembler of the model
`MobilityMatters.Assemble.DecidingAgents` reads it from
`MobilityMatters/Assemble/DecidingAgents.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `base` | `model_base` |
| `verification` | **none**: the assembler has no value `given` for the axis `certificate`; the model is hand-written (hub tasks 67 and 193): the axes `axes_verification` (`Survey/DecidingAgents/VerificationCert.lean`) with the goal `MAV` (`Assemble/DecidingAgentsVerify.lean`, [Bampas2018Mobile] Definition 5, p.9), which the claims file of the variant states its rows over |
| `known-team` | `model_known_team` |
| `single` | `model_single` |
| `single-size` | `model_single_size` |
| `single-map` | `model_single_map` |
| `single-whiteboards` | **none**: the assembler has no value `whiteboard` for the axis `node-memory` |

The variants with **no** model, and why:

* `verification`: the assembler has no value `given` for the axis
`certificate`; the model is hand-written (hub tasks 67 and 193): the axes
`axes_verification` (`Survey/DecidingAgents/VerificationCert.lean`) with the
goal `MAV` (`Assemble/DecidingAgentsVerify.lean`, [Bampas2018Mobile]
Definition 5, p.9), which the claims file of the variant states its rows
over.
  The assumptions of [Bampas2018Mobile] and their Lean reading (CONTRACT
  #193, accepted in the ruling of 18 Nov 2026): simple connected
  port-labelled graphs (p.6) -> `VerifyWF` = Valid ∧ Simple ∧ Connected;
  distinct IDs chosen after the certificate -> ∀ injective ids inside ∃ y; 0
  < k, starts a list -> 1 ≤ k, start not injective; deterministic TM ->
  `Program` with states ℕ (a superset); ↦ yes / ↦ n̂o (p.8) -> `AllAccept` /
  `SomeReject`; Def. 3 automorphism-closed problems -> isomorphism-invariant
  predicates of (G, s, x), no ids (as in the paper), computability not
  required.
  F1: closure under port-preserving isomorphisms between different node
  namings is stronger than the automorphism closure of Def. 3 (p.9), so the
  Lean problems are a sub-class of the paper's; an impossibility witnessed
  inside the sub-class is still the paper's (`teamsize` is
  isomorphism-invariant). F2: Turing decidability is not required of a
  problem, so membership in Δ01 is not expressible (report-only).
* `single-whiteboards`: the assembler has no value `whiteboard` for the axis
`node-memory`.

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.DecidingAgents.Models

end MobilityMatters.Survey.DecidingAgents.Models
