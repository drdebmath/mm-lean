module

public import MobilityMatters.Assemble.DecidingAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.DecidingAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `known_team` of the family `deciding-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.DecidingAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents

/-- The **axes** of the variant "Two or more agents that know their number" of
the family `deciding-agents`, as the survey records them:
`communication = local`, `direction = undirected`, `dynamics = static`,
`ids = unique`, `team = known`, `timing = sync`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_known_team : DecideAxes where
  certificate := .none
  communication := .local_
  direction := .undirected
  dynamics := .static
  ids := .unique
  knowledge := .none
  nodeMemory := .none
  team := .known
  timing := .sync

/-- The **model** of the variant "Two or more agents that know their number"
of the family `deciding-agents`: every agent decides; on a yes-instance all
say yes, on a no-instance some agent says no, for every assignment of
identifiers ([Fraigniaud2017Decidability]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Fraigniaud2017Decidability] (pp. 2-4) and their Lean
reading** (hub task 191, 18 Nov 2026).

Graph: simple connected port-labelled graph -> `PGraph.Valid` ∧ `Connected`.
`PGraph.Simple` is in `InstanceOk` after the engine change D1; until then it
is in the class of each restated row (`Survey/DecidingAgents/Problems.lean`).

Agents: multiset of start positions -> `start : Fin k → Fin n`, not injective;
distinct positive identifiers -> injective `ids : Fin k → ℕ`, chosen by the
adversary; unlimited memory -> states `ℕ`; meeting agents exchange all
information -> the view holds the multiset of the co-located agents' states.

Problems: Π Turing-decidable and closed under port-preserving automorphisms ->
every isomorphism-invariant predicate of (G, S, w): identifiers are not read,
narrower than the paper's Δ (D3), and computability is not required.

Rounds: synchronous rounds, an agent stays or traverses one edge; decisions
are final.

Team: base k ≥ 1 unknown; single k = 1; known-team k ≥ 2 known. -/
noncomputable def model_known_team : Model :=
  assemble axes_known_team familyGoal

/-- The team belongs to the instance (the assembler reads it there). -/
theorem model_known_team_teamAt (u : model_known_team.Algo) (w : model_known_team.World) :
    model_known_team.teamAt u w = model_known_team.team w := rfl

end MobilityMatters.Survey.DecidingAgents.Models
