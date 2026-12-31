module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Survey.DecidingAgents.Problems

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `single_map` of the family `deciding-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/DecidingAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models
open MobilityMatters.Survey.DecidingAgents.Problems

namespace deciding_agents
-- The survey's problem `deciding-agents`: Deciding graph properties by mobile agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section single_map
-- Variant "One agent with a map".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, knowledge = map, team = single, timing = sync. -/
def assumptions_single_map : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("knowledge", "map"), ("team", "single"), ("timing", "sync")]

/-- **Survey result [Fraigniaud2017Decidability]** (role "best"), on the variant "One agent with a
map": time \\text{finite}.  Introductory and current best (Theorem 4.3): with the map the agent
finds its start node up to a port-preserving automorphism and so knows the whole configuration.
Restated on simple graphs (p.2, §2.1): one algorithm decides every problem on every simple
instance of the variant.  The source's claim "MAD1^map = Δ1" (Thm 4.3, p.14) is a source error
in arXiv v1: a lone agent without marks learns only the view of its start (Lemma 3.1, p.7), and
view-equivalent starts need not be related by a port-preserving automorphism (`mapCheckG`;
the six-node prism with self-paired ports, tracker).  The JPDC 2017 version is to be checked. -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 192, ruling of 18 Nov 2026, Q1): stated over the concrete model `model_single_map`
-- on the simple graphs (engine finding D1); the proposition does not read `M`.  The class
-- is met (`Survey.DecidingAgents.Problems.met_simple_single_map`).  Flagged REFUTED
-- (SOURCE ERROR, arXiv v1 Thm 4.3), not REFUTED IN THE MODEL: counterexample `mapCheckG`
-- with `rootChordProblem` (`Survey.DecidingAgents.Proofs.mapCheck_no_uniform_decision`);
-- `¬` of this proposition is not proved yet.  STATED ONLY.
def obligation_Fraigniaud2017Decidability_single_map_0 (M : Model) (hassumptions : M.assumptions = assumptions_single_map) : Prop :=
  ClaimTOn model_single_map (fun w : DInstance => w.c.g.Simple)
    .finite .finite .finite .finite

-- **Survey optimality**: the measure `memory` of the variant "One agent with a map" is unknown.  The agents have unlimited memory; no memory bound is studied.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "One agent with a map" is unknown.  Only finiteness is shown.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end single_map

end deciding_agents

end Claims
