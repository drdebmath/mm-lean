module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Survey.DecidingAgents.Problems

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `base` of the family `deciding-agents`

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

section base
-- Variant "Any number of agents".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, timing = sync. -/
def assumptions_base : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey lower bound [Fraigniaud2017Decidability]** on the measure `time`: at least
\\text{impossible}. Bottleneck: locality.
Preconditions: the problem `path` ([Fraigniaud2017Decidability], p.4: "even `path = {(G, S, Id,
ε) : G is a path}` is not in MAD"), which a centralised algorithm decides; inherited from the
single-agent setting (footnote 2, p.4: a lone agent that decides after `t` rounds cannot
distinguish the centre of a consistently labelled path of `2t + 3` nodes from a consistently
labelled cycle). Graphs are simple (p.2, §2.1). No algorithm decides `path` on the simple graphs
of the variant. -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 191, APPROVAL #191 of 18 Nov 2026): stated over the concrete model
-- `model_base`, on the instances whose problem is the concrete one and whose graph is
-- simple; the proposition does not read `M`.  The classes are met
-- (`Survey.DecidingAgents.Problems.met_*_base`).  STATED ONLY.
def obligation_lb_Fraigniaud2017Decidability_base_0 (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  QuestionOnT model_base (fun w : DInstance => w.prob = pathProb ∧ w.c.g.Simple)
    .finite .finite .finite .finite

/-- **Survey optimality**: the measure `memory` of the variant "Any number of agents" is
impossible. "Impossible whatever the memory of the agents": the memory bound is `finite`, the
weakest, and the statement is that of the lower bound (`path`, simple graphs). -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 191, APPROVAL #191 of 18 Nov 2026): stated over the concrete model
-- `model_base`, on the instances whose problem is the concrete one and whose graph is
-- simple; the proposition does not read `M`.  The classes are met
-- (`Survey.DecidingAgents.Problems.met_*_base`).  STATED ONLY.
def obligation_optimal_memory_base (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  QuestionOnT model_base (fun w : DInstance => w.prob = pathProb ∧ w.c.g.Simple)
    .finite .finite .finite .finite

/-- **Survey optimality**: the measure `time` of the variant "Any number of agents" is
impossible. "Some decidable problems cannot be decided, e.g. whether `G` is a path, a tree, or has
a given number of nodes" ([Fraigniaud2017Decidability], p.4): no algorithm decides `path`, none
decides `tree`, none decides `#nodes`, on the simple graphs of the variant. -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 191, APPROVAL #191 of 18 Nov 2026): stated over the concrete model
-- `model_base`, on the instances whose problem is the concrete one and whose graph is
-- simple; the proposition does not read `M`.  The classes are met
-- (`Survey.DecidingAgents.Problems.met_*_base`).  STATED ONLY.
def obligation_optimal_time_base (M : Model) (hassumptions : M.assumptions = assumptions_base) : Prop :=
  QuestionOnT model_base (fun w : DInstance => w.prob = pathProb ∧ w.c.g.Simple)
      .finite .finite .finite .finite ∧
    QuestionOnT model_base (fun w : DInstance => w.prob = treeProb ∧ w.c.g.Simple)
      .finite .finite .finite .finite ∧
    QuestionOnT model_base (fun w : DInstance => w.prob = nodesProb ∧ w.c.g.Simple)
      .finite .finite .finite .finite

-- **Open question of the survey**: What is the least information about the number of agents that lets several agents reconstruct the whole configuration? Posed in [Fraigniaud2017Decidability].
-- Not stated (hub task 191, APPROVAL #191 of 18 Nov 2026).  [Fraigniaud2017Decidability]
-- §5, pp.14-15: "what is the minimal information about the size of the team of agents (if
-- there are many of them) that permits the agents to reconstruct the initial configuration?"
-- "Minimal information" has no measure in the model, so the question is a text record; it
-- was the placeholder `True`.

end base

end deciding_agents

end Claims
