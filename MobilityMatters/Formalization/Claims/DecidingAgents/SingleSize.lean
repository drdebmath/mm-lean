module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Survey.DecidingAgents.Problems

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `single_size` of the family `deciding-agents`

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

section single_size
-- Variant "One agent that knows $n$".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, knowledge = size, team = single, timing = sync. -/
def assumptions_single_size : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("knowledge", "size"), ("team", "single"), ("timing", "sync")]

/-- **Survey lower bound [Fraigniaud2017Decidability]** on the measure `time`: at least
\\text{impossible}. Bottleneck: symmetry breaking.
Preconditions: the problem whether `G` is a given graph (p.13: `map = {(G, S, Id, H) : G = H}`;
Thm 4.3, p.14: "map ∉ MAD1^#nodes ... there exist non-isomorphic graphs with the same size and
the same quotient", Figure 1 (c), (d)). Graphs are simple (p.2, §2.1). For some valid,
connected, simple `H`, no lone agent that knows `n` decides whether the graph is `H` on the
simple graphs of the variant. -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 192, ruling of 18 Nov 2026, Q2): stated over the concrete model `model_single_size`,
-- for some valid, connected, simple `H`, on the instances whose problem is `isoProb H` and
-- whose graph is simple; the proposition does not read `M`.  The class is met for every
-- such `H` (`Survey.DecidingAgents.Problems.met_iso_single_size`; witness
-- `Previews.deciding_agents.restated_single_size_met`, `H = trianglesG`).  STATED ONLY.
def obligation_lb_Fraigniaud2017Decidability_single_size_0 (M : Model) (hassumptions : M.assumptions = assumptions_single_size) : Prop :=
  ∃ H : PGraph, H.Valid ∧ H.Connected ∧ H.Simple ∧
    QuestionOnT model_single_size (fun w : DInstance => w.prob = isoProb H ∧ w.c.g.Simple)
      .finite .finite .finite .finite

/-- **Survey optimality**: the measure `memory` of the variant "One agent that knows $n$" is
impossible. "Impossible whatever the memory of the agents": the memory bound is `finite`, the
weakest, and the statement is that of the lower bound (`isoProb H`, simple graphs). -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 192, ruling of 18 Nov 2026, Q2): stated over the concrete model `model_single_size`,
-- for some valid, connected, simple `H`, on the instances whose problem is `isoProb H` and
-- whose graph is simple; the proposition does not read `M`.  The class is met for every
-- such `H` (`Survey.DecidingAgents.Problems.met_iso_single_size`; witness
-- `Previews.deciding_agents.restated_single_size_met`, `H = trianglesG`).  STATED ONLY.
def obligation_optimal_memory_single_size (M : Model) (hassumptions : M.assumptions = assumptions_single_size) : Prop :=
  ∃ H : PGraph, H.Valid ∧ H.Connected ∧ H.Simple ∧
    QuestionOnT model_single_size (fun w : DInstance => w.prob = isoProb H ∧ w.c.g.Simple)
      .finite .finite .finite .finite

/-- **Survey optimality**: the measure `time` of the variant "One agent that knows $n$" is
impossible. "Whether `G` is a given graph cannot be decided" [Fraigniaud2017Decidability]:
the statement of the lower bound (`isoProb H`, simple graphs). -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 192, ruling of 18 Nov 2026, Q2): stated over the concrete model `model_single_size`,
-- for some valid, connected, simple `H`, on the instances whose problem is `isoProb H` and
-- whose graph is simple; the proposition does not read `M`.  The class is met for every
-- such `H` (`Survey.DecidingAgents.Problems.met_iso_single_size`; witness
-- `Previews.deciding_agents.restated_single_size_met`, `H = trianglesG`).  STATED ONLY.
def obligation_optimal_time_single_size (M : Model) (hassumptions : M.assumptions = assumptions_single_size) : Prop :=
  ∃ H : PGraph, H.Valid ∧ H.Connected ∧ H.Simple ∧
    QuestionOnT model_single_size (fun w : DInstance => w.prob = isoProb H ∧ w.c.g.Simple)
      .finite .finite .finite .finite

-- **Open question of the survey**: Is it decidable whether a lone agent that knows $n$ can decide a given problem? Posed in [Fraigniaud2017Decidability].
-- Not stated (hub task 192, ruling of 18 Nov 2026).  [Fraigniaud2017Decidability] §5, p.15:
-- "Does there exist a Turing machine which, given ... a Turing machine deciding if an initial
-- configuration is in Π, decides whether Π is in MAD1 (respectively in MAD1^#nodes)".  A
-- `Problem` carries no Turing machine (engine finding D3), so the question is a text record; it
-- was the placeholder `True`.

end single_size

end deciding_agents

end Claims
