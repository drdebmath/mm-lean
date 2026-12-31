module

public import MobilityMatters.Survey.DecidingAgents.Problems
public import MobilityMatters.Formalization.Claims.DecidingAgents.Base

@[expose] public section

/-!
# Statement preview: the impossibility rows of `deciding-agents/base` (task #191, step 2,
18 Nov 2026)

NOT GENERATED. Since step 2b (coordinator, 18 Nov 2026) `scripts/formalize.py` emits the restated
rows (table `CONCRETE_QUESTION_ON`) into `Formalization/Claims/DecidingAgents/Base.lean`, namespace
`Claims.deciding_agents`, exactly as previewed here in step 2 (APPROVAL #191 of 18 Nov 2026: Q1
the classes carry `w.c.g.Simple`; Q2 `QuestionOnT` over the concrete model, as #67; Q3 optimal
time is the conjunction over `path`, `tree` and `#nodes`). The duplicate definitions of the
preview were deleted then, so the generated file is the one source. This file keeps the table
below and the non-vacuity of the restated classes. No impossibility is proved (brief item 3;
status STATED ONLY).

| entry | source | Lean | status |
|---|---|---|---|
| lower bound 0 (time: impossible) | [Fraigniaud2017Decidability] p.4 and footnote 2 (`path ∉ MAD`) | `obligation_lb_Fraigniaud2017Decidability_base_0` | STATED ONLY |
| optimality, memory (impossible) | same | `obligation_optimal_memory_base` | STATED ONLY |
| optimality, time (impossible) | p.4: "neither `#nodes` nor `tree` belongs to MAD (even `path` ...)" | `obligation_optimal_time_base` | STATED ONLY |
| open 0 (least information on the team size) | p.14-15, §5 | `open_base_deciding_agents_0` | NOT STATED (no Lean measure for "minimal information"; text record) |

The variant admits every team `k ≥ 1` (`Team.ok .unknown`), so a configuration with a lone agent is
a configuration of the variant (the survey's precondition "inherited from the single-agent
setting"); the agents do not know `k` (`knowOf`). The classes are inhabited and met
(`Problems.met_path_base`, `met_tree_base`, `met_nodes_base`), so the rows are not vacuous.

Fidelity: programs are arbitrary deterministic functions with unbounded state, a superset of the
paper's Turing machines, so an impossibility over this class is at least as strong as the
paper's. Problems read no identifiers (engine finding D3); `path`, `tree` and `#nodes` do not.
-/

namespace Previews

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models
open MobilityMatters.Survey.DecidingAgents.Problems

namespace deciding_agents

/-- The classes of the restated rows of `base` are met (non-vacuity). -/
theorem restated_base_met :
    QuestionOnT.Met model_base (fun w : DInstance => w.prob = pathProb ∧ w.c.g.Simple) .finite ∧
      QuestionOnT.Met model_base (fun w : DInstance => w.prob = treeProb ∧ w.c.g.Simple)
        .finite ∧
      QuestionOnT.Met model_base (fun w : DInstance => w.prob = nodesProb ∧ w.c.g.Simple)
        .finite :=
  ⟨met_path_base, met_tree_base, met_nodes_base⟩

end deciding_agents

end Previews
