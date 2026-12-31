module

public import MobilityMatters.Survey.DecidingAgents.Problems
public import MobilityMatters.Formalization.Claims.DecidingAgents.Single

@[expose] public section

/-!
# Statement preview: the impossibility rows of `deciding-agents/single` (task #191, step 2,
18 Nov 2026)

NOT GENERATED. Since step 2b (coordinator, 18 Nov 2026) `scripts/formalize.py` emits the restated
rows (table `CONCRETE_QUESTION_ON`) into `Formalization/Claims/DecidingAgents/Single.lean`, namespace
`Claims.deciding_agents`, exactly as previewed here in step 2 (APPROVAL #191 of 18 Nov 2026: Q1
the classes carry `w.c.g.Simple`; Q2 `QuestionOnT` over the concrete model, as #67; Q3 optimal
time is the conjunction over `path`, `tree` and `#nodes`). The duplicate definitions of the
preview were deleted then, so the generated file is the one source. This file keeps the table
below and the non-vacuity of the restated classes. No impossibility is proved (brief item 3;
status STATED ONLY).

| entry | source | Lean | status |
|---|---|---|---|
| lower bound 0 (time: impossible) | [Fraigniaud2017Decidability] p.4 and footnote 2 (`path ∉ MAD`) | `obligation_lb_Fraigniaud2017Decidability_single_0` | STATED ONLY |
| optimality, memory (impossible) | same | `obligation_optimal_memory_single` | STATED ONLY |
| optimality, time (impossible) | p.4: "neither `#nodes` nor `tree` belongs to MAD (even `path` ...)" | `obligation_optimal_time_single` | STATED ONLY |
| open 0 (combinatorial characterisation of MAD1) | p.15, §5 | `open_single_deciding_agents_0` | NOT STATED (text record; the oracle classes `MAD1^quotient`, `MAD1^#nodes` belong to the variants of #192) |
| open 1 (decidability of membership in MAD1) | p.15, §5 | `open_single_deciding_agents_1` | NOT STATED (a `Problem` carries no Turing machine: engine finding D3) |

The variant admits exactly one agent (`Team.ok .single`, `k = 1`). The classes are inhabited and
met (`Problems.met_path_single`, `met_tree_single`, `met_nodes_single`), so the rows are not vacuous.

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

/-- The classes of the restated rows of `single` are met (non-vacuity). -/
theorem restated_single_met :
    QuestionOnT.Met model_single (fun w : DInstance => w.prob = pathProb ∧ w.c.g.Simple) .finite ∧
      QuestionOnT.Met model_single (fun w : DInstance => w.prob = treeProb ∧ w.c.g.Simple)
        .finite ∧
      QuestionOnT.Met model_single (fun w : DInstance => w.prob = nodesProb ∧ w.c.g.Simple)
        .finite :=
  ⟨met_path_single, met_tree_single, met_nodes_single⟩

end deciding_agents

end Previews
