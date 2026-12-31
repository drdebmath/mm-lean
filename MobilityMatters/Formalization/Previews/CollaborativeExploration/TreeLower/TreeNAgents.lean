module

public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.TreeNAgents
public import MobilityMatters.Assemble.CollaborativeExplorationTree
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeNAgents

@[expose] public section

/-!
# Statement preview, variant `tree_n_agents`: collaborative exploration lower bounds (task #53, step 2a, 16 Nov 2026)

NOT GENERATED. One variant's part of the preview of task #53 (index:
`Formalization/Previews/CollaborativeExploration/TreeLower.lean`). Since the coordinator 2b of hub
task 184 (19 Nov 2026) the lower-bound row is emitted by `scripts/formalize.py`
(`REVIEWED_LOWER_BOUNDS`) into `Formalization/Claims/CollaborativeExploration/TreeNAgents.lean`, and
this file holds only the **pins** of the variant's rows (as hub task 183 did for `tree_global`):
each `*_at_model` instantiates the generated row at `model_tree_n_agents` and
`measures axes_tree_n_agents`. The family's obligations take a free `measures` argument, so an
unpinned row is trivial; only the pins count as the rows. The pins cannot live in the generated
claims file: they need `model_tree_n_agents_assumptions`, whose file imports the claims file (hub
task 183, finding P1). Removing the free argument family-wide is planned task #364. The
[Fraigniaud2006Collective] row `_1` that the survey-data batch adds (hub task 184, ruling (6)) is
pinned here once it is generated. Statements only, status STATED ONLY.

| entry | source | Lean | status |
|---|---|---|---|
| tree-n-agents, result 0 | [Disser2020General] Sect. 2, p.5 | `Claims.collaborative_exploration.obligation_Disser2020General_tree_n_agents_0`, pinned `_at_model` | STATED ONLY (its proof over the co-located run was withdrawn by hub task 362) |
| tree-n-agents, lower bound 0 | [Disser2020General] Thm 2.5, p.5 (proof p.10) | `Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_n_agents_0` (emitted in hub task 184 2b), pinned `_at_model` | STATED ONLY |
| tree-n-agents, lower bound 1 | distance bound Ω(D) (hub task 40) | `Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_n_agents_1`, pinned `_at_model` | see the tracker |
-/

namespace Previews

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

namespace collaborative_exploration

/-! ### `tree_n_agents`: the rows at the variant's model (hub task 184) -/

/-- R1, [Disser2020General] Sect. 2 p.5 (`D²`): the generated row at the variant's model and the
family's measures. Only this pin counts as the row (family follow-up #364). -/
def obligation_Disser2020General_tree_n_agents_0_at_model : Prop :=
  Claims.collaborative_exploration.obligation_Disser2020General_tree_n_agents_0
    model_tree_n_agents model_tree_n_agents_assumptions (measures axes_tree_n_agents (by decide))

/-- R2, [Disser2020General] Thm 2.5 p.5 (`D²/3` on some trees): the generated row at the
variant's model and the family's measures. Transfer from Thm 2.5 argued; `communication = global` is
read with the global view (engine finding GA-global, fixed by hub task 362). -/
def obligation_lb_Disser2020General_tree_n_agents_0_at_model : Prop :=
  Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_n_agents_0
    model_tree_n_agents model_tree_n_agents_assumptions (measures axes_tree_n_agents (by decide))

/-- R3, the `Ω(D)` row (hub task 40): the generated row at the variant's model and the family's
measures. -/
def obligation_lb_Disser2020General_tree_n_agents_1_at_model : Prop :=
  Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_n_agents_1
    model_tree_n_agents model_tree_n_agents_assumptions (measures axes_tree_n_agents (by decide))

theorem obligation_Disser2020General_tree_n_agents_0_at_model_iff :
    obligation_Disser2020General_tree_n_agents_0_at_model ↔
      RoundUpper model_tree_n_agents
        (fun w => ((measures axes_tree_n_agents (by decide)).depth w) ^ 2) := Iff.rfl

theorem obligation_lb_Disser2020General_tree_n_agents_0_at_model_iff :
    obligation_lb_Disser2020General_tree_n_agents_0_at_model ↔
      DepthSquaredLower model_tree_n_agents (measures axes_tree_n_agents (by decide)) := Iff.rfl

theorem obligation_lb_Disser2020General_tree_n_agents_1_at_model_iff :
    obligation_lb_Disser2020General_tree_n_agents_1_at_model ↔
      NeedsOmegaTimeT model_tree_n_agents
        (fun w => (measures axes_tree_n_agents (by decide)).depth w) := Iff.rfl

end collaborative_exploration

end Previews
