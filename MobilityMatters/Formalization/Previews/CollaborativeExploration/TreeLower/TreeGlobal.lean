module

public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.TreeGlobal
public import MobilityMatters.Assemble.CollaborativeExplorationTree
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeGlobal

@[expose] public section

/-!
# Statement preview, variant `tree_global`: collaborative exploration lower bounds (task #53, step 2a, 16 Nov 2026)

NOT GENERATED. One variant's part of the preview of task #53 (index:
`Formalization/Previews/CollaborativeExploration/TreeLower.lean`). Since the coordinator 2b of hub
task 183 (19 Nov 2026) the lower-bound row is emitted by `scripts/formalize.py`
(`REVIEWED_LOWER_BOUNDS`) into `Formalization/Claims/CollaborativeExploration/TreeGlobal.lean`, and
this file holds only the **pins** of the variant's six rows (hub task 183, ruling (3)): each
`*_at_model` instantiates the generated row at `model_tree_global` and `measures axes_tree_global`.
The family's obligations take a free `measures` argument, so an unpinned row is trivial (with
`depth := time` any terminating solver proves the upper rows); only the pins count as the rows.
The pins cannot live in the generated claims file: they need `model_tree_global_assumptions`, whose
file imports the claims file (hub task 183, finding P1). Removing the free argument family-wide is
planned task #364. Statements only, status STATED ONLY.

| entry | source | Lean | status |
|---|---|---|---|
| tree-global, lower bound 0 | [Disser2020General] Thm 2.1, p.4 (proof pp.9-10) | `Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_global_0`, pinned `_at_model` | STATED ONLY |
| tree-global note: ratio `2 - 1/k` | [Fraigniaud2006Collective] Thm 3.2, p.173; [Dynia2007Maps] Thm 1, p.47 | none | NOT STATED (note text of the row) |
-/

namespace Previews

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

namespace collaborative_exploration

/-! ### `tree_global`: the rows at the variant's model (hub task 183, ruling (3)) -/

/-- R1, [Fraigniaud2006Collective] Lemma 3.3 p.170 / Thm 4.1 p.175: the generated row `Claims.collaborative_exploration.obligation_Fraigniaud2006Collective_tree_global_0` at the variant's model and
the family's measures. Only this pin counts as the row (the free `measures` argument trivialises the
unpinned row; hub task 183 ruling (3), family follow-up #364). -/
def obligation_Fraigniaud2006Collective_tree_global_0_at_model : Prop :=
  Claims.collaborative_exploration.obligation_Fraigniaud2006Collective_tree_global_0
    model_tree_global model_tree_global_assumptions (measures axes_tree_global (by decide))

/-- R2, [Cosson2023BFDN] Thm 1 p.4: the generated row `Claims.collaborative_exploration.obligation_Cosson2023BFDN_tree_global_1` at the variant's model and
the family's measures. Only this pin counts as the row (the free `measures` argument trivialises the
unpinned row; hub task 183 ruling (3), family follow-up #364). -/
def obligation_Cosson2023BFDN_tree_global_1_at_model : Prop :=
  Claims.collaborative_exploration.obligation_Cosson2023BFDN_tree_global_1
    model_tree_global model_tree_global_assumptions (measures axes_tree_global (by decide))

/-- R3, [Cosson2024Mining] Thm 1.1 p.3: the generated row `Claims.collaborative_exploration.obligation_Cosson2024Mining_tree_global_2` at the variant's model and
the family's measures. Only this pin counts as the row (the free `measures` argument trivialises the
unpinned row; hub task 183 ruling (3), family follow-up #364). -/
def obligation_Cosson2024Mining_tree_global_2_at_model : Prop :=
  Claims.collaborative_exploration.obligation_Cosson2024Mining_tree_global_2
    model_tree_global model_tree_global_assumptions (measures axes_tree_global (by decide))

/-- R4, [Cosson2024Potential] Thm 4.2 p.18: the generated row `Claims.collaborative_exploration.obligation_Cosson2024Potential_tree_global_3` at the variant's model and
the family's measures. Only this pin counts as the row (the free `measures` argument trivialises the
unpinned row; hub task 183 ruling (3), family follow-up #364). -/
def obligation_Cosson2024Potential_tree_global_3_at_model : Prop :=
  Claims.collaborative_exploration.obligation_Cosson2024Potential_tree_global_3
    model_tree_global model_tree_global_assumptions (measures axes_tree_global (by decide))

/-- R5, [Cosson2026Polylog] Thm 1.2 p.2 (preprint): the generated row `Claims.collaborative_exploration.obligation_Cosson2026Polylog_tree_global_4` at the variant's model and
the family's measures. Only this pin counts as the row (the free `measures` argument trivialises the
unpinned row; hub task 183 ruling (3), family follow-up #364). -/
def obligation_Cosson2026Polylog_tree_global_4_at_model : Prop :=
  Claims.collaborative_exploration.obligation_Cosson2026Polylog_tree_global_4
    model_tree_global model_tree_global_assumptions (measures axes_tree_global (by decide))

/-- R6, [Disser2020General] Thm 2.1 p.4: the generated row `Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_global_0` at the variant's model and
the family's measures. Only this pin counts as the row (the free `measures` argument trivialises the
unpinned row; hub task 183 ruling (3), family follow-up #364). -/
def obligation_lb_Disser2020General_tree_global_0_at_model : Prop :=
  Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_global_0
    model_tree_global model_tree_global_assumptions (measures axes_tree_global (by decide))

theorem obligation_Fraigniaud2006Collective_tree_global_0_at_model_iff :
    obligation_Fraigniaud2006Collective_tree_global_0_at_model ↔
      RoundUpper model_tree_global (fun w => (measures axes_tree_global (by decide)).depth w +
        ((model_tree_global.size w + Nat.log2 (max 2 (model_tree_global.team w)) - 1) /
          Nat.log2 (max 2 (model_tree_global.team w)))) := Iff.rfl

theorem obligation_lb_Disser2020General_tree_global_0_at_model_iff :
    obligation_lb_Disser2020General_tree_global_0_at_model ↔
      ∀ κ : ℕ, 1 ≤ κ → TreeRevelationLower model_tree_global
        (measures axes_tree_global (by decide)) κ := Iff.rfl

end collaborative_exploration

end Previews
