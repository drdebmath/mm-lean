module

public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.TreeGlobal.TreeLower

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: the audited rows over the generated model

Hub task 406.  Variant `tree_global` ("Trees, complete communication"), model
`Models.model_tree_global`; readings and declared deviations of the accepted audit, hub task 183
(commit `123a6c58`).  Each row counts only at its `_at_model` pin, `measures axes_tree_global`
(`Formalization/Previews/CollaborativeExploration/TreeLower/TreeGlobal.lean`): the generated
obligations take a free `measures` argument, which trivialises an unpinned row (hub task 183
ruling (3), #364).

| source | Lean name | status |
|---|---|---|
| [Disser2020General] Thm 2.1, p.4 (proof pp.9-10) | `obligation_lb_Disser2020General_tree_global_0` (at `measures axes_tree_global`) | PROVED over the global synchronous run (re-proved by hub task 1526 after the withdrawal of 26 Nov 2026, #362) via `TreeGlobal/TreeLower.lean` (`treeGlobal_treeRevelationLower`; revealer `TreeGlobalRevealG.reveal_adversary_KG`, subtask of #1526); transfer deviations E4, labelled nodes |
| [Fraigniaud2006Collective] Lemma 3.3, p.170 / Thm 4.1, p.175 | `Claims.collaborative_exploration.obligation_Fraigniaud2006Collective_tree_global_0` | PROVED at its `_at_model` pin in `TreeGlobal/Fraigniaud.lean` (hub task 6291) |
| [Cosson2023BFDN] Thm 1, p.4 | `Claims.collaborative_exploration.obligation_Cosson2023BFDN_tree_global_1` | PROVED at its `_at_model` pin in `TreeGlobal/Bfdn.lean` (hub task 6289) |
| [Cosson2024Mining] Thm 1.1, p.3 | `Claims.collaborative_exploration.obligation_Cosson2024Mining_tree_global_2` | PROVED at its `_at_model` pin in `TreeGlobal/Mining.lean` (hub task 6292, as a corollary of the row of [Cosson2024Potential]; the recursive strategy of the source is not formalised) |
| [Cosson2024Potential] Thm 4.2, p.18 | `Claims.collaborative_exploration.obligation_Cosson2024Potential_tree_global_3` | PROVED at its `_at_model` pin in `TreeGlobal/Potential.lean` (hub task 6290) |
| [Cosson2026Polylog] Thm 1.2, p.2 (preprint) | `Claims.collaborative_exploration.obligation_Cosson2026Polylog_tree_global_4` | PROVED at its `_at_model` pin in `TreeGlobal/Polylog.lean` (hub task 6293) |

**Declared deviations relied on** (audit #183): since hub task 362 the model reads
`communication := .global` with the global view (no whiteboards); the lower bound is proved over
the global synchronous run (`GlobalSync.canonG`, hub task 1526), which the model admits.  It
transfers, since the engine's programs (global view, no neighbour identifiers) are among the
paper's deterministic strategies; labelled nodes make no difference (Disser p.2); the `arrival`
port reveals nothing when the parent edge has port 0 (finding E4).

**The upper rows** are proved in the files named above, over the global view of hub task 362, each
for some program that meets the bound; the file headers say how far the program follows the source.
Audit #183 left them open, since the model had no complete communication before that task.  The
local-communication bound of the literature, BFDN Remark 4.1 p.12
(`4n/(k-1) + D²(min{log k, log Δ} + 2)`), is not used: its leading term is `4n/(k-1)`, not the
rows' `2⌈n/k⌉`, and its `D²` term is not `O(D + n/log k)` (R1).
-/

namespace MobilityMatters.Survey.CollaborativeExploration.RowsTreeGlobal

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

/-- [Disser2020General] Thm 2.1 p.4, at the row's pin (`measures axes_tree_global`). -/
theorem obligation_lb_Disser2020General_tree_global_0 :
    Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_global_0
      model_tree_global model_tree_global_assumptions
      (measures axes_tree_global (by decide)) :=
  -- over the global synchronous run (hub task 1526)
  fun κ hκ => TreeGlobalTreeLower.treeGlobal_treeRevelationLower κ hκ

end MobilityMatters.Survey.CollaborativeExploration.RowsTreeGlobal
