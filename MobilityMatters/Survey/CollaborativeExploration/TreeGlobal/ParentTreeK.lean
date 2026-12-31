module

public import MobilityMatters.Techniques.ParentTreeAdversary.ParentTreeK
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.TreeNAgents.ParentTree

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: parent-array trees with a team of `k` agents (re-export)

The model-free part (`ptInstK`, `ptPosK`, `ptPosK_extend`, ...) moved to `Techniques/ParentTreeAdversary/ParentTreeK.lean`
(same names and namespace, hub task 7299), so that dispersion files can import it without importing this family.  This file
re-exports it and keeps `ptInstK_ok`, which names the generated model.

| source | Lean name | status |
|---|---|---|
| [Disser2020General] Thm 2.1 p.4: the instance is a tree on `n` nodes, team `k ≥ 1` at the root | `ptInstK_ok` | PROVED |
| the moved chain starts in the variant's initial configuration | `parts_tree_global_initialConf` | PROVED (`rfl`) |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeGlobalParentTree

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree

/-- The initial configuration of the variant's parts is the reveal chain's `revealInitialConf`. -/
theorem parts_tree_global_initialConf : parts_tree_global.initialConf = revealInitialConf := rfl

/-- With `N = n` nodes the instance is admitted by the variant `tree_global`. -/
theorem ptInstK_ok (n k : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    parts_tree_global.instanceOk axes_tree_global (ptInstK n n k par hpar hn le_rfl hk) := by
  refine ⟨hk, fun a b h => Fin.ext h, fun i => ?_, ⟨hk, le_rfl, fun _ => rfl⟩, fun _ _ => rfl,
    ptH_isTree hpar hn, fun _ => (ptH_isTree hpar hn).connected, fun _ _ _ h => h.symm, hk,
    ?_, rfl, trivial⟩
  · show i.val < k + 0
    exact i.isLt
  · show Countable (Fin n)
    infer_instance

end MobilityMatters.Survey.CollaborativeExploration.TreeGlobalParentTree
