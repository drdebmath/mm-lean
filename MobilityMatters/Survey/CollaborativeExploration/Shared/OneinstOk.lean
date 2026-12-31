module

public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PortTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Shared: the one-node, one-robot instance is admitted by `tree_global`

One proof that `oneInst` (of `Lemmas/PortTree.lean`) satisfies the instance conditions of the
variant `tree_global`, shared by the `oneInst_ok` of `Rows/TreeGlobal/{Bfdn,Fraigniaud,Polylog,
Potential}.lean`, which are thin applications of it (hub task 6563).

| source | Lean name | status |
|---|---|---|
| the variant is inhabited (one node, one robot) | `oneInst_instanceOk_tree_global` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Shared

open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.PortTree (oneInst)

/-- The trivial one-node, one-robot instance `oneInst` satisfies the instance conditions
`parts_tree_global.instanceOk axes_tree_global oneInst` of the variant. -/
theorem oneInst_instanceOk_tree_global :
    parts_tree_global.instanceOk axes_tree_global oneInst := by
  have hc : (⊥ : SimpleGraph (Fin 1)).Connected :=
    SimpleGraph.connected_iff_exists_forall_reachable _ |>.2
      ⟨0, fun v => by rw [Subsingleton.elim v 0]⟩
  refine ⟨(le_rfl : 1 ≤ 1), fun a b _ => Subsingleton.elim (α := Fin 1) a b,
    fun i => by show 0 < 1 + 0; omega, ⟨le_rfl, le_rfl, fun _ => rfl⟩, fun a b => rfl, ?_,
    fun _ => hc, fun _ _ _ h => h.symm, (by first | exact trivial | exact le_rfl),
    inferInstanceAs (Countable (Fin 1)), rfl, trivial⟩
  exact ⟨hc, SimpleGraph.isAcyclic_bot⟩

end MobilityMatters.Survey.CollaborativeExploration.Shared
