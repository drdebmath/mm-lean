module

public import MobilityMatters.Techniques.ParentTreeAdversary.ParentTree
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeNAgents
public import MobilityMatters.Assemble.ParentTreeRevealParts

@[expose] public section

/-!
# Collaborative exploration, `tree_n_agents`: parent-array trees (re-export; hub task 4643)

The model-free part (`ParentOk`, `ptInst`, the port-graph lemmas, `ptH_isTree`, ...) moved verbatim to
`Techniques/ParentTreeAdversary/ParentTree.lean` (same namespace), so that dispersion files can import it
without importing this family.  This file re-exports it and keeps `ptInst_ok`, which names the generated
model, together with `parts_tree_n_agents_eq`: the generated parts equal the copy `parts_reveal` used by the
moved chain.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.Models

/-- The generated parts of `tree_n_agents` are the parts `parts_reveal` of the moved chain. -/
theorem parts_tree_n_agents_eq : parts_tree_n_agents = parts_reveal := rfl

/-- With `N = n` nodes the instance is admitted by the variant `tree_n_agents`. -/
theorem ptInst_ok (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par) (hn : 1 ≤ n) :
    parts_tree_n_agents.instanceOk axes_tree_n_agents (ptInst n n par hpar hn le_rfl) := by
  refine ⟨show 1 ≤ n from hn, fun a b hab => Fin.ext hab,
    fun i => by show i.val < n + 0; have : i.val < n := i.isLt; omega,
    ⟨show 1 ≤ n from hn, le_rfl, fun _ => rfl⟩, fun a b => rfl, ptH_isTree hpar hn,
    fun _ => (ptH_isTree hpar hn).1, fun _ _ _ h => h.symm, rfl,
    inferInstanceAs (Countable (Fin n)), rfl, trivial⟩

end MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree
