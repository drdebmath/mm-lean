module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs

@[expose] public section

/-!
# bfs-agents / dispersed: every agent lies in the subtree of its root (GvgoodSub.lean)

Shared proof of the fact used by `gvGood_sub` (GuessVisitStepGood.lean) and `gvOut_subtree` (GuessVisitStepOut.lean) in [Chand2025Trees] Alg. 2-6.

| source | Lean name | status |
|---|---|---|
| depth induction along parent ports | `gvForest_sub` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- In a good start of a phase with fragment data `rt`, `dd`, every agent reaches its root along parent ports. -/
theorem gvForest_sub (w : GraphAgentInstance) (L B ph : ℕ) (hg : GvGood w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd) :
    ∀ (m : ℕ) (j : Fin w.team), dd j = m →
      Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j (rt j) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    rcases (hg.1 j).2.2.2.2.2.2 with h | ⟨j', hj'⟩
    · rw [((hf j).2.2.1 h).1]
    · have := ((hf j).2.2.2 j' hj').2
      omega
  | succ m ih =>
    intro j hj
    rcases (hg.1 j).2.2.2.2.2.2 with h | ⟨j', hj'⟩
    · rw [((hf j).2.2.1 h).1]
    · obtain ⟨hr, hd⟩ := (hf j).2.2.2 j' hj'
      rw [hr]
      exact Relation.ReflTransGen.head hj' (ih j' (by omega))

end MobilityMatters.Survey.BfsAgents.DispersedAbs
