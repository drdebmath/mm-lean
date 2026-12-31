module

public import MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.Helpers16

@[expose] public section

/-!
# The uniform view shows the co-located lights

Shared helper (cleanup task 5087). It replaces the two identical proofs of
* `MobilityMatters.Survey.Dispersion.AsyncLinearTimeBridge.eO_eq`
  (`Survey/Dispersion/AsyncLinearTimeBridge.lean`) and
* `MobilityMatters.Survey.Dispersion.LinearTimeBridge.eO_eq`
  (`Survey/Dispersion/LinearTimeBridge.lean`),

which now apply the lemma below to their own engine runs (`toProgram`, `Exec`, `ePos`, `eLt`,
`eO` stay local to each file). The lemma is stated for any program and any configuration of the
engine's graph-agent system, so it does not depend on the file-local definitions.

No survey claim.

| Source | Lean name | Status |
|---|---|---|
| `collapseView` of the engine's look lists the co-located lights (`coLights`) | `collapseView_look_others_eq_coLights` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.Shared

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec

open MobilityMatters.Survey.Dispersion.GraphFacts (look_others_some) in
/-- **The uniform view shows the co-located lights** (`coLights`): in the uniform view
(`collapseView`) of the engine's look of agent `i` under the configuration `c`, the other agents'
lights are the lights of the agents `a ≠ i` at the node of `i`, with multiplicity. -/
theorem collapseView_look_others_eq_coLights {w : GraphAgentInstance} (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) :
    (collapseView ((graphAgentSystem w p).look env c i)).others =
      coLights (fun j => ((c j).1 : Fin w.n)) (fun j => (c j).2) i := by
  have hf : (id ∘ ((graphAgentSystem w p).look env c i).others) =
      fun a => if (a ≠ i ∧ @id (Fin w.n) (c a).1 = @id (Fin w.n) (c i).1) then some (c a).2
        else none := by
    classical
    funext a
    show ((graphAgentSystem w p).look env c i).others a = _
    by_cases h1 : a ≠ i ∧ @id (Fin w.n) (c a).1 = @id (Fin w.n) (c i).1
    · simp only [eq_true h1, ite_true]
      exact (look_others_some _ _ _ i a _).2 ⟨h1.1, h1.2, rfl⟩
    · simp only [eq_false h1, ite_false]
      cases hx : ((graphAgentSystem w p).look env c i).others a with
      | none => rfl
      | some m =>
        exact absurd ((look_others_some _ _ _ i a m).1 hx) (fun h => h1 ⟨h.1, h.2.1⟩)
  unfold coLights
  rw [show (collapseView ((graphAgentSystem w p).look env c i)).others = (Finset.univ.val.map
      ((graphAgentSystem w p).look env c i).others).filterMap id from rfl]
  rw [Multiset.filterMap_map, hf]
  refine (filterMap_ite (β := (graphAgentSystem w p).Light) Finset.univ.val _
    (fun a => (c a).2)).trans ?_
  rw [Finset.filter_val]
  rfl

end MobilityMatters.Survey.Dispersion.Shared
