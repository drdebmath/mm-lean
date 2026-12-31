module

public import MobilityMatters.Graphs.AgentsRound

@[expose] public section

/-!
# Shared light helpers of the family `dispersion` (hub task 4636, dedup batch 16)

Engine-free helper facts that several Dispersion files proved separately. The file imports only
`Graphs.AgentsRound`, so the light files (`StrongByzTokenExplorer`, `CoverDFSEngineMemory`) can use it
without a heavier closure. The graph-agent facts of the batch (`degree_eq_H`, `sum_degree_le`,
`look_others_some`, `knowledgeOf_control_of_ne_boundN`) live in `GraphFacts`.

| statement | Lean name | status |
|---|---|---|
| a node of a port graph on `Fin n` has at most `n` ports | `portGraph_degree_le_n` | PROVED |
| `filterMap` of a guarded `some` is `map` of `filter` | `filterMap_ite` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.Shared

open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound

/-- A node of a port graph on `Fin n` has at most `n` ports: the ports below the degree reach
pairwise distinct neighbours (`nbr_inj`). -/
theorem portGraph_degree_le_n {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) :
    G.degree v ≤ n := by
  have hinj : Function.Injective
      (fun j : Fin (G.degree v) => G.nbr v ⟨j.val, lt_of_lt_of_le j.isLt (G.degree_le v)⟩) := by
    intro a b hab
    by_contra hne
    exact G.nbr_inj v _ _ a.isLt b.isLt
      (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hab
  simpa using Fintype.card_le_of_injective _ hinj

/-- A `filterMap` of a multiset by a guarded `some` is the `map` of a `filter`. -/
theorem filterMap_ite {α β : Type*} (s : Multiset α) (p : α → Prop) [DecidablePred p]
    (f : α → β) : s.filterMap (fun a => if p a then some (f a) else none) = (s.filter p).map f := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    by_cases ha : p a
    · simp [Multiset.filterMap_cons_some, Multiset.filter_cons_of_pos _ ha, ha, ih]
    · simp [Multiset.filter_cons_of_neg _ ha, ha, ih]

end MobilityMatters.Survey.Dispersion.Shared
