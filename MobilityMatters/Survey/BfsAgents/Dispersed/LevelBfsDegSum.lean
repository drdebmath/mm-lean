module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs

@[expose] public section

/-!
# bfs-agents / dispersed: Degree sums are at most 2m (subtask of hub task 3008)

Proves `LvDegSum` (LevelBfsDefs.lean): on every instance the port degrees of any set of nodes sum to at most `2m` (`instanceEdges`).

The valid ports of a node lead to distinct neighbours (`nbr_inj`) in the underlying graph
(`compat`), so the port degree is at most the degree in `w.H` (`portDeg_le_degree`); the sum
over `s` is at most the sum over all nodes, which is `2m` (`sum_degrees_eq_twice_card_edges`).

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] Lemma 5.2 (degree sum) | `portDeg_le_degree`, `lvDegSum` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The port degree of a node is at most its degree in the underlying graph. -/
theorem portDeg_le_degree (w : GraphAgentInstance) (v : Fin w.n) :
    w.G.degree v ≤ (letI := w.hAdj; w.H.degree v) := by
  let _ : DecidableRel w.H.Adj := w.hAdj
  have hD : w.G.degree v ≤ w.D := w.G.degree_le v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h := Finset.card_le_card_of_injOn
    (s := (Finset.univ : Finset (Fin (w.G.degree v))))
    (t := w.H.neighborFinset v)
    (fun k => w.G.nbr v (Fin.castLE hD k))
    (by
      intro k _
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      exact (w.compat v _).mpr ⟨Fin.castLE hD k, k.2, rfl⟩)
    (by
      intro a _ b _ hab
      by_contra hne
      exact w.G.nbr_inj v (Fin.castLE hD a) (Fin.castLE hD b) a.2 b.2
        (fun h => hne (Fin.castLE_inj.mp h)) hab)
  simpa using h

/-- Port degrees of a set of nodes sum to at most twice the number of edges. -/
theorem lvDegSum : LvDegSum := by
  intro w s
  let _ : DecidableRel w.H.Adj := w.hAdj
  calc ∑ v ∈ s, w.G.degree v ≤ ∑ v ∈ s, w.H.degree v :=
        Finset.sum_le_sum fun v _ => portDeg_le_degree w v
    _ ≤ ∑ v, w.H.degree v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ => Nat.zero_le _)
    _ = 2 * instanceEdges w := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges]; rfl

end MobilityMatters.Survey.BfsAgents.DispersedAbs
