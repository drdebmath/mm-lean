module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths

@[expose] public section

/-!
# bfs-agents: a node at distance `k + 1` has a neighbour at distance `k`

Shared graph fact, used by the degree-BFS phase proofs (`dsl_pred` in `DegBfsStepLev`,
`dbs_pred` in `DegBfsStepStop`). Pure `SimpleGraph` lemma, no survey imports.

| source | Lean name | status |
|---|---|---|
| graph fact (shortest path predecessor) | `BfsAgents.Shared.dist_pred` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.Shared

/-- A node at distance `k + 1` from `r` has a neighbour at distance `k` from `r`. -/
theorem dist_pred {V : Type} {G : SimpleGraph V} (hc : G.Connected) (r u : V) (k : ℕ)
    (h : G.dist r u = k + 1) : ∃ v, G.Adj v u ∧ G.dist r v = k := by
  obtain ⟨p, -, hlen⟩ := hc.exists_path_of_dist r u
  refine ⟨p.getVert k, ?_, ?_⟩
  · have := p.adj_getVert_succ (show k < p.length by omega)
    rwa [show k + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at this
  · have h1 := SimpleGraph.dist_le (p.take k)
    rw [SimpleGraph.Walk.take_length, inf_eq_left.mpr (by omega)] at h1
    have h2 := SimpleGraph.dist_le (p.drop k)
    rw [SimpleGraph.Walk.drop_length] at h2
    have h3 : G.dist r u ≤ G.dist r (p.getVert k) + G.dist (p.getVert k) u := hc.dist_triangle
    omega

end MobilityMatters.Survey.BfsAgents.Shared
