module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsDefs

@[expose] public section

/-!
# bfs-agents / dispersed: levels of a level-synchronous BFS are distances (subtask of hub task 3007)

Proves `LevelsBfs` (DegBfsDefs.lean): a pure graph fact. Levels with `lev r = 0`, a parent one
level lower for every other node, and at most `+1` along every edge equal `G.dist r`, so the
parents form a BFS tree.

| source | Lean name | status |
|---|---|---|
| levels grow by at most one along a walk | `lev_le_add_length` | PROVED |
| a node of level `n` is the end of a walk of length `n` from the root | `exists_walk_of_lev` | PROVED |
| levels are the distances from the root | `lev_eq_dist` | PROVED |
| level-synchronous BFS gives a BFS tree | `levels_bfs` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Along any walk, levels grow by at most the walk's length. -/
theorem lev_le_add_length {V : Type} {G : SimpleGraph V} {lev : V → ℕ}
    (hedge : ∀ u v, G.Adj u v → lev v ≤ lev u + 1) :
    ∀ {a b : V} (p : G.Walk a b), lev b ≤ lev a + p.length
  | _, _, .nil => by simp
  | _, _, .cons h q => by
      have h1 := hedge _ _ h
      have h2 := lev_le_add_length hedge q
      rw [SimpleGraph.Walk.length_cons]
      omega

/-- A node of level `n` is the end of a walk of length `n` from the root (along parents). -/
theorem exists_walk_of_lev {V : Type} {G : SimpleGraph V} {r : V} {lev : V → ℕ}
    {parent : V → Option V} (hr : lev r = 0)
    (hpar : ∀ v, v ≠ r → ∃ u, parent v = some u ∧ G.Adj u v ∧ lev v = lev u + 1) :
    ∀ (n : ℕ) (v : V), lev v = n → ∃ p : G.Walk r v, p.length = n
  | 0, v, hv => by
      by_cases hvr : v = r
      · subst hvr; exact ⟨.nil, rfl⟩
      · obtain ⟨u, -, -, hu⟩ := hpar v hvr
        omega
  | n + 1, v, hv => by
      have hvr : v ≠ r := by rintro rfl; omega
      obtain ⟨u, -, hadj, hu⟩ := hpar v hvr
      obtain ⟨p, hp⟩ := exists_walk_of_lev hr hpar n u (by omega)
      exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat, hp]⟩

/-- Levels are the distances from the root. -/
theorem lev_eq_dist {V : Type} {G : SimpleGraph V} {r : V} {lev : V → ℕ}
    {parent : V → Option V} (hr : lev r = 0)
    (hpar : ∀ v, v ≠ r → ∃ u, parent v = some u ∧ G.Adj u v ∧ lev v = lev u + 1)
    (hedge : ∀ u v, G.Adj u v → lev v ≤ lev u + 1) (v : V) :
    lev v = G.dist r v := by
  obtain ⟨p, hp⟩ := exists_walk_of_lev hr hpar (lev v) v rfl
  have hle : G.dist r v ≤ lev v := hp ▸ SimpleGraph.dist_le p
  obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (p.reachable)
  have hge := lev_le_add_length hedge q
  rw [hr, hq] at hge
  omega

/-- Levels of a level-synchronous BFS are the distances from the root: the parents form a BFS
tree. -/
theorem levels_bfs : LevelsBfs := by
  intro V G r lev parent hr hpr hpar hedge
  refine ⟨hpr, fun v hv => ?_⟩
  obtain ⟨u, hu, hadj, hlev⟩ := hpar v hv
  refine ⟨u, hu, hadj, ?_⟩
  rw [← lev_eq_dist hr hpar hedge u, ← lev_eq_dist hr hpar hedge v, hlev]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
