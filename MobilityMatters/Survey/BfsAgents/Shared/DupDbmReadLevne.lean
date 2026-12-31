module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs

@[expose] public section

/-!
# bfs-agents / dispersed: shared reading lemmas of the degree BFS

The three reading lemmas of `dbRead` that `DegBfsStepMx` (`dbm_read_*`) and `DegBfsStepStop`
(`dbs_read_*`) both used, proved once here.

| source | Lean name | status |
|---|---|---|
| reading with a level keeps `lev`, `par`; `mx` grows | `dbRead_levne` | PROVED |
| reading a levelless state that gets a level sets `mx = ph + 1` | `dbRead_lev0` | PROVED |
| reading: `mx` bounded by the convergecast maximum, or just discovered | `dbRead_mx` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Reading at offset `j` of phase `ph` with a nonzero level keeps `lev` and `par`, and `mx` does not decrease. -/
theorem dbRead_levne (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (h : s.lev ≠ 0) :
    (dbRead dg j ph s obs).lev = s.lev ∧ (dbRead dg j ph s obs).par = s.par ∧
      s.mx ≤ (dbRead dg j ph s obs).mx := by
  unfold dbRead
  split_ifs with h1 h2 h3
  · exact absurd h2.2.2.1 h
  · exact ⟨rfl, rfl, le_max_left _ _⟩
  · exact ⟨rfl, rfl, le_rfl⟩
  · exact ⟨rfl, rfl, le_rfl⟩
  · exact ⟨rfl, rfl, le_rfl⟩

/-- A levelless state that the reading gives a level was discovered in phase `ph`: `mx = ph + 1`. -/
theorem dbRead_lev0 (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (h : s.lev = 0)
    (h' : (dbRead dg j ph s obs).lev ≠ 0) : (dbRead dg j ph s obs).mx = ph + 1 := by
  unfold dbRead at h' ⊢
  split_ifs at h' ⊢ with h1 h2 h3
  · rfl
  · exact absurd h h3.2
  · exact absurd h h'
  · exact absurd h h'
  · exact absurd h h'

/-- The reading's `mx` is bounded by `max s.mx (dbChildMax obs)`, or the state was just discovered (`lev = mx + 1`). -/
theorem dbRead_mx (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) :
    (dbRead dg j ph s obs).mx ≤ max s.mx (dbChildMax obs) ∨
      (dbRead dg j ph s obs).lev = (dbRead dg j ph s obs).mx + 1 := by
  unfold dbRead
  split_ifs with h1 h2 h3
  · right; rfl
  · left; exact le_rfl
  · left; exact le_max_left _ _
  · left; exact le_max_left _ _
  · left; exact le_max_left _ _

end MobilityMatters.Survey.BfsAgents.DispersedAbs
