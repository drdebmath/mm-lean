module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs
public import MobilityMatters.Survey.BfsAgents.Shared.DupDbmReadLevne

@[expose] public section

/-!
# bfs-agents / dispersed: the departure step of the degree BFS, shared

`DegBfsStepMx` (`dbm_step_go`) and `DegBfsStepStop` (`dbs_step_go`) proved the same statement; it
is proved once here, directly from `dbStep`.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] §5 after [8]: an unstopped home agent with a level moves by `dbGo` of its own state | `dbStep_go_common` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The move of an active, unstopped, home agent with a level: it departs by the port `dbGo` of its own state gives (when `clk + 2 ≤ dbCut`) with `away ≠ 0`, and otherwise stays at home. -/
theorem dbStep_go_common (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) (hs : (dbView r).stop = false)
    (h0 : (dbView r).away = 0) (hl : (dbView r).lev ≠ 0)
    (hR : (dbView r).clk + 2 ≤ dbCut (dbView r).info) :
    (dbGo d (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
        ((dbView r).clk / dbPer (dbView r).info) (dbView r) = none →
      (dbStep d arr l r obs).2 = none ∧ (dbView (dbStep d arr l r obs).1).away = 0) ∧
    (∀ q, dbGo d (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
        ((dbView r).clk / dbPer (dbView r).info) (dbView r) = some q →
      (dbStep d arr l r obs).2 = some q ∧ (dbView (dbStep d arr l r obs).1).away ≠ 0) := by
  have h2 : ¬ ((dbView r).stop = true ∧ (dbView r).away = 0) := by simp [hs]
  obtain ⟨c1, c2, -⟩ := dbRead_levne (dbDeg (dbView r).info)
    ((dbView r).clk % dbPer (dbView r).info) ((dbView r).clk / dbPer (dbView r).info)
    (dbView r) obs hl
  have key : ∀ s2 : DbState, s2.lev = (dbView r).lev → s2.par = (dbView r).par →
      s2.away = 0 →
      dbGo d (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
        ((dbView r).clk / dbPer (dbView r).info) s2 =
      dbGo d (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
        ((dbView r).clk / dbPer (dbView r).info) (dbView r) := by
    intro s2 e1 e2 _
    simp only [dbGo, e1, e2]
  unfold dbStep
  dsimp only
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_not.2 h0)]
  generalize hS : (if (dbView r).clk % dbPer (dbView r).info = dbPer (dbView r).info - 1 then
      { dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs with
        stop := (dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs).stop ||
          dbRootStop (dbPer (dbView r).info) (dbCut (dbView r).info)
            ((dbView r).clk / dbPer (dbView r).info)
            (dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
              ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs) } else
      dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs) = s2
  have hA : (dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
      ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs).away = (dbView r).away := by
    unfold dbRead
    split_ifs <;> rfl
  have e : s2.lev = (dbView r).lev ∧ s2.par = (dbView r).par ∧ s2.away = 0 := by
    rw [← hS]
    split_ifs <;> exact ⟨c1, c2, by simpa using hA.trans h0⟩
  obtain ⟨e1, e2, e3⟩ := e
  rw [key s2 e1 e2 e3]
  constructor
  · intro hn
    rw [hn]
    refine ⟨rfl, ?_⟩
    rw [dbView_dbCode]
    exact e3
  · intro q hq
    rw [hq]
    dsimp only
    rw [ite_eq_left hR]
    exact ⟨rfl, by rw [dbView_dbCode]; exact Nat.succ_ne_zero _⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
