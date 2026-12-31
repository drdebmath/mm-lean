module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs
public import MobilityMatters.Survey.BfsAgents.Shared.DupDbmReadLevne

@[expose] public section

/-!
# bfs-agents / dispersed: shared one-round lemmas of the degree BFS

`DegBfsStepMx` (`dbm_step_levne`, `dbm_step_conv`) and `DegBfsStepStop`
(`dbs_step_levne`, `dbs_step_conv`) proved the same two statements, from the
same shape of case split on `dbStep`, differing only in the read-state
function (`dbmS2` / `dbsS2`). The proofs are given once here, parameterised
by that function: each file supplies its own `*_S2_fields` and `*_step_cases`
and keeps its old theorem names as thin applications.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] §5 after [8]: a reading at a convergecast offset takes the maximum over visitors | `dbRead_conv` | PROVED |
| one round with a nonzero level keeps `lev` and `par`, and `mx` does not decrease (for any `S2` whose fields are those of `dbRead`) | `db_step_levne_common` | PROVED |
| one round at a convergecast offset takes `mx` to the maximum over visitors (for any such `S2`) | `db_step_conv_common` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The convergecast reading: a home state (`h0 : s.away = 0`) with a nonzero level (`hl`) at offset `j = 2 * dg + 1` or `j = 2 * dg + 3` takes the maximum over itself and its visitors. -/
theorem dbRead_conv (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (h0 : s.away = 0)
    (hj : j = 2 * dg + 1 ∨ j = 2 * dg + 3) (hl : s.lev ≠ 0) :
    (dbRead dg j ph s obs).mx = max s.mx (dbChildMax obs) := by
  unfold dbRead
  rw [ite_eq_left h0, ite_eq_right (fun h => by rcases h with ⟨h1, h2, -⟩; omega), ite_eq_left ⟨hj, hl⟩]

/-- One round of `dbStep d arr l r obs` with a nonzero level (`h : (dbView r).lev ≠ 0`): the new record keeps `lev` and `par` of `(dbView r)`, and its `mx` is at least `(dbView r).mx`. Here `S2` is the read-state function (the reading plus the root's decision) and `hS2` says its `lev`, `par` and `mx` fields are those of `dbRead`, while `hcases` gives the two shapes of one round: active, with the new fields those of `S2 (dbView r) obs`, or frozen, with all fields unchanged. -/
theorem db_step_levne_common (S2 : DbState → Multiset (ℕ × ℕ) → DbState)
    (hS2 : ∀ s obs, (S2 s obs).lev =
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).lev ∧
      (S2 s obs).par =
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).par ∧
      (S2 s obs).mx =
        (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).mx)
    (hcases : ∀ d : ℕ, ∀ (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ)),
      (¬ dbCut (dbView r).info ≤ (dbView r).clk ∧
        ¬ ((dbView r).stop = true ∧ (dbView r).away = 0) ∧
        (dbView (dbStep d arr l r obs).1).lev = (S2 (dbView r) obs).lev ∧
        (dbView (dbStep d arr l r obs).1).par = (S2 (dbView r) obs).par ∧
        (dbView (dbStep d arr l r obs).1).mx = (S2 (dbView r) obs).mx ∧
        (dbView (dbStep d arr l r obs).1).stop = (S2 (dbView r) obs).stop) ∨
      ((dbCut (dbView r).info ≤ (dbView r).clk ∨
        ((dbView r).stop = true ∧ (dbView r).away = 0)) ∧
        (dbView (dbStep d arr l r obs).1).lev = (dbView r).lev ∧
        (dbView (dbStep d arr l r obs).1).par = (dbView r).par ∧
        (dbView (dbStep d arr l r obs).1).mx = (dbView r).mx ∧
        (dbView (dbStep d arr l r obs).1).stop = (dbView r).stop))
    (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h : (dbView r).lev ≠ 0) :
    (dbView (dbStep d arr l r obs).1).lev = (dbView r).lev ∧
      (dbView (dbStep d arr l r obs).1).par = (dbView r).par ∧
      (dbView r).mx ≤ (dbView (dbStep d arr l r obs).1).mx := by
  rcases hcases d arr l r obs with ⟨-, -, a1, a2, a3, -⟩ | ⟨-, a1, a2, a3, -⟩
  · obtain ⟨b1, b2, b3⟩ := hS2 (dbView r) obs
    obtain ⟨c1, c2, c3⟩ := dbRead_levne (dbDeg (dbView r).info)
      ((dbView r).clk % dbPer (dbView r).info) ((dbView r).clk / dbPer (dbView r).info)
      (dbView r) obs h
    refine ⟨by rw [a1, b1, c1], by rw [a2, b2, c2], by rw [a3, b3]; exact c3⟩
  · exact ⟨a1, a2, a3.ge⟩

/-- Convergecast step: before the cutoff (`h1`), at home (`h0`) with a level (`hl`) and at a convergecast offset (`hj`, `2 * dbDeg + 1` or `2 * dbDeg + 3`), an unstopped agent (`hs`) has its next `mx` set to exactly `max (dbView r).mx (dbChildMax obs)`. Here `S2` is the read-state function, `hS2mx` says its `mx` field is that of `dbRead`, and `hcases` gives the two shapes of one round: active, with the new fields those of `S2 (dbView r) obs`, or frozen, with all fields unchanged. -/
theorem db_step_conv_common (S2 : DbState → Multiset (ℕ × ℕ) → DbState)
    (hS2mx : ∀ s obs, (S2 s obs).mx =
      (dbRead (dbDeg s.info) (s.clk % dbPer s.info) (s.clk / dbPer s.info) s obs).mx)
    (hcases : ∀ d : ℕ, ∀ (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ)),
      (¬ dbCut (dbView r).info ≤ (dbView r).clk ∧
        ¬ ((dbView r).stop = true ∧ (dbView r).away = 0) ∧
        (dbView (dbStep d arr l r obs).1).lev = (S2 (dbView r) obs).lev ∧
        (dbView (dbStep d arr l r obs).1).par = (S2 (dbView r) obs).par ∧
        (dbView (dbStep d arr l r obs).1).mx = (S2 (dbView r) obs).mx ∧
        (dbView (dbStep d arr l r obs).1).stop = (S2 (dbView r) obs).stop) ∨
      ((dbCut (dbView r).info ≤ (dbView r).clk ∨
        ((dbView r).stop = true ∧ (dbView r).away = 0)) ∧
        (dbView (dbStep d arr l r obs).1).lev = (dbView r).lev ∧
        (dbView (dbStep d arr l r obs).1).par = (dbView r).par ∧
        (dbView (dbStep d arr l r obs).1).mx = (dbView r).mx ∧
        (dbView (dbStep d arr l r obs).1).stop = (dbView r).stop))
    (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) (hs : (dbView r).stop = false)
    (h0 : (dbView r).away = 0) (hl : (dbView r).lev ≠ 0)
    (hj : (dbView r).clk % dbPer (dbView r).info = 2 * dbDeg (dbView r).info + 1 ∨
      (dbView r).clk % dbPer (dbView r).info = 2 * dbDeg (dbView r).info + 3) :
    (dbView (dbStep d arr l r obs).1).mx = max (dbView r).mx (dbChildMax obs) := by
  rcases hcases d arr l r obs with ⟨-, -, -, -, a3, -⟩ | ⟨hc, -⟩
  · rw [a3, hS2mx]
    exact dbRead_conv _ _ _ _ _ h0 hj hl
  · rcases hc with hc | hc
    · exact absurd hc h1
    · rw [hs] at hc; exact absurd hc.1 (by decide)

end MobilityMatters.Survey.BfsAgents.DispersedAbs
