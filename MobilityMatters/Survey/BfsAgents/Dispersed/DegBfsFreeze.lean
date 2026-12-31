module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs

@[expose] public section

/-!
# bfs-agents / dispersed: success: frozen after the stop broadcast (subtask of hub task 3046)

At the phase boundary `k = 3e + 2` (inside the cutoff by hypothesis) `DbStopAt` gives the stop
flag to every agent (`2e + 2 + ⌈d / 2⌉ ≤ 3e + 2` since `d ≤ e`), and offset `0` of the phase
means every agent is home (`DbShape`). A stopped agent at home only counts its rounds (or, from
the cutoff on, keeps its record), never leaves, and keeps its level, parent port and stop flag
(`dbStep_frozen_stop`, `dbRun_frozen_succ`); induction on the round closes the proof.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] §5 after [8], success: frozen after the stop broadcast | `db_freeze` | PROVED |
| a stopped agent at home stays frozen (one round) | `dbStep_frozen_stop`, `dbRun_frozen_succ` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A stopped agent at home stays, and keeps its stop flag, home status, level and parent. -/
theorem dbStep_frozen_stop (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : (dbView r).stop = true) (h2 : (dbView r).away = 0) :
    (dbStep d arr l r obs).2 = none ∧ (dbView (dbStep d arr l r obs).1).stop = true ∧
      (dbView (dbStep d arr l r obs).1).away = 0 ∧
      (dbView (dbStep d arr l r obs).1).lev = (dbView r).lev ∧
      (dbView (dbStep d arr l r obs).1).par = (dbView r).par := by
  by_cases hc : dbCut (dbView r).info ≤ (dbView r).clk
  · simp [dbStep, hc, h1, h2]
  · simp [dbStep, hc, h1, h2, dbView_dbCode]

/-- One round of a stopped agent at home in `dbRun`. -/
theorem dbRun_frozen_succ (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) (h1 : (dbSt w info t i).stop = true) (h2 : (dbSt w info t i).away = 0) :
    (dbRun w info (t + 1) i).1 = (dbRun w info t i).1 ∧ (dbSt w info (t + 1) i).stop = true ∧
      (dbSt w info (t + 1) i).away = 0 ∧
      (dbSt w info (t + 1) i).lev = (dbSt w info t i).lev ∧
      (dbSt w info (t + 1) i).par = (dbSt w info t i).par := by
  have hrun : dbRun w info (t + 1) i = absNext dbStep w (dbRun w info t) i := rfl
  unfold dbSt at *
  rw [hrun]
  obtain ⟨hn, hs, ha, hl, hp⟩ := dbStep_frozen_stop (w.G.degree (dbRun w info t i).1)
    (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i) h1 h2
  unfold absNext
  simp only [hn]
  exact ⟨trivial, hs, ha, hl, hp⟩

/-- **Success**: from round `(3e+2) λ` on every agent is stopped at home, frozen. -/
theorem db_freeze (hS : DbShape) (hI : DbInvAll) : DbFreeze := by
  intro w hw info hP i₀ hl hK t ht i
  set K := (3 * dbEcc w i₀ + 2) * dbLam (info i₀) with hKdef
  -- the stop flag at round `K`
  have hstopK : (dbSt w info K i).stop = true := by
    have h := (hI w hw info hP i₀ hl (3 * dbEcc w i₀ + 2) hK).2.2 i
    rw [h]
    have hd : dbDist w i₀ i ≤ dbEcc w i₀ :=
      Finset.le_sup (f := fun i => dbDist w i₀ i) (Finset.mem_univ i)
    simp only [decide_eq_true_eq]
    exact ⟨hK, by omega⟩
  -- home at round `K`
  have hlam : dbLam (info i) = dbLam (info i₀) := by
    obtain ⟨dg, hdg, -⟩ := hP.2.2.2.1
    simp [dbLam, hdg]
  have hhomeK : (dbSt w info K i).away = 0 ∧ (dbRun w info K i).1 = w.start i := by
    rcases (hS w hw info hP K i).2.2.2 with h | ⟨h, -⟩
    · exact h
    · exfalso
      rw [hlam, hKdef, Nat.mul_mod_left] at h
      exact absurd h (by decide)
  -- induction from round `K`
  have key : ∀ t, K ≤ t →
      (dbRun w info t i).1 = w.start i ∧ (dbSt w info t i).stop = true ∧
        (dbSt w info t i).away = 0 ∧
        (dbSt w info t i).lev = (dbSt w info K i).lev ∧
        (dbSt w info t i).par = (dbSt w info K i).par := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨hhomeK.2, hstopK, hhomeK.1, rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨hpos, hs, ha, hlv, hpr⟩ := ih
      obtain ⟨h1, h2, h3, h4, h5⟩ := dbRun_frozen_succ w info n i hs ha
      exact ⟨h1.trans hpos, h2, h3, h4.trans hlv, h5.trans hpr⟩
  obtain ⟨h1, h2, -, h4, h5⟩ := key t ht
  exact ⟨h1, h2, h4, h5⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
