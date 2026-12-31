module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs

@[expose] public section

/-!
# bfs-agents / dispersed: failure: no stop before the cutoff (subtask of hub task 3046)

When `R < (3e+2) λ`, no agent is stopped up to round `R`. By induction on the round `t ≤ R`:
a round `t = k λ` is a phase boundary with `k λ ≤ R`, where `DbStopAt k` (from `DbInvAll`) gives
`stop = false` since `(3e+2) λ ≤ R` fails. Any other round `t + 1` follows a round `t < R` whose
offset is not `λ - 1`, so the root's decision is not taken, and reading only copies the stop flag
of a co-located agent, none of which is stopped in round `t` (`dbNS_sees`). All agents share
`λ` and `R` (`LeaderPost`).

| source | Lean name | status |
|---|---|---|
| reading keeps an unset stop flag | `dbNS_read_stop`, `dbNS_sees` | PROVED |
| one round off the decision offset keeps the stop flag unset | `dbNS_step_stop`, `dbNS_mod` | PROVED |
| [Chand2025Trees] §5 after [8], failure: no stop before the cutoff | `db_noStop` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Reading keeps the stop flag unset when no co-located agent at home is stopped. -/
theorem dbNS_read_stop (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ))
    (hs : s.stop = false) (ho : dbSeesStop obs = false) :
    (dbRead dg j ph s obs).stop = false := by
  unfold dbRead; split_ifs <;> simp [hs, ho]

/-- One step off the decision offset keeps the stop flag unset. -/
theorem dbNS_step_stop (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) (hs : (dbView r).stop = false)
    (hj : ¬ (dbView r).clk % dbPer (dbView r).info = dbPer (dbView r).info - 1)
    (ho : dbSeesStop obs = false) :
    (dbView (dbStep d arr l r obs).1).stop = false := by
  have hs' : ¬ ((dbView r).stop = true ∧ (dbView r).away = 0) := by simp [hs]
  have hR := dbNS_read_stop (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
    ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs hs ho
  unfold dbStep
  dsimp only
  rw [ite_eq_right h1, ite_eq_right hs', ite_eq_right hj]
  by_cases ha : (dbView r).away ≠ 0
  · rw [ite_eq_left ha, dbView_dbCode]; exact hR
  · rw [ite_eq_right ha]
    split
    · split_ifs <;> (rw [dbView_dbCode]; exact hR)
    · rw [dbView_dbCode]; exact hR

/-- No co-located agent is seen stopped when nobody is stopped. -/
theorem dbNS_sees (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × ℕ) (i : Fin w.team)
    (h : ∀ j, (dbView (c j).2).stop = false) : dbSeesStop (absObs w c i) = false := by
  unfold dbSeesStop absObs
  rw [decide_eq_false_iff_not, not_not, Multiset.filter_eq_nil]
  intro p hp
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hp
  simp [h j]

/-- The offset before a non-boundary round is not the last one. -/
theorem dbNS_mod (t L : ℕ) (hL : 1 ≤ L) (h : ¬ (t + 1) % L = 0) : ¬ t % L = L - 1 := by
  intro hj; apply h
  have h1 := Nat.div_add_mod t L
  have e : t + 1 = L * (t / L + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    generalize L * (t / L) = a at h1 ⊢
    omega
  rw [e, Nat.mul_mod_right]

/-- **Failure**: when `R < (3e+2) λ` nobody is stopped up to round `R`. -/
theorem db_noStop (hS : DbShape) (hI : DbInvAll) : DbNoStop := by
  intro w hw info hpost i₀ hl hR
  have hp := hpost
  obtain ⟨_, hsz, hed, ⟨dg, hdg, -⟩, -⟩ := hp
  have hlam : ∀ i, dbLam (info i) = dbLam (info i₀) := fun i => by simp [dbLam, hdg]
  have hcut : ∀ i, dbR (info i) = dbR (info i₀) := fun i => by simp [dbR, hsz, hed]
  have hB : ∀ k, k * dbLam (info i₀) ≤ dbR (info i₀) →
      ∀ i, (dbSt w info (k * dbLam (info i₀)) i).stop = false := by
    intro k hk i
    rw [(hI w hw info hpost i₀ hl k hk).2.2 i]
    exact decide_eq_false (fun h => absurd h.1 (not_le.mpr hR))
  have hL : 1 ≤ dbLam (info i₀) := by unfold dbLam; omega
  have key : ∀ t, t ≤ dbR (info i₀) → ∀ i, (dbSt w info t i).stop = false := by
    intro t
    induction t with
    | zero =>
      intro _ i
      have := hB 0 (by simp) i
      simpa using this
    | succ t ih =>
      intro ht i
      by_cases hm : (t + 1) % dbLam (info i₀) = 0
      · have e : (t + 1) / dbLam (info i₀) * dbLam (info i₀) = t + 1 :=
          Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
        have := hB ((t + 1) / dbLam (info i₀)) (by rw [e]; exact ht) i
        rwa [e] at this
      · have ih' := ih (by omega)
        obtain ⟨hinf, hclk, -⟩ := hS w hw info hpost t i
        have hct : (dbSt w info t i).clk = t := by rw [hclk, hcut]; omega
        have hP : dbPer (dbSt w info t i).info = dbLam (info i₀) := by
          rw [hinf, dbPer_encInfo, hlam]
        have hC : dbCut (dbSt w info t i).info = dbR (info i₀) := by
          rw [hinf, dbCut_encInfo, hcut]
        show (dbView (absNext dbStep w (dbRun w info t) i).2).stop = false
        unfold absNext
        dsimp only
        apply dbNS_step_stop
        · show ¬ dbCut (dbSt w info t i).info ≤ (dbSt w info t i).clk
          rw [hC, hct]; omega
        · exact ih' i
        · show ¬ (dbSt w info t i).clk % dbPer (dbSt w info t i).info =
            dbPer (dbSt w info t i).info - 1
          rw [hct, hP]; exact dbNS_mod t _ hL hm
        · exact dbNS_sees w _ i ih'
  intro t ht i
  exact key t ht i

end MobilityMatters.Survey.BfsAgents.DispersedAbs
