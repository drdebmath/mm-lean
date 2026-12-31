module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSched
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitRec
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitFrozen
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStamp
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSuccess
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSafe
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStep
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitFinal
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitLive

@[expose] public section

/-!
# bfs-agents / dispersed: the election for one guess in the visit model (subtask of hub task 3038)

Proves `VGuessSpec` (GuessDefs.lean): [Chand2025Trees] Alg. 1-6 (Thm 4.7) and the aggregation
of §4.3 for a guessed length `L` and a budget `B`, as a program of the visit model.

| Source | Lean name | Status |
|---|---|---|
| [Chand2025Trees] Alg. 1-6, Thm 4.7 (one guess, visit model) | `exists_vGuessSpec` | PROVED (with the coordinator-approved cap `L ≤ 6 * Nat.log2 n + 18` of `VGuessSpec`, 7 Dec ruling) |
| helper: port degree at most n | `degree_le_n`, `gvc_maxDeg_le_n` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The largest degree is at most `n`. -/
theorem gvc_maxDeg_le_n (w : GraphAgentInstance) : maxDeg w ≤ w.n :=
  Finset.sup_le fun v _ => degree_le_n w v

/-- Enlarging the constant keeps the bound. -/
theorem gvc_mono (C D X : ℕ) : C * X + C ≤ (C + D) * X + (C + D) := by
  have : C * X ≤ (C + D) * X := Nat.mul_le_mul_right X (Nat.le_add_right C D)
  omega

/-- [Chand2025Trees] Alg. 1-6 and §4.3 for one guessed length, in the visit model. -/
theorem exists_vGuessSpec : VGuessSpec := by
  obtain ⟨C1, hC1⟩ := gv_sched
  obtain ⟨C2, hC2⟩ := gv_rec
  have hF := gv_frozen
  have hS := gv_stamp
  have hSafe := gv_safe_of hF hS (gv_success_of hS)
  have hLive := gv_live_of hF (gv_step_of hF hS) (gv_final_of hF hS)
  refine ⟨gvProg, gvOk, gvInfo, C1 + C2, ?_⟩
  intro w hw L B hL hB
  obtain ⟨h1, h2⟩ := hSafe w hw L B hL hB
  refine ⟨h1, h2, ?_, ?_⟩
  · intro hfit hLn hbud
    have hn : 1 ≤ w.n := by have := w.hteam; rw [hw.2] at this; exact this
    have hb1 : C1 * (w.n * Nat.log2 w.n + maxDeg w * L * Nat.log2 w.n) + C1 ≤ B :=
      le_trans (gvc_mono C1 C2 _) hbud
    obtain ⟨hK, hT, hP, hFit⟩ := hC1 w.n (maxDeg w) L B hn (gvc_maxDeg_le_n w) hL hLn hb1
    exact hLive w hw L B hL hfit hK hT hP hFit
  · intro k hk i
    exact le_trans (hC2 w hw L B hL k hk i) (gvc_mono C2 C1 _ |>.trans_eq (by ring))

end MobilityMatters.Survey.BfsAgents.DispersedAbs
