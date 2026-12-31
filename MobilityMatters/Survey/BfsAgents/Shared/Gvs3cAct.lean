module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStamp

@[expose] public section

/-!
# bfs-agents / dispersed: an active agent takes one stage (Gvs3cAct.lean)

Shared proof of the one-round step of an active agent of `gvProg`, used by `gvS3c_act`
(GuessVisitStepS3.lean) and `gvCast_act` (GuessVisitSuccessCast.lean) in [Chand2025Trees]
Alg. 2-6. Factored out by hub task 5099 (cleanup); both old names remain as one-line
applications. No survey claim.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] Alg. 2-6, one round of an active agent | `gvAct_step` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- An active agent takes one stage. -/
theorem gvAct_step (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) (hfit : gvFit L B) (k : ℕ)
    (hP : k / gvPhi B < gvP B) (i : Fin w.team) (hl : w.labels i < 2 ^ L)
    (hok : (gvSt w L B k i).ok = false) :
    (gvSt w L B k i).clk = k ∧ (gvSt w L B k i).L = L ∧ (gvSt w L B k i).B = B ∧
    gvSt w L B (k + 1) i =
      { gvStage (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i)
          (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) with
        clk := k + 1 } := by
  obtain ⟨hL', hB', hclk, -⟩ := (gvStamp_inv0 w L B hL k i).2 hl
  have hon : gvOn (gvSt w L B k i) = true := by simp [gvOn, hB', hclk hok, hfit, hP, hL']
  refine ⟨hclk hok, hL', hB', ?_⟩
  rw [gvStamp_st_succ, ite_eq_left ⟨by rw [hL']; exact hl, hok⟩, ite_eq_left hon, hclk hok]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
