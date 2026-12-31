module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs

@[expose] public section

/-!
# bfs-agents / dispersed: the move of stage S4 (Gvfins4Act.lean)

Shared proof of the `S4` move used by `gvFinS4_act` (GuessVisitFinalS4.lean) and `gvS4_act`
(GuessVisitStepS4.lean) in [Chand2025Trees] Alg. 2-6: between offsets `E3` and `E4` of a phase, a
stamped agent without the decision visits its parent. Factored out by hub task 5097 (cleanup);
both old names remain as one-line applications. No survey claim.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] Alg. 2-6, stage S4 move | `gvAct_s4` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

/-- The move of `S4`: a stamped agent without the decision visits its parent. -/
theorem gvAct_s4 (d l : ℕ) (x : GvState) (hl : l < 2 ^ x.L) (hok : x.ok = false)
    (hon : gvOn x = true) (h1 : gvE3 x.L x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE4 x.L x.B) :
    gvAct d l x = if x.fst = x.clk / gvPhi x.B + 1 ∧ x.dst ≠ x.clk / gvPhi x.B + 1
      then x.par else none := by
  have hT : gvT x.B ≤ gvE2 x.L x.B := by unfold gvE2; omega
  have hT3 : gvE2 x.L x.B ≤ gvE3 x.L x.B := by unfold gvE3; omega
  unfold gvAct
  rw [ite_eq_left ⟨hl, hok, hon⟩, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left h2]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
