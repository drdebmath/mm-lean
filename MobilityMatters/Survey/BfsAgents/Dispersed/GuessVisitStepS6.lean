module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStamp

@[expose] public section

/-!
# bfs-agents / dispersed: stage S6 and the idle rest of the phase (GuessVisitStepS6.lean, gvStep_s6) (subtask of hub task 3177)

[Chand2025Trees] Alg. 2-6, one phase of gvProg; definitions in GuessVisitStepDefs.lean and GuessVisitDefs.lean (stages S1-S6 in its docstring).

Proof: at offset `E5` every agent is active (its label fits, `ok = false`, the phase is `< gvP B`
and `gvFit L B`), so one round applies `gvS6` (`gvStepS6_stage_s6`, `gvStepS6_run_s6`); at the
offsets in `(E5, Phi)` the stage update is the identity (`gvStepS6_stage_idle`), so only the
clock advances (`gvStepS6_run_idle`); `gvS6` changes only the parent port (`gvStepS6_fields`).
One round of the run is `gvStamp_st_succ` (GuessVisitStamp.lean).

| source | Lean name | status |
|---|---|---|
| Alg. 2-6, one phase | `gvStep_s6` | PROVED |
| `gvS6` keeps the length, budget, flag and clock | `gvStepS6_fields` | PROVED (helper) |
| stage update at offset `E5` / after it | `gvStepS6_stage_s6`, `gvStepS6_stage_idle` | PROVED (helpers) |
| one round at offset `E5` / after it | `gvStepS6_run_s6`, `gvStepS6_run_idle` | PROVED (helpers) |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- `gvS6` changes only the parent port. -/
theorem gvStepS6_fields (l : ℕ) (x : GvState) (st : ℕ) :
    (gvS6 l x st).L = x.L ∧ (gvS6 l x st).B = x.B ∧ (gvS6 l x st).ok = x.ok ∧
      (gvS6 l x st).clk = x.clk := by
  unfold gvS6
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The stage offsets are ordered: for every length `L` and budget `B`, `gvT B ≤ gvE2 L B ≤ gvE3 L B ≤ gvE4 L B ≤ gvE5 L B`. Each offset is the previous one plus a nonnegative term, so each inequality is `Nat.le_add_right` after unfolding. It is used to settle the branch conditions of `gvStage` in `gvStepS6_stage_s6` and `gvStepS6_stage_idle`. -/
theorem gvStepS6_le (L B : ℕ) :
    gvT B ≤ gvE2 L B ∧ gvE2 L B ≤ gvE3 L B ∧ gvE3 L B ≤ gvE4 L B ∧ gvE4 L B ≤ gvE5 L B := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gvE2; exact Nat.le_add_right _ _
  · unfold gvE3; exact Nat.le_add_right _ _
  · unfold gvE4; exact Nat.le_add_right _ _
  · unfold gvE5; exact Nat.le_add_right _ _

/-- At offset `E5` the stage update is the merge `gvS6`. -/
theorem gvStepS6_stage_s6 (d l : ℕ) (y : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (h : y.clk % gvPhi y.B = gvE5 y.L y.B) :
    gvStage d l y me obs = gvS6 l y (y.clk / gvPhi y.B + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := gvStepS6_le y.L y.B
  unfold gvStage
  split_ifs <;> first | rfl | omega

/-- After offset `E5` the stage update is the identity. -/
theorem gvStepS6_stage_idle (d l : ℕ) (y : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (h : gvE5 y.L y.B < y.clk % gvPhi y.B) :
    gvStage d l y me obs = y := by
  obtain ⟨h1, h2, h3, h4⟩ := gvStepS6_le y.L y.B
  unfold gvStage
  split_ifs <;> first | rfl | omega

/-- An active agent at offset `E5` applies `gvS6`. -/
theorem gvStepS6_run_s6 (w : GraphAgentInstance) (L B k : ℕ) (i : Fin w.team)
    (hl : w.labels i < 2 ^ L) (hfit : gvFit L B) (hk : k / gvPhi B < gvP B)
    (hr : k % gvPhi B = gvE5 L B) (hL : (gvSt w L B k i).L = L) (hB : (gvSt w L B k i).B = B)
    (hok : (gvSt w L B k i).ok = false) (hclk : (gvSt w L B k i).clk = k) :
    gvSt w L B (k + 1) i =
      { gvS6 (w.labels i) (gvSt w L B k i) (k / gvPhi B + 1) with clk := k + 1 } := by
  have hon : gvOn (gvSt w L B k i) = true := by
    simp [gvOn, hL, hB, hclk, hfit, hk]
  rw [gvStamp_st_succ,
    ite_eq_left (show w.labels i < 2 ^ (gvSt w L B k i).L ∧ (gvSt w L B k i).ok = false from
      ⟨by rw [hL]; exact hl, hok⟩), ite_eq_left hon,
    gvStepS6_stage_s6 _ _ _ _ _ (by rw [hL, hB, hclk]; exact hr), hclk, hB]

/-- An active agent after offset `E5` only advances its clock. -/
theorem gvStepS6_run_idle (w : GraphAgentInstance) (L B k : ℕ) (i : Fin w.team)
    (hl : w.labels i < 2 ^ L) (hfit : gvFit L B) (hk : k / gvPhi B < gvP B)
    (hr : gvE5 L B < k % gvPhi B) (hL : (gvSt w L B k i).L = L) (hB : (gvSt w L B k i).B = B)
    (hok : (gvSt w L B k i).ok = false) (hclk : (gvSt w L B k i).clk = k) :
    gvSt w L B (k + 1) i = { gvSt w L B k i with clk := k + 1 } := by
  have hon : gvOn (gvSt w L B k i) = true := by
    simp [gvOn, hL, hB, hclk, hfit, hk]
  rw [gvStamp_st_succ,
    ite_eq_left (show w.labels i < 2 ^ (gvSt w L B k i).L ∧ (gvSt w L B k i).ok = false from
      ⟨by rw [hL]; exact hl, hok⟩), ite_eq_left hon,
    gvStepS6_stage_idle _ _ _ _ _ (by rw [hL, hB, hclk]; exact hr), hclk]

/-- Stage S6 and the idle rest of the phase. -/
theorem gvStep_s6 (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (h1 : GvAtS1 w L B ph rt dd)
    (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ) (h2 : GvAtS2 w L B ph lb lp)
    (aw ap : Fin w.team → WithTop ℕ) (ao : Fin w.team → Bool) (h3 : GvAtS3 w L B ph aw ap ao)
    (h4 : GvAtS4 w L B ph rt aw) (h5 : GvAtS5 w L B ph rt lb lp aw ap) :
    GvAtS6 w L B ph := by
  obtain ⟨_, _, hfits, _, _, hfit, hph, hgood, _⟩ := hc
  have hfit' : gvE5 L B < gvPhi B := hfit
  have hΦ : 0 < gvPhi B := lt_of_le_of_lt (Nat.zero_le _) hfit'
  have hdm : ∀ r, r < gvPhi B →
      (ph * gvPhi B + r) / gvPhi B = ph ∧ (ph * gvPhi B + r) % gvPhi B = r := by
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_right r ph hΦ, Nat.div_eq_of_lt hr, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  intro i
  obtain ⟨c, sd, md, ml, h3i⟩ := h3 i
  obtain ⟨hok0, hL0, hB0, -⟩ := hgood.1 i
  have hx : (gvSt w L B (ph * gvPhi B + gvE5 L B) i).L = L ∧
      (gvSt w L B (ph * gvPhi B + gvE5 L B) i).B = B ∧
      (gvSt w L B (ph * gvPhi B + gvE5 L B) i).ok = false ∧
      (gvSt w L B (ph * gvPhi B + gvE5 L B) i).clk = ph * gvPhi B + gvE5 L B := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [h5 i, h4 i, h3i, h2 i, h1 i, hL0, hB0, hok0]
  obtain ⟨hxL, hxB, hxok, hxclk⟩ := hx
  have hclaim : ∀ m, 1 ≤ m → gvE5 L B + m ≤ gvPhi B →
      gvSt w L B (ph * gvPhi B + gvE5 L B + m) i =
        { gvS6 (w.labels i) (gvSt w L B (ph * gvPhi B + gvE5 L B) i) (ph + 1) with
          clk := ph * gvPhi B + gvE5 L B + m } := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hm
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        show gvSt w L B (ph * gvPhi B + gvE5 L B + 1) i = _
        rw [gvStepS6_run_s6 w L B _ i (hfits i) hfit
          (by rw [(hdm _ hfit').1]; exact hph) (hdm _ hfit').2 hxL hxB hxok hxclk,
          (hdm _ hfit').1]
      · have hm' : gvE5 L B + m < gvPhi B := by omega
        have ih' := ih h0 (by omega)
        have hs := gvStepS6_fields (w.labels i) (gvSt w L B (ph * gvPhi B + gvE5 L B) i) (ph + 1)
        have hk : ph * gvPhi B + gvE5 L B + m = ph * gvPhi B + (gvE5 L B + m) := by omega
        show gvSt w L B (ph * gvPhi B + gvE5 L B + m + 1) i = _
        rw [gvStepS6_run_idle w L B _ i (hfits i) hfit
          (by rw [hk, (hdm _ hm').1]; exact hph) (by rw [hk, (hdm _ hm').2]; omega)
          (by rw [ih']; exact hs.1.trans hxL) (by rw [ih']; exact hs.2.1.trans hxB)
          (by rw [ih']; exact hs.2.2.1.trans hxok) (by rw [ih']), ih']
        rfl
  have he : (ph + 1) * gvPhi B = ph * gvPhi B + gvE5 L B + (gvPhi B - gvE5 L B) := by
    rw [Nat.succ_mul]; omega
  rw [he]
  exact hclaim _ (by omega) (by omega)

end MobilityMatters.Survey.BfsAgents.DispersedAbs
