module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStamp

@[expose] public section

/-!
# bfs-agents / dispersed: a stamped agent has its flag lowered up to S4 (subtask of hub task 3175)

Flags are raised only in `gvS4` (offsets `[E3, E4)`), and an agent with its flag raised keeps its record, so its stamp is at most the phase in which it raised the flag.

The proof is an invariant over the macro round `k` (`gvSuccOk_inv`): a raised flag was raised
at some clock `c < k` with `E3 ≤ c % Φ` (only `gvS4` raises it, `gvOk_stage`; `gvUpd` keeps a
record whose flag is raised), and the stamp is then `c / Φ + 1`. At a round `k` with
`k % Φ ≤ E3`, the phase `k / Φ` differs from `c / Φ`, so the stamp is not `k / Φ + 1`.
It uses `gvStamp_inv0` and `gvStamp_st_succ` (GuessVisitStamp.lean).

| source | Lean name | status |
|---|---|---|
| flags raised only in S4 | `gvOk_stage`, `gvSuccOk_inv` | PROVED |
| flags raised only in S4 | `gvSucc_ok` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- `S4` keeps the stamp and changes the flag only for an agent stamped `st`. -/
theorem gvOk_s4 (x : GvState) (st : ℕ) (me : Option ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    (gvS4 x st me obs).fst = x.fst ∧ ((gvS4 x st me obs).ok = x.ok ∨ x.fst = st) := by
  unfold gvS4
  split_ifs <;> (repeat' split) <;> simp_all

/-- A stage raises the flag only in `S4` (offsets `≥ E3`), stamped with the current phase. -/
theorem gvOk_stage (d l : ℕ) (x : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    (gvStage d l x me obs).ok = x.ok ∨
      (gvE3 x.L x.B ≤ x.clk % gvPhi x.B ∧
        (gvStage d l x me obs).fst = x.clk / gvPhi x.B + 1) := by
  unfold gvStage
  split_ifs with h1 h2 h3 h4 h5 h6
  · left; unfold gvS1; (repeat' split) <;> simp_all
  · left; unfold gvS2; (repeat' split) <;> simp_all
  · left; unfold gvS3; (repeat' split) <;> simp_all
  · left; rfl
  · obtain ⟨hf, hok⟩ := gvOk_s4 x (x.clk / gvPhi x.B + 1) me obs
    rcases hok with hok | hok
    · exact Or.inl hok
    · exact Or.inr ⟨by omega, hf.trans hok⟩
  · left; unfold gvS5; (repeat' split) <;> simp_all
  · left; unfold gvS6; (repeat' split) <;> simp_all
  · left; rfl

/-- **The invariant**: a raised flag was raised at a clock `c < k` with `E3 ≤ c % Φ`, and the
stamp is `c / Φ + 1`. -/
theorem gvSuccOk_inv (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) :
    ∀ (k : ℕ) (i : Fin w.team), (gvSt w L B k i).ok = true →
      ∃ c < k, gvE3 L B ≤ c % gvPhi B ∧ (gvSt w L B k i).fst = c / gvPhi B + 1
  | 0, i, h => by
    have h0 : gvRun w L B 0 i = encGuess L B := rfl
    simp [gvSt, h0, gvView_encGuess B hL, gvInit] at h
  | k + 1, i, h => by
    have ih := gvSuccOk_inv w L B hL k i
    by_cases hl : w.labels i < 2 ^ L
    · obtain ⟨hL', hB', hclk, -⟩ := (gvStamp_inv0 w L B hL k i).2 hl
      rw [gvStamp_st_succ] at h ⊢
      by_cases hc : w.labels i < 2 ^ (gvSt w L B k i).L ∧ (gvSt w L B k i).ok = false
      · rw [ite_eq_left hc] at h ⊢
        by_cases hon : gvOn (gvSt w L B k i) = true
        · rw [ite_eq_left hon] at h ⊢
          rcases gvOk_stage (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i)
              (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) with
            h1 | ⟨h1, h2⟩
          · simp only at h
            rw [h1, hc.2] at h
            exact absurd h Bool.false_ne_true
          · rw [hL', hB', hclk hc.2] at h1
            rw [hB', hclk hc.2] at h2
            exact ⟨k, Nat.lt_succ_self k, h1, h2⟩
        · rw [ite_eq_right hon] at h
          simp only at h
          rw [hc.2] at h
          exact absurd h Bool.false_ne_true
      · rw [ite_eq_right hc] at h ⊢
        obtain ⟨c, hc1, hc2⟩ := ih h
        exact ⟨c, by omega, hc2⟩
    · have hu := gvStamp_unfit_succ w L B k hL i ((gvStamp_inv0 w L B hL k i).1 hl) hl
      simp [gvSt, hu, gvView_encGuess B hL, gvInit] at h

/-- Up to the start of the broadcast `S4`, an agent stamped with the phase has its flag lowered. -/
theorem gvSucc_ok (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) (hfit : gvFit L B)
    (k : ℕ) (i : Fin w.team) (hk : k % gvPhi B ≤ gvE3 L B)
    (hf : (gvSt w L B k i).fst = k / gvPhi B + 1) : (gvSt w L B k i).ok = false := by
  cases hok : (gvSt w L B k i).ok
  · rfl
  · exfalso
    obtain ⟨c, hck, hE3, hfc⟩ := gvSuccOk_inv w L B hL k i hok
    have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
    have hq : c / gvPhi B = k / gvPhi B := by omega
    have hc := Nat.mod_add_div c (gvPhi B)
    have hkk := Nat.mod_add_div k (gvPhi B)
    rw [hq] at hc
    generalize gvPhi B * (k / gvPhi B) = m at hc hkk
    omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs
