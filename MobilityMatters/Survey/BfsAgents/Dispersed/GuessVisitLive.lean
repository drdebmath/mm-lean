module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs

@[expose] public section

/-!
# bfs-agents / dispersed: liveness of gvProg (GuessVisitLive.lean, gv_live_of) (subtask of hub task 3073)

Proves `GvLive` from `GvFrozen`, `GvStep` and `GvFinal`: under the schedule facts every flag is raised in macro round `B / 2`.

| source | Lean name | status |
|---|---|---|
| Thm 4.7 for one guess | `gv_live_of` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- In macro round `0` every agent holds the initial state. -/
theorem gvSt_zero (w : GraphAgentInstance) {L : ℕ} (B : ℕ) (hL : 0 < L) (i : Fin w.team) :
    gvSt w L B 0 i = gvInit L B := by
  show gvView (encGuess L B) = gvInit L B
  exact gvView_encGuess B hL

/-- Round `0` is a good start of phase `0`: every agent is a root. -/
theorem gvGood_zero (w : GraphAgentInstance) {L : ℕ} (B : ℕ) (hL : 0 < L) : GvGood w L B 0 := by
  have h0 : ∀ i, gvSt w L B (0 * gvPhi B) i = gvInit L B := by
    intro i; rw [Nat.zero_mul]; exact gvSt_zero w B hL i
  refine ⟨fun i => ?_, fun _ => 0, fun i => ⟨?_, fun j hj => ?_⟩⟩
  · rw [h0 i]; simp [gvInit]
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (w.start i).isLt
  · exfalso
    obtain ⟨p, hp, -⟩ := hj
    rw [h0 i] at hp
    simp [gvInit] at hp

/-- A good start has a root (an agent of least depth), when some agent exists. -/
theorem gvRoots_pos (w : GraphAgentInstance) (L B ph : ℕ) (hG : GvGood w L B ph)
    (i0 : Fin w.team) : 0 < (gvRoots w L B (ph * gvPhi B)).card := by
  obtain ⟨h1, dp, hdp⟩ := hG
  obtain ⟨i, -, hmin⟩ := Finset.exists_min_image Finset.univ dp ⟨i0, Finset.mem_univ _⟩
  apply Finset.card_pos.mpr
  refine ⟨i, ?_⟩
  simp only [gvRoots, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases (h1 i).2.2.2.2.2.2 with h | ⟨j, hj⟩
  · exact h
  · have e1 := (hdp i).2 j hj
    have e2 := hmin j (Finset.mem_univ _)
    omega

/-- All phases end by macro round `B / 2`. -/
theorem gvP_mul_gvPhi_le (B : ℕ) : gvP B * gvPhi B ≤ B / 2 := by
  unfold gvP gvPhi
  calc Nat.size B * (B / (2 * (Nat.size B + 1)))
      ≤ (Nat.size B + 1) * (B / 2 / (Nat.size B + 1)) := by
        rw [Nat.div_div_eq_div_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ B / 2 := Nat.mul_div_le _ _

/-- A raised flag keeps the record for ever. -/
theorem gv_ok_persist (hF : GvFrozen) (w : GraphAgentInstance) {L B : ℕ} (hL : 0 < L)
    (i : Fin w.team) (k : ℕ) (hk : gvOk (gvRun w L B k i) = true) :
    ∀ m, gvRun w L B (k + m) i = gvRun w L B k i := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, (hF w L B hL (k + m) i).2 (by rw [ih]; exact hk), ih]

/-- The halving descent: up to phase `ph`, either a good start with at most one root was
reached, or phase `ph` starts well with `roots · 2^ph ≤ team`. -/
theorem gv_descent (hS : GvStep) (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ)
    (hL : 0 < L) (hfit : Fits w L) (hK : maxDeg w ≤ gvK L B) (hT : 2 * w.n + 2 ≤ gvT B)
    (hE : gvFit L B) :
    ∀ ph, ph < gvP B → ∃ q ≤ ph, GvGood w L B q ∧
      ((gvRoots w L B (q * gvPhi B)).card ≤ 1 ∨
        (q = ph ∧ (gvRoots w L B (q * gvPhi B)).card * 2 ^ q ≤ w.team)) := by
  intro ph
  induction ph with
  | zero =>
    intro _
    refine ⟨0, le_rfl, gvGood_zero w B hL, Or.inr ⟨rfl, ?_⟩⟩
    simpa using Finset.card_le_univ (gvRoots w L B (0 * gvPhi B))
  | succ ph ih =>
    intro hph
    obtain ⟨q, hq, hG, h⟩ := ih (by omega)
    rcases h with h | ⟨hqe, h⟩
    · exact ⟨q, by omega, hG, Or.inl h⟩
    · rw [hqe] at hG h
      by_cases h1 : (gvRoots w L B (ph * gvPhi B)).card ≤ 1
      · exact ⟨ph, by omega, hG, Or.inl h1⟩
      · obtain ⟨hG', h2⟩ := hS w hw L B hL hfit hK hT hE ph (by omega) hG (by omega)
        refine ⟨ph + 1, le_rfl, hG', Or.inr ⟨rfl, ?_⟩⟩
        calc (gvRoots w L B ((ph + 1) * gvPhi B)).card * 2 ^ (ph + 1)
            = 2 * (gvRoots w L B ((ph + 1) * gvPhi B)).card * 2 ^ ph := by
              rw [Nat.pow_succ]; ac_rfl
          _ ≤ (gvRoots w L B (ph * gvPhi B)).card * 2 ^ ph := Nat.mul_le_mul_right _ h2
          _ ≤ w.team := h

/-- Every flag is raised by macro round `B / 2`. -/
theorem gv_live_of (hF : GvFrozen) (hS : GvStep) (hE : GvFinal) : GvLive := by
  intro w hw L B hL hfit hK hT hP hfit' i
  have hlt : w.team < 2 ^ (Nat.log2 w.n + 1) := hw.2 ▸ Nat.lt_log2_self
  obtain ⟨q, hq, hG, h⟩ := gv_descent hS w hw L B hL hfit hK hT hfit' (Nat.log2 w.n + 1)
    (by omega)
  have hc1 : (gvRoots w L B (q * gvPhi B)).card ≤ 1 := by
    rcases h with h | ⟨hqe, h⟩
    · exact h
    · rw [← hqe] at hlt
      by_contra hc
      have h3 := Nat.mul_le_mul_right (2 ^ q)
        (show 1 ≤ (gvRoots w L B (q * gvPhi B)).card by omega)
      rw [Nat.one_mul] at h3
      omega
  have hc0 := gvRoots_pos w L B q hG i
  have hall := hE w hw L B hL hfit hK hT hfit' q (by omega) hG (by omega)
  have hk : (q + 1) * gvPhi B ≤ B / 2 :=
    le_trans (Nat.mul_le_mul_right _ (by omega : q + 1 ≤ gvP B)) (gvP_mul_gvPhi_le B)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [hm, gv_ok_persist hF w hL i _ (hall i) m]
  exact hall i

end MobilityMatters.Survey.BfsAgents.DispersedAbs
