module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSafeInv
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSafeFirst
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSafeWave
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSafePost

@[expose] public section

/-!
# bfs-agents / dispersed: agreement and LeaderPost of gvProg (GuessVisitSafe.lean, gv_safe_of) (subtask of hub task 3073)

Proves `GvSafe` from `GvFrozen`, `GvStamp` and `GvSuccess`: in macro round `B / 2` the flags agree and a raised flag certifies a `LeaderPost`.

If some flag is raised by round `B / 2`, take the first round `k + 1` with a flag: it was raised by a
root's success decision at offset `gvE3` of an active phase `ph` (`gv_first_raise`); `GvSuccess`
gives exact counts; the broadcast of S4 gives every agent the flag, the root's counts and its
parent port by offset `gvE4` (`gv_wave`); flagged agents are frozen (`GvFrozen`) and
`gvP B * gvPhi B ≤ B / 2`, so round `B / 2` shows the same; the leader is the only root (`GvStamp`,
distinct labels), and `gv_post_of_counts` gives the `LeaderPost`. Otherwise no flag is raised.

| source | Lean name | status |
|---|---|---|
| agreement, LeaderPost (S4) | `gv_safe_of` | PROVED (from the pieces `gv_inv`, `gv_first_raise`, `gv_wave`, `gv_post_of_counts`, hub tasks 3187-3190) |
| phases end by `B / 2` | `gvP_mul_gvPhi_le` | PROVED |
| flagged agents keep their record | `gv_frozen_from` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The phases end by macro round `B / 2`. -/
theorem gvP_mul_gvPhi_le (B : ℕ) : gvP B * gvPhi B ≤ B / 2 := by
  unfold gvP gvPhi
  have h1 : 2 * (Nat.size B + 1) * (B / (2 * (Nat.size B + 1))) ≤ B :=
    Nat.mul_div_le B (2 * (Nat.size B + 1))
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith [h1, Nat.zero_le (B / (2 * (Nat.size B + 1)))]

/-- A raised flag keeps the record. -/
theorem gv_frozen_from (hF : GvFrozen) {w : GraphAgentInstance} {L B : ℕ} (hL : 0 < L)
    {a : ℕ} {i : Fin w.team} (ha : (gvSt w L B a i).ok = true) :
    ∀ b, a ≤ b → gvRun w L B b i = gvRun w L B a i := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b _ ih =>
    have h : gvOk (gvRun w L B b i) = true := by
      show (gvView (gvRun w L B b i)).ok = true
      rw [ih]; exact ha
    rw [(hF w L B hL b i).2 h, ih]

/-- No flag in macro round `0`. -/
theorem gvSt_zero_ok (w : GraphAgentInstance) {L : ℕ} (B : ℕ) (hL : 0 < L) (i : Fin w.team) :
    (gvSt w L B 0 i).ok = false := by
  show (gvView (encGuess L B)).ok = false
  rw [gvView_encGuess B hL]; rfl

/-- Agreement and `LeaderPost`. -/
theorem gv_safe_of (hF : GvFrozen) (hS : GvStamp) (hU : GvSuccess) : GvSafe := by
  classical
  intro w hw L B hL hB
  by_cases hany : ∃ i, (gvSt w L B (B / 2) i).ok = true
  swap
  · have hf : ∀ i, gvOk (gvRun w L B (B / 2) i) = false := fun i => by
      show (gvSt w L B (B / 2) i).ok = false
      simpa using not_exists.mp hany i
    refine ⟨fun i j => by rw [hf i, hf j], fun ⟨i, hi⟩ => ?_⟩
    rw [hf i] at hi; exact absurd hi (by simp)
  have hex : ∃ k, ∃ i, (gvSt w L B k i).ok = true := ⟨B / 2, hany⟩
  have hKle : Nat.find hex ≤ B / 2 := Nat.find_min' hex hany
  obtain ⟨r, hr⟩ := Nat.find_spec hex
  obtain ⟨k, hkK⟩ : ∃ k, Nat.find hex = k + 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 from fun h0 => by
      obtain ⟨j, hj⟩ := Nat.find_spec hex
      rw [h0, gvSt_zero_ok w B hL j] at hj
      exact absurd hj (by simp)) with ⟨k, hk⟩
    exact ⟨k, hk⟩
  rw [hkK] at hr hKle
  have hk : ∀ i, (gvSt w L B k i).ok = false := by
    intro i
    have := not_exists.mp (Nat.find_min hex (show k < Nat.find hex by omega)) i
    simpa using this
  obtain ⟨hfit, hph, hoff, hrL, hfst, hpar, hdone, hao, hcnt, hsdeg⟩ :=
    gv_first_raise (gv_inv) hF w hw L B hL k hk r hr
  set ph := k / gvPhi B with hphdef
  have hk0 : ph * gvPhi B + gvE3 L B = k := by
    rw [← hoff, hphdef, mul_comm]; exact Nat.div_add_mod k (gvPhi B)
  have hfst' := hfst
  rw [← hk0] at hk hfst hpar hdone hao hcnt hsdeg
  obtain ⟨hall, hn, hsum, hmd, hml⟩ :=
    hU w hw L B hL hfit ph hph r hrL (hk r) hfst hpar hdone hao hcnt hsdeg
  have hwave := fun i => gv_wave (gv_inv) hF hS hU w hw L B hL hfit ph hph r hrL (hk r) hfst
    hpar hdone hao hcnt hsdeg i
  -- the end of the broadcast is before macro round `B / 2`
  have hE5 : gvE4 L B < gvPhi B := by
    have : gvE5 L B = gvE4 L B + 2 * L := rfl
    unfold gvFit at hfit; omega
  have hk1 : ph * gvPhi B + gvE4 L B ≤ B / 2 := by
    have h1 : (ph + 1) * gvPhi B ≤ gvP B * gvPhi B := Nat.mul_le_mul_right _ hph
    have h2 := gvP_mul_gvPhi_le B
    rw [Nat.succ_mul] at h1
    omega
  have hfin : ∀ i, gvRun w L B (B / 2) i = gvRun w L B (ph * gvPhi B + gvE4 L B) i :=
    fun i => gv_frozen_from hF hL (hwave i).1 _ hk1
  have hSt : ∀ i, gvSt w L B (B / 2) i = gvSt w L B (ph * gvPhi B + gvE4 L B) i := fun i => by
    unfold gvSt; rw [hfin i]
  have hok : ∀ i, gvOk (gvRun w L B (B / 2) i) = true := fun i => by
    show (gvSt w L B (B / 2) i).ok = true
    rw [hSt i]; exact (hwave i).1
  refine ⟨fun i j => by rw [hok i, hok j], fun _ => ?_⟩
  -- the leader is the root `r`
  have hinj : Function.Injective w.labels := hw.1.2.1
  have hroot : ∀ i, (gvSt w L B (ph * gvPhi B + gvE3 L B) i).par = none ↔ i = r := by
    intro i
    constructor
    · intro hi
      have hst := hS w hw L B hL hfit k i (by omega) (by rw [hoff]; unfold gvE5 gvE4; omega)
        (by have h := (hall i).2.1; rw [hk0] at h; exact h)
      rw [← hk0] at hst
      rcases hst.2 with ⟨_, hfid, _⟩ | ⟨p, j, hp, _⟩
      · exact hinj (hfid.symm.trans (hall i).2.2.1)
      · rw [hi] at hp; exact absurd hp (by simp)
    · rintro rfl; exact hpar
  apply gv_post_of_counts w hw _ r
  · intro i
    show ((gvView (gvRun w L B (B / 2) i)).ok && (gvView (gvRun w L B (B / 2) i)).par.isNone) =
      true ↔ i = r
    change ((gvSt w L B (B / 2) i).ok && (gvSt w L B (B / 2) i).par.isNone) = true ↔ i = r
    rw [hSt i, (hwave i).1, (hwave i).2.1, ← hroot i]
    cases (gvSt w L B (ph * gvPhi B + gvE3 L B) i).par <;> simp
  · intro i
    change (gvSt w L B (B / 2) i).cnt = w.n
    rw [hSt i, (hwave i).2.2.1, hn]
  · intro i
    change (gvSt w L B (B / 2) i).sdeg / 2 = _
    rw [hSt i, (hwave i).2.2.2.1, hsum]
  · intro i
    change (gvSt w L B (B / 2) i).mdeg = _
    rw [hSt i, (hwave i).2.2.2.2.1, hmd]
  · intro i
    change Nat.size (gvSt w L B (B / 2) i).mlab = _
    rw [hSt i, (hwave i).2.2.2.2.2, hml]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
