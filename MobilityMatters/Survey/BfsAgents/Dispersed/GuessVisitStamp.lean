module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs

@[expose] public section

/-!
# bfs-agents / dispersed: stamped fragment trees of gvProg (GuessVisitStamp.lean, gv_stamp) (subtask of hub task 3073)

Proves `GvStamp`: within a phase, up to the merge, an agent stamped with the phase is a fitting root with its label as id, or its parent port leads to an agent with the same stamp and id and depth one less.

| source | Lean name | status |
|---|---|---|
| fragment identity (S1) | `gv_stamp` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The fields of `S1`. -/
theorem gvStamp_s1 (d l : ℕ) (x : GvState) (st : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    (gvS1 d l x st me obs).par = x.par ∧ (gvS1 d l x st me obs).L = x.L ∧
    (gvS1 d l x st me obs).B = x.B ∧
    (x.par = none → (gvS1 d l x st me obs).fid = l ∧ (gvS1 d l x st me obs).fst = st ∧
      (gvS1 d l x st me obs).dep = 0) ∧
    (x.par ≠ none → x.fst = st → (gvS1 d l x st me obs).fid = x.fid ∧
      (gvS1 d l x st me obs).fst = x.fst ∧ (gvS1 d l x st me obs).dep = x.dep) ∧
    (x.par ≠ none → x.fst ≠ st →
      ((gvS1 d l x st me obs).fid = x.fid ∧ (gvS1 d l x st me obs).fst = x.fst ∧
        (gvS1 d l x st me obs).dep = x.dep) ∨
      (me ≠ none ∧ ∃ h, gvHostSt x.L obs = some h ∧ h.2.fst = st ∧
        (gvS1 d l x st me obs).fid = h.2.fid ∧ (gvS1 d l x st me obs).fst = st ∧
        (gvS1 d l x st me obs).dep = h.2.dep + 1)) := by
  unfold gvS1
  rcases hp : x.par with _ | q
  · simp
  · by_cases hf : x.fst = st
    · simp [hf]
    · simp only [hf, ite_false]
      rcases me with _ | m
      · simp
      · rcases hh : gvHostSt x.L obs with _ | h
        · simp
        · by_cases h2 : h.2.fst = st
          · refine ⟨by simp [h2], by simp [h2], by simp [h2], by simp, by simp,
              fun _ _ => Or.inr ⟨by simp, h, rfl, h2, by simp [h2], by simp [h2], by simp [h2]⟩⟩
          · simp [h2]

/-- The stages `S2`-`S6` keep the identity of the fragment (and `S2`-`S5` the parent). -/
theorem gvStamp_keep (d l : ℕ) (x : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (hT : gvT x.B ≤ x.clk % gvPhi x.B) :
    (gvStage d l x me obs).fid = x.fid ∧ (gvStage d l x me obs).fst = x.fst ∧
    (gvStage d l x me obs).dep = x.dep ∧ (gvStage d l x me obs).L = x.L ∧
    (gvStage d l x me obs).B = x.B ∧
    (x.clk % gvPhi x.B ≠ gvE5 x.L x.B → (gvStage d l x me obs).par = x.par) := by
  unfold gvStage
  rw [ite_eq_right (by omega)]
  unfold gvS2 gvS3 gvS4 gvS5 gvS6
  split_ifs <;> (repeat' split) <;> simp_all

/-- Every stage keeps the guess and the budget, and stamps with the current phase or not at all. -/
theorem gvStamp_stage (d l : ℕ) (x : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    (gvStage d l x me obs).L = x.L ∧ (gvStage d l x me obs).B = x.B ∧
    ((gvStage d l x me obs).fst = x.fst ∨
      (gvStage d l x me obs).fst = x.clk / gvPhi x.B + 1) := by
  by_cases hT : x.clk % gvPhi x.B < gvT x.B
  · have he : gvStage d l x me obs = gvS1 d l x (x.clk / gvPhi x.B + 1) me obs := by
      unfold gvStage; rw [ite_eq_left hT]
    rw [he]
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := gvStamp_s1 d l x (x.clk / gvPhi x.B + 1) me obs
    refine ⟨h1, h2, ?_⟩
    rcases hp : x.par with _ | q
    · exact Or.inr (h3 hp).2.1
    · have hne : x.par ≠ none := by simp [hp]
      by_cases hf : x.fst = x.clk / gvPhi x.B + 1
      · exact Or.inl (h4 hne hf).2.1
      · rcases h5 hne hf with h | h
        · exact Or.inl h.2.1
        · obtain ⟨-, -, -, -, -, hf', -⟩ := h
          exact Or.inr hf'
  · obtain ⟨-, h1, -, h2, h3, -⟩ := gvStamp_keep d l x me obs (by omega)
    exact ⟨h2, h3, Or.inl h1⟩

/-- A host comes from an agent at home at the meeting node. -/
theorem gvStamp_host (w : GraphAgentInstance) (s : Fin w.team → ℕ) (i : Fin w.team) (L : ℕ)
    (h : ℕ × GvState) (hh : gvHostSt L (vObs gvProg w s i) = some h) :
    ∃ j, vLoc gvProg w s j = vLoc gvProg w s i ∧ vArr gvProg w s j = none ∧
      h = (w.labels j, gvView (s j)) := by
  unfold gvHostSt at hh
  obtain ⟨h0, hh0, hh1⟩ := Option.bind_eq_some_iff.mp hh
  split_ifs at hh1 with hlt
  cases hh1
  unfold gvHost at hh0
  have hmem := List.mem_of_mem_head? hh0
  rw [Multiset.mem_toList, Multiset.mem_map] at hmem
  obtain ⟨o, ho, rfl⟩ := hmem
  rw [Multiset.mem_filter] at ho
  obtain ⟨ho, hnone⟩ := ho
  unfold vObs at ho
  rw [Multiset.mem_map] at ho
  obtain ⟨j, hj, rfl⟩ := ho
  simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨j, hj.2, hnone, rfl⟩

/-- A visited port is a port the program asked for. -/
theorem gvStamp_vPort (w : GraphAgentInstance) (s : Fin w.team → ℕ) (i : Fin w.team)
    (p : Fin w.D) (hp : vPort gvProg w s i = some p) :
    gvProg.act (w.G.degree (w.start i)) (w.labels i) (s i) = some p.val ∧
      p.val < w.G.degree (w.start i) := by
  unfold vPort at hp
  split at hp
  · rename_i q hq
    split_ifs at hp with hlt
    cases hp
    exact ⟨hq, hlt.2⟩
  · cases hp

/-- Successor equation of `gvRun`: the state of agent `i` in round `k + 1` is `gvUpd` applied to its round-`k` state, home degree and label, with its round-`k` arrival port (`vArr`) and observation multiset (`vObs`). Holds by definition (`rfl`); used by `gvStamp_st_succ` and `gvStamp_unfit_succ`. -/
theorem gvStamp_run_succ (w : GraphAgentInstance) (L B k : ℕ) (i : Fin w.team) :
    gvRun w L B (k + 1) i = gvUpd (w.G.degree (w.start i)) (w.labels i) (gvRun w L B k i)
      (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) := rfl

/-- One-step recurrence for `gvSt`: if agent `i` is fit for its stored guess (`w.labels i < 2 ^ (gvSt w L B k i).L`) and its flag is lowered (`ok = false`), its state moves to `gvStage` with the clock increased by one when `gvOn` holds, and otherwise keeps its state with the clock increased by one; if the agent is not fit or its flag is raised, the state is unchanged. Used by `gvStamp_fit_succ`, `gvStamp_pres`, `gvStamp_inv`, `gvM_keep`, `gvM_ok`, `gvM_lopen`, `gvSucc_meet`, `gvFinS2_round`, `ps1_step`, `gvStep_s2`, `gvS3c_act`, `gvStepS6_run_s6`, `gvStepS6_run_idle`, `gvCast_act` and `gvSuccOk_inv`. -/
theorem gvStamp_st_succ (w : GraphAgentInstance) (L B k : ℕ) (i : Fin w.team) :
    gvSt w L B (k + 1) i =
      if w.labels i < 2 ^ (gvSt w L B k i).L ∧ (gvSt w L B k i).ok = false then
        (if gvOn (gvSt w L B k i) = true then
          { gvStage (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i)
              (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) with
            clk := (gvSt w L B k i).clk + 1 }
        else { gvSt w L B k i with clk := (gvSt w L B k i).clk + 1 })
      else gvSt w L B k i := by
  unfold gvSt
  rw [gvStamp_run_succ]
  unfold gvUpd
  split_ifs <;> simp [gvView_gvCode]

/-- The basic invariant: unfit agents keep the start record; fit agents read the guess and the
budget, a fit agent without flag reads the clock, and stamps are not newer than the phase. -/
def gvStampInv0 (w : GraphAgentInstance) (L B k : ℕ) : Prop :=
  ∀ i : Fin w.team, (¬ w.labels i < 2 ^ L → gvRun w L B k i = encGuess L B) ∧
    (w.labels i < 2 ^ L → (gvSt w L B k i).L = L ∧ (gvSt w L B k i).B = B ∧
      ((gvSt w L B k i).ok = false → (gvSt w L B k i).clk = k) ∧
      (gvSt w L B k i).fst ≤ k / gvPhi B + 1)

/-- For `L > 0`, an unfit agent (`¬ w.labels i < 2 ^ L`) holding the encoded start record `encGuess L B` in round `k` still holds it in round `k + 1`. Uses `gvStamp_run_succ` and `gvView_encGuess`; used by `gvStamp_inv0` and `gvSuccOk_inv`. -/
theorem gvStamp_unfit_succ (w : GraphAgentInstance) (L B k : ℕ) (hL : 0 < L) (i : Fin w.team)
    (h : gvRun w L B k i = encGuess L B) (hl : ¬ w.labels i < 2 ^ L) :
    gvRun w L B (k + 1) i = encGuess L B := by
  rw [gvStamp_run_succ, h]
  unfold gvUpd
  rw [gvView_encGuess B hL]
  simp [gvInit, hl]

/-- For a fit agent (`w.labels i < 2 ^ L`), assuming the basic invariant `gvStampInv0 w L B k`, the fit-agent clauses of `gvStampInv0` persist in round `k + 1`: its guess `L` and budget `B` are kept, a lowered flag (`ok = false`) gives clock `k + 1`, and its stamp is at most `k / gvPhi B + 1`. Used by `gvStamp_inv0`, `gvStamp_inv` and `gvCast_done0`. -/
theorem gvStamp_fit_succ (w : GraphAgentInstance) (L B k : ℕ) (hinv : gvStampInv0 w L B k)
    (i : Fin w.team) (hl : w.labels i < 2 ^ L) :
    (gvSt w L B (k + 1) i).L = L ∧ (gvSt w L B (k + 1) i).B = B ∧
    ((gvSt w L B (k + 1) i).ok = false → (gvSt w L B (k + 1) i).clk = k + 1) ∧
    (gvSt w L B (k + 1) i).fst ≤ k / gvPhi B + 1 := by
  obtain ⟨hL', hB', hclk, hfst⟩ := (hinv i).2 hl
  rw [gvStamp_st_succ]
  by_cases hok : (gvSt w L B k i).ok = false
  · rw [ite_eq_left ⟨by rw [hL']; exact hl, hok⟩]
    split_ifs
    · obtain ⟨h1, h2, h3⟩ := gvStamp_stage (w.G.degree (w.start i)) (w.labels i)
        (gvSt w L B k i) (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i)
      refine ⟨h1.trans hL', h2.trans hB', fun _ => by simp [hclk hok], ?_⟩
      rcases h3 with h3 | h3
      · simpa [h3] using hfst
      · rw [hB', hclk hok] at h3; simp [h3]
    · exact ⟨hL', hB', fun _ => by simp [hclk hok], by simpa using hfst⟩
  · rw [ite_eq_right (fun h => hok h.2)]
    exact ⟨hL', hB', fun h => absurd h hok, hfst⟩

/-- For `L > 0`, the basic invariant `gvStampInv0 w L B` holds at every round `k`: unfit agents keep `encGuess L B`; fit agents keep guess `L` and budget `B`, have clock `k` while their flag is lowered (`ok = false`), and have stamp at most `k / gvPhi B + 1`. Proved by induction using `gvStamp_unfit_succ` and `gvStamp_fit_succ`; used by `gvStamp_fit_of_fst`, `gvStamp_pres`, `gvStamp_inv`, `gvM_keep`, `gvM_lopen`, `gvSucc_meet`, `gvS3c_act`, `gvCast_act`, `gvCast_done0` and `gvSuccOk_inv`. -/
theorem gvStamp_inv0 (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) :
    ∀ k, gvStampInv0 w L B k
  | 0 => by
    intro i
    have h0 : gvRun w L B 0 i = encGuess L B := rfl
    refine ⟨fun _ => h0, fun _ => ?_⟩
    simp [gvSt, h0, gvView_encGuess B hL, gvInit]
  | k + 1 => by
    have hinv := gvStamp_inv0 w L B hL k
    intro i
    refine ⟨fun hl => gvStamp_unfit_succ w L B k hL i ((hinv i).1 hl) hl, fun hl => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := gvStamp_fit_succ w L B k hinv i hl
    have : k / gvPhi B ≤ (k + 1) / gvPhi B := Nat.div_le_div_right (Nat.le_succ k)
    exact ⟨h1, h2, h3, by omega⟩

/-- A stamped agent fits. -/
theorem gvStamp_fit_of_fst (w : GraphAgentInstance) (L B k : ℕ) (hL : 0 < L)
    (i : Fin w.team) (hf : (gvSt w L B k i).fst ≠ 0) : w.labels i < 2 ^ L := by
  by_contra hl
  apply hf
  unfold gvSt
  rw [(gvStamp_inv0 w L B hL k i).1 hl, gvView_encGuess B hL]
  rfl

/-- The clause of `GvStamp` for agent `i` with stamp `st`. -/
def gvStampCl (w : GraphAgentInstance) (L B k st : ℕ) (i : Fin w.team) : Prop :=
  ((gvSt w L B k i).par = none ∧ (gvSt w L B k i).fid = w.labels i ∧
      (gvSt w L B k i).dep = 0) ∨
    ∃ p : Fin w.D, ∃ j : Fin w.team, (gvSt w L B k i).par = some p.val ∧
      p.val < w.G.degree (w.start i) ∧ w.G.nbr (w.start i) p = w.start j ∧
      (gvSt w L B k j).fst = st ∧
      (gvSt w L B k j).fid = (gvSt w L B k i).fid ∧
      (gvSt w L B k j).dep + 1 = (gvSt w L B k i).dep

/-- The stamp invariant. -/
def gvStampInv (w : GraphAgentInstance) (L B k : ℕ) : Prop :=
  ∀ i : Fin w.team, k % gvPhi B ≤ gvE5 L B → k / gvPhi B < gvP B →
    (gvSt w L B k i).fst = k / gvPhi B + 1 → gvStampCl w L B k (k / gvPhi B + 1) i

/-- Euclidean division successor split for modulus `Φ > 0`: either `k + 1` is a multiple of `Φ`, so `(k + 1) % Φ = 0` and `(k + 1) / Φ = k / Φ + 1`, or the quotient is unchanged and `(k + 1) % Φ = k % Φ + 1`. Used by `gvStamp_inv`. -/
theorem gvStamp_dm (Φ k : ℕ) (hΦ : 0 < Φ) :
    ((k + 1) % Φ = 0 ∧ (k + 1) / Φ = k / Φ + 1) ∨
      ((k + 1) / Φ = k / Φ ∧ (k + 1) % Φ = k % Φ + 1) := by
  have h1 := Nat.div_add_mod k Φ
  have h2 := Nat.mod_lt k hΦ
  by_cases h : k % Φ + 1 < Φ
  · right
    refine (Nat.div_mod_unique hΦ).2 ⟨?_, h⟩
    generalize Φ * (k / Φ) = a at h1 ⊢
    omega
  · left
    have : (k + 1) / Φ = k / Φ + 1 ∧ (k + 1) % Φ = 0 := (Nat.div_mod_unique hΦ).2 ⟨?_, hΦ⟩
    · exact ⟨this.2, this.1⟩
    · rw [Nat.mul_add, Nat.mul_one]
      generalize Φ * (k / Φ) = a at h1 ⊢
      omega

/-- An agent with flag lowered, stamped or not, asks in `S1` for its parent when unstamped. -/
theorem gvStamp_act (d l : ℕ) (x : GvState) (hl : l < 2 ^ x.L) (hok : x.ok = false)
    (hon : gvOn x = true) (hT : x.clk % gvPhi x.B < gvT x.B)
    (hf : x.fst ≠ x.clk / gvPhi x.B + 1) : gvAct d l x = x.par := by
  unfold gvAct
  rw [ite_eq_left ⟨hl, hok, hon⟩, ite_eq_left hT, ite_eq_right hf]

/-- Within a phase, before the merge, a stamped agent keeps its fragment fields. -/
theorem gvStamp_pres (w : GraphAgentInstance) (L B k : ℕ) (hL : 0 < L) (hfit : gvFit L B)
    (hS : ∀ i, (gvSt w L B k i).fst = k / gvPhi B + 1 → gvStampCl w L B k (k / gvPhi B + 1) i)
    (hk : k % gvPhi B < gvE5 L B) (hP : k / gvPhi B < gvP B)
    (j : Fin w.team) (hj : (gvSt w L B k j).fst = k / gvPhi B + 1) :
    (gvSt w L B (k + 1) j).fid = (gvSt w L B k j).fid ∧
      (gvSt w L B (k + 1) j).fst = (gvSt w L B k j).fst ∧
      (gvSt w L B (k + 1) j).dep = (gvSt w L B k j).dep ∧
      (gvSt w L B (k + 1) j).par = (gvSt w L B k j).par := by
  have hfitj : w.labels j < 2 ^ L := gvStamp_fit_of_fst w L B k hL j (by rw [hj]; exact Nat.succ_ne_zero _)
  obtain ⟨hL', hB', hclk, -⟩ := (gvStamp_inv0 w L B hL k j).2 hfitj
  rw [gvStamp_st_succ]
  by_cases hok : (gvSt w L B k j).ok = false
  · have hon : gvOn (gvSt w L B k j) = true := by
      simp [gvOn, hB', hclk hok, hfit, hP, hL']
    rw [ite_eq_left ⟨by rw [hL']; exact hfitj, hok⟩, ite_eq_left hon]
    by_cases hT : (gvSt w L B k j).clk % gvPhi (gvSt w L B k j).B < gvT (gvSt w L B k j).B
    · have he : gvStage (w.G.degree (w.start j)) (w.labels j) (gvSt w L B k j)
          (vArr gvProg w (gvRun w L B k) j) (vObs gvProg w (gvRun w L B k) j) =
          gvS1 (w.G.degree (w.start j)) (w.labels j) (gvSt w L B k j)
            ((gvSt w L B k j).clk / gvPhi (gvSt w L B k j).B + 1)
            (vArr gvProg w (gvRun w L B k) j) (vObs gvProg w (gvRun w L B k) j) := by
        unfold gvStage; rw [ite_eq_left hT]
      rw [he]
      have hst : (gvSt w L B k j).clk / gvPhi (gvSt w L B k j).B + 1 = (gvSt w L B k j).fst := by
        rw [hclk hok, hB', hj]
      rw [hst]
      obtain ⟨h0, -, -, h3, h4, -⟩ := gvStamp_s1 (w.G.degree (w.start j)) (w.labels j)
        (gvSt w L B k j) (gvSt w L B k j).fst
        (vArr gvProg w (gvRun w L B k) j) (vObs gvProg w (gvRun w L B k) j)
      rcases hp : (gvSt w L B k j).par with _ | q
      · obtain ⟨a1, a2, a3⟩ := h3 hp
        rcases hS j hj with ⟨-, b2, b3⟩ | ⟨p, j', b1, -⟩
        · exact ⟨a1.trans b2.symm, a2, a3.trans b3.symm, h0.trans hp⟩
        · rw [hp] at b1; cases b1
      · obtain ⟨a1, a2, a3⟩ := h4 (by simp [hp]) rfl
        exact ⟨a1, a2, a3, h0.trans hp⟩
    · obtain ⟨h1, h2, h3, -, -, h6⟩ := gvStamp_keep (w.G.degree (w.start j)) (w.labels j)
        (gvSt w L B k j) (vArr gvProg w (gvRun w L B k) j) (vObs gvProg w (gvRun w L B k) j)
        (by omega)
      exact ⟨h1, h2, h3, h6 (by rw [hclk hok, hB', hL']; omega)⟩
  · rw [ite_eq_right (fun h => hok h.2)]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Assuming `L > 0` and `gvFit L B`, the stamp invariant `gvStampInv w L B` holds at every round `k`: in a phase (remainder `k % gvPhi B ≤ gvE5 L B` and phase index `k / gvPhi B < gvP B`), an agent stamped `k / gvPhi B + 1` is either a root (`par = none`, `fid` its label, depth `0`) or its parent port leads to a neighbour with the same stamp and `fid` and depth one less. Used by `gv_stamp`. -/
theorem gvStamp_inv (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) (hfit : gvFit L B) :
    ∀ k, gvStampInv w L B k
  | 0 => by
    intro i _ _ hf
    exfalso
    have : (gvSt w L B 0 i).fst = 0 := by
      show (gvView (encGuess L B)).fst = 0
      rw [gvView_encGuess B hL]; rfl
    rw [this] at hf; simp at hf
  | k + 1 => by
    have hS := gvStamp_inv w L B hL hfit k
    have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
    intro i hk1 hP1 hf1
    have hfi : w.labels i < 2 ^ L := gvStamp_fit_of_fst w L B (k + 1) hL i (by rw [hf1]; exact Nat.succ_ne_zero _)
    obtain ⟨hL1, hB1, -, hle⟩ := gvStamp_fit_succ w L B k (gvStamp_inv0 w L B hL k) i hfi
    rcases gvStamp_dm (gvPhi B) k hΦ with ⟨-, hq⟩ | ⟨hq, hr⟩
    · exfalso; rw [hq] at hf1; rw [hf1] at hle; omega
    unfold gvStampCl
    rw [hq] at hf1 hP1 ⊢
    have hk : k % gvPhi B < gvE5 L B := by rw [hr] at hk1; omega
    have hSk : ∀ i, (gvSt w L B k i).fst = k / gvPhi B + 1 →
        gvStampCl w L B k (k / gvPhi B + 1) i :=
      fun i h => hS i (by omega) hP1 h
    by_cases hfk : (gvSt w L B k i).fst = k / gvPhi B + 1
    · obtain ⟨a1, -, a3, a4⟩ := gvStamp_pres w L B k hL hfit hSk hk hP1 i hfk
      rcases hSk i hfk with ⟨b1, b2, b3⟩ | ⟨p, j, b1, b2, b3, b4, b5, b6⟩
      · exact Or.inl ⟨a4.trans b1, a1.trans b2, a3.trans b3⟩
      · obtain ⟨c1, c2, c3, -⟩ := gvStamp_pres w L B k hL hfit hSk hk hP1 j b4
        exact Or.inr ⟨p, j, a4.trans b1, b2, b3, c2.trans b4, c1.trans (b5.trans a1.symm),
          by rw [c3, a3]; exact b6⟩
    · obtain ⟨hL', hB', hclk, -⟩ := (gvStamp_inv0 w L B hL k i).2 hfi
      have hok : (gvSt w L B k i).ok = false := by
        by_contra hok
        rw [gvStamp_st_succ, ite_eq_right (fun h => hok h.2)] at hf1
        exact hfk hf1
      have hon : gvOn (gvSt w L B k i) = true := by
        simp [gvOn, hB', hclk hok, hfit, hP1, hL']
      have hsucc := gvStamp_st_succ w L B k i
      rw [ite_eq_left ⟨by rw [hL']; exact hfi, hok⟩, ite_eq_left hon] at hsucc
      by_cases hT : (gvSt w L B k i).clk % gvPhi (gvSt w L B k i).B < gvT (gvSt w L B k i).B
      · have he : gvStage (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i)
            (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) =
            gvS1 (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i)
              (k / gvPhi B + 1)
              (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) := by
          unfold gvStage; rw [ite_eq_left hT, hclk hok, hB']
        rw [he] at hsucc
        obtain ⟨h0, -, -, h3, -, h5⟩ := gvStamp_s1 (w.G.degree (w.start i)) (w.labels i)
          (gvSt w L B k i) (k / gvPhi B + 1)
          (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i)
        rw [hsucc]
        rcases hp : (gvSt w L B k i).par with _ | q
        · obtain ⟨a1, -, a3⟩ := h3 hp
          exact Or.inl ⟨h0.trans hp, a1, a3⟩
        · rcases h5 (by simp [hp]) hfk with ⟨-, a2, -⟩ | ⟨hme, h, hh, hhf, a1, -, a3⟩
          · exfalso; rw [hsucc] at hf1; exact hfk (a2 ▸ hf1)
          · obtain ⟨p, hport⟩ : ∃ p, vPort gvProg w (gvRun w L B k) i = some p := by
              unfold vArr at hme
              cases hv : vPort gvProg w (gvRun w L B k) i with
              | none => rw [hv] at hme; exact absurd rfl hme
              | some p => exact ⟨p, rfl⟩
            obtain ⟨hact, hdeg⟩ := gvStamp_vPort w (gvRun w L B k) i p hport
            have hact' : gvAct (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i) =
                (gvSt w L B k i).par :=
              gvStamp_act _ _ _ (by rw [hL']; exact hfi) hok hon hT
                (by rw [hclk hok, hB']; exact hfk)
            have hpq : p.val = q := by
              have : gvAct (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i) = some p.val :=
                hact
              rw [hact', hp] at this
              exact (Option.some.inj this).symm
            obtain ⟨j, hloc, harr, rfl⟩ := gvStamp_host w (gvRun w L B k) i _ h hh
            have hpj : vPort gvProg w (gvRun w L B k) j = none := by
              unfold vArr at harr
              exact Option.map_eq_none_iff.mp harr
            have hlocj : vLoc gvProg w (gvRun w L B k) j = w.start j := by
              unfold vLoc; rw [hpj]
            have hloci : vLoc gvProg w (gvRun w L B k) i = w.G.nbr (w.start i) p := by
              unfold vLoc; rw [hport]
            have hjf : (gvSt w L B k j).fst = k / gvPhi B + 1 := hhf
            obtain ⟨c1, c2, c3, -⟩ := gvStamp_pres w L B k hL hfit hSk hk hP1 j hjf
            refine Or.inr ⟨p, j, by rw [h0, hp, hpq], hdeg, ?_, c2.trans hjf, ?_, ?_⟩
            · rw [← hloci, ← hloc, hlocj]
            · exact c1.trans a1.symm
            · rw [c3, a3]; rfl
      · exfalso
        obtain ⟨-, h2, -, -, -, -⟩ := gvStamp_keep (w.G.degree (w.start i)) (w.labels i)
          (gvSt w L B k i) (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i)
          (by omega)
        rw [hsucc] at hf1
        exact hfk (h2 ▸ hf1)

/-- Stamped agents form trees towards a root of their id. -/
theorem gv_stamp : GvStamp := by
  intro w _ L B hL hfit k i hP hk hf
  exact ⟨gvStamp_fit_of_fst w L B k hL i (by rw [hf]; exact Nat.succ_ne_zero _), gvStamp_inv w L B hL hfit k i hk hP hf⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
