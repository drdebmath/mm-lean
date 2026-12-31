module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs

@[expose] public section

/-!
# bfs-agents / dispersed: the first flag is raised by a root's success decision (GuessVisitSafeFirst.lean, gv_first_raise) (piece of hub task 3176)

If no agent holds the flag in macro round `k` and agent `r` holds it in round `k + 1`, then `r`
raised it by the success decision of S4 (`gvS4`, root branch): the stages fit, `k` lies in an
active phase `k / Φ < gvP B` at offset exactly `gvE3` (a stamped root decides in the first round of
S4, so a later round would find `dst = st`), and in round `k` agent `r` fits, is a root stamped
`k / Φ + 1`, `done`, not open and below the caps. The copy branch of S4 needs a host with
`dec = 2`, which holds the flag already (`gv_inv`, taken here as the hypothesis `hInv`).

| source | Lean name | status |
|---|---|---|
| a flag starts at a root's success decision (S4, Alg. 6) | `gv_first_raise` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- An `if` whose condition holds. -/
theorem gvIfPos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

/-- An `if` whose condition fails. -/
theorem gvIfNeg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- S1 keeps the flag. -/
theorem gvS1_ok (d l : ℕ) (x : GvState) (st : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) : (gvS1 d l x st me obs).ok = x.ok := by
  dsimp only [gvS1]
  repeat' split
  all_goals rfl

/-- S2 keeps the flag. -/
theorem gvS2_ok (d l : ℕ) (x : GvState) (st p : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) : (gvS2 d l x st p me obs).ok = x.ok := by
  dsimp only [gvS2]
  repeat' split
  all_goals rfl

/-- S3 keeps the flag. -/
theorem gvS3_ok (d l : ℕ) (x : GvState) (kids : Multiset (WithTop ℕ × GvState)) :
    (gvS3 d l x kids).ok = x.ok := by
  unfold gvS3
  split <;> rfl

/-- S5 keeps the flag. -/
theorem gvS5_ok (x : GvState) (st : ℕ) (me : Option ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    (gvS5 x st me obs).ok = x.ok := by
  unfold gvS5
  repeat' split
  all_goals rfl

/-- S6 keeps the flag. -/
theorem gvS6_ok (l : ℕ) (x : GvState) (st : ℕ) : (gvS6 l x st).ok = x.ok := by
  unfold gvS6
  repeat' split
  all_goals rfl

/-- S4 raises a flag only by a root success decision or by copying a host with `dec = 2`. -/
theorem gvS4_ok {x : GvState} {st : ℕ} {me : Option ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (h : (gvS4 x st me obs).ok = true) (hx : x.ok = false) :
    (x.fst = st ∧ x.dst ≠ st ∧ x.par = none ∧ x.done = true ∧ x.aopen = false ∧
      x.cnt < x.B ∧ x.sdeg < x.B * x.B) ∨
    ∃ hs, gvHostSt x.L obs = some hs ∧ hs.2.dec = 2 := by
  unfold gvS4 at h
  by_cases h1 : x.fst = st ∧ x.dst ≠ st
  · rw [gvIfPos h1] at h
    cases hp : x.par with
    | none =>
      rw [hp] at h
      by_cases h2 : x.done = true ∧ x.aopen = false ∧ x.cnt < x.B ∧ x.sdeg < x.B * x.B
      · exact Or.inl ⟨h1.1, h1.2, by simp, h2⟩
      · rw [gvIfNeg h2] at h
        split_ifs at h <;> simp_all
    | some q =>
      rw [hp] at h
      cases me with
      | none => simp_all
      | some m =>
        cases hh : gvHostSt x.L obs with
        | none => rw [hh] at h; simp_all
        | some hs =>
          rw [hh] at h
          by_cases h3 : hs.2.dst = st
          · by_cases h4 : hs.2.dec = 2
            · exact Or.inr ⟨hs, by simp, h4⟩
            · simp only [h3, h4, ite_true, ite_false] at h; simp_all
          · simp only [h3, ite_false] at h; simp_all
  · rw [gvIfNeg h1] at h; simp_all

/-- S4 changes nothing when it leaves the decision stamp unset. -/
theorem gvS4_dst {x : GvState} {st : ℕ} {me : Option ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (h : (gvS4 x st me obs).dst ≠ st) : gvS4 x st me obs = x := by
  revert h
  unfold gvS4
  by_cases h1 : x.fst = st ∧ x.dst ≠ st
  · rw [gvIfPos h1]
    cases hp : x.par with
    | none =>
      dsimp only
      intro h
      split_ifs at h ⊢ <;> simp at h
    | some q =>
      dsimp only
      cases me <;> cases hh : gvHostSt x.L obs <;> dsimp only <;> intro h <;>
        (try split_ifs at h ⊢) <;> simp_all
  · rw [gvIfNeg h1]; intro _; rfl

/-- A stamped undecided root decides in S4. -/
theorem gvS4_root_dst {x : GvState} {st : ℕ} {me : Option ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (h1 : x.fst = st) (h2 : x.dst ≠ st) (h3 : x.par = none) : (gvS4 x st me obs).dst = st := by
  unfold gvS4
  rw [gvIfPos ⟨h1, h2⟩, h3]
  dsimp only
  split_ifs <;> rfl

/-- After an S4 round, an agent is not a stamped undecided root. -/
theorem gvS4_not_later {y : GvState} {st c : ℕ} {me : Option ℕ}
    {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (h1 : ({ gvS4 y st me obs with clk := c } : GvState).fst = st)
    (h2 : ({ gvS4 y st me obs with clk := c } : GvState).dst ≠ st)
    (h3 : ({ gvS4 y st me obs with clk := c } : GvState).par = none) : False := by
  have h2' : (gvS4 y st me obs).dst ≠ st := h2
  have e := gvS4_dst h2'
  have h1' : (gvS4 y st me obs).fst = st := h1
  have h3' : (gvS4 y st me obs).par = none := h3
  rw [e] at h1' h2' h3'
  exact h2 (gvS4_root_dst h1' h2' h3')

/-- The host state is read from an observed record. -/
theorem gvHostSt_mem {L : ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)} {hs : ℕ × GvState}
    (h : gvHostSt L obs = some hs) : ∃ o ∈ obs, hs.2 = gvView o.2.1 := by
  unfold gvHostSt gvHost at h
  cases ha : ((obs.filter fun o => o.2.2 = none).map fun o => (o.1, o.2.1)).toList.head? with
  | none => rw [ha] at h; simp at h
  | some a =>
    rw [ha] at h
    have hm : a ∈ ((obs.filter fun o => o.2.2 = none).map fun o => (o.1, o.2.1)) := by
      rw [← Multiset.mem_toList]; exact List.mem_of_mem_head? ha
    obtain ⟨o, ho, rfl⟩ := Multiset.mem_map.mp hm
    refine ⟨o, (Multiset.mem_filter.mp ho).1, ?_⟩
    change (if o.1 < 2 ^ L then some (o.1, gvView o.2.1) else none) = some hs at h
    split_ifs at h
    · rw [← Option.some.inj h]

/-- Observed records are records of the run. -/
theorem vObs_mem {P : VProg} {w : GraphAgentInstance} {s : Fin w.team → ℕ} {i : Fin w.team}
    {o : ℕ × ℕ × Option ℕ} (h : o ∈ vObs P w s i) : ∃ j, o.2.1 = s j := by
  unfold vObs at h
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp h
  exact ⟨j, rfl⟩

/-- A flag raised by `gvUpd` is raised by the stage update of an active agent. -/
theorem gvUpd_ok {d l s : ℕ} {me : Option ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (h : (gvView (gvUpd d l s me obs)).ok = true) (hs : (gvView s).ok = false) :
    l < 2 ^ (gvView s).L ∧ gvOn (gvView s) = true ∧
      (gvStage d l (gvView s) me obs).ok = true := by
  unfold gvUpd at h
  by_cases h1 : l < 2 ^ (gvView s).L ∧ (gvView s).ok = false
  · rw [gvIfPos h1] at h
    by_cases h2 : gvOn (gvView s) = true
    · rw [gvIfPos h2, gvView_gvCode] at h
      exact ⟨h1.1, h2, h⟩
    · rw [gvIfNeg h2, gvView_gvCode] at h
      simp [hs] at h
  · rw [gvIfNeg h1] at h; simp [hs] at h

/-- The update of an active agent. -/
theorem gvUpd_on {d l s : ℕ} {me : Option ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (h1 : l < 2 ^ (gvView s).L) (h2 : (gvView s).ok = false) (h3 : gvOn (gvView s) = true) :
    gvView (gvUpd d l s me obs) =
      { gvStage d l (gvView s) me obs with clk := (gvView s).clk + 1 } := by
  unfold gvUpd
  rw [gvIfPos ⟨h1, h2⟩, gvIfPos h3, gvView_gvCode]

/-- Only S4 raises a flag. -/
theorem gvStage_ok {d l : ℕ} {x : GvState} {me : Option ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (h : (gvStage d l x me obs).ok = true) (hx : x.ok = false) :
    gvE3 x.L x.B ≤ x.clk % gvPhi x.B ∧ x.clk % gvPhi x.B < gvE4 x.L x.B ∧
      (gvS4 x (x.clk / gvPhi x.B + 1) me obs).ok = true := by
  unfold gvStage at h
  split_ifs at h <;>
    first
    | exact ⟨by omega, by omega, h⟩
    | simp [gvS1_ok, gvS2_ok, gvS3_ok, gvS5_ok, gvS6_ok, hx] at h

/-- At an offset of S4 the stage update is `gvS4`. -/
theorem gvStage_S4 {d l : ℕ} {x : GvState} {me : Option ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (h1 : gvE3 x.L x.B ≤ x.clk % gvPhi x.B) (h2 : x.clk % gvPhi x.B < gvE4 x.L x.B) :
    gvStage d l x me obs = gvS4 x (x.clk / gvPhi x.B + 1) me obs := by
  have hT : gvT x.B ≤ gvE2 x.L x.B := Nat.le_add_right _ _
  have hE : gvE2 x.L x.B ≤ gvE3 x.L x.B := Nat.le_add_right _ _
  unfold gvStage
  rw [gvIfNeg (by omega), gvIfNeg (by omega), gvIfNeg (by omega), gvIfPos h2]

/-- The first raised flag comes from a root's success decision at the start of S4. -/
theorem gv_first_raise
    (hInv : ∀ (w : GraphAgentInstance) (L B : ℕ), 0 < L → ∀ (k : ℕ) (i : Fin w.team),
      (gvSt w L B k i).L = L ∧ (gvSt w L B k i).B = B ∧
      (w.labels i < 2 ^ L → (gvSt w L B k i).ok = false → (gvSt w L B k i).clk = k) ∧
      ((gvSt w L B k i).dec = 2 → (gvSt w L B k i).ok = true) ∧
      (gvFit L B → w.labels i < 2 ^ L → (gvSt w L B k i).ok = false →
        (gvSt w L B k i).dst ≤ k / gvPhi B ∨
        ((gvSt w L B k i).dst = k / gvPhi B + 1 ∧ gvE3 L B < k % gvPhi B)))
    (hF : GvFrozen) (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ) (hL : 0 < L) (k : ℕ)
    (hk : ∀ i : Fin w.team, (gvSt w L B k i).ok = false) (r : Fin w.team)
    (hr : (gvSt w L B (k + 1) r).ok = true) :
    gvFit L B ∧ k / gvPhi B < gvP B ∧ k % gvPhi B = gvE3 L B ∧ w.labels r < 2 ^ L ∧
      (gvSt w L B k r).fst = k / gvPhi B + 1 ∧ (gvSt w L B k r).par = none ∧
      (gvSt w L B k r).done = true ∧ (gvSt w L B k r).aopen = false ∧
      (gvSt w L B k r).cnt < B ∧ (gvSt w L B k r).sdeg < B * B := by
  -- `hw` is not needed: the argument reads the program only.
  have _ := hw
  obtain ⟨hxL, hxB, hxclk, -, -⟩ := hInv w L B hL k r
  have hxok := hk r
  have hr' : (gvView (gvUpd (w.G.degree (w.start r)) (w.labels r) (gvRun w L B k r)
      (vArr gvProg w (gvRun w L B k) r) (vObs gvProg w (gvRun w L B k) r))).ok = true := hr
  obtain ⟨hl, hon, hst⟩ := gvUpd_ok hr' hxok
  change w.labels r < 2 ^ (gvSt w L B k r).L at hl
  change gvOn (gvSt w L B k r) = true at hon
  change (gvStage _ _ (gvSt w L B k r) _ _).ok = true at hst
  rw [hxL] at hl
  have hclk := hxclk hl hxok
  have hon' : gvFit L B ∧ k / gvPhi B < gvP B := by
    unfold gvOn at hon
    rw [hxL, hxB, hclk] at hon
    simpa using hon
  obtain ⟨hE3, hE4, h4⟩ := gvStage_ok hst hxok
  rw [hxB, hxL, hclk] at hE3 hE4
  rw [hclk, hxB] at h4
  rcases gvS4_ok h4 hxok with ⟨hf, hd, hp, hdone, hao, hc, hs⟩ | ⟨hs, hh, hdec⟩
  swap
  · exfalso
    obtain ⟨o, ho, he⟩ := gvHostSt_mem hh
    obtain ⟨j, hj⟩ := vObs_mem ho
    have hj2 := (hInv w L B hL k j).2.2.2.1
    rw [hj] at he
    change hs.2 = gvSt w L B k j at he
    rw [he] at hdec
    have := hj2 hdec
    rw [hk j] at this
    exact absurd this (by decide)
  rw [hxB] at hc hs
  refine ⟨hon'.1, hon'.2, ?_, hl, hf, hp, hdone, hao, hc, hs⟩
  by_contra hne
  have hlt : gvE3 L B < k % gvPhi B := by omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hlt
    · omega⟩
  have hndvd : ¬ gvPhi B ∣ k' + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hdiv : (k' + 1) / gvPhi B = k' / gvPhi B := Nat.succ_div_of_not_dvd hndvd
  have hmod : (k' + 1) % gvPhi B = k' % gvPhi B + 1 := by
    have e1 := Nat.div_add_mod k' (gvPhi B)
    have e2 := Nat.div_add_mod (k' + 1) (gvPhi B)
    rw [hdiv] at e2
    omega
  obtain ⟨hyL, hyB, hyclk, -, -⟩ := hInv w L B hL k' r
  have hyok : (gvSt w L B k' r).ok = false := by
    cases hy : (gvSt w L B k' r).ok
    · rfl
    · exfalso
      have e := (hF w L B hL k' r).2 hy
      have e' : gvSt w L B (k' + 1) r = gvSt w L B k' r := by unfold gvSt; rw [e]
      rw [e', hy] at hxok
      exact absurd hxok (by decide)
  have hyclk' := hyclk hl hyok
  have hyon : gvOn (gvSt w L B k' r) = true := by
    unfold gvOn
    rw [hyL, hyB, hyclk', ← hdiv]
    simpa using hon'
  have hyl : w.labels r < 2 ^ (gvSt w L B k' r).L := by rw [hyL]; exact hl
  have hxe : gvSt w L B (k' + 1) r =
      { gvStage (w.G.degree (w.start r)) (w.labels r) (gvSt w L B k' r)
          (vArr gvProg w (gvRun w L B k') r) (vObs gvProg w (gvRun w L B k') r) with
        clk := (gvSt w L B k' r).clk + 1 } := gvUpd_on hyl hyok hyon
  have hy3 : gvE3 (gvSt w L B k' r).L (gvSt w L B k' r).B ≤
      (gvSt w L B k' r).clk % gvPhi (gvSt w L B k' r).B := by
    rw [hyL, hyB, hyclk']; omega
  have hy4 : (gvSt w L B k' r).clk % gvPhi (gvSt w L B k' r).B <
      gvE4 (gvSt w L B k' r).L (gvSt w L B k' r).B := by
    rw [hyL, hyB, hyclk']; omega
  rw [gvStage_S4 hy3 hy4, hyclk', hyB, ← hdiv] at hxe
  rw [hxe] at hf hd hp
  exact gvS4_not_later hf hd hp

end MobilityMatters.Survey.BfsAgents.DispersedAbs
