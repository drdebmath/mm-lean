module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStamp
public import MobilityMatters.Survey.BfsAgents.Dispersed.Meeting

@[expose] public section

/-!
# bfs-agents / dispersed: a stamped agent not open has its neighbours in its fragment (subtask of hub task 3175)

`lopen` is set to `K < d` in every `S1` round and only raised in `S2`; in slot `p` of `S2` the agent meets the agent at the end of port `p` (Meeting with Neighbor, `meetMove_sep`/`meetMove_some` of Meeting.lean) and becomes open unless that host fits and is stamped with the same id.

| source | Lean name | status |
|---|---|---|
| Meeting with Neighbor in S2 (Alg. 1) | `gvSucc_meet` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- `S1` sets the open flag to `K < d`. -/
theorem gvM_s1_lopen (d l : ℕ) (x : GvState) (st : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    (gvS1 d l x st me obs).lopen = decide (gvK x.L x.B < d) := by
  unfold gvS1
  split
  · rfl
  · split_ifs
    · rfl
    · split
      · split_ifs <;> rfl
      · rfl

/-- `S2` and `S3` never lower the open flag. -/
theorem gvM_stage_lopen (d l : ℕ) (x : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (h1 : gvT x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE3 x.L x.B) (hx : x.lopen = true) :
    (gvStage d l x me obs).lopen = true := by
  unfold gvStage
  rw [ite_eq_right (by omega)]
  by_cases hE2 : x.clk % gvPhi x.B < gvE2 x.L x.B
  · rw [ite_eq_left hE2]
    unfold gvS2
    split
    · split_ifs <;> simp [hx]
    · simp [hx]
  · rw [ite_eq_right hE2, ite_eq_left h2]
    split_ifs
    · unfold gvS3
      split_ifs <;> exact hx
    · exact hx

/-- A visitor of `S2` that stays closed met a fitting host stamped with its own stamp and id. -/
theorem gvM_s2 (d l : ℕ) (x : GvState) (st p m : ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ))
    (h : ℕ × ℕ) (hh : gvHost obs = some h) (H : (gvS2 d l x st p (some m) obs).lopen = false) :
    h.1 < 2 ^ x.L ∧ (gvView h.2).fst = st ∧ (gvView h.2).fid = x.fid := by
  unfold gvS2 at H
  rw [hh] at H
  simp only at H
  split_ifs at H with c1 c2 c3 c4
  · exact ⟨c1, c2.1, c2.2.2⟩


/-- The stage of an `S2` round. -/
theorem gvM_stage2 (d l : ℕ) (x : GvState) (me : Option ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ))
    (L B o q : ℕ) (hL : x.L = L) (hB : x.B = B) (hc : x.clk % gvPhi B = o)
    (hq : x.clk / gvPhi B = q) (h1 : gvT B ≤ o) (h2 : o < gvE2 L B) :
    gvStage d l x me obs = gvS2 d l x (q + 1) ((o - gvT B) / (2 * L)) me obs := by
  unfold gvStage
  rw [hB, hL, hc, hq, ite_eq_right (by omega), ite_eq_left h2]

/-- The port asked for in an `S2` round. -/
theorem gvM_act2 (d l : ℕ) (x : GvState) (L B o : ℕ) (hL : x.L = L) (hB : x.B = B)
    (hl : l < 2 ^ L) (hok : x.ok = false) (hon : gvOn x = true) (hc : x.clk % gvPhi B = o)
    (h1 : gvT B ≤ o) (h2 : o < gvE2 L B) :
    gvAct d l x = if (o - gvT B) / (2 * L) < d ∧ meetMove L l ((o - gvT B) % (2 * L)) = true
      then some ((o - gvT B) / (2 * L)) else none := by
  unfold gvAct
  rw [ite_eq_left ⟨by rw [hL]; exact hl, hok, hon⟩, hL, hB, hc, ite_eq_right (by omega), ite_eq_left h2]

/-- The head of a list of a multiset with one value. -/
theorem gvM_head {α : Type*} (M : Multiset α) (a : α) (ha : a ∈ M) (hu : ∀ b ∈ M, b = a) :
    M.toList.head? = some a := by
  cases hl : M.toList with
  | nil =>
    have := Multiset.mem_toList.mpr ha
    rw [hl] at this
    simp at this
  | cons b t =>
    have hb : b ∈ M := Multiset.mem_toList.mp (by rw [hl]; exact List.mem_cons_self ..)
    simp [hu b hb]

/-- The host seen by `x` is the only agent at home at its meeting node. -/
theorem gvM_host (w : GraphAgentInstance) (s : Fin w.team → ℕ) (x j : Fin w.team)
    (hjx : j ≠ x) (hloc : vLoc gvProg w s j = vLoc gvProg w s x)
    (harr : vArr gvProg w s j = none)
    (hu : ∀ i, vLoc gvProg w s i = vLoc gvProg w s x → vArr gvProg w s i = none → i = j) :
    gvHost (vObs gvProg w s x) = some (w.labels j, s j) := by
  unfold gvHost
  apply gvM_head
  · rw [Multiset.mem_map]
    refine ⟨(w.labels j, s j, none), ?_, rfl⟩
    rw [Multiset.mem_filter]
    refine ⟨?_, rfl⟩
    unfold vObs
    rw [Multiset.mem_map]
    refine ⟨j, ?_, by rw [harr]⟩
    simp [hjx, hloc]
  · intro b hb
    rw [Multiset.mem_map] at hb
    obtain ⟨o, ho, rfl⟩ := hb
    rw [Multiset.mem_filter] at ho
    obtain ⟨ho, hn⟩ := ho
    unfold vObs at ho
    rw [Multiset.mem_map] at ho
    obtain ⟨i, hi, rfl⟩ := ho
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have := hu i hi.2 hn
    subst this
    rfl

/-- After `S1` the fragment fields of every agent are kept. -/
theorem gvM_keep (w : GraphAgentInstance) (L B k : ℕ) (hL : 0 < L) (i : Fin w.team)
    (hT : gvT B ≤ k % gvPhi B) :
    (gvSt w L B (k + 1) i).fst = (gvSt w L B k i).fst ∧
      (gvSt w L B (k + 1) i).fid = (gvSt w L B k i).fid := by
  by_cases hl : w.labels i < 2 ^ L
  · obtain ⟨hL', hB', hclk, -⟩ := (gvStamp_inv0 w L B hL k i).2 hl
    rw [gvStamp_st_succ]
    by_cases hok : (gvSt w L B k i).ok = false
    · rw [ite_eq_left ⟨by rw [hL']; exact hl, hok⟩]
      split_ifs
      · obtain ⟨h1, h2, -⟩ := gvStamp_keep (w.G.degree (w.start i)) (w.labels i)
          (gvSt w L B k i) (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i)
          (by rw [hclk hok, hB']; exact hT)
        exact ⟨h2, h1⟩
      · exact ⟨rfl, rfl⟩
    · rw [ite_eq_right (fun h => hok h.2)]
      exact ⟨rfl, rfl⟩
  · unfold gvSt
    rw [(gvStamp_inv0 w L B hL (k + 1) i).1 hl, (gvStamp_inv0 w L B hL k i).1 hl]
    exact ⟨rfl, rfl⟩

/-- A raised flag stays raised. -/
theorem gvM_ok (w : GraphAgentInstance) (L B k : ℕ) (i : Fin w.team)
    (h : (gvSt w L B k i).ok = true) : (gvSt w L B (k + 1) i).ok = true := by
  rw [gvStamp_st_succ, ite_eq_right (fun h' => by rw [h'.2] at h; exact Bool.false_ne_true h)]
  exact h

/-- In `S2` and `S3` the open flag of a fitting agent is never lowered. -/
theorem gvM_lopen (w : GraphAgentInstance) (L B k : ℕ) (hL : 0 < L) (i : Fin w.team)
    (hl : w.labels i < 2 ^ L) (h1 : gvT B ≤ k % gvPhi B) (h2 : k % gvPhi B < gvE3 L B)
    (h : (gvSt w L B k i).lopen = true) : (gvSt w L B (k + 1) i).lopen = true := by
  obtain ⟨hL', hB', hclk, -⟩ := (gvStamp_inv0 w L B hL k i).2 hl
  rw [gvStamp_st_succ]
  by_cases hok : (gvSt w L B k i).ok = false
  · rw [ite_eq_left ⟨by rw [hL']; exact hl, hok⟩]
    split_ifs
    · exact gvM_stage_lopen _ _ _ _ _ (by rw [hclk hok, hB']; exact h1)
        (by rw [hclk hok, hB', hL']; exact h2) h
    · exact h
  · rw [ite_eq_right (fun h' => hok h'.2)]
    exact h

/-- At the start of `S4` a stamped agent that is not open serves its degree, and every neighbour fits and carries the same stamp and id. -/
theorem gvSucc_meet (hS : GvStamp) (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ)
    (hL : 0 < L) (hfit : gvFit L B) (ph : ℕ) (hph : ph < gvP B)
    (hO : ∀ (k : ℕ) (i : Fin w.team), k % gvPhi B ≤ gvE3 L B →
      (gvSt w L B k i).fst = k / gvPhi B + 1 → (gvSt w L B k i).ok = false)
    (x : Fin w.team) (hx : (gvSt w L B (ph * gvPhi B + gvE3 L B) x).fst = ph + 1)
    (hlo : (gvSt w L B (ph * gvPhi B + gvE3 L B) x).lopen = false) :
    w.G.degree (w.start x) ≤ gvK L B ∧
      ∀ (p : Fin w.D) (j : Fin w.team), p.val < w.G.degree (w.start x) →
        w.G.nbr (w.start x) p = w.start j →
        w.labels j < 2 ^ L ∧ (gvSt w L B (ph * gvPhi B + gvE3 L B) j).fst = ph + 1 ∧
        (gvSt w L B (ph * gvPhi B + gvE3 L B) j).fid =
          (gvSt w L B (ph * gvPhi B + gvE3 L B) x).fid := by
  have hfit' := hfit
  unfold gvFit gvE5 gvE4 at hfit'
  have hΦ : 0 < gvPhi B := by omega
  have hE3 : gvE3 L B < gvPhi B := by omega
  have hE23 : gvE2 L B ≤ gvE3 L B := by unfold gvE3; omega
  have hTE2 : gvT B ≤ gvE2 L B := by unfold gvE2; omega
  have hdm : ∀ o < gvPhi B, (ph * gvPhi B + o) / gvPhi B = ph ∧
      (ph * gvPhi B + o) % gvPhi B = o := fun o ho =>
    (Nat.div_mod_unique hΦ).2 ⟨by rw [Nat.mul_comm, Nat.add_comm], ho⟩
  have hfx : w.labels x < 2 ^ L :=
    gvStamp_fit_of_fst w L B _ hL x (by rw [hx]; exact Nat.succ_ne_zero _)
  -- fields are kept from `T` to `E3`
  have hiter : ∀ (i : Fin w.team) (m o : ℕ), gvT B ≤ o → o + m < gvPhi B →
      (gvSt w L B (ph * gvPhi B + o + m) i).fst = (gvSt w L B (ph * gvPhi B + o) i).fst ∧
      (gvSt w L B (ph * gvPhi B + o + m) i).fid = (gvSt w L B (ph * gvPhi B + o) i).fid := by
    intro i m o hTo hm
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      have ih := ih (by omega)
      have hmod := (hdm (o + m) (by omega)).2
      rw [← Nat.add_assoc] at hmod
      have hk := gvM_keep w L B (ph * gvPhi B + o + m) hL i (by rw [hmod]; omega)
      exact ⟨hk.1.trans ih.1, hk.2.trans ih.2⟩
  have hto3 : ∀ (i : Fin w.team) (o : ℕ), gvT B ≤ o → o ≤ gvE3 L B →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fst = (gvSt w L B (ph * gvPhi B + o) i).fst ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fid = (gvSt w L B (ph * gvPhi B + o) i).fid := by
    intro i o h1 h2
    have := hiter i (gvE3 L B - o) o h1 (by omega)
    rwa [show ph * gvPhi B + o + (gvE3 L B - o) = ph * gvPhi B + gvE3 L B by omega] at this
  -- the tree stage is not empty
  have hT0 : 0 < gvT B := by
    by_contra hT
    have h0 : ∀ k, (gvSt w L B k x).fst = 0 := by
      intro k
      induction k with
      | zero =>
        show (gvView (encGuess L B)).fst = 0
        rw [gvView_encGuess B hL]; rfl
      | succ k ih => rw [(gvM_keep w L B k hL x (by omega)).1, ih]
    rw [h0] at hx
    exact absurd hx (by omega)
  -- the state of `x` from `T` to `E3`
  have hxo : ∀ o, gvT B ≤ o → o ≤ gvE3 L B →
      (gvSt w L B (ph * gvPhi B + o) x).fst = ph + 1 ∧
        (gvSt w L B (ph * gvPhi B + o) x).ok = false := by
    intro o h1 h2
    have hf : (gvSt w L B (ph * gvPhi B + o) x).fst = ph + 1 := (hto3 x o h1 h2).1 ▸ hx
    refine ⟨hf, hO _ x (by rw [(hdm o (by omega)).2]; exact h2) ?_⟩
    rw [hf, (hdm o (by omega)).1]
  have hlopen : ∀ o, gvT B ≤ o → o ≤ gvE3 L B →
      (gvSt w L B (ph * gvPhi B + o) x).lopen = false := by
    intro o h1 h2
    have key : ∀ m, o + m ≤ gvE3 L B → (gvSt w L B (ph * gvPhi B + o) x).lopen = true →
        (gvSt w L B (ph * gvPhi B + o + m) x).lopen = true := by
      intro m hm hlt
      induction m with
      | zero => exact hlt
      | succ m ih =>
        have hmod := (hdm (o + m) (by omega)).2
        rw [← Nat.add_assoc] at hmod
        exact gvM_lopen w L B (ph * gvPhi B + o + m) hL x hfx (by rw [hmod]; omega) (by rw [hmod]; omega)
          (ih (by omega))
    cases hc : (gvSt w L B (ph * gvPhi B + o) x).lopen
    · rfl
    · have := key (gvE3 L B - o) (by omega) hc
      rw [show ph * gvPhi B + o + (gvE3 L B - o) = ph * gvPhi B + gvE3 L B by omega, hlo] at this
      exact absurd this (by simp)
  -- the degree is served
  have hdeg : w.G.degree (w.start x) ≤ gvK L B := by
    have hk1 : ph * gvPhi B + (gvT B - 1) + 1 = ph * gvPhi B + gvT B := by omega
    have hok1 : (gvSt w L B (ph * gvPhi B + (gvT B - 1)) x).ok = false := by
      cases hc : (gvSt w L B (ph * gvPhi B + (gvT B - 1)) x).ok
      · rfl
      · have := gvM_ok w L B _ x hc
        rw [hk1, (hxo (gvT B) le_rfl (by omega)).2] at this
        exact absurd this (by simp)
    obtain ⟨hL', hB', hclk, -⟩ := (gvStamp_inv0 w L B hL (ph * gvPhi B + (gvT B - 1)) x).2 hfx
    have hd := (hdm (gvT B - 1) (by omega))
    have hon : gvOn (gvSt w L B (ph * gvPhi B + (gvT B - 1)) x) = true := by
      simp [gvOn, hL', hB', hclk hok1, hd.1, hfit, hph]
    have h := hlopen (gvT B) le_rfl (by omega)
    rw [← hk1, gvStamp_st_succ, ite_eq_left ⟨by rw [hL']; exact hfx, hok1⟩, ite_eq_left hon] at h
    have hst : gvStage (w.G.degree (w.start x)) (w.labels x)
        (gvSt w L B (ph * gvPhi B + (gvT B - 1)) x)
        (vArr gvProg w (gvRun w L B (ph * gvPhi B + (gvT B - 1))) x)
        (vObs gvProg w (gvRun w L B (ph * gvPhi B + (gvT B - 1))) x) =
        gvS1 (w.G.degree (w.start x)) (w.labels x) (gvSt w L B (ph * gvPhi B + (gvT B - 1)) x)
          ((gvSt w L B (ph * gvPhi B + (gvT B - 1)) x).clk /
            gvPhi (gvSt w L B (ph * gvPhi B + (gvT B - 1)) x).B + 1)
          (vArr gvProg w (gvRun w L B (ph * gvPhi B + (gvT B - 1))) x)
          (vObs gvProg w (gvRun w L B (ph * gvPhi B + (gvT B - 1))) x) := by
      unfold gvStage
      rw [ite_eq_left (by rw [hclk hok1, hB', hd.2]; omega)]
    change (gvStage _ _ _ _ _).lopen = false at h
    rw [hst, gvM_s1_lopen, hL', hB'] at h
    simpa using h
  refine ⟨hdeg, fun p j hpd hnbr => ?_⟩
  by_cases hjx : j = x
  · subst hjx
    exact ⟨hfx, hx, rfl⟩
  obtain ⟨⟨-, hlab, -, -, hinit, -, -⟩, -⟩ := hw
  have hsx : w.start j ≠ w.start x := fun h => hjx (hinit h)
  obtain ⟨s, hs, hmx, hmj⟩ : ∃ s < 2 * L, meetMove L (w.labels x) s = true ∧
      (w.labels j < 2 ^ L → meetMove L (w.labels j) s = false) := by
    by_cases hjf : w.labels j < 2 ^ L
    · obtain ⟨s, hs, h1, h2⟩ := meetMove_sep (fun h => hjx (hlab h).symm) hfx hjf
      exact ⟨s, hs, h1, fun _ => h2⟩
    · obtain ⟨s, hs, h1⟩ := meetMove_some hL hfx
      exact ⟨s, hs, h1, fun h => absurd h hjf⟩
  have hpK : p.val + 1 ≤ gvK L B := by omega
  have hmul : 2 * L * (p.val + 1) ≤ 2 * L * gvK L B := Nat.mul_le_mul_left _ hpK
  rw [Nat.mul_succ] at hmul
  set o := gvT B + 2 * L * p.val + s with ho_def
  have ho2 : o < gvE2 L B := by unfold gvE2; omega
  have hoT : gvT B ≤ o := by omega
  have hslot : (o - gvT B) / (2 * L) = p.val ∧ (o - gvT B) % (2 * L) = s :=
    (Nat.div_mod_unique (by omega)).2 ⟨by omega, hs⟩
  have hdk := hdm o (by omega)
  set k := ph * gvPhi B + o with hk_def
  obtain ⟨hfk, hok⟩ := hxo o hoT (by omega)
  obtain ⟨hL', hB', hclk, -⟩ := (gvStamp_inv0 w L B hL k x).2 hfx
  have hon : gvOn (gvSt w L B k x) = true := by
    simp [gvOn, hL', hB', hclk hok, hdk.1, hfit, hph]
  -- `x` visits port `p`
  have hax : gvAct (w.G.degree (w.start x)) (w.labels x) (gvSt w L B k x) = some p.val := by
    rw [gvM_act2 _ _ _ L B o hL' hB' hfx hok hon (by rw [hclk hok]; exact hdk.2) hoT ho2,
      hslot.1, hslot.2, ite_eq_left ⟨hpd, hmx⟩]
  have hpx : vPort gvProg w (gvRun w L B k) x = some p := by
    unfold vPort
    have : gvProg.act (w.G.degree (w.start x)) (w.labels x) (gvRun w L B k x) = some p.val := hax
    rw [this]
    show (if h : p.val < w.D ∧ p.val < w.G.degree (w.start x) then some ⟨p.val, h.1⟩ else none) =
      some p
    rw [dite_eq_left ⟨p.isLt, hpd⟩]
  -- `j` stays home
  have haj : gvAct (w.G.degree (w.start j)) (w.labels j) (gvSt w L B k j) = none := by
    by_cases hjf : w.labels j < 2 ^ L
    · obtain ⟨hLj, hBj, hclkj, -⟩ := (gvStamp_inv0 w L B hL k j).2 hjf
      by_cases hokj : (gvSt w L B k j).ok = false
      · have honj : gvOn (gvSt w L B k j) = true := by
          simp [gvOn, hLj, hBj, hclkj hokj, hdk.1, hfit, hph]
        rw [gvM_act2 _ _ _ L B o hLj hBj hjf hokj honj (by rw [hclkj hokj]; exact hdk.2) hoT ho2,
          hslot.2, hmj hjf]
        simp
      · unfold gvAct
        rw [ite_eq_right (fun h => hokj h.2.1)]
    · have hr : gvSt w L B k j = gvInit L B := by
        unfold gvSt
        rw [(gvStamp_inv0 w L B hL k j).1 hjf, gvView_encGuess B hL]
      unfold gvAct
      rw [ite_eq_right (fun h => hjf (by rw [hr] at h; exact h.1))]
  have hpj : vPort gvProg w (gvRun w L B k) j = none := by
    unfold vPort
    have : gvProg.act (w.G.degree (w.start j)) (w.labels j) (gvRun w L B k j) = none := haj
    rw [this]
  have hlocx : vLoc gvProg w (gvRun w L B k) x = w.start j := by
    unfold vLoc; rw [hpx]; exact hnbr
  have hlocj : vLoc gvProg w (gvRun w L B k) j = w.start j := by
    unfold vLoc; rw [hpj]
  have harrj : vArr gvProg w (gvRun w L B k) j = none := by
    unfold vArr; rw [hpj]; rfl
  have hhost : gvHost (vObs gvProg w (gvRun w L B k) x) = some (w.labels j, gvRun w L B k j) := by
    apply gvM_host w _ x j hjx (by rw [hlocj, hlocx]) harrj
    intro i hi hn
    have hpi : vPort gvProg w (gvRun w L B k) i = none := by
      unfold vArr at hn; exact Option.map_eq_none_iff.mp hn
    have : vLoc gvProg w (gvRun w L B k) i = w.start i := by unfold vLoc; rw [hpi]
    rw [this, hlocx] at hi
    exact hinit hi
  -- the step of `x` from `k` to `k + 1`
  have hlk1 := hlopen (o + 1) (by omega) (by omega)
  rw [← Nat.add_assoc, gvStamp_st_succ, ite_eq_left ⟨by rw [hL']; exact hfx, hok⟩, ite_eq_left hon] at hlk1
  change (gvStage _ _ _ _ _).lopen = false at hlk1
  rw [gvM_stage2 _ _ _ _ _ L B o ph hL' hB' (by rw [hclk hok]; exact hdk.2)
    (by rw [hclk hok]; exact hdk.1) hoT ho2] at hlk1
  have harrx : vArr gvProg w (gvRun w L B k) x = some (w.G.rev (w.start x) p).val := by
    unfold vArr; rw [hpx]; rfl
  rw [harrx] at hlk1
  obtain ⟨c1, c2, c3⟩ := gvM_s2 _ _ _ _ _ _ _ _ hhost hlk1
  rw [hL'] at c1
  have hj3 := hto3 j o hoT (by omega)
  have hx3 := hto3 x o hoT (by omega)
  refine ⟨c1, hj3.1.trans c2, ?_⟩
  rw [hj3.2, hx3.2]
  exact c3


end MobilityMatters.Survey.BfsAgents.DispersedAbs
