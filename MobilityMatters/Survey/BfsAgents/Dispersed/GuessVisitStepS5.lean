module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSuccessCast
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitPhaseS1
public import MobilityMatters.Survey.BfsAgents.Dispersed.Meeting

@[expose] public section

/-!
# bfs-agents / dispersed: stage S5: the mutual check across the chosen edge (GuessVisitStepS5.lean, gvStep_s5) (subtask of hub task 3177)

[Chand2025Trees] Alg. 2-6, one phase of gvProg; definitions in GuessVisitStepDefs.lean and GuessVisitDefs.lean (stages S1-S6 in its docstring).

Proof: in round `E4 + s` of the phase every agent holds its record of offset `E4` with the clock
advanced and `mtl` true exactly when some slot `s' < s` was a hit (`gvS5M`, `gvS5_step`): the
agent is the endpoint of its fragment's chosen edge (`gvS5E`), it visited `lport` in slot `s'`
(`meetMove`), the neighbour `j` behind `lport` stayed home in that slot, and `j` holds the same
chosen weight. The neighbour lies in another fragment (`GvMwoe`), so it has a distinct label
and by `meetMove_sep` (Meeting.lean) some slot `< 2L` is a hit whenever the weights agree.
Uses the proved run lemmas of GuessVisitSuccessCast.lean (`gvCast_dm`, `gvCast_act`),
GuessVisitPhaseS1.lean (`ps1_host_eq`, `ps1_host_of`, `ps1_home`, `ps1_vPort_some`,
`ps1_vPort_none`) and GuessVisitStamp.lean (`gvStamp_host`).

| source | Lean name | status |
|---|---|---|
| Alg. 2-6, one phase | `gvStep_s5` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The move of `S5`: an endpoint of the chosen edge visits `lport` when `meetMove` says so. -/
theorem gvS5_act (d l : ℕ) (x : GvState) (hl : l < 2 ^ x.L) (hok : x.ok = false)
    (hon : gvOn x = true) (h1 : gvE4 x.L x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE5 x.L x.B) :
    gvAct d l x = if gvEnd x (x.clk / gvPhi x.B + 1) ∧
        meetMove x.L l (x.clk % gvPhi x.B - gvE4 x.L x.B) = true then some x.lport
      else none := by
  have hT : gvT x.B ≤ gvE2 x.L x.B := by unfold gvE2; omega
  have hT3 : gvE2 x.L x.B ≤ gvE3 x.L x.B := by unfold gvE3; omega
  have hT4 : gvE3 x.L x.B ≤ gvE4 x.L x.B := by unfold gvE4; omega
  unfold gvAct
  rw [ite_eq_left ⟨hl, hok, hon⟩, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

/-- The stage of `S5`. -/
theorem gvS5_stage (d l : ℕ) (x : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (h1 : gvE4 x.L x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE5 x.L x.B) :
    gvStage d l x me obs = gvS5 x (x.clk / gvPhi x.B + 1) me obs := by
  have hT : gvT x.B ≤ gvE2 x.L x.B := by unfold gvE2; omega
  have hT3 : gvE2 x.L x.B ≤ gvE3 x.L x.B := by unfold gvE3; omega
  have hT4 : gvE3 x.L x.B ≤ gvE4 x.L x.B := by unfold gvE4; omega
  unfold gvStage
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left h2]

/-- `S5` leaves an agent that is not an endpoint unchanged. -/
theorem gvS5_eq_not (x : GvState) (st : ℕ) (me : Option ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ))
    (hE : ¬ gvEnd x st) : gvS5 x st me obs = x := by
  unfold gvS5
  rw [ite_eq_right hE]

/-- `S5` leaves an agent at home unchanged. -/
theorem gvS5_eq_home (x : GvState) (st : ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    gvS5 x st none obs = x := by
  unfold gvS5
  split_ifs <;> rfl

/-- `S5` leaves a visitor without a host unchanged. -/
theorem gvS5_eq_nohost (x : GvState) (st m : ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ))
    (hh : gvHostSt x.L obs = none) : gvS5 x st (some m) obs = x := by
  unfold gvS5
  split_ifs
  · rw [hh]
  · rfl

/-- `S5` at an endpoint visiting a host: `mtl` is raised when the host has the same weight. -/
theorem gvS5_eq_host (x : GvState) (st m : ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) (L' : ℕ)
    (hx : x.L = L') (lj : ℕ) (z : GvState) (hh : gvHostSt L' obs = some (lj, z))
    (hE : gvEnd x st) :
    gvS5 x st (some m) obs =
      if z.dst = st ∧ z.dec = 1 ∧ z.dw = x.dw then { x with mtl := true } else x := by
  subst hx
  unfold gvS5
  rw [ite_eq_left hE, hh]

/-- The agent is the endpoint of the chosen edge of its fragment. -/
def gvS5E (w : GraphAgentInstance) (rt : Fin w.team → Fin w.team) (lb : Fin w.team → WithTop ℕ)
    (aw ap : Fin w.team → WithTop ℕ) (y : Fin w.team) : Prop :=
  ap y = ⊤ ∧ lb y = ((WithTop.untopD 0 (aw (rt y)) : ℕ) : WithTop ℕ)

/-- Slot `s'` is a hit for `y`: `y` visits `lport`, the neighbour behind it stays home and has
the same chosen weight. -/
def gvS5Hit (w : GraphAgentInstance) (L : ℕ) (rt : Fin w.team → Fin w.team)
    (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ) (aw ap : Fin w.team → WithTop ℕ)
    (y : Fin w.team) (s' : ℕ) : Prop :=
  meetMove L (w.labels y) s' = true ∧ ∃ (p : Fin w.D) (j : Fin w.team), p.val = lp y ∧
    p.val < w.G.degree (w.start y) ∧ w.G.nbr (w.start y) p = w.start j ∧
    ¬ (gvS5E w rt lb aw ap j ∧ meetMove L (w.labels j) s' = true) ∧
    WithTop.untopD 0 (aw (rt j)) = WithTop.untopD 0 (aw (rt y))

/-- An endpoint with a hit before slot `s`. -/
def gvS5M (w : GraphAgentInstance) (L : ℕ) (rt : Fin w.team → Fin w.team)
    (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ) (aw ap : Fin w.team → WithTop ℕ)
    (y : Fin w.team) (s : ℕ) : Prop :=
  gvS5E w rt lb aw ap y ∧ ∃ s' < s, gvS5Hit w L rt lb lp aw ap y s'

/-- Recurrence for `gvS5M`: for any agent `y` and slot count `s`, a hit before slot `s + 1` holds exactly when a hit before slot `s` already held, or `y` is an endpoint of the chosen edge (`gvS5E`) and slot `s` itself is a hit (`gvS5Hit`). Pure bookkeeping on the bounded existential, with no hypotheses beyond the arguments. -/
theorem gvS5M_succ (w : GraphAgentInstance) (L : ℕ) (rt : Fin w.team → Fin w.team)
    (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ) (aw ap : Fin w.team → WithTop ℕ)
    (y : Fin w.team) (s : ℕ) :
    gvS5M w L rt lb lp aw ap y (s + 1) ↔
      gvS5M w L rt lb lp aw ap y s ∨
        (gvS5E w rt lb aw ap y ∧ gvS5Hit w L rt lb lp aw ap y s) := by
  constructor
  · rintro ⟨hE, s', hs', hh⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with h | rfl
    · exact Or.inl ⟨hE, s', h, hh⟩
    · exact Or.inr ⟨hE, hh⟩
  · rintro (⟨hE, s', hs', hh⟩ | ⟨hE, hh⟩)
    · exact ⟨hE, s', by omega, hh⟩
    · exact ⟨hE, s, by omega, hh⟩

/-- The fields of the records at offset `E4` that `S5` reads. -/
theorem gvS5_e4 (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ)
    (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ)
    (h2 : GvAtS2 w L B ph lb lp) (aw ap : Fin w.team → WithTop ℕ) (ao : Fin w.team → Bool)
    (h3 : GvAtS3 w L B ph aw ap ao) (h4 : GvAtS4 w L B ph rt aw) (y : Fin w.team) :
    (gvSt w L B (ph * gvPhi B + gvE4 L B) y).ok = false ∧
    (gvSt w L B (ph * gvPhi B + gvE4 L B) y).dst = ph + 1 ∧
    (gvSt w L B (ph * gvPhi B + gvE4 L B) y).dec = 1 ∧
    (gvSt w L B (ph * gvPhi B + gvE4 L B) y).aport = ap y ∧
    (gvSt w L B (ph * gvPhi B + gvE4 L B) y).lbest = lb y ∧
    (gvSt w L B (ph * gvPhi B + gvE4 L B) y).lport = lp y ∧
    (gvSt w L B (ph * gvPhi B + gvE4 L B) y).dw = WithTop.untopD 0 (aw (rt y)) ∧
    (gvSt w L B (ph * gvPhi B + gvE4 L B) y).mtl = false ∧
    (gvSt w L B (ph * gvPhi B + gvE4 L B) y).clk = ph * gvPhi B + gvE4 L B := by
  obtain ⟨c, sd, md, ml, he⟩ := h3 y
  have hok := (hc.2.2.2.2.2.2.2.1.1 y).1
  rw [h4 y, he, h2 y, h1 y]
  exact ⟨hok, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A record with the given clock and `mtl` is its own update. -/
theorem gvS5_eta (x : GvState) (c : ℕ) (b : Bool) (hc : x.clk = c) (hb : x.mtl = b) :
    x = { x with clk := c, mtl := b } := by
  subst hc hb
  rfl

/-- One round of `S5`. -/
theorem gvS5_step (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ)
    (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ)
    (hmw : GvMwoe w rt lb lp) (h2 : GvAtS2 w L B ph lb lp) (aw ap : Fin w.team → WithTop ℕ)
    (ao : Fin w.team → Bool) (h3 : GvAtS3 w L B ph aw ap ao) (h4 : GvAtS4 w L B ph rt aw)
    (s t : ℕ) (hs : s < 2 * L) (ht : t = ph * gvPhi B + (gvE4 L B + s))
    (ih : ∀ y, ∃ b : Bool, gvSt w L B t y =
        { gvSt w L B (ph * gvPhi B + gvE4 L B) y with clk := t, mtl := b } ∧
        (b = true ↔ gvS5M w L rt lb lp aw ap y s)) :
    ∀ y, ∃ b : Bool, gvSt w L B (t + 1) y =
        { gvSt w L B (ph * gvPhi B + gvE4 L B) y with clk := t + 1, mtl := b } ∧
        (b = true ↔ gvS5M w L rt lb lp aw ap y (s + 1)) := by
  classical
  have hX := gvS5_e4 w L B ph hc rt dd h1 lb lp h2 aw ap ao h3 h4
  obtain ⟨hw, hL, hfits, -, -, hfit, hph, -, -⟩ := hc
  obtain ⟨⟨-, hlab, -, -, hinj, -, -⟩, -⟩ := hw
  have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
  have hE5 : gvE4 L B + 2 * L < gvPhi B := by
    have h := hfit; unfold gvFit gvE5 at h; omega
  obtain ⟨hq, hm⟩ := gvCast_dm hΦ ph (gvE4 L B + s) (by omega)
  rw [← ht] at hq hm
  have hP : t / gvPhi B < gvP B := by rw [hq]; exact hph
  have hw1 : gvE4 L B ≤ t % gvPhi B := by rw [hm]; omega
  have hw2 : t % gvPhi B < gvE5 L B := by rw [hm]; unfold gvE5; omega
  choose bb hbb using ih
  have hok : ∀ a, (gvSt w L B t a).ok = false := by
    intro a; rw [(hbb a).1]; exact (hX a).1
  have hlport : ∀ a, (gvSt w L B t a).lport = lp a := by
    intro a; rw [(hbb a).1]; exact (hX a).2.2.2.2.2.1
  have hdw : ∀ a, (gvSt w L B t a).dw = WithTop.untopD 0 (aw (rt a)) := by
    intro a; rw [(hbb a).1]; exact (hX a).2.2.2.2.2.2.1
  have hdst : ∀ a, (gvSt w L B t a).dst = ph + 1 := by
    intro a; rw [(hbb a).1]; exact (hX a).2.1
  have hdec : ∀ a, (gvSt w L B t a).dec = 1 := by
    intro a; rw [(hbb a).1]; exact (hX a).2.2.1
  have hEnd : ∀ a, gvEnd (gvSt w L B t a) (ph + 1) ↔ gvS5E w rt lb aw ap a := by
    intro a
    obtain ⟨-, x2, x3, x4, x5, -, x7, -⟩ := hX a
    rw [(hbb a).1]
    show (gvSt w L B (ph * gvPhi B + gvE4 L B) a).dst = ph + 1 ∧
        (gvSt w L B (ph * gvPhi B + gvE4 L B) a).dec = 1 ∧
        (gvSt w L B (ph * gvPhi B + gvE4 L B) a).aport = ⊤ ∧
        (gvSt w L B (ph * gvPhi B + gvE4 L B) a).lbest =
          (((gvSt w L B (ph * gvPhi B + gvE4 L B) a).dw : ℕ) : WithTop ℕ) ↔ _
    rw [x2, x3, x4, x5, x7]
    simp [gvS5E]
  have hA : ∀ a, gvAct (w.G.degree (w.start a)) (w.labels a) (gvSt w L B t a) =
      if gvS5E w rt lb aw ap a ∧ meetMove L (w.labels a) s = true then some (lp a)
      else none := by
    intro a
    obtain ⟨hc', hL', hB', -⟩ := gvCast_act w L B hL hfit t hP a (hfits a) (hok a)
    have hon : gvOn (gvSt w L B t a) = true := by simp [gvOn, hB', hc', hfit, hP, hL']
    have h := gvS5_act (w.G.degree (w.start a)) (w.labels a) (gvSt w L B t a)
      (by rw [hL']; exact hfits a) (hok a) hon (by rw [hc', hB', hL']; exact hw1)
      (by rw [hc', hB', hL']; exact hw2)
    rw [hc', hB', hL', hq, hm, Nat.add_sub_cancel_left, hlport a] at h
    rw [h]
    simp only [hEnd a]
  -- the neighbour behind `lport` of an endpoint
  have hnbr : ∀ a, gvS5E w rt lb aw ap a → ∃ (p : Fin w.D) (j : Fin w.team), p.val = lp a ∧
      p.val < w.G.degree (w.start a) ∧ w.G.nbr (w.start a) p = w.start j ∧ rt j ≠ rt a := by
    intro a hE
    obtain ⟨p, j, h1', h2', h3', h4', -⟩ := (hmw a).2 (by rw [hE.2]; exact WithTop.coe_ne_top)
    exact ⟨p, j, h1', h2', h3', h4'⟩
  have huniq : ∀ a (p p' : Fin w.D) (j j' : Fin w.team), p.val = lp a → p'.val = lp a →
      w.G.nbr (w.start a) p = w.start j → w.G.nbr (w.start a) p' = w.start j' → j' = j := by
    intro a p p' j j' hp hp' hn hn'
    have : p' = p := Fin.ext (hp'.trans hp.symm)
    subst this
    exact hinj (hn'.symm.trans hn)
  have hmove : ∀ a, gvS5E w rt lb aw ap a → meetMove L (w.labels a) s = true →
      ∀ (p : Fin w.D), p.val = lp a → p.val < w.G.degree (w.start a) →
        vPort gvProg w (gvRun w L B t) a = some p := by
    intro a hE hmm p hp hpd
    exact ps1_vPort_some w L B t a p hpd (by rw [hA a, ite_eq_left ⟨hE, hmm⟩, hp])
  have hstay : ∀ a, ¬ (gvS5E w rt lb aw ap a ∧ meetMove L (w.labels a) s = true) →
      vArr gvProg w (gvRun w L B t) a = none := by
    intro a hn
    have hv := ps1_vPort_none w L B t a (by rw [hA a, ite_eq_right hn])
    simp [vArr, hv]
  intro y
  obtain ⟨hcy, hLy, hBy, hsty⟩ := gvCast_act w L B hL hfit t hP y (hfits y) (hok y)
  have hs5 := gvS5_stage (w.G.degree (w.start y)) (w.labels y) (gvSt w L B t y)
    (vArr gvProg w (gvRun w L B t) y) (vObs gvProg w (gvRun w L B t) y)
    (by rw [hcy, hBy, hLy]; exact hw1) (by rw [hcy, hBy, hLy]; exact hw2)
  rw [hcy, hBy, hq] at hs5
  rw [hsty, hs5]
  have hsame : ¬ (gvS5E w rt lb aw ap y ∧ gvS5Hit w L rt lb lp aw ap y s) →
      ∃ b : Bool, { gvSt w L B t y with clk := t + 1 } =
        { gvSt w L B (ph * gvPhi B + gvE4 L B) y with clk := t + 1, mtl := b } ∧
        (b = true ↔ gvS5M w L rt lb lp aw ap y (s + 1)) := by
    intro hn
    refine ⟨bb y, by rw [(hbb y).1], ?_⟩
    rw [(hbb y).2, gvS5M_succ]
    exact ⟨Or.inl, fun h => h.resolve_right hn⟩
  by_cases hE : gvS5E w rt lb aw ap y
  · by_cases hmy : meetMove L (w.labels y) s = true
    · obtain ⟨p, j, hp, hpd, hnb, hrt⟩ := hnbr y hE
      have hjy : j ≠ y := fun e => hrt (by rw [e])
      have hvp := hmove y hE hmy p hp hpd
      have hme : vArr gvProg w (gvRun w L B t) y = some (w.G.rev (w.start y) p).val := by
        simp [vArr, hvp]
      rw [hme]
      by_cases hjm : gvS5E w rt lb aw ap j ∧ meetMove L (w.labels j) s = true
      · -- the neighbour is away: no host
        have hnh : gvHostSt (gvSt w L B t y).L (vObs gvProg w (gvRun w L B t) y) = none := by
          cases hh : gvHostSt (gvSt w L B t y).L (vObs gvProg w (gvRun w L B t) y) with
          | none => rfl
          | some h =>
            exfalso
            obtain ⟨j', hl', ha', -⟩ := gvStamp_host w _ y _ h hh
            have hloc : vLoc gvProg w (gvRun w L B t) y = w.start j := by
              unfold vLoc; rw [hvp]; exact hnb
            have hj' := ps1_home w hinj _ j j' (hl'.trans hloc) ha'
            subst hj'
            obtain ⟨pj, jj, hpj, hpjd, -, -⟩ := hnbr j' hjm.1
            have hvj := hmove j' hjm.1 hjm.2 pj hpj hpjd
            simp [vArr, hvj] at ha'
        rw [gvS5_eq_nohost _ _ _ _ hnh]
        apply hsame
        rintro ⟨-, -, p', j', hp', -, hn', hno, -⟩
        obtain rfl := huniq y p p' j j' hp hp' hnb hn'
        exact hno hjm
      · -- the neighbour is home: it is the host
        have hhost : gvHostSt L (vObs gvProg w (gvRun w L B t) y) =
            some (w.labels j, gvSt w L B t j) :=
          ps1_host_eq w hinj _ L y j p hvp hnb (hstay j hjm) hjy (hfits j)
        rw [gvS5_eq_host _ _ _ _ _ hLy _ _ hhost ((hEnd y).mpr hE)]
        by_cases hw : WithTop.untopD 0 (aw (rt j)) = WithTop.untopD 0 (aw (rt y))
        · rw [ite_eq_left ⟨hdst j, hdec j, by rw [hdw j, hdw y]; exact hw⟩]
          refine ⟨true, by rw [(hbb y).1], ?_⟩
          rw [gvS5M_succ]
          exact ⟨fun _ => Or.inr ⟨hE, hmy, p, j, hp, hpd, hnb, hjm, hw⟩, fun _ => rfl⟩
        · rw [ite_eq_right (fun h => hw (by rw [← hdw j, ← hdw y]; exact h.2.2))]
          apply hsame
          rintro ⟨-, -, p', j', hp', -, hn', -, hw'⟩
          obtain rfl := huniq y p p' j j' hp hp' hnb hn'
          exact hw hw'
    · rw [hstay y (fun h => hmy h.2), gvS5_eq_home]
      exact hsame (fun h => hmy h.2.1)
  · rw [gvS5_eq_not _ _ _ _ (fun h => hE ((hEnd y).mp h))]
    exact hsame (fun h => hE h.1)

/-- Stage S5: the mutual check across the chosen edge. -/
theorem gvStep_s5 (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd)
    (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ)
    (hm : GvMwoe w rt lb lp) (h2 : GvAtS2 w L B ph lb lp) (aw ap : Fin w.team → WithTop ℕ)
    (ao : Fin w.team → Bool) (h3 : GvAtS3 w L B ph aw ap ao) (h4 : GvAtS4 w L B ph rt aw) :
    GvAtS5 w L B ph rt lb lp aw ap := by
  have _ := hf
  have hX := gvS5_e4 w L B ph hc rt dd h1 lb lp h2 aw ap ao h3 h4
  have hL : 0 < L := hc.2.1
  have hfits : Fits w L := hc.2.2.1
  obtain ⟨⟨-, hlab, -, -, hinj, -, -⟩, -⟩ := hc.1
  have inv : ∀ s, s ≤ 2 * L → ∀ y, ∃ b : Bool,
      gvSt w L B (ph * gvPhi B + (gvE4 L B + s)) y =
        { gvSt w L B (ph * gvPhi B + gvE4 L B) y with
          clk := ph * gvPhi B + (gvE4 L B + s), mtl := b } ∧
        (b = true ↔ gvS5M w L rt lb lp aw ap y s) := by
    intro s
    induction s with
    | zero =>
      intro _ y
      refine ⟨false, ?_, ?_⟩
      · rw [Nat.add_zero]
        exact gvS5_eta _ _ _ (hX y).2.2.2.2.2.2.2.2 (hX y).2.2.2.2.2.2.2.1
      · simp [gvS5M]
    | succ s ihs =>
      intro hs y
      have h := gvS5_step w L B ph hc rt dd h1 lb lp hm h2 aw ap ao h3 h4 s _ (by omega) rfl
        (ihs (by omega)) y
      have he : ph * gvPhi B + (gvE4 L B + (s + 1)) = ph * gvPhi B + (gvE4 L B + s) + 1 := by
        omega
      rw [he]; exact h
  intro i
  obtain ⟨b, he, hb⟩ := inv (2 * L) le_rfl i
  have key : gvS5M w L rt lb lp aw ap i (2 * L) ↔
      (ap i = ⊤ ∧ lb i = ((WithTop.untopD 0 (aw (rt i)) : ℕ) : WithTop ℕ) ∧
        ∃ (p : Fin w.D) (j : Fin w.team), p.val = lp i ∧ p.val < w.G.degree (w.start i) ∧
          w.G.nbr (w.start i) p = w.start j ∧
          WithTop.untopD 0 (aw (rt j)) = WithTop.untopD 0 (aw (rt i))) := by
    constructor
    · rintro ⟨⟨hap, hlb⟩, -, -, -, p, j, hp, hpd, hnb, -, hw⟩
      exact ⟨hap, hlb, p, j, hp, hpd, hnb, hw⟩
    · rintro ⟨hap, hlb, p, j, hp, hpd, hnb, hw⟩
      obtain ⟨p', j', hp', -, hnb', hrt, -⟩ := (hm i).2 (by rw [hlb]; exact WithTop.coe_ne_top)
      have hpp : p' = p := Fin.ext (hp'.trans hp.symm)
      subst hpp
      have hjj : j' = j := hinj (hnb'.symm.trans hnb)
      subst hjj
      have hjy : j' ≠ i := fun e => hrt (by rw [e])
      obtain ⟨s, hs, hmi, hmj⟩ := meetMove_sep (fun e => hjy (hlab e).symm) (hfits i) (hfits j')
      refine ⟨⟨hap, hlb⟩, s, hs, hmi, p', j', hp, hpd, hnb, fun h => ?_, hw⟩
      rw [hmj] at h
      exact Bool.false_ne_true h.2
  have hbd : b = decide (ap i = ⊤ ∧ lb i = ((WithTop.untopD 0 (aw (rt i)) : ℕ) : WithTop ℕ) ∧
        ∃ (p : Fin w.D) (j : Fin w.team), p.val = lp i ∧ p.val < w.G.degree (w.start i) ∧
          w.G.nbr (w.start i) p = w.start j ∧
          WithTop.untopD 0 (aw (rt j)) = WithTop.untopD 0 (aw (rt i))) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hb.trans key
  have h5 : ph * gvPhi B + gvE5 L B = ph * gvPhi B + (gvE4 L B + 2 * L) := by
    unfold gvE5; omega
  rw [h5, he, hbd]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
