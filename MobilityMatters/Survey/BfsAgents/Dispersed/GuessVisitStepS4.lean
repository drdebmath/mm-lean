module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSuccessCast
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitPhaseS1
public import MobilityMatters.Survey.BfsAgents.Shared.Gvfins4Act

@[expose] public section

/-!
# bfs-agents / dispersed: stage S4: every root decides merge and the decision reaches every agent (GuessVisitStepS4.lean, gvStep_s4) (subtask of hub task 3177)

[Chand2025Trees] Alg. 2-6, one phase of gvProg; definitions in GuessVisitStepDefs.lean and GuessVisitDefs.lean (stages S1-S6 in its docstring).

Proof: in round `E3 + s` of the phase every agent of depth `< s` holds the merge decision of
its root and every other agent holds its record of offset `E3` (`gvS4Want`, `gvS4_step`). A root
is `done`, open and has a finite `aw` at `E3`, so it decides merge (not success) in the first
round; an agent of depth `d` visits its parent and copies the decision in round `E3 + d`; since
depths are `< n` and `2n + 2 ≤ T`, all agents are decided by `E4 = E3 + T`. Uses the
proved run lemmas of GuessVisitSuccessCast.lean (`gvCast_dm`, `gvCast_act`) and
GuessVisitPhaseS1.lean (`ps1_host_eq`, `ps1_host_of`).

| source | Lean name | status |
|---|---|---|
| Alg. 2-6, one phase | `gvStep_s4` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The move of `S4`: a stamped agent without the decision visits its parent. -/
theorem gvS4_act (d l : ℕ) (x : GvState) (hl : l < 2 ^ x.L) (hok : x.ok = false)
    (hon : gvOn x = true) (h1 : gvE3 x.L x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE4 x.L x.B) :
    gvAct d l x = if x.fst = x.clk / gvPhi x.B + 1 ∧ x.dst ≠ x.clk / gvPhi x.B + 1
      then x.par else none :=
  gvAct_s4 d l x hl hok hon h1 h2

/-- The stage of `S4`. -/
theorem gvS4_stage (d l : ℕ) (x : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (h1 : gvE3 x.L x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE4 x.L x.B) :
    gvStage d l x me obs = gvS4 x (x.clk / gvPhi x.B + 1) me obs := by
  have hT : gvT x.B ≤ gvE2 x.L x.B := by unfold gvE2; omega
  have hT3 : gvE2 x.L x.B ≤ gvE3 x.L x.B := by unfold gvE3; omega
  unfold gvStage
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

/-- `S4` leaves a decided agent unchanged. -/
theorem gvS4_eq_done (x : GvState) (st : ℕ) (me : Option ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ))
    (hd : x.dst = st) : gvS4 x st me obs = x := by
  unfold gvS4
  rw [ite_eq_right (fun h => h.2 hd)]

/-- `S4` at an open root that is `done` with a finite `aw`: the merge decision. -/
theorem gvS4_eq_root (x : GvState) (st : ℕ) (me : Option ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ))
    (h : x.fst = st) (hd : x.dst ≠ st) (hp : x.par = none) (hao : x.aopen = true)
    (hdone : x.done = true) (haw : x.aw ≠ ⊤) :
    gvS4 x st me obs = { x with dst := st, dec := 1, dw := WithTop.untopD 0 x.aw } := by
  unfold gvS4
  rw [ite_eq_left ⟨h, hd⟩, hp]
  dsimp only
  rw [ite_eq_right (fun h' => by rw [hao] at h'; exact Bool.noConfusion h'.2.1),
    ite_eq_left ⟨hdone, haw⟩]

/-- `S4` at a visitor whose host holds the merge decision: it copies it. -/
theorem gvS4_eq_copy (x : GvState) (st mv : ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) (L' : ℕ)
    (hx : x.L = L') (h : x.fst = st) (hd : x.dst ≠ st) (q : ℕ) (hp : x.par = some q)
    (lj : ℕ) (z : GvState) (hh : gvHostSt L' obs = some (lj, z)) (hd2 : z.dst = st)
    (hdec : z.dec = 1) :
    gvS4 x st (some mv) obs = { x with dst := st, dec := 1, dw := z.dw } := by
  subst hx
  unfold gvS4
  rw [ite_eq_left ⟨h, hd⟩, hp]
  dsimp only
  rw [hh]
  dsimp only
  rw [ite_eq_left hd2, ite_eq_right (by rw [hdec]; decide), hdec]

/-- `S4` at a visitor whose host has no decision of this phase: nothing changes. -/
theorem gvS4_eq_wait (x : GvState) (st mv : ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) (L' : ℕ)
    (hx : x.L = L') (h : x.fst = st) (hd : x.dst ≠ st) (q : ℕ) (hp : x.par = some q)
    (hno : ∀ hst, gvHostSt L' obs = some hst → hst.2.dst ≠ st) :
    gvS4 x st (some mv) obs = x := by
  subst hx
  unfold gvS4
  rw [ite_eq_left ⟨h, hd⟩, hp]
  dsimp only
  cases hh : gvHostSt x.L obs with
  | none => rfl
  | some hst =>
    dsimp only
    rw [ite_eq_right (hno hst hh)]

/-- The fields of the records at offset `E3` that `S4` reads. -/
theorem gvS4_e3 (w : GraphAgentInstance) (L B ph : ℕ) (rt : Fin w.team → Fin w.team)
    (dd : Fin w.team → ℕ) (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ)
    (lp : Fin w.team → ℕ) (h2 : GvAtS2 w L B ph lb lp) (aw ap : Fin w.team → WithTop ℕ)
    (ao : Fin w.team → Bool) (h3 : GvAtS3 w L B ph aw ap ao) (y : Fin w.team) :
    (gvSt w L B (ph * gvPhi B + gvE3 L B) y).ok = (gvSt w L B (ph * gvPhi B) y).ok ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) y).par = (gvSt w L B (ph * gvPhi B) y).par ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) y).fst = ph + 1 ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) y).dst = (gvSt w L B (ph * gvPhi B) y).dst ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) y).done = true ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) y).aw = aw y ∧
    (gvSt w L B (ph * gvPhi B + gvE3 L B) y).aopen = ao y := by
  obtain ⟨c, sd, md, ml, he⟩ := h3 y
  rw [he, h2 y, h1 y]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The state wanted in macro round `t`, `s` rounds into `S4`: an agent of depth `< s` holds
the merge decision of its root, the others their record of offset `E3`. -/
noncomputable def gvS4Want (w : GraphAgentInstance) (L B ph : ℕ) (rt : Fin w.team → Fin w.team)
    (dd : Fin w.team → ℕ) (aw : Fin w.team → WithTop ℕ) (s t : ℕ) (y : Fin w.team) : GvState :=
  if dd y < s then
    { gvSt w L B (ph * gvPhi B + gvE3 L B) y with
      clk := t, dst := ph + 1, dec := 1, dw := WithTop.untopD 0 (aw (rt y)) }
  else { gvSt w L B (ph * gvPhi B + gvE3 L B) y with clk := t }

/-- One round of `S4`. -/
theorem gvS4_step (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd)
    (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ)
    (h2 : GvAtS2 w L B ph lb lp) (aw ap : Fin w.team → WithTop ℕ) (ao : Fin w.team → Bool)
    (h3 : GvAtS3 w L B ph aw ap ao)
    (hr : ∀ i : Fin w.team, (gvSt w L B (ph * gvPhi B) i).par = none → aw i ≠ ⊤ ∧ ao i = true)
    (s t : ℕ) (hs : s < gvT B) (ht : t = ph * gvPhi B + (gvE3 L B + s))
    (ih : ∀ y, gvSt w L B t y = gvS4Want w L B ph rt dd aw s t y) :
    ∀ y, gvSt w L B (t + 1) y = gvS4Want w L B ph rt dd aw (s + 1) (t + 1) y := by
  classical
  obtain ⟨hw, hL, hfits, -, -, hfit, hph, hgood, -⟩ := hc
  have hinj : Function.Injective w.start := by
    obtain ⟨⟨-, -, -, -, hinit, -, -⟩, -⟩ := hw
    exact hinit
  have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
  have hE : gvE3 L B + gvT B + 2 * L < gvPhi B := by
    have h := hfit; unfold gvFit gvE5 gvE4 at h; omega
  obtain ⟨hq, hm⟩ := gvCast_dm hΦ ph (gvE3 L B + s) (by omega)
  rw [← ht] at hq hm
  have hP : t / gvPhi B < gvP B := by rw [hq]; exact hph
  have hw1 : gvE3 L B ≤ t % gvPhi B := by rw [hm]; omega
  have hw2 : t % gvPhi B < gvE4 L B := by rw [hm]; unfold gvE4; omega
  have hE3 := gvS4_e3 w L B ph rt dd h1 lb lp h2 aw ap ao h3
  have hok : ∀ y, (gvSt w L B t y).ok = false := by
    intro y; rw [ih y]; unfold gvS4Want
    split_ifs <;> exact (hE3 y).1.trans (hgood.1 y).1
  have hpar : ∀ y, (gvSt w L B t y).par = (gvSt w L B (ph * gvPhi B) y).par := by
    intro y; rw [ih y]; unfold gvS4Want
    split_ifs <;> exact (hE3 y).2.1
  have hfst : ∀ y, (gvSt w L B t y).fst = ph + 1 := by
    intro y; rw [ih y]; unfold gvS4Want
    split_ifs <;> exact (hE3 y).2.2.1
  have hdone : ∀ y, (gvSt w L B t y).done = true := by
    intro y; rw [ih y]; unfold gvS4Want
    split_ifs <;> exact (hE3 y).2.2.2.2.1
  have haw : ∀ y, (gvSt w L B t y).aw = aw y := by
    intro y; rw [ih y]; unfold gvS4Want
    split_ifs <;> exact (hE3 y).2.2.2.2.2.1
  have haop : ∀ y, (gvSt w L B t y).aopen = ao y := by
    intro y; rw [ih y]; unfold gvS4Want
    split_ifs <;> exact (hE3 y).2.2.2.2.2.2
  have hyes : ∀ y, dd y < s → (gvSt w L B t y).dst = ph + 1 ∧ (gvSt w L B t y).dec = 1 ∧
      (gvSt w L B t y).dw = WithTop.untopD 0 (aw (rt y)) := by
    intro y hy; rw [ih y]; unfold gvS4Want; rw [ite_eq_left hy]; exact ⟨rfl, rfl, rfl⟩
  have hno : ∀ y, ¬ dd y < s → (gvSt w L B t y).dst ≤ ph := by
    intro y hy; rw [ih y]; unfold gvS4Want; rw [ite_eq_right hy]
    exact (hE3 y).2.2.2.1.trans_le (hgood.1 y).2.2.2.2.2.1
  have hA : ∀ j, gvProg.act (w.G.degree (w.start j)) (w.labels j) (gvRun w L B t j) =
      if (gvSt w L B t j).dst ≠ ph + 1 then (gvSt w L B t j).par else none := by
    intro j
    obtain ⟨hc', hL', hB', -⟩ := gvCast_act w L B hL hfit t hP j (hfits j) (hok j)
    have hon : gvOn (gvSt w L B t j) = true := by simp [gvOn, hB', hc', hfit, hP, hL']
    have h := gvS4_act (w.G.degree (w.start j)) (w.labels j) (gvSt w L B t j)
      (by rw [hL']; exact hfits j) (hok j) hon (by rw [hc', hB', hL']; exact hw1)
      (by rw [hc', hB', hL']; exact hw2)
    rw [hc', hB', hq] at h
    show gvAct _ _ (gvSt w L B t j) = _
    rw [h, hfst j]
    simp
  have hport : ∀ j (p : Fin w.D), (gvSt w L B t j).dst ≠ ph + 1 →
      (gvSt w L B t j).par = some p.val → p.val < w.G.degree (w.start j) →
      vPort gvProg w (gvRun w L B t) j = some p := by
    intro j p hd hpj hpd
    have hact : gvProg.act (w.G.degree (w.start j)) (w.labels j) (gvRun w L B t j) =
        some p.val := by
      rw [hA j, ite_eq_left hd, hpj]
    unfold vPort
    rw [hact]
    exact dite_eq_left (⟨p.isLt, hpd⟩ : p.val < w.D ∧ p.val < w.G.degree (w.start j))
  have hhome : ∀ j, (gvSt w L B t j).dst = ph + 1 →
      vArr gvProg w (gvRun w L B t) j = none := by
    intro j hd
    have hact : gvProg.act (w.G.degree (w.start j)) (w.labels j) (gvRun w L B t j) = none := by
      rw [hA j, ite_eq_right (not_not.mpr hd)]
    simp [vArr, vPort, hact]
  intro y
  obtain ⟨hcy, hLy, hBy, hsty⟩ := gvCast_act w L B hL hfit t hP y (hfits y) (hok y)
  have hs4 := gvS4_stage (w.G.degree (w.start y)) (w.labels y) (gvSt w L B t y)
    (vArr gvProg w (gvRun w L B t) y) (vObs gvProg w (gvRun w L B t) y)
    (by rw [hcy, hBy, hLy]; exact hw1) (by rw [hcy, hBy, hLy]; exact hw2)
  rw [hcy, hBy, hq] at hs4
  rw [hsty, hs4]
  by_cases hys : dd y < s
  · -- already decided: nothing changes but the clock
    rw [gvS4_eq_done _ _ _ _ (hyes y hys).1, ih y]
    unfold gvS4Want
    rw [ite_eq_left hys, ite_eq_left (show dd y < s + 1 by omega)]
  · have hdy := hno y hys
    rcases (hgood.1 y).2.2.2.2.2.2 with hroot | ⟨j, p, hp, hpd, hnb⟩
    · -- a root decides merge in the first round
      obtain ⟨hrty, hddy⟩ := (hf y).2.2.1 hroot
      obtain ⟨hawy, haoy⟩ := hr y hroot
      have hpn : (gvSt w L B t y).par = none := (hpar y).trans hroot
      rw [gvS4_eq_root _ _ _ _ (hfst y) (by omega) hpn (by rw [haop y]; exact haoy) (hdone y)
          (by rw [haw y]; exact hawy),
        show WithTop.untopD 0 (gvSt w L B t y).aw = WithTop.untopD 0 (aw (rt y)) by
          rw [hrty, haw y], ih y]
      unfold gvS4Want
      rw [ite_eq_right hys, ite_eq_left (show dd y < s + 1 by omega)]
    · -- a non-root agent visits its parent
      obtain ⟨hrtj, hddj⟩ := (hf y).2.2.2 j ⟨p, hp, hpd, hnb⟩
      have hpt : (gvSt w L B t y).par = some p.val := (hpar y).trans hp
      have hvp := hport y p (by omega) hpt hpd
      have hme : vArr gvProg w (gvRun w L B t) y = some (w.G.rev (w.start y) p).val := by
        simp [vArr, hvp]
      have hhj : ∀ h, gvHostSt L (vObs gvProg w (gvRun w L B t) y) = some h →
          h = (w.labels j, gvSt w L B t j) :=
        fun h hh => ps1_host_of w hinj _ L y j p hvp hnb h hh
      rw [hme]
      by_cases hjs : dd j < s
      · -- the parent is decided: copy its decision
        obtain ⟨hdj, hdecj, hdwj⟩ := hyes j hjs
        have hjy : j ≠ y := by rintro rfl; omega
        have hhost : gvHostSt L (vObs gvProg w (gvRun w L B t) y) =
            some (w.labels j, gvSt w L B t j) :=
          ps1_host_eq w hinj _ L y j p hvp hnb (hhome j hdj) hjy (hfits j)
        rw [gvS4_eq_copy _ _ _ _ _ hLy (hfst y) (by omega) _ hpt _ _ hhost hdj hdecj, hdwj,
          ← hrtj, ih y]
        unfold gvS4Want
        rw [ite_eq_right hys, ite_eq_left (show dd y < s + 1 by omega)]
      · -- the parent is not decided yet: nothing changes but the clock
        have hny : ¬ dd y < s + 1 := by omega
        have hdj := hno j hjs
        rw [gvS4_eq_wait _ _ _ _ _ hLy (hfst y) (by omega) _ hpt (fun hst hh => by
            obtain rfl := hhj hst hh
            show (gvSt w L B t j).dst ≠ ph + 1
            omega), ih y]
        unfold gvS4Want
        rw [ite_eq_right hys, ite_eq_right hny]

/-- Stage S4: every root decides merge and the decision reaches every agent. -/
theorem gvStep_s4 (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd)
    (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ)
    (h2 : GvAtS2 w L B ph lb lp) (aw ap : Fin w.team → WithTop ℕ) (ao : Fin w.team → Bool)
    (h3 : GvAtS3 w L B ph aw ap ao)
    (hr : ∀ i : Fin w.team, (gvSt w L B (ph * gvPhi B) i).par = none → aw i ≠ ⊤ ∧ ao i = true) :
    GvAtS4 w L B ph rt aw := by
  have hT : 2 * w.n + 2 ≤ gvT B := hc.2.2.2.2.1
  have hInv : ∀ s, s ≤ gvT B → ∀ y, gvSt w L B (ph * gvPhi B + (gvE3 L B + s)) y =
      gvS4Want w L B ph rt dd aw s (ph * gvPhi B + (gvE3 L B + s)) y := by
    intro s
    induction s with
    | zero =>
      intro _ y
      unfold gvS4Want
      rw [ite_eq_right (Nat.not_lt_zero _), Nat.add_zero]
      obtain ⟨c, sd, md, ml, he⟩ := h3 y
      rw [he]
    | succ s ihs =>
      intro hs y
      have h := gvS4_step w L B ph hc rt dd hf h1 lb lp h2 aw ap ao h3 hr s _ (by omega) rfl
        (ihs (by omega)) y
      have he : ph * gvPhi B + (gvE3 L B + (s + 1)) = ph * gvPhi B + (gvE3 L B + s) + 1 := by
        omega
      rw [he]; exact h
  intro i
  have h := hInv (gvT B) le_rfl i
  unfold gvS4Want at h
  rw [ite_eq_left (by have := (hf i).2.1; omega)] at h
  exact h

end MobilityMatters.Survey.BfsAgents.DispersedAbs
