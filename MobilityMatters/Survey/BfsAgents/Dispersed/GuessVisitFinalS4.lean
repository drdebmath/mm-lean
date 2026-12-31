module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStamp
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSuccessCast
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitPhaseS1
public import MobilityMatters.Survey.BfsAgents.Shared.Gvfins4Act

@[expose] public section

/-!
# bfs-agents / dispersed: the success broadcast S4 raises every flag (GuessVisitFinalS4.lean, gvFin_s4) (piece of hub task 3178)

Proves `gvFin_s4`: with a single root `r` that is `done`, not open and below the caps at offset `E3`, every agent stamped `ph + 1` with an older decision stamp and a parent one level up, the root decides success and the broadcast `S4` raises every flag by offset `E4`.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] §4.3 success decision and broadcast (S4) | `gvFin_s4` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The move of `S4`: a stamped agent without the decision visits its parent. -/
theorem gvFinS4_act (d l : ℕ) (x : GvState) (hl : l < 2 ^ x.L) (hok : x.ok = false)
    (hon : gvOn x = true) (h1 : gvE3 x.L x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE4 x.L x.B) :
    gvAct d l x = if x.fst = x.clk / gvPhi x.B + 1 ∧ x.dst ≠ x.clk / gvPhi x.B + 1
      then x.par else none :=
  gvAct_s4 d l x hl hok hon h1 h2

/-- An agent with a raised flag stays home. -/
theorem gvFinS4_act_ok (d l : ℕ) (x : GvState) (hok : x.ok = true) : gvAct d l x = none := by
  unfold gvAct
  rw [ite_eq_right]
  intro h
  rw [hok] at h
  exact absurd h.2.1 (by decide)

/-- The stage of `S4`. -/
theorem gvFinS4_stage (d l : ℕ) (x : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (h1 : gvE3 x.L x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE4 x.L x.B) :
    gvStage d l x me obs = gvS4 x (x.clk / gvPhi x.B + 1) me obs := by
  have hT : gvT x.B ≤ gvE2 x.L x.B := by unfold gvE2; omega
  have hT3 : gvE2 x.L x.B ≤ gvE3 x.L x.B := by unfold gvE3; omega
  unfold gvStage
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

/-- The invariant of `S4` in macro round `t`, `s` rounds into `S4` of phase `ph`: stamps and
parents are kept, a raised flag comes with the success decision of the phase, a lowered flag
with an older decision stamp, and an agent of depth `< s` (read at `E3`) has its flag raised. -/
def GvFinS4Inv (w : GraphAgentInstance) (L B ph t s : ℕ) : Prop :=
  ∀ y : Fin w.team,
    (gvSt w L B t y).fst = ph + 1 ∧
    (gvSt w L B t y).par = (gvSt w L B (ph * gvPhi B + gvE3 L B) y).par ∧
    ((gvSt w L B t y).ok = true → (gvSt w L B t y).dst = ph + 1 ∧ (gvSt w L B t y).dec = 2) ∧
    ((gvSt w L B t y).ok = false → (gvSt w L B t y).dst ≤ ph) ∧
    ((gvSt w L B (ph * gvPhi B + gvE3 L B) y).dep < s → (gvSt w L B t y).ok = true)

/-- One round of `S4` keeps the invariant. -/
theorem gvFinS4_step (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ) (hL : 0 < L)
    (hfits : Fits w L) (hfit : gvFit L B) (ph : ℕ) (hph : ph < gvP B) (r : Fin w.team)
    (hX : ∀ i : Fin w.team,
      (i = r ∧ (gvSt w L B (ph * gvPhi B + gvE3 L B) i).par = none ∧
          (gvSt w L B (ph * gvPhi B + gvE3 L B) i).dep = 0) ∨
        ∃ j, GvPar w L B (ph * gvPhi B + gvE3 L B) i j ∧
          (gvSt w L B (ph * gvPhi B + gvE3 L B) j).dep + 1 =
            (gvSt w L B (ph * gvPhi B + gvE3 L B) i).dep)
    (hr : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).done = true ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).aopen = false ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).cnt < B ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).sdeg < B * B)
    (s t : ℕ) (hs : s < gvT B) (ht : t = ph * gvPhi B + (gvE3 L B + s))
    (ih : GvFinS4Inv w L B ph t s) : GvFinS4Inv w L B ph (t + 1) (s + 1) := by
  classical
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
  have hA : ∀ j, gvProg.act (w.G.degree (w.start j)) (w.labels j) (gvRun w L B t j) =
      if (gvSt w L B t j).ok = false ∧ (gvSt w L B t j).dst ≠ ph + 1
        then (gvSt w L B t j).par else none := by
    intro j
    cases hok : (gvSt w L B t j).ok
    · obtain ⟨hc, hL', hB', -⟩ := gvCast_act w L B hL hfit t hP j (hfits j) hok
      have hon : gvOn (gvSt w L B t j) = true := by simp [gvOn, hB', hc, hfit, hP, hL']
      have h := gvFinS4_act (w.G.degree (w.start j)) (w.labels j) (gvSt w L B t j)
        (by rw [hL']; exact hfits j) hok hon (by rw [hc, hB', hL']; exact hw1)
        (by rw [hc, hB', hL']; exact hw2)
      rw [hc, hB', hq] at h
      show gvAct _ _ (gvSt w L B t j) = _
      rw [h, (ih j).1]
      simp
    · show gvAct _ _ (gvSt w L B t j) = _
      rw [gvFinS4_act_ok _ _ _ hok]
      simp
  have hport : ∀ j (p : Fin w.D), (gvSt w L B t j).ok = false →
      (gvSt w L B t j).par = some p.val → p.val < w.G.degree (w.start j) →
      vPort gvProg w (gvRun w L B t) j = some p := by
    intro j p hok hpj hpd
    have hd := (ih j).2.2.2.1 hok
    have hact : gvProg.act (w.G.degree (w.start j)) (w.labels j) (gvRun w L B t j) =
        some p.val := by
      rw [hA j, ite_eq_left ⟨hok, by omega⟩, hpj]
    unfold vPort
    rw [hact]
    exact dite_eq_left (⟨p.isLt, hpd⟩ : p.val < w.D ∧ p.val < w.G.degree (w.start j))
  have hhome : ∀ j, (gvSt w L B t j).ok = true → vArr gvProg w (gvRun w L B t) j = none := by
    intro j hok
    have hact : gvProg.act (w.G.degree (w.start j)) (w.labels j) (gvRun w L B t j) = none := by
      rw [hA j, hok]; simp
    simp [vArr, vPort, hact]
  intro y
  obtain ⟨i1, i2, i3, i4, i5⟩ := ih y
  cases hoky : (gvSt w L B t y).ok
  · obtain ⟨hcy, hLy, hBy, hsty⟩ := gvCast_act w L B hL hfit t hP y (hfits y) hoky
    have hs4 := gvFinS4_stage (w.G.degree (w.start y)) (w.labels y) (gvSt w L B t y)
      (vArr gvProg w (gvRun w L B t) y) (vObs gvProg w (gvRun w L B t) y)
      (by rw [hcy, hBy, hLy]; exact hw1) (by rw [hcy, hBy, hLy]; exact hw2)
    rw [hcy, hBy, hq] at hs4
    have hdy : (gvSt w L B t y).dst ≤ ph := i4 hoky
    rcases hX y with ⟨hyr, hpar0, hdep0⟩ | ⟨j, ⟨p, hp, hpd, hnb⟩, hdj⟩
    · -- the root decides success
      have hs0 : s = 0 := by
        by_contra hne
        have h := i5 (by rw [hdep0]; omega)
        rw [hoky] at h
        exact Bool.false_ne_true h
      have hxe : gvSt w L B t y = gvSt w L B (ph * gvPhi B + gvE3 L B) y := by
        rw [ht, hs0, Nat.add_zero]
      have hcond : (gvSt w L B t y).done = true ∧ (gvSt w L B t y).aopen = false ∧
          (gvSt w L B t y).cnt < (gvSt w L B t y).B ∧
          (gvSt w L B t y).sdeg < (gvSt w L B t y).B * (gvSt w L B t y).B := by
        rw [hBy, hxe, hyr]; exact hr
      have hpn : (gvSt w L B t y).par = none := i2.trans hpar0
      rw [hsty, hs4]
      unfold gvS4
      rw [ite_eq_left ⟨i1, by omega⟩, hpn]
      dsimp only
      rw [ite_eq_left hcond]
      exact ⟨i1, hpar0.symm, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by simp), fun _ => rfl⟩
    · -- a non-root agent copies a decided parent
      have hpt : (gvSt w L B t y).par = some p.val := i2.trans hp
      have hvp := hport y p hoky hpt hpd
      have hme : vArr gvProg w (gvRun w L B t) y = some (w.G.rev (w.start y) p).val := by
        simp [vArr, hvp]
      have hjt : (gvSt w L B t j).ok = true →
          gvHostSt L (vObs gvProg w (gvRun w L B t) y) = some (w.labels j, gvSt w L B t j) := by
        intro hokj
        have hjy : j ≠ y := by rintro rfl; omega
        exact ps1_host_eq w hinj _ L y j p hvp hnb (hhome j hokj) hjy (hfits j)
      have hhj : ∀ h, gvHostSt L (vObs gvProg w (gvRun w L B t) y) = some h →
          h = (w.labels j, gvSt w L B t j) :=
        fun h hh => ps1_host_of w hinj _ L y j p hvp hnb h hh
      rw [hsty, hs4]
      unfold gvS4
      rw [ite_eq_left ⟨i1, by omega⟩, hpt, hme, hLy]
      dsimp only
      cases hh : gvHostSt L (vObs gvProg w (gvRun w L B t) y) with
      | none =>
        dsimp only
        refine ⟨i1, i2, fun h => absurd (hoky.symm.trans h) Bool.false_ne_true,
          fun _ => hdy, fun hl => ?_⟩
        have hokj := (ih j).2.2.2.2 (by omega)
        rw [hjt hokj] at hh
        cases hh
      | some h =>
        obtain rfl := hhj h hh
        dsimp only
        by_cases hd : (gvSt w L B t j).dst = ph + 1
        · have hokj : (gvSt w L B t j).ok = true := by
            cases hk : (gvSt w L B t j).ok
            · have := (ih j).2.2.2.1 hk; omega
            · rfl
          obtain ⟨-, hdec⟩ := (ih j).2.2.1 hokj
          rw [ite_eq_left hd, ite_eq_left hdec]
          exact ⟨i1, hp.symm, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by simp), fun _ => rfl⟩
        · rw [ite_eq_right hd]
          refine ⟨i1, i2, fun h => absurd (hoky.symm.trans h) Bool.false_ne_true,
            fun _ => hdy, fun hl => ?_⟩
          exact absurd ((ih j).2.2.1 ((ih j).2.2.2.2 (by omega))).1 hd
  · rw [gvCast_frz w L B hL t y (fun h => by rw [hoky] at h; exact absurd h.2 (by decide))]
    exact ⟨i1, i2, i3, i4, fun _ => hoky⟩

/-- Stage `S4`: the root decides success and every flag is raised. -/
theorem gvFin_s4 (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ) (hL : 0 < L)
    (hfits : Fits w L) (hK : maxDeg w ≤ gvK L B) (hT : 2 * w.n + 2 ≤ gvT B) (hfit : gvFit L B)
    (ph : ℕ) (hph : ph < gvP B) (r : Fin w.team)
    (h3 : ∀ i : Fin w.team,
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).ok = false ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).L = L ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).B = B ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).clk = ph * gvPhi B + gvE3 L B ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).dst ≤ ph ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).dep < w.n ∧
      ((i = r ∧ (gvSt w L B (ph * gvPhi B + gvE3 L B) i).par = none ∧
          (gvSt w L B (ph * gvPhi B + gvE3 L B) i).dep = 0) ∨
        ∃ j, GvPar w L B (ph * gvPhi B + gvE3 L B) i j ∧
          (gvSt w L B (ph * gvPhi B + gvE3 L B) j).dep + 1 =
            (gvSt w L B (ph * gvPhi B + gvE3 L B) i).dep))
    (hr : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).done = true ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).aopen = false ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).cnt < B ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).sdeg < B * B)
    (i : Fin w.team) :
    (gvSt w L B (ph * gvPhi B + gvE4 L B) i).ok = true := by
  -- the degree bound is not needed here: the broadcast only follows parent ports
  have _ := hK
  have hX := fun i => (h3 i).2.2.2.2.2.2.2
  have hInv : ∀ s, s ≤ gvT B →
      GvFinS4Inv w L B ph (ph * gvPhi B + (gvE3 L B + s)) s := by
    intro s
    induction s with
    | zero =>
      intro _ y
      rw [Nat.add_zero]
      obtain ⟨hok, -, -, -, hfst, hdst, -⟩ := h3 y
      exact ⟨hfst, rfl, fun h => absurd (hok.symm.trans h) Bool.false_ne_true, fun _ => hdst,
        fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ s ihs =>
      intro hs
      have h := gvFinS4_step w hw L B hL hfits hfit ph hph r hX hr s _ (by omega) rfl
        (ihs (by omega))
      have he : ph * gvPhi B + (gvE3 L B + (s + 1)) = ph * gvPhi B + (gvE3 L B + s) + 1 := by
        omega
      rw [he]; exact h
  have he : ph * gvPhi B + gvE4 L B = ph * gvPhi B + (gvE3 L B + gvT B) := rfl
  rw [he]
  exact (hInv (gvT B) le_rfl i).2.2.2.2 (by have := (h3 i).2.2.2.2.2.2.1; omega)

end MobilityMatters.Survey.BfsAgents.DispersedAbs
