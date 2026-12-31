module

public import MobilityMatters.Survey.Gathering.FcomSixAsync

@[expose] public section

/-!
# NS-FCOM-6-color gathers in every fair event run (modes)

The invariant of `proof/gathering-fcom-alg2.md` §2 on the global transition system of
`FcomSixAsync`: the modes `Pre` (nobody has moved), `Chase a y` (`a` goes to the waiting robot at
`y`), `HH` (both go to the midpoint), `HS r` (`r` goes to the midpoint, the other waits and becomes
the chaser once `r` shows `N`) and the absorbing `G p`.
-/

namespace MobilityMatters.Survey.Gathering.FcomSixAsync

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

theorem fin_two' (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

theorem other_eq_iff {i j : Fin 2} : j ≠ i ↔ j = other i := by
  fin_cases i <;> fin_cases j <;> decide

theorem mem_segment_same {x q : P} (h : q ∈ segment ℝ x x) : q = x := by
  rw [segment_same] at h; exact h

/-! ## The rule, case by case -/

theorem keepR_zero (c : Fin 6) : keepR 0 c = true := by simp [keepR]
theorem keepR_M (d : ℝ) : keepR d cM = true := by simp [keepR]
theorem keepR_ne {d : ℝ} {c : Fin 6} (hd : d ≠ 0) (hc : c ≠ cM) : keepR d c = false := by
  simp [keepR, hd, hc]

theorem rule_zero (c : Fin 6) : rule 0 c = (cM, .stay) := by simp [rule]
theorem rule_M (d : ℝ) : (rule d cM).2 = .stay := by
  unfold rule; by_cases hd : d = 0 <;> simp [hd, show cM ≠ cI by decide]
theorem rule_I {d : ℝ} (hd : d ≠ 0) : rule d cI = (cC (kap d), .stay) := by simp [rule, hd]
theorem rule_N {d : ℝ} (hd : d ≠ 0) : rule d cN = (cM, .chase) := by
  simp [rule, hd, cN, cI, cM]
theorem rule_C {d : ℝ} (hd : d ≠ 0) (j : ZMod 3) :
    rule d (cC j) = if kap d - j = 0 then (cM, .half) else if kap d - j = 1 then (cM, .chase)
      else (cN, .stay) := by
  simp [rule, hd, cC_ne_cI, cC_ne_cM, cC_ne_cN, idx_cC]

/-- The current configuration, as a snapshot. -/
def cur (g : GS) : CF := fun j => (g.pos j, g.col j)

theorem gd_ne_zero {σ : ℝ} (hσ : 0 < σ) {cf : CF} {i : Fin 2}
    (h : (cf i).1 ≠ (cf (other i)).1) : gd σ cf i ≠ 0 := by
  unfold gd
  exact mul_ne_zero hσ.ne' (dist_ne_zero.2 h)

theorem gdest_eq_of_same (σ : ℝ) (cf : CF) (i : Fin 2) (h : (cf i).1 = (cf (other i)).1) :
    gdest σ cf i = (cf i).1 := by
  simp [gdest, gd, h, rule_zero, toDest]

theorem gcol_eq_of_same (σ : ℝ) (cf : CF) (i : Fin 2) (h : (cf i).1 = (cf (other i)).1)
    (old : Fin 6) : gcol σ cf i old = old := by
  simp [gcol, gd, h, keepR_zero]

theorem gdest_eq_of_M (σ : ℝ) (cf : CF) (i : Fin 2) (h : (cf (other i)).2 = cM) :
    gdest σ cf i = (cf i).1 := by
  simp only [gdest, h, rule_M, toDest]

theorem gcol_eq_of_M (σ : ℝ) (cf : CF) (i : Fin 2) (h : (cf (other i)).2 = cM) (old : Fin 6) :
    gcol σ cf i old = old := by
  simp [gcol, h, keepR_M]

theorem gdest_I {σ : ℝ} (hσ : 0 < σ) {cf : CF} {i : Fin 2}
    (h : (cf i).1 ≠ (cf (other i)).1) (hc : (cf (other i)).2 = cI) : gdest σ cf i = (cf i).1 := by
  simp only [gdest, hc, rule_I (gd_ne_zero hσ h), toDest]

theorem gcol_I {σ : ℝ} (hσ : 0 < σ) {cf : CF} {i : Fin 2}
    (h : (cf i).1 ≠ (cf (other i)).1) (hc : (cf (other i)).2 = cI) (old : Fin 6) :
    gcol σ cf i old = cC (kap (gd σ cf i)) := by
  simp [gcol, hc, keepR_ne (gd_ne_zero hσ h) (show cI ≠ cM by decide), rule_I (gd_ne_zero hσ h)]

theorem gdest_N {σ : ℝ} (hσ : 0 < σ) {cf : CF} {i : Fin 2}
    (h : (cf i).1 ≠ (cf (other i)).1) (hc : (cf (other i)).2 = cN) :
    gdest σ cf i = (cf (other i)).1 := by
  simp only [gdest, hc, rule_N (gd_ne_zero hσ h), toDest]

theorem gcol_N {σ : ℝ} (hσ : 0 < σ) {cf : CF} {i : Fin 2}
    (h : (cf i).1 ≠ (cf (other i)).1) (hc : (cf (other i)).2 = cN) (old : Fin 6) :
    gcol σ cf i old = cM := by
  simp [gcol, hc, keepR_ne (gd_ne_zero hσ h) (show cN ≠ cM by decide), rule_N (gd_ne_zero hσ h)]

/-- The outcome of a phase colour `C j`, by the offset `κ - j`. -/
theorem gout_C {σ : ℝ} (hσ : 0 < σ) {cf : CF} {i : Fin 2}
    (h : (cf i).1 ≠ (cf (other i)).1) {j : ZMod 3} (hc : (cf (other i)).2 = cC j) (old : Fin 6) :
    (kap (gd σ cf i) - j = 0 → gdest σ cf i = Plane.midpoint (cf i).1 (cf (other i)).1 ∧
      gcol σ cf i old = cM) ∧
    (kap (gd σ cf i) - j = 1 → gdest σ cf i = (cf (other i)).1 ∧ gcol σ cf i old = cM) ∧
    (kap (gd σ cf i) - j = 2 → gdest σ cf i = (cf i).1 ∧ gcol σ cf i old = cN) := by
  have hd := gd_ne_zero hσ h
  have hk : keepR (gd σ cf i) (cC j) = false := keepR_ne hd (cC_ne_cM j)
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · simp [gdest, gcol, hk, hc, rule_C hd, h0, toDest]
  · have : kap (gd σ cf i) - j ≠ 0 := by rw [h1]; decide
    simp [gdest, gcol, hk, hc, rule_C hd, this, h1, toDest]
  · have h0 : kap (gd σ cf i) - j ≠ 0 := by rw [h2]; decide
    have h1 : kap (gd σ cf i) - j ≠ 1 := by rw [h2]; decide
    simp [gdest, gcol, hk, hc, rule_C hd, h0, h1, toDest]

/-- Every offset in `ZMod 3` is `0`, `1` or `2`. -/
theorem zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-! ## The adversary of a run and the invariant of the snapshots -/

section Fixed

variable (s : Fin 2 → ℝ)

/-- The adversary uses the units `s` (fixed unit of distance). -/
def AdvOk (adv : PlaneAdv 2) : Prop := ∀ i, (adv.frames i).scale = s i

/-- A robot holding a snapshot has not moved nor changed colour since, and its unit is `s`. -/
def GInv (g : GS) : Prop :=
  ∀ i σ cf, g.ph i = .looked σ cf → cf i = (g.pos i, g.col i) ∧ σ = s i

/-- A phase transition of robot `i`. -/
def GTrans (g : GS) (ev : Ev 2 P) (i : Fin 2) : Prop :=
  (ev = .look i ∧ g.ph i = .idle) ∨ (ev = .compute i ∧ ∃ σ cf, g.ph i = .looked σ cf) ∨
    (ev = .arrive i ∧ ∃ y, g.ph i = .moving y)

theorem gstep_cases (g : GS) (adv : PlaneAdv 2) (ev : Ev 2 P) :
    gstep g adv ev = g ∨
    (∃ i, ev = .look i ∧ g.ph i = .idle ∧ gstep g adv ev =
      { g with ph := Function.update g.ph i (.looked ((adv.frames i).scale) (cur g)) }) ∨
    (∃ i σ cf, ev = .compute i ∧ g.ph i = .looked σ cf ∧ gstep g adv ev =
      { g with col := Function.update g.col i (gcol σ cf i (g.col i)),
               ph := Function.update g.ph i (.moving (gdest σ cf i)) }) ∨
    (∃ i q y, ev = .progress i q ∧ g.ph i = .moving y ∧ q ∈ segment ℝ (g.pos i) y ∧
      gstep g adv ev = { g with pos := Function.update g.pos i q }) ∨
    (∃ i y, ev = .arrive i ∧ g.ph i = .moving y ∧ gstep g adv ev =
      { g with pos := Function.update g.pos i y, ph := Function.update g.ph i .idle }) := by
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · cases h : g.ph i with
    | idle => exact Or.inr (Or.inl ⟨i, rfl, h, by simp [gstep, h]; rfl⟩)
    | looked σ cf => left; simp [gstep, h]
    | moving y => left; simp [gstep, h]
  · cases h : g.ph i with
    | looked σ cf => exact Or.inr (Or.inr (Or.inl ⟨i, σ, cf, rfl, h, by simp [gstep, h]⟩))
    | idle => left; simp [gstep, h]
    | moving y => left; simp [gstep, h]
  · cases h : g.ph i with
    | moving y =>
      by_cases hq : q ∈ segment ℝ (g.pos i) y
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, q, y, rfl, h, hq, by simp [gstep, h, hq]⟩)))
      · left; simp [gstep, h, hq]
    | idle => left; simp [gstep, h]
    | looked σ cf => left; simp [gstep, h]
  · cases h : g.ph i with
    | moving y => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, y, rfl, h, by simp [gstep, h]⟩)))
    | idle => left; simp [gstep, h]
    | looked σ cf => left; simp [gstep, h]

/-- The phase of a robot changes only at its own phase transitions. -/
theorem ph_stable (g : GS) (adv : PlaneAdv 2) (ev : Ev 2 P) (i : Fin 2) (h : ¬ GTrans g ev i) :
    (gstep g adv ev).ph i = g.ph i := by
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, σ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · by_cases hij : i = j
    · subst hij; exact absurd (Or.inl ⟨rfl, hj⟩) h
    · simp [Function.update_apply, hij]
  · by_cases hij : i = j
    · subst hij; exact absurd (Or.inr (Or.inl ⟨rfl, σ, cf, hj⟩)) h
    · simp [Function.update_apply, hij]
  · by_cases hij : i = j
    · subst hij; exact absurd (Or.inr (Or.inr ⟨rfl, y, hj⟩)) h
    · simp [Function.update_apply, hij]

theorem ginv_step {g : GS} {adv : PlaneAdv 2} (ev : Ev 2 P) (hI : GInv s g) (hA : AdvOk s adv) :
    GInv s (gstep g adv ev) := by
  intro i σ' cf' hph
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, σ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1] at hph ⊢
  · exact hI i σ' cf' hph
  · by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, GPh.looked.injEq] at hph
      obtain ⟨rfl, rfl⟩ := hph
      exact ⟨rfl, hA i⟩
    · simp only [Function.update_apply, hij, ite_false] at hph
      exact hI i σ' cf' hph
  · by_cases hij : i = j
    · subst hij; simp at hph
    · simp only [Function.update_apply, hij, ite_false] at hph ⊢
      exact hI i σ' cf' hph
  · by_cases hij : i = j
    · subst hij; rw [hj] at hph; cases hph
    · simp only [Function.update_apply, hij, ite_false] at hph ⊢
      exact hI i σ' cf' hph
  · by_cases hij : i = j
    · subst hij; simp at hph
    · simp only [Function.update_apply, hij, ite_false] at hph ⊢
      exact hI i σ' cf' hph

/-! ## Runs: fairness and leaving a mode -/

/-- The adversary of the run uses the units `s` at every time. -/
def RunOk (r : Run) : Prop := ∀ t, AdvOk s (r.adv t)

theorem ginv_gst (r : Run) (hR : RunOk s r) : ∀ t, GInv s (gst r t) := by
  intro t
  induction t with
  | zero => intro i σ cf h; simp [gst_zero] at h
  | succ t ih => rw [gst_succ]; exact ginv_step s _ ih (hR t)

/-- A predicate false at `a` and true at `b ≥ a` changes somewhere in between. -/
theorem first_change (Q : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) (ha : ¬ Q a) (hb : Q b) :
    ∃ t, a ≤ t ∧ t < b ∧ ¬ Q t ∧ Q (t + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd hb ha
  | succ b hab ih =>
    by_cases hq : Q b
    · obtain ⟨t, h1, h2, h3, h4⟩ := ih hq
      exact ⟨t, h1, by omega, h3, h4⟩
    · exact ⟨b, hab, by omega, hq, hb⟩

theorem idle_after_arrive {g : GS} {adv : PlaneAdv 2} {i : Fin 2} {y : P}
    (h : g.ph i = .moving y) : (gstep g adv (.arrive i)).ph i = .idle := by
  simp [gstep, h]

/-- A robot leaves `idle` only by a *Look*. -/
theorem leave_idle {g : GS} {adv : PlaneAdv 2} {ev : Ev 2 P} {i : Fin 2} (h : g.ph i = .idle)
    (h' : (gstep g adv ev).ph i ≠ .idle) : ev = .look i := by
  by_contra hne
  apply h'
  rw [ph_stable g adv ev i ?_, h]
  rintro (⟨h1, -⟩ | ⟨-, σ, cf, h2⟩ | ⟨-, y, h2⟩)
  · exact hne h1
  · rw [h] at h2; cases h2
  · rw [h] at h2; cases h2

/-- A robot becomes `moving` only by a *Compute*. -/
theorem enter_moving {g : GS} {adv : PlaneAdv 2} {ev : Ev 2 P} {i : Fin 2}
    (h : ∀ y, g.ph i ≠ .moving y) (h' : ∃ y, (gstep g adv ev).ph i = .moving y) :
    ev = .compute i ∧ ∃ σ cf, g.ph i = .looked σ cf := by
  by_cases htr : GTrans g ev i
  · rcases htr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, y, h2⟩
    · subst h1
      obtain ⟨y, hy⟩ := h'
      simp [gstep, h2] at hy
    · exact ⟨h1, h2⟩
    · exact absurd h2 (h y)
  · obtain ⟨y, hy⟩ := h'
    rw [ph_stable g adv ev i htr] at hy
    exact absurd hy (h y)

/-- **Fairness forces *Looks***: every robot looks after every time. -/
theorem fair_look (r : Run) (hF : r.Fair) (i : Fin 2) (T : ℕ) :
    ∃ t ≥ T, r.ev t = .look i ∧ (gst r t).ph i = .idle := by
  obtain ⟨t1, ht1, hc1⟩ := hF i T
  obtain ⟨t2, ht2, hc2⟩ := hF i (t1 + 1)
  rw [completes_iff] at hc1 hc2
  obtain ⟨he1, y1, hy1⟩ := hc1
  obtain ⟨-, y2, hy2⟩ := hc2
  have hidle : (gst r (t1 + 1)).ph i = .idle := by
    rw [gst_succ, he1]; exact idle_after_arrive hy1
  obtain ⟨t, h1, h2, h3, h4⟩ := first_change (fun t => (gst r t).ph i ≠ .idle) ht2
    (by simpa using hidle) (by rw [hy2]; simp)
  simp only [not_not] at h3
  refine ⟨t, by omega, ?_, h3⟩
  rw [gst_succ] at h4
  exact leave_idle h3 h4

/-- **Fairness forces *Computes***: every robot computes after every time. -/
theorem fair_compute (r : Run) (hF : r.Fair) (i : Fin 2) (T : ℕ) :
    ∃ t ≥ T, r.ev t = .compute i ∧ ∃ σ cf, (gst r t).ph i = .looked σ cf := by
  obtain ⟨t1, ht1, hc1⟩ := hF i T
  obtain ⟨t2, ht2, hc2⟩ := hF i (t1 + 1)
  rw [completes_iff] at hc1 hc2
  obtain ⟨he1, y1, hy1⟩ := hc1
  obtain ⟨-, y2, hy2⟩ := hc2
  have hidle : (gst r (t1 + 1)).ph i = .idle := by
    rw [gst_succ, he1]; exact idle_after_arrive hy1
  obtain ⟨t, h1, h2, h3, h4⟩ := first_change (fun t => ∃ y, (gst r t).ph i = .moving y) ht2
    (by rw [hidle]; simp) ⟨y2, hy2⟩
  simp only [not_exists] at h3
  rw [gst_succ] at h4
  exact ⟨t, by omega, enter_moving h3 h4⟩

/-- Fairness forces phase transitions. -/
theorem fair_trans (r : Run) (hF : r.Fair) (i : Fin 2) (T : ℕ) :
    ∃ t ≥ T, GTrans (gst r t) (r.ev t) i := by
  obtain ⟨t, ht, hc⟩ := hF i T
  rw [completes_iff] at hc
  exact ⟨t, ht, Or.inr (Or.inr hc)⟩

/-- A mode preserved by every step (unless the state enters `L`). -/
def Pres (M L : GS → Prop) : Prop :=
  ∀ g adv ev, GInv s g → AdvOk s adv → M g → ¬ L (gstep g adv ev) → M (gstep g adv ev)

theorem stays (r : Run) (hR : RunOk s r) {M L : GS → Prop} (hM : Pres s M L) {t₀ : ℕ}
    (h₀ : M (gst r t₀)) (hno : ∀ t ≥ t₀, ¬ L (gst r t)) : ∀ t ≥ t₀, M (gst r t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h₀
  | succ t ht ih =>
    have hL := hno (t + 1) (by omega)
    rw [gst_succ] at hL ⊢
    exact hM _ _ _ (ginv_gst s r hR t) (hR t) ih hL

/-- **Leaving a mode by a phase transition.** -/
theorem exit (r : Run) (hF : r.Fair) (hR : RunOk s r) {M L : GS → Prop} (i : Fin 2)
    (hM : Pres s M L)
    (hT : ∀ g adv ev, GInv s g → AdvOk s adv → M g → GTrans g ev i → L (gstep g adv ev))
    {t₀ : ℕ} (h₀ : M (gst r t₀)) : ∃ t ≥ t₀, L (gst r t) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hall := stays s r hR hM h₀ hno
  obtain ⟨t, ht, htr⟩ := fair_trans r hF i t₀
  have := hT _ (r.adv t) (r.ev t) (ginv_gst s r hR t) (hR t) (hall t ht) htr
  rw [← gst_succ] at this
  exact hno (t + 1) (by omega) this

/-- **Leaving a mode by a *Look*.** -/
theorem exit_look (r : Run) (hF : r.Fair) (hR : RunOk s r) {M L : GS → Prop} (i : Fin 2)
    (hM : Pres s M L)
    (hT : ∀ g adv, GInv s g → AdvOk s adv → M g → g.ph i = .idle → L (gstep g adv (.look i)))
    {t₀ : ℕ} (h₀ : M (gst r t₀)) : ∃ t ≥ t₀, L (gst r t) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hall := stays s r hR hM h₀ hno
  obtain ⟨t, ht, he, hph⟩ := fair_look r hF i t₀
  have := hT _ (r.adv t) (ginv_gst s r hR t) (hR t) (hall t ht) hph
  have h2 : gst r (t + 1) = gstep (gst r t) (r.adv t) (.look i) := by
    rw [gst_succ]; exact congrArg _ he
  rw [← h2] at this
  exact hno (t + 1) (by omega) this

/-- **Leaving a mode by a *Compute*.** -/
theorem exit_compute (r : Run) (hF : r.Fair) (hR : RunOk s r) {M L : GS → Prop} (i : Fin 2)
    (hM : Pres s M L)
    (hT : ∀ g adv σ cf, GInv s g → AdvOk s adv → M g → g.ph i = .looked σ cf →
      L (gstep g adv (.compute i)))
    {t₀ : ℕ} (h₀ : M (gst r t₀)) : ∃ t ≥ t₀, L (gst r t) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hall := stays s r hR hM h₀ hno
  obtain ⟨t, ht, he, σ, cf, hph⟩ := fair_compute r hF i t₀
  have := hT _ (r.adv t) σ cf (ginv_gst s r hR t) (hR t) (hall t ht) hph
  have h2 : gst r (t + 1) = gstep (gst r t) (r.adv t) (.compute i) := by
    rw [gst_succ]; exact congrArg _ he
  rw [← h2] at this
  exact hno (t + 1) (by omega) this

/-- **Leaving a mode by an arrival** (fairness: every robot completes infinitely many cycles). -/
theorem exit_arrive (r : Run) (hF : r.Fair) (hR : RunOk s r) {M L : GS → Prop} (i : Fin 2)
    (hM : Pres s M L)
    (hT : ∀ g adv y, GInv s g → AdvOk s adv → M g → g.ph i = .moving y →
      L (gstep g adv (.arrive i)))
    {t₀ : ℕ} (h₀ : M (gst r t₀)) : ∃ t ≥ t₀, L (gst r t) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hall := stays s r hR hM h₀ hno
  obtain ⟨t, ht, hc⟩ := hF i t₀
  rw [completes_iff] at hc
  obtain ⟨he, y, hy⟩ := hc
  have := hT _ (r.adv t) y (ginv_gst s r hR t) (hR t) (hall t ht) hy
  have h2 : gst r (t + 1) = gstep (gst r t) (r.adv t) (.arrive i) := by
    rw [gst_succ]; exact congrArg _ he
  rw [← h2] at this
  exact hno (t + 1) (by omega) this

/-- **Leaving a sub-mode fixed by the phase of robot `i`.** -/
theorem exit_phase (r : Run) (hF : r.Fair) (hR : RunOk s r) {M L : GS → Prop} (i : Fin 2)
    (Φ : GPh → Prop) (hM : Pres s M L)
    (hT : ∀ g adv ev, GInv s g → AdvOk s adv → M g → Φ (g.ph i) → GTrans g ev i →
      L (gstep g adv ev))
    {t₀ : ℕ} (h₀ : M (gst r t₀)) (hΦ : Φ ((gst r t₀).ph i)) : ∃ t ≥ t₀, L (gst r t) := by
  refine exit (M := fun g => M g ∧ Φ (g.ph i)) s r hF hR i ?_ ?_ ⟨h₀, hΦ⟩
  · intro g adv ev hI hA ⟨hm, hφ⟩ hL
    refine ⟨hM g adv ev hI hA hm hL, ?_⟩
    by_cases htr : GTrans g ev i
    · exact absurd (hT g adv ev hI hA hm hφ htr) hL
    · rw [ph_stable g adv ev i htr]; exact hφ
  · intro g adv ev hI hA ⟨hm, hφ⟩ htr
    exact hT g adv ev hI hA hm hφ htr

/-! ## Robots at a point with null pending actions -/

@[simp] theorem upd_other_self {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f (other i) v i = f i := Function.update_of_ne (other_ne i).symm _ _

@[simp] theorem upd_self_other {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f i v (other i) = f (other i) := Function.update_of_ne (other_ne i) _ _

/-- Robot `i` is at `p`, and every pending action of it keeps it there. -/
def AtNull (i : Fin 2) (p : P) (g : GS) : Prop :=
  g.pos i = p ∧ (∀ σ cf, g.ph i = .looked σ cf → gdest σ cf i = p) ∧
    (∀ y, g.ph i = .moving y → y = p)

theorem atNull_congr {i : Fin 2} {p : P} {g g' : GS} (h : AtNull i p g) (hp : g'.pos i = g.pos i)
    (hph : g'.ph i = g.ph i) : AtNull i p g' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨hp.trans h1, fun σ cf h => h2 σ cf (hph ▸ h), fun y h => h3 y (hph ▸ h)⟩

/-- A *Look* of robot `i` now gives a null action. -/
def Quiet (i : Fin 2) (g : GS) : Prop := gdest (s i) (cur g) i = g.pos i

theorem gdest_congr {σ : ℝ} {cf cf' : CF} {i : Fin 2} (h1 : (cf' i).1 = (cf i).1)
    (h2 : cf' (other i) = cf (other i)) : gdest σ cf' i = gdest σ cf i := by
  simp only [gdest, gd, h1, h2]

theorem quiet_congr {i : Fin 2} {g g' : GS} (h : Quiet s i g) (hp : g'.pos i = g.pos i)
    (hpo : g'.pos (other i) = g.pos (other i)) (hco : g'.col (other i) = g.col (other i)) :
    Quiet s i g' := by
  unfold Quiet at h ⊢
  rw [gdest_congr (cf := cur g) (show (cur g' i).1 = (cur g i).1 from hp)
    (show cur g' (other i) = cur g (other i) by simp [cur, hpo, hco]), hp]
  exact h

/-- **A robot at rest stays at rest**: under its own events, if its *Looks* are quiet; the
events of the other robot do not touch it. -/
theorem atNull_step {g : GS} {adv : PlaneAdv 2} {ev : Ev 2 P} {i : Fin 2} {p : P}
    (hA : AdvOk s adv) (h : AtNull i p g) (hq : g.ph i = .idle → Quiet s i g) :
    AtNull i p (gstep g adv ev) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases gstep_cases g adv ev with e | ⟨j, rfl, hj, e⟩ | ⟨j, σ, cf, rfl, hj, e⟩ |
    ⟨j, q, y, rfl, hj, hqs, e⟩ | ⟨j, y, rfl, hj, e⟩ <;> rw [e]
  · exact ⟨h1, h2, h3⟩
  · by_cases hij : i = j
    · subst hij
      refine ⟨h1, fun σ cf hph => ?_, fun y hph => by simp at hph⟩
      simp only [Function.update_self, GPh.looked.injEq] at hph
      obtain ⟨rfl, rfl⟩ := hph
      rw [hA i]; have := hq hj; unfold Quiet at this; rw [this, h1]
    · exact atNull_congr ⟨h1, h2, h3⟩ rfl (by simp [Function.update_of_ne hij])
  · by_cases hij : i = j
    · subst hij
      refine ⟨h1, fun σ' cf' hph => by simp at hph, fun y hph => ?_⟩
      simp only [Function.update_self, GPh.moving.injEq] at hph
      rw [← hph]; exact h2 σ cf hj
    · exact atNull_congr ⟨h1, h2, h3⟩ rfl (by simp [Function.update_of_ne hij])
  · by_cases hij : i = j
    · subst hij
      have hy := h3 y hj
      rw [h1, hy] at hqs
      refine ⟨by simpa using mem_segment_same hqs, h2, h3⟩
    · exact atNull_congr ⟨h1, h2, h3⟩ (by simp [Function.update_of_ne hij]) rfl
  · by_cases hij : i = j
    · subst hij
      refine ⟨by simpa using h3 y hj, fun σ cf hph => by simp at hph,
        fun y' hph => by simp at hph⟩
    · exact atNull_congr ⟨h1, h2, h3⟩ (by simp [Function.update_of_ne hij])
        (by simp [Function.update_of_ne hij])

/-- Two robots at one point are quiet. -/
theorem quiet_of_same {g : GS} {i : Fin 2} (h : g.pos i = g.pos (other i)) : Quiet s i g :=
  gdest_eq_of_same _ _ _ h

/-- A robot that sees `M` is quiet. -/
theorem quiet_of_M {g : GS} {i : Fin 2} (h : g.col (other i) = cM) : Quiet s i g :=
  gdest_eq_of_M _ _ _ h

/-- The effect of an event of robot `j` on the other robot: nothing. -/
theorem other_unchanged (g : GS) (adv : PlaneAdv 2) (ev : Ev 2 P) (k : Fin 2)
    (hk : ∀ j, (ev = .look j ∨ ev = .compute j ∨ (∃ q, ev = .progress j q) ∨ ev = .arrive j) →
      j ≠ k) :
    (gstep g adv ev).pos k = g.pos k ∧ (gstep g adv ev).col k = g.col k ∧
      (gstep g adv ev).ph k = g.ph k := by
  rcases gstep_cases g adv ev with e | ⟨j, rfl, hj, e⟩ | ⟨j, σ, cf, rfl, hj, e⟩ |
    ⟨j, q, y, rfl, hj, hqs, e⟩ | ⟨j, y, rfl, hj, e⟩ <;> rw [e]
  · exact ⟨rfl, rfl, rfl⟩
  · have := (hk j (Or.inl rfl)).symm; simp [Function.update_of_ne this]
  · have := (hk j (Or.inr (Or.inl rfl))).symm; simp [Function.update_of_ne this]
  · have := (hk j (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩)))).symm; simp [Function.update_of_ne this]
  · have := (hk j (Or.inr (Or.inr (Or.inr rfl)))).symm; simp [Function.update_of_ne this]

/-! ## The gathered mode -/

/-- **Gathered at `p`**: both robots at `p`, every pending action keeps them there. -/
def G (p : P) (g : GS) : Prop := ∀ i, AtNull i p g

theorem g_step (p : P) : ∀ g adv ev, GInv s g → AdvOk s adv → G p g → G p (gstep g adv ev) := by
  intro g adv ev _ hA hG i
  refine atNull_step s hA (hG i) (fun _ => quiet_of_same s ?_)
  rw [(hG i).1, (hG (other i)).1]

theorem g_forever (r : Run) (hR : RunOk s r) {p : P} {t₀ : ℕ} (h : G p (gst r t₀)) :
    ∀ t ≥ t₀, G p (gst r t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => rw [gst_succ]; exact g_step s p _ _ _ (ginv_gst s r hR t) (hR t) ih

/-- The run reaches a gathered state after `t₀`. -/
def ReachG (r : Run) (t₀ : ℕ) : Prop := ∃ t ≥ t₀, ∃ p, G p (gst r t)

theorem reachG_of {r : Run} {t₀ t₁ : ℕ} (h : t₀ ≤ t₁) (h₁ : ReachG r t₁) : ReachG r t₀ := by
  obtain ⟨t, ht, p, hp⟩ := h₁
  exact ⟨t, by omega, p, hp⟩

/-! ## Chase: robot `a` goes to the waiting robot at `y` -/

/-- The part of `Chase` about the chaser `a`. -/
def ChaserOK (a : Fin 2) (y : P) (g : GS) : Prop :=
  (∃ σ cf, g.ph a = .looked σ cf ∧ gdest σ cf a = y ∧ gcol σ cf a (g.col a) = cM) ∨
    (g.ph a = .moving y ∧ g.col a = cM)

/-- **Chase `a y`**: the other robot waits at `y` with null actions and quiet *Looks*; `a` holds
a snapshot that sends it to `y` showing `M`, or is moving to `y` showing `M`. -/
def Chase (a : Fin 2) (y : P) (g : GS) : Prop :=
  AtNull (other a) y g ∧ Quiet s (other a) g ∧ ChaserOK a y g

theorem chaserOK_congr {a : Fin 2} {y : P} {g g' : GS} (h : ChaserOK a y g)
    (hc : g'.col a = g.col a) (hph : g'.ph a = g.ph a) : ChaserOK a y g' := by
  unfold ChaserOK at h ⊢
  rw [hc, hph]; exact h

/-- The chaser is never waiting. -/
theorem chaserOK_not_idle {a : Fin 2} {y : P} {g : GS} (h : ChaserOK a y g) : g.ph a ≠ .idle := by
  rcases h with ⟨σ, cf, h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp

theorem chase_step (a : Fin 2) (y : P) :
    Pres s (Chase s a y) (G y) := by
  intro g adv ev hI hA ⟨hb, hqb, ha⟩ hnG
  have hab : a ≠ other a := (other_ne a).symm
  have hoo : other (other a) = a := other_other a
  -- the waiting robot stays at rest
  have hb' : AtNull (other a) y (gstep g adv ev) :=
    atNull_step s hA hb (fun _ => hqb)
  rcases gstep_cases g adv ev with e | ⟨j, rfl, hj, e⟩ | ⟨j, σ, cf, rfl, hj, e⟩ |
    ⟨j, q, y', rfl, hj, hqs, e⟩ | ⟨j, y', rfl, hj, e⟩
  · rw [e]; exact ⟨hb, hqb, ha⟩
  · -- a look: by the waiting robot (the chaser is never idle)
    have hja : j ≠ a := by rintro rfl; exact chaserOK_not_idle ha hj
    have hjb : j = other a := other_eq_iff.1 hja
    subst hjb
    rw [e] at hb' ⊢
    exact ⟨hb', quiet_congr s hqb rfl (by rw [hoo]) (by rw [hoo]),
      chaserOK_congr ha rfl (by simp [Function.update_of_ne hab])⟩
  · by_cases hja : j = a
    · -- the chaser computes: it shows `M` and moves to `y`
      subst hja
      rcases ha with ⟨σ', cf', h, hd, hc⟩ | ⟨h, -⟩
      · rw [h] at hj
        simp only [GPh.looked.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [e] at hb' ⊢
        refine ⟨hb', quiet_of_M s (by rw [hoo]; simp [hc]), Or.inr ⟨by simp [hd], by simp [hc]⟩⟩
      · rw [h] at hj; cases hj
    · have hjb : j = other a := other_eq_iff.1 hja
      subst hjb
      rw [e] at hb' ⊢
      exact ⟨hb', quiet_congr s hqb rfl (by rw [hoo]) (by rw [hoo]; simp [Function.update_of_ne hab]),
        chaserOK_congr ha (by simp [Function.update_of_ne hab]) (by simp [Function.update_of_ne hab])⟩
  · by_cases hja : j = a
    · subst hja
      rcases ha with ⟨σ', cf', h, -⟩ | ⟨h, hc⟩
      · rw [h] at hj; cases hj
      · rw [e] at hb' ⊢
        exact ⟨hb', quiet_of_M s (by rw [hoo]; exact hc), Or.inr ⟨h, hc⟩⟩
    · have hjb : j = other a := other_eq_iff.1 hja
      subst hjb
      have hq : q = g.pos (other a) := by
        have := hb.2.2 y' hj; rw [hb.1, this] at hqs; rw [hb.1]; exact mem_segment_same hqs
      have hgg : ({ g with pos := Function.update g.pos (other a) q } : GS) = g := by
        rw [hq, update_same_eq]
      rw [e, hgg]
      exact ⟨hb, hqb, ha⟩
  · by_cases hja : j = a
    · subst hja
      rcases ha with ⟨σ', cf', h, -⟩ | ⟨h, hc⟩
      · rw [h] at hj; cases hj
      · rw [h] at hj
        simp only [GPh.moving.injEq] at hj
        subst hj
        exfalso; apply hnG; rw [e]
        intro k
        rcases eq_or_eq_other j k with rfl | rfl
        · exact ⟨by simp, fun σ cf h => by simp at h, fun y h => by simp at h⟩
        · exact atNull_congr hb (by simp) (by simp)
    · have hjb : j = other a := other_eq_iff.1 hja
      subst hjb
      have hy := hb.2.2 y' hj
      rw [e] at hb' ⊢
      refine ⟨hb', ?_, chaserOK_congr ha rfl (by simp [Function.update_of_ne hab])⟩
      exact quiet_congr s hqb (by simp [hy, hb.1]) (by simp) (by rw [hoo])

theorem chase_compute_moving {g : GS} {adv : PlaneAdv 2} {a : Fin 2} {y : P} {σ : ℝ} {cf : CF}
    (h : Chase s a y g) (hl : g.ph a = .looked σ cf) :
    (gstep g adv (.compute a)).ph a = .moving y := by
  rcases h.2.2 with ⟨σ', cf', h', hd, -⟩ | ⟨h', -⟩
  · rw [h'] at hl
    simp only [GPh.looked.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    simp [gstep, h', hd]
  · rw [h'] at hl; cases hl

/-- **A chase ends gathered.** -/
theorem chase_reach (r : Run) (hF : r.Fair) (hR : RunOk s r) {a : Fin 2} {y : P} {t₀ : ℕ}
    (h : Chase s a y (gst r t₀)) : ReachG r t₀ := by
  have hT : ∀ g adv ev, GInv s g → AdvOk s adv → Chase s a y g → g.ph a = .moving y →
      GTrans g ev a → G y (gstep g adv ev) := by
    intro g adv ev hI hA hC hφ htr
    obtain ⟨hb, -, -⟩ := hC
    rcases htr with ⟨-, h2⟩ | ⟨-, σ, cf, h2⟩ | ⟨rfl, y', h2⟩
    · simp [hφ] at h2
    · simp [hφ] at h2
    · rw [hφ] at h2
      simp only [GPh.moving.injEq] at h2
      subst h2
      intro k
      simp only [gstep, hφ]
      rcases eq_or_eq_other a k with rfl | rfl
      · exact ⟨by simp, fun σ cf h => by simp at h, fun y h => by simp at h⟩
      · exact atNull_congr hb (by simp) (by simp)
  have hmov : ∀ t₁, Chase s a y (gst r t₁) → (gst r t₁).ph a = .moving y → ReachG r t₁ := by
    intro t₁ h₁ hm
    obtain ⟨t, ht, hG⟩ := exit_phase s r hF hR a (fun φ => φ = .moving y) (chase_step s a y)
      hT h₁ hm
    exact ⟨t, ht, y, hG⟩
  rcases h.2.2 with ⟨σ, cf, hl, -⟩ | ⟨hm, -⟩
  · obtain ⟨t, ht, hL⟩ := exit s r hF hR a
      (M := fun g => Chase s a y g ∧ ∃ σ cf, g.ph a = .looked σ cf)
      (L := fun g => G y g ∨ (Chase s a y g ∧ g.ph a = .moving y))
      (fun g adv ev hI hA ⟨hC, σ, cf, hl⟩ hnL => by
        have hC' := chase_step s a y g adv ev hI hA hC (fun hg => hnL (Or.inl hg))
        refine ⟨hC', ?_⟩
        by_cases htr : GTrans g ev a
        · rcases htr with ⟨-, h2⟩ | ⟨rfl, -⟩ | ⟨-, y', h2⟩
          · rw [hl] at h2; cases h2
          · exact absurd (Or.inr ⟨hC', chase_compute_moving s hC hl⟩) hnL
          · rw [hl] at h2; cases h2
        · exact ⟨σ, cf, by rw [ph_stable g adv ev a htr, hl]⟩)
      (fun g adv ev hI hA ⟨hC, σ, cf, hl⟩ htr => by
        by_cases hG : G y (gstep g adv ev)
        · exact Or.inl hG
        · have hC' := chase_step s a y g adv ev hI hA hC hG
          rcases htr with ⟨-, h2⟩ | ⟨rfl, -⟩ | ⟨-, y', h2⟩
          · rw [hl] at h2; cases h2
          · exact Or.inr ⟨hC', chase_compute_moving s hC hl⟩
          · rw [hl] at h2; cases h2)
      ⟨h, σ, cf, hl⟩
    rcases hL with hG | ⟨hC, hm⟩
    · exact ⟨t, ht, y, hG⟩
    · exact reachG_of ht (hmov t hC hm)
  · exact hmov t₀ h hm

end Fixed

end MobilityMatters.Survey.Gathering.FcomSixAsync
