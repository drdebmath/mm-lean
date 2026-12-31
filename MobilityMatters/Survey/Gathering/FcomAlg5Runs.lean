module

public import MobilityMatters.Survey.Gathering.FcomAlg5Line

@[expose] public section

/-!
# Algorithm 5: runs on the line, fairness with termination, leaving a mode

The admitted event runs of `model_two_fcom` are read on the line (`lst`, `lst_succ`); this file
gives the step cases of `lstep`, the snapshot invariant `LInv`, and the fairness tools
(`exit_look`, `exit_compute`, `exit_arrive`): a robot that stays non-terminated in a mode is fair.
-/

namespace MobilityMatters.Survey.Gathering.FcomAlg5

set_option linter.unusedSectionVars false

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

theorem fin_two' (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

theorem other_eq_iff {i j : Fin 2} : j ≠ i ↔ j = other i := by
  fin_cases i <;> fin_cases j <;> decide

@[simp] theorem upd_other_self {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f (other i) v i = f i := Function.update_of_ne (other_ne i).symm _ _

@[simp] theorem upd_self_other {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f i v (other i) = f (other i) := Function.update_of_ne (other_ne i) _ _

/-- The current configuration on the line, as a snapshot. -/
def lcur (l : LS) : LCF := fun j => (l.pos j, l.col j)

section Steps

variable {u₀ e : P} (he : ‖e‖ = 1)
include he

/-- **Every step on the line is one of five kinds** (the progress point lies between the robot
and its target). -/
theorem lstep_cases (l : LS) (adv : PlaneAdv 2) (ev : Ev 2 P) :
    lstep u₀ e l adv ev = l ∨
    (∃ i, ev = .look i ∧ ¬ l.hal i ∧ l.ph i = .idle ∧ lstep u₀ e l adv ev =
      { l with ph := Function.update l.ph i (.looked (adv.travel i) (lcur l)) }) ∨
    (∃ i τ cf, ev = .compute i ∧ ¬ l.hal i ∧ l.ph i = .looked τ cf ∧ lstep u₀ e l adv ev =
      { l with col := Function.update l.col i (lcol cf i),
               ph := Function.update l.ph i (.moving (stop1 (cf i).1 (ldest cf i) τ)),
               hal := Function.update l.hal i (l.hal i ∨ lhalt cf i) }) ∨
    (∃ i y z, ¬ l.hal i ∧ l.ph i = .moving y ∧ z ∈ Set.uIcc (l.pos i) y ∧
      lstep u₀ e l adv ev = { l with pos := Function.update l.pos i z }) ∨
    (∃ i y, ev = .arrive i ∧ ¬ l.hal i ∧ l.ph i = .moving y ∧ lstep u₀ e l adv ev =
      { l with pos := Function.update l.pos i y, ph := Function.update l.ph i .idle }) := by
  unfold lstep
  by_cases hh : ∃ i, ev.robot = some i ∧ l.hal i
  · rw [if_pos hh]; exact Or.inl rfl
  rw [if_neg hh]
  push_neg at hh
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · have hi := hh i rfl
    cases h : l.ph i with
    | idle => exact Or.inr (Or.inl ⟨i, rfl, hi, h, by simp [lstep0, h]; rfl⟩)
    | looked τ cf => left; simp [lstep0, h]
    | moving y => left; simp [lstep0, h]
  · have hi := hh i rfl
    cases h : l.ph i with
    | looked τ cf => exact Or.inr (Or.inr (Or.inl ⟨i, τ, cf, rfl, hi, h, by simp [lstep0, h]⟩))
    | idle => left; simp [lstep0, h]
    | moving y => left; simp [lstep0, h]
  · have hi := hh i rfl
    cases h : l.ph i with
    | moving y =>
      by_cases hq : q ∈ segment ℝ (Lp u₀ e (l.pos i)) (Lp u₀ e y)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, y, prj u₀ e q, hi, h,
          (mem_segment_Lp he hq).2, by simp [lstep0, h, hq]⟩)))
      · left; simp [lstep0, h, hq]
    | idle => left; simp [lstep0, h]
    | looked τ cf => left; simp [lstep0, h]
  · have hi := hh i rfl
    cases h : l.ph i with
    | moving y => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, y, rfl, hi, h, by simp [lstep0, h]⟩)))
    | idle => left; simp [lstep0, h]
    | looked τ cf => left; simp [lstep0, h]

end Steps

/-- A robot holding a snapshot has not moved nor changed colour since. -/
def LInv (l : LS) : Prop := ∀ i τ cf, l.ph i = .looked τ cf → cf i = (l.pos i, l.col i)

/-- A phase transition of robot `i`. -/
def GTrans (l : LS) (ev : Ev 2 P) (i : Fin 2) : Prop :=
  (ev = .look i ∧ l.ph i = .idle) ∨ (ev = .compute i ∧ ∃ τ cf, l.ph i = .looked τ cf) ∨
    (ev = .arrive i ∧ ∃ y, l.ph i = .moving y)

section Steps2

variable {u₀ e : P} (he : ‖e‖ = 1)
include he

theorem linv_step {l : LS} {adv : PlaneAdv 2} (ev : Ev 2 P) (hI : LInv l) :
    LInv (lstep u₀ e l adv ev) := by
  intro i τ' cf' hph
  rcases lstep_cases he l adv ev with h1 | ⟨j, rfl, -, hj, h1⟩ | ⟨j, τ, cf, rfl, -, hj, h1⟩ |
    ⟨j, y, z, -, hj, hz, h1⟩ | ⟨j, y, rfl, -, hj, h1⟩ <;> rw [h1] at hph ⊢
  · exact hI i τ' cf' hph
  · by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, LPh.looked.injEq] at hph
      obtain ⟨-, rfl⟩ := hph
      rfl
    · simp only [Function.update_of_ne hij] at hph
      exact hI i τ' cf' hph
  · by_cases hij : i = j
    · subst hij; simp at hph
    · simp only [Function.update_of_ne hij] at hph ⊢
      exact hI i τ' cf' hph
  · by_cases hij : i = j
    · subst hij; simp only at hph; rw [hj] at hph; cases hph
    · simp only [Function.update_of_ne hij] at hph ⊢
      exact hI i τ' cf' hph
  · by_cases hij : i = j
    · subst hij; simp at hph
    · simp only [Function.update_of_ne hij] at hph ⊢
      exact hI i τ' cf' hph

/-- The phase of a robot changes only at its own phase transitions. -/
theorem ph_stable (l : LS) (adv : PlaneAdv 2) (ev : Ev 2 P) (i : Fin 2) (h : ¬ GTrans l ev i) :
    (lstep u₀ e l adv ev).ph i = l.ph i := by
  rcases lstep_cases he l adv ev with h1 | ⟨j, rfl, -, hj, h1⟩ | ⟨j, τ, cf, rfl, -, hj, h1⟩ |
    ⟨j, y, z, -, hj, hz, h1⟩ | ⟨j, y, rfl, -, hj, h1⟩ <;> rw [h1]
  · by_cases hij : i = j
    · subst hij; exact absurd (Or.inl ⟨rfl, hj⟩) h
    · simp [Function.update_of_ne hij]
  · by_cases hij : i = j
    · subst hij; exact absurd (Or.inr (Or.inl ⟨rfl, τ, cf, hj⟩)) h
    · simp [Function.update_of_ne hij]
  · by_cases hij : i = j
    · subst hij; exact absurd (Or.inr (Or.inr ⟨rfl, y, hj⟩)) h
    · simp [Function.update_of_ne hij]

/-- A robot leaves `idle` only by a *Look*. -/
theorem leave_idle {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} {i : Fin 2} (h : l.ph i = .idle)
    (h' : (lstep u₀ e l adv ev).ph i ≠ .idle) : ev = .look i := by
  by_contra hne
  apply h'
  rw [ph_stable he l adv ev i ?_, h]
  rintro (⟨h1, -⟩ | ⟨-, τ, cf, h2⟩ | ⟨-, y, h2⟩)
  · exact hne h1
  · rw [h] at h2; cases h2
  · rw [h] at h2; cases h2

/-- A robot becomes `moving` only by a *Compute*. -/
theorem enter_moving {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} {i : Fin 2}
    (h : ∀ y, l.ph i ≠ .moving y) (h' : ∃ y, (lstep u₀ e l adv ev).ph i = .moving y) :
    ev = .compute i ∧ ∃ τ cf, l.ph i = .looked τ cf := by
  by_cases htr : GTrans l ev i
  · rcases htr with ⟨rfl, h2⟩ | ⟨h1, h2⟩ | ⟨-, y, h2⟩
    · obtain ⟨y, hy⟩ := h'
      rcases lstep_cases he l adv (.look i) with h1 | ⟨j, hj1, -, hj, h1⟩ | ⟨j, τ, cf, hj1, -, hj, h1⟩ |
        ⟨j, y', z, -, hj, hz, h1⟩ | ⟨j, y', hj1, -, hj, h1⟩ <;> rw [h1] at hy
      · rw [h2] at hy; cases hy
      · injection hj1 with hj1; subst hj1; simp at hy
      · cases hj1
      · by_cases hij : i = j
        · subst hij; rw [h2] at hj; cases hj
        · simp only at hy; rw [h2] at hy; cases hy
      · cases hj1
    · exact ⟨h1, h2⟩
    · exact absurd h2 (h y)
  · obtain ⟨y, hy⟩ := h'
    rw [ph_stable he l adv ev i htr] at hy
    exact absurd hy (h y)

theorem idle_after_arrive {l : LS} {adv : PlaneAdv 2} {i : Fin 2} {y : ℝ} (hn : ¬ l.hal i)
    (h : l.ph i = .moving y) : (lstep u₀ e l adv (.arrive i)).ph i = .idle := by
  rcases lstep_cases he l adv (.arrive i) with h1 | ⟨j, hj1, -, hj, h1⟩ | ⟨j, τ, cf, hj1, -, hj, h1⟩ |
    ⟨j, y', z, -, hj, hz, h1⟩ | ⟨j, y', hj1, -, hj, h1⟩
  · exfalso
    have : lstep u₀ e l adv (.arrive i) = lstep0 u₀ e l adv (.arrive i) := by
      unfold lstep; rw [if_neg]; rintro ⟨k, hk, hk'⟩; injection hk with hk; subst hk; exact hn hk'
    rw [this] at h1
    have := congrArg (fun l => l.ph i) h1
    simp [lstep0, h] at this
  · cases hj1
  · cases hj1
  · exfalso
    have : lstep u₀ e l adv (.arrive i) = lstep0 u₀ e l adv (.arrive i) := by
      unfold lstep; rw [if_neg]; rintro ⟨k, hk, hk'⟩; injection hk with hk; subst hk; exact hn hk'
    rw [this] at h1
    have h2 := congrArg (fun l => l.ph i) h1
    by_cases hij : i = j
    · subst hij; simp [lstep0, h] at h2
    · simp [lstep0, h, Function.update_of_ne hij] at h2
  · injection hj1 with hj1; subst hj1; rw [h1]; simp

/-- Terminated robots stay terminated. -/
theorem hal_step {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} {i : Fin 2} (h : l.hal i) :
    (lstep u₀ e l adv ev).hal i := by
  rcases lstep_cases he l adv ev with h1 | ⟨j, rfl, -, hj, h1⟩ | ⟨j, τ, cf, rfl, -, hj, h1⟩ |
    ⟨j, y, z, -, hj, hz, h1⟩ | ⟨j, y, rfl, -, hj, h1⟩ <;> rw [h1] <;> try exact h
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [Function.update_of_ne hij, h]

end Steps2

/-! ## Runs on the line -/

/-- The hypotheses on an admitted event run that the proof uses, with the line `u₀ + t • e`. -/
structure RunOk (r : Run) (u₀ e : P) : Prop where
  he : ‖e‖ = 1
  noEv : NoEvAfterHalt r
  unit : ∀ t, UnitOne (r.adv t)
  line0 : OnLineG u₀ e (gst r 0)
  fair : ∀ i, ¬ PlaneEventRun.Halts (axes := axes_two_fcom) (alg := program) r i →
    ∀ T, ∃ t ≥ T, r.Completes t i

/-- The state on the line of a run at time `t`. -/
noncomputable def lst (r : Run) (u₀ e : P) (t : ℕ) : LS := absL u₀ e (gst r t)

section RunSec

variable {r : Run} {u₀ e : P} (hR : RunOk r u₀ e)
include hR

theorem onLine_gst : ∀ t, OnLineG u₀ e (gst r t) := by
  intro t
  induction t with
  | zero => exact hR.line0
  | succ t ih => rw [gst_succ r hR.noEv]; exact (absL_step hR.he _ ih (hR.unit t)).1

theorem lst_succ (t : ℕ) : lst r u₀ e (t + 1) = lstep u₀ e (lst r u₀ e t) (r.adv t) (r.ev t) := by
  unfold lst
  rw [gst_succ r hR.noEv]
  exact (absL_step hR.he _ (onLine_gst hR t) (hR.unit t)).2

theorem linv_lst_of (h0 : LInv (lst r u₀ e 0)) : ∀ t, LInv (lst r u₀ e t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => rw [lst_succ hR]; exact linv_step hR.he _ ih

theorem completes_iff_l (t : ℕ) (i : Fin 2) :
    r.Completes t i ↔ r.ev t = .arrive i ∧ ∃ y, (lst r u₀ e t).ph i = .moving y := by
  rw [completes_iff]
  constructor
  · rintro ⟨h1, y, hy⟩
    exact ⟨h1, prj u₀ e y, by simp [lst, absL, hy, absLPh]⟩
  · rintro ⟨h1, y, hy⟩
    refine ⟨h1, ?_⟩
    simp only [lst, absL] at hy
    cases h : (gst r t).ph i with
    | moving y' => exact ⟨y', rfl⟩
    | idle => rw [h] at hy; simp [absLPh] at hy
    | looked σ τ cf => rw [h] at hy; simp [absLPh] at hy

theorem hal_lst_iff (t : ℕ) (i : Fin 2) : (lst r u₀ e t).hal i ↔ haltedBefore r t i := Iff.rfl

/-- A robot that is never seen terminated completes infinitely many cycles. -/
theorem fair_of_not_hal (i : Fin 2) (hn : ∀ t, ¬ (lst r u₀ e t).hal i) (T : ℕ) :
    ∃ t ≥ T, r.Completes t i := by
  apply hR.fair i
  rintro ⟨t, ht⟩
  exact hn (t + 1) ⟨t, by omega, ht⟩

/-- A predicate false at `a` and true at `b ≥ a` changes somewhere in between. -/
theorem first_change' (Q : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) (ha : ¬ Q a) (hb : Q b) :
    ∃ t, a ≤ t ∧ t < b ∧ ¬ Q t ∧ Q (t + 1) := by
  clear hR
  induction b, hab using Nat.le_induction with
  | base => exact absurd hb ha
  | succ b hab ih =>
    by_cases hq : Q b
    · obtain ⟨t, h1, h2, h3, h4⟩ := ih hq
      exact ⟨t, h1, by omega, h3, h4⟩
    · exact ⟨b, hab, by omega, hq, hb⟩

theorem fair_look (i : Fin 2) (hn : ∀ t, ¬ (lst r u₀ e t).hal i) (T : ℕ) :
    ∃ t ≥ T, r.ev t = .look i ∧ (lst r u₀ e t).ph i = .idle := by
  obtain ⟨t1, ht1, hc1⟩ := fair_of_not_hal hR i hn T
  obtain ⟨t2, ht2, hc2⟩ := fair_of_not_hal hR i hn (t1 + 1)
  rw [completes_iff_l hR] at hc1 hc2
  obtain ⟨he1, y1, hy1⟩ := hc1
  obtain ⟨-, y2, hy2⟩ := hc2
  have hidle : (lst r u₀ e (t1 + 1)).ph i = .idle := by
    rw [lst_succ hR, he1]; exact idle_after_arrive hR.he (hn t1) hy1
  obtain ⟨t, h1, h2, h3, h4⟩ := first_change' hR (fun t => (lst r u₀ e t).ph i ≠ .idle) ht2
    (by simpa using hidle) (by rw [hy2]; simp)
  simp only [not_not] at h3
  refine ⟨t, by omega, ?_, h3⟩
  rw [lst_succ hR] at h4
  exact leave_idle hR.he h3 h4

theorem fair_compute (i : Fin 2) (hn : ∀ t, ¬ (lst r u₀ e t).hal i) (T : ℕ) :
    ∃ t ≥ T, r.ev t = .compute i ∧ ∃ τ cf, (lst r u₀ e t).ph i = .looked τ cf := by
  obtain ⟨t1, ht1, hc1⟩ := fair_of_not_hal hR i hn T
  obtain ⟨t2, ht2, hc2⟩ := fair_of_not_hal hR i hn (t1 + 1)
  rw [completes_iff_l hR] at hc1 hc2
  obtain ⟨he1, y1, hy1⟩ := hc1
  obtain ⟨-, y2, hy2⟩ := hc2
  have hidle : (lst r u₀ e (t1 + 1)).ph i = .idle := by
    rw [lst_succ hR, he1]; exact idle_after_arrive hR.he (hn t1) hy1
  obtain ⟨t, h1, h2, h3, h4⟩ := first_change' hR (fun t => ∃ y, (lst r u₀ e t).ph i = .moving y) ht2
    (by rw [hidle]; simp) ⟨y2, hy2⟩
  simp only [not_exists] at h3
  rw [lst_succ hR] at h4
  exact ⟨t, by omega, enter_moving hR.he h3 h4⟩

/-- A mode preserved by every step (unless the state enters `L`). -/
def Pres (u₀ e : P) (M L : LS → Prop) : Prop :=
  ∀ l adv ev, LInv l → M l → ¬ L (lstep u₀ e l adv ev) → M (lstep u₀ e l adv ev)

variable (hI : ∀ t, LInv (lst r u₀ e t))
include hI

theorem stays {M L : LS → Prop} (hM : Pres u₀ e M L) {t₀ : ℕ}
    (h₀ : M (lst r u₀ e t₀)) (hno : ∀ t ≥ t₀, ¬ L (lst r u₀ e t)) : ∀ t ≥ t₀, M (lst r u₀ e t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h₀
  | succ t ht ih =>
    have hL := hno (t + 1) (by omega)
    rw [lst_succ hR] at hL ⊢
    exact hM _ _ _ (hI t) ih hL

/-- In a mode that keeps robot `i` non-terminated, robot `i` is never terminated (from `t₀`;
and terminated robots stay terminated, so not before either). -/
theorem never_hal {M : LS → Prop} (i : Fin 2) (hMi : ∀ l, M l → ¬ l.hal i) {t₀ : ℕ}
    (hall : ∀ t ≥ t₀, M (lst r u₀ e t)) : ∀ t, ¬ (lst r u₀ e t).hal i := by
  intro t ht
  rcases le_total t t₀ with h | h
  · obtain ⟨t', ht', hh⟩ := ht
    exact hMi _ (hall t₀ le_rfl) ⟨t', by omega, hh⟩
  · exact hMi _ (hall t h) ht

/-- **Leaving a mode by a *Look* of robot `i`.** -/
theorem exit_look {M L : LS → Prop} (i : Fin 2) (hM : Pres u₀ e M L)
    (hMi : ∀ l, M l → ¬ l.hal i)
    (hT : ∀ l adv, LInv l → M l → l.ph i = .idle → L (lstep u₀ e l adv (.look i)))
    {t₀ : ℕ} (h₀ : M (lst r u₀ e t₀)) : ∃ t ≥ t₀, L (lst r u₀ e t) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hall := stays hR hI hM h₀ hno
  obtain ⟨t, ht, he, hph⟩ := fair_look hR i (never_hal hR hI i hMi hall) t₀
  have := hT _ (r.adv t) (hI t) (hall t ht) hph
  have h2 : lst r u₀ e (t + 1) = lstep u₀ e (lst r u₀ e t) (r.adv t) (.look i) := by
    rw [lst_succ hR]; exact congrArg _ he
  rw [← h2] at this
  exact hno (t + 1) (by omega) this

/-- **Leaving a mode by a *Compute* of robot `i`.** -/
theorem exit_compute {M L : LS → Prop} (i : Fin 2) (hM : Pres u₀ e M L)
    (hMi : ∀ l, M l → ¬ l.hal i)
    (hT : ∀ l adv τ cf, LInv l → M l → l.ph i = .looked τ cf → L (lstep u₀ e l adv (.compute i)))
    {t₀ : ℕ} (h₀ : M (lst r u₀ e t₀)) : ∃ t ≥ t₀, L (lst r u₀ e t) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hall := stays hR hI hM h₀ hno
  obtain ⟨t, ht, he, τ, cf, hph⟩ := fair_compute hR i (never_hal hR hI i hMi hall) t₀
  have := hT _ (r.adv t) τ cf (hI t) (hall t ht) hph
  have h2 : lst r u₀ e (t + 1) = lstep u₀ e (lst r u₀ e t) (r.adv t) (.compute i) := by
    rw [lst_succ hR]; exact congrArg _ he
  rw [← h2] at this
  exact hno (t + 1) (by omega) this

/-- **Leaving a mode by an arrival of robot `i`.** -/
theorem exit_arrive {M L : LS → Prop} (i : Fin 2) (hM : Pres u₀ e M L)
    (hMi : ∀ l, M l → ¬ l.hal i)
    (hT : ∀ l adv y, LInv l → M l → l.ph i = .moving y → L (lstep u₀ e l adv (.arrive i)))
    {t₀ : ℕ} (h₀ : M (lst r u₀ e t₀)) : ∃ t ≥ t₀, L (lst r u₀ e t) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hall := stays hR hI hM h₀ hno
  obtain ⟨t, ht, hc⟩ := fair_of_not_hal hR i (never_hal hR hI i hMi hall) t₀
  rw [completes_iff_l hR] at hc
  obtain ⟨he, y, hy⟩ := hc
  have := hT _ (r.adv t) y (hI t) (hall t ht) hy
  have h2 : lst r u₀ e (t + 1) = lstep u₀ e (lst r u₀ e t) (r.adv t) (.arrive i) := by
    rw [lst_succ hR]; exact congrArg _ he
  rw [← h2] at this
  exact hno (t + 1) (by omega) this

end RunSec

end MobilityMatters.Survey.Gathering.FcomAlg5
