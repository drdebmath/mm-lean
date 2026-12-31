module

public import MobilityMatters.Survey.Gathering.FcomAlg5Come

@[expose] public section

/-!
# Algorithm 5: every fair admitted run gathers

The fairness arguments of `proof/gathering-fcom-alg5.md` §1 on top of the one-step mode lemmas of
`FcomAlg5Start` and `FcomAlg5Come`: Y, X and HH end gathered (`y_reach`, `x_reach`, `hh_reach`),
Band ends in the *Come* phase (`band_reach`), PIn and PAway end in Band (`pin_reach`,
`paw_reach`), and so every run on the line gathers (`reach_G`).
-/

namespace MobilityMatters.Survey.Gathering.FcomAlg5

open Classical MobilityMatters
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

set_option linter.unusedSectionVars false

/-! ## Frame lemmas -/

section Frame

variable {u₀ e : P} (he : ‖e‖ = 1)
include he

theorem pos_unchanged {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} {i : Fin 2}
    (h : ∀ y, l.ph i ≠ .moving y) : (lstep u₀ e l adv ev).pos i = l.pos i := by
  rcases lstep_cases' he l adv ev with h' | ⟨j, rfl, -, hj, h'⟩ | ⟨j, τ, cf, rfl, -, hj, h'⟩ |
    ⟨j, y, z, -, hj, hz, h'⟩ | ⟨j, y, rfl, -, hj, h'⟩
  · rw [h']
  · rw [h']; try rfl
  · rw [h']; try rfl
  · rw [h']
    by_cases hij : i = j
    · subst hij; exact absurd hj (h y)
    · simp [progS, Function.update_of_ne hij]
  · rw [h']
    by_cases hij : i = j
    · subst hij; exact absurd hj (h y)
    · simp [arrS, Function.update_of_ne hij]

theorem col_unchanged {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} {i : Fin 2}
    (h : ∀ τ cf, l.ph i ≠ .looked τ cf) : (lstep u₀ e l adv ev).col i = l.col i := by
  rcases lstep_cases' he l adv ev with h' | ⟨j, rfl, -, hj, h'⟩ | ⟨j, τ, cf, rfl, -, hj, h'⟩ |
    ⟨j, y, z, -, hj, hz, h'⟩ | ⟨j, y, rfl, -, hj, h'⟩
  · rw [h']
  · rw [h']; try rfl
  · rw [h']
    by_cases hij : i = j
    · subst hij; exact absurd hj (h τ cf)
    · simp [compS, Function.update_of_ne hij]
  · rw [h']; try rfl
  · rw [h']; try rfl

theorem col_stable {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} {i : Fin 2}
    (h : ¬ GTrans l ev i) : (lstep u₀ e l adv ev).col i = l.col i := by
  rcases lstep_cases' he l adv ev with h' | ⟨j, rfl, -, hj, h'⟩ | ⟨j, τ, cf, rfl, -, hj, h'⟩ |
    ⟨j, y, z, -, hj, hz, h'⟩ | ⟨j, y, rfl, -, hj, h'⟩
  · rw [h']
  · rw [h']; try rfl
  · rw [h']
    by_cases hij : i = j
    · subst hij; exact absurd (Or.inr (Or.inl ⟨rfl, τ, cf, hj⟩)) h
    · simp [compS, Function.update_of_ne hij]
  · rw [h']; try rfl
  · rw [h']; try rfl

/-- A terminated robot does not change. -/
theorem hal_frozen {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} {i : Fin 2} (h : l.hal i) :
    (lstep u₀ e l adv ev).pos i = l.pos i ∧ (lstep u₀ e l adv ev).col i = l.col i ∧
      (lstep u₀ e l adv ev).ph i = l.ph i := by
  rcases lstep_cases' he l adv ev with h' | ⟨j, rfl, hn, hj, h'⟩ | ⟨j, τ, cf, rfl, hn, hj, h'⟩ |
    ⟨j, y, z, hn, hj, hz, h'⟩ | ⟨j, y, rfl, hn, hj, h'⟩ <;> rw [h']
  · exact ⟨rfl, rfl, rfl⟩
  all_goals have hij : i ≠ j := fun hij => by subst hij; exact hn h
  · exact ⟨rfl, rfl, by simp [lookS, Function.update_of_ne hij]⟩
  · exact ⟨rfl, by simp [compS, Function.update_of_ne hij], by simp [compS, Function.update_of_ne hij]⟩
  · exact ⟨by simp [progS, Function.update_of_ne hij], rfl, rfl⟩
  · exact ⟨by simp [arrS, Function.update_of_ne hij], rfl, by simp [arrS, Function.update_of_ne hij]⟩

end Frame

/-! ## Runs: gathered for ever -/

/-- The run reaches a gathered state after `t₀`. -/
def ReachG (r : Run) (u₀ e : P) (t₀ : ℕ) : Prop := ∃ t ≥ t₀, ∃ p, G p (lst r u₀ e t)

theorem reachG_of {r : Run} {u₀ e : P} {t₀ t₁ : ℕ} (h : t₀ ≤ t₁) (h₁ : ReachG r u₀ e t₁) :
    ReachG r u₀ e t₀ := by
  obtain ⟨t, ht, p, hp⟩ := h₁
  exact ⟨t, by omega, p, hp⟩

section Runs

variable {r : Run} {u₀ e : P} (hR : RunOk r u₀ e) (hI : ∀ t, LInv (lst r u₀ e t))
include hR hI

theorem g_forever {p : ℝ} {t₀ : ℕ} (h : G p (lst r u₀ e t₀)) : ∀ t ≥ t₀, G p (lst r u₀ e t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => rw [lst_succ hR]; exact g_step hR.he ih

end Runs

/-! ## Y ends gathered -/

/-- Y, the other robot holding a fresh snapshot of the terminated one. -/
def YF (q : Fin 2 → ℝ) (a : Fin 2) (l : LS) : Prop :=
  Y q a l ∧ ∃ τ cf, l.ph (other a) = .looked τ cf ∧ cf a = (l.pos a, cC)

/-- Y, the other robot moving to a target within `c` of the terminated one. -/
def YM (q : Fin 2 → ℝ) (a : Fin 2) (c : ℝ) (l : LS) : Prop :=
  Y q a l ∧ ∃ t, l.ph (other a) = .moving t ∧ |t - l.pos a| ≤ c

/-- Y, the other robot waiting within `c` of the terminated one. -/
def YI (q : Fin 2 → ℝ) (a : Fin 2) (c : ℝ) (l : LS) : Prop :=
  Y q a l ∧ l.ph (other a) = .idle ∧ |l.pos (other a) - l.pos a| ≤ c

theorem YI_zero_G {q : Fin 2 → ℝ} {a : Fin 2} {l : LS} (h : YI q a 0 l) : G (l.pos a) l := by
  obtain ⟨⟨-, -, hpa, -⟩, hid, hd⟩ := h
  have hb : l.pos (other a) = l.pos a := by
    have := abs_nonneg (l.pos (other a) - l.pos a); have h0 : |l.pos (other a) - l.pos a| = 0 := by
      linarith
    rw [abs_eq_zero, sub_eq_zero] at h0; exact h0
  intro i
  by_cases hi : i = a
  · subst hi
    refine ⟨rfl, fun τ cf h => ?_, fun y h => ?_⟩
    · rw [hpa] at h; cases h
    · rw [hpa] at h; simp only [LPh.moving.injEq] at h; exact h.symm
  · obtain rfl : i = other a := other_eq_iff.1 hi
    refine ⟨hb, fun τ cf h => ?_, fun y h => ?_⟩
    · rw [hid] at h; cases h
    · rw [hid] at h; cases h

/-- Gathered somewhere. -/
def GAny (l : LS) : Prop := ∃ p, G p l

section YReach

variable {r : Run} {u₀ e : P} (hR : RunOk r u₀ e) (hI : ∀ t, LInv (lst r u₀ e t))
  {q : Fin 2 → ℝ} (hq : QOk q) {a : Fin 2}
include hR hI hq

theorem y_pres {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} (hl : LInv l) (hY : Y q a l)
    (hn : ¬ GAny (lstep u₀ e l adv ev)) : Y q a (lstep u₀ e l adv ev) := by
  rcases y_step hR.he hq (adv := adv) (ev := ev) hl hY with h | h
  · exact h
  · exact absurd ⟨_, h⟩ hn

theorem y_reach {t₀ : ℕ} (h : Y q a (lst r u₀ e t₀)) : ReachG r u₀ e t₀ := by
  have he := hR.he
  have hab : a ≠ other a := (other_ne a).symm
  -- Stage A: a fresh look of the other robot
  have stA : ∀ t₁, Y q a (lst r u₀ e t₁) → ∃ t ≥ t₁, GAny (lst r u₀ e t) ∨ YF q a (lst r u₀ e t) := by
    intro t₁ h₁
    refine exit_look hR hI (other a) (M := Y q a)
      (L := fun l => GAny l ∨ YF q a l)
      (fun l adv ev hl hY hn => y_pres hR hI hq hl hY (fun h => hn (Or.inl h)))
      (fun l hY => hY.2.2.2.2.1) (fun l adv hl hY hid => ?_) h₁
    rw [lstep_look_eq (u₀ := u₀) he hY.2.2.2.2.1 hid]
    rcases y_step he hq (adv := adv) (ev := .look (other a)) hl hY with h' | h'
    · rw [lstep_look_eq (u₀ := u₀) he hY.2.2.2.2.1 hid] at h'
      exact Or.inr ⟨h', adv.travel (other a), lcur l, by simp [lookS], by simp [lcur, lookS, hY.2.1]⟩
    · rw [lstep_look_eq (u₀ := u₀) he hY.2.2.2.2.1 hid] at h'
      exact Or.inl ⟨_, h'⟩
  -- Stage B: its *Compute*, towards the terminated robot (within `d`)
  have stB : ∀ (d c : ℝ), (∀ x y τ : ℝ, |x - y| ≤ d → |stop1 y x τ - x| ≤ c) → 0 ≤ c →
      ∀ t₁, YF q a (lst r u₀ e t₁) → |(lst r u₀ e t₁).pos (other a) - (lst r u₀ e t₁).pos a| ≤ d →
      ∃ t ≥ t₁, GAny (lst r u₀ e t) ∨ YM q a c (lst r u₀ e t) := by
    intro d c hdc hc t₁ h₁ hd₁
    have hT : ∀ l adv τ cf, LInv l → (YF q a l ∧ |l.pos (other a) - l.pos a| ≤ d) →
        l.ph (other a) = .looked τ cf →
        GAny (lstep u₀ e l adv (.compute (other a))) ∨ YM q a c (lstep u₀ e l adv (.compute (other a))) := by
      intro l adv τ cf hl ⟨⟨hY, τ', cf', hf, hcf⟩, hd⟩ hph
      rw [hph] at hf; simp only [LPh.looked.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
      rcases y_step he hq (adv := adv) (ev := .compute (other a)) hl hY with h' | h'
      · right
        refine ⟨h', ?_⟩
        rw [lstep_compute_eq (u₀ := u₀) he hY.2.2.2.2.1 hph]
        have hcb : (cf (other a)).1 = l.pos (other a) := by rw [hl _ τ cf hph]
        have hC : (cf (other (other a))).2 = cC := by rw [other_other, hcf]
        refine ⟨stop1 (cf (other a)).1 (ldest cf (other a)) τ, by simp [compS], ?_⟩
        simp only [compS, Function.update_of_ne hab]
        by_cases h0 : (cf (other (other a))).1 = (cf (other a)).1
        · rw [ldest_same h0, stop1_exact _ (by simp)]
          rw [other_other, hcf, hcb] at h0; simp only at h0
          rw [hcb, ← h0, sub_self, abs_zero]; exact hc
        · obtain ⟨-, hdest, -⟩ := C_compute_pos τ hC h0
          rw [hdest, other_other, hcf, hcb]
          exact hdc _ _ τ (by rw [abs_sub_comm]; exact hd)
      · exact Or.inl ⟨_, h'⟩
    refine exit_compute hR hI (other a) (M := fun l => YF q a l ∧ |l.pos (other a) - l.pos a| ≤ d)
      (L := fun l => GAny l ∨ YM q a c l) ?_ (fun l h => h.1.1.2.2.2.2.1)
      (fun l adv τ cf hl hM hph => hT l adv τ cf hl hM hph) ⟨h₁, hd₁⟩
    intro l adv ev hl ⟨⟨hY, τ', cf', hf, hcf⟩, hd⟩ hn
    have hY' := y_pres hR hI hq hl hY (fun h => hn (Or.inl h))
    have hfa := hal_frozen (u₀ := u₀) he (adv := adv) (ev := ev) hY.1
    by_cases htr : GTrans l ev (other a)
    · rcases htr with ⟨-, h2⟩ | ⟨rfl, -⟩ | ⟨-, y, h2⟩
      · rw [hf] at h2; cases h2
      · exact absurd (hT l adv τ' cf' hl ⟨⟨hY, τ', cf', hf, hcf⟩, hd⟩ hf) hn
      · rw [hf] at h2; cases h2
    · have hph := ph_stable (u₀ := u₀) he l adv ev (other a) htr
      have hpb := pos_unchanged (u₀ := u₀) he (adv := adv) (ev := ev) (i := other a)
        (fun y h => by rw [hf] at h; cases h)
      refine ⟨⟨hY', τ', cf', by rw [hph, hf], by rw [hfa.1, hcf]⟩, by rw [hpb, hfa.1]; exact hd⟩
  -- Stage C: its arrival
  have stC : ∀ (c : ℝ) (t₁ : ℕ), YM q a c (lst r u₀ e t₁) →
      ∃ t ≥ t₁, GAny (lst r u₀ e t) ∨ YI q a c (lst r u₀ e t) := by
    intro c t₁ h₁
    have hT : ∀ l adv y, LInv l → YM q a c l → l.ph (other a) = .moving y →
        GAny (lstep u₀ e l adv (.arrive (other a))) ∨ YI q a c (lstep u₀ e l adv (.arrive (other a))) := by
      intro l adv y hl ⟨hY, t, hm, ht⟩ hph
      rw [hm] at hph; simp only [LPh.moving.injEq] at hph; subst hph
      rcases y_step he hq (adv := adv) (ev := .arrive (other a)) hl hY with h' | h'
      · right
        refine ⟨h', ?_, ?_⟩ <;> rw [lstep_arrive_eq (u₀ := u₀) he hY.2.2.2.2.1 hm]
        · simp [arrS]
        · simp only [arrS, Function.update_self, Function.update_of_ne hab]; exact ht
      · exact Or.inl ⟨_, h'⟩
    refine exit_arrive hR hI (other a) (M := YM q a c) (L := fun l => GAny l ∨ YI q a c l) ?_
      (fun l h => h.1.2.2.2.2.1) (fun l adv y hl hM hph => hT l adv y hl hM hph) h₁
    intro l adv ev hl ⟨hY, t, hm, ht⟩ hn
    have hY' := y_pres hR hI hq hl hY (fun h => hn (Or.inl h))
    have hfa := hal_frozen (u₀ := u₀) he (adv := adv) (ev := ev) hY.1
    by_cases htr : GTrans l ev (other a)
    · rcases htr with ⟨-, h2⟩ | ⟨-, τ, cf, h2⟩ | ⟨rfl, y, h2⟩
      · rw [hm] at h2; cases h2
      · rw [hm] at h2; cases h2
      · exact absurd (hT l adv y hl ⟨hY, t, hm, ht⟩ h2) hn
    · exact ⟨hY', t, by rw [ph_stable (u₀ := u₀) he l adv ev (other a) htr, hm], by rw [hfa.1]; exact ht⟩
  -- Stage D: a fresh look from a waiting position within `c`
  have stD : ∀ (c : ℝ) (t₁ : ℕ), YI q a c (lst r u₀ e t₁) →
      ∃ t ≥ t₁, GAny (lst r u₀ e t) ∨
        (YF q a (lst r u₀ e t) ∧
          |(lst r u₀ e t).pos (other a) - (lst r u₀ e t).pos a| ≤ c) := by
    intro c t₁ h₁
    have hT : ∀ l adv, LInv l → YI q a c l → l.ph (other a) = .idle →
        GAny (lstep u₀ e l adv (.look (other a))) ∨
          (YF q a (lstep u₀ e l adv (.look (other a))) ∧
            |(lstep u₀ e l adv (.look (other a))).pos (other a) -
              (lstep u₀ e l adv (.look (other a))).pos a| ≤ c) := by
      intro l adv hl ⟨hY, hid, hd⟩ _
      rcases y_step he hq (adv := adv) (ev := .look (other a)) hl hY with h' | h'
      · rw [lstep_look_eq (u₀ := u₀) he hY.2.2.2.2.1 hid] at h' ⊢
        exact Or.inr ⟨⟨h', adv.travel (other a), lcur l, by simp [lookS],
          by simp [lcur, lookS, hY.2.1]⟩, hd⟩
      · exact Or.inl ⟨_, h'⟩
    refine exit_look hR hI (other a) (M := YI q a c)
      (L := fun l => GAny l ∨ (YF q a l ∧ |l.pos (other a) - l.pos a| ≤ c)) ?_
      (fun l h => h.1.2.2.2.2.1)
      (fun l adv hl hM hid => hT l adv hl hM hid) h₁
    intro l adv ev hl ⟨hY, hid, hd⟩ hn
    have hY' := y_pres hR hI hq hl hY (fun h => hn (Or.inl h))
    have hfa := hal_frozen (u₀ := u₀) he (adv := adv) (ev := ev) hY.1
    by_cases htr : GTrans l ev (other a)
    · rcases htr with ⟨rfl, -⟩ | ⟨-, τ, cf, h2⟩ | ⟨-, y, h2⟩
      · exact absurd (hT l adv hl ⟨hY, hid, hd⟩ hid) hn
      · rw [hid] at h2; cases h2
      · rw [hid] at h2; cases h2
    · have hpb := pos_unchanged (u₀ := u₀) he (adv := adv) (ev := ev) (i := other a)
        (fun y h => by rw [hid] at h; cases h)
      exact ⟨hY', by rw [ph_stable (u₀ := u₀) he l adv ev (other a) htr, hid], by rw [hpb, hfa.1]; exact hd⟩
  -- the chain
  have hYgap : ∀ l, Y q a l → |l.pos (other a) - l.pos a| ≤ 2 := fun l hY =>
    I_close hq hY.2.2.2.2.2.1 hY.2.2.2.1
  obtain ⟨t1, ht1, hA⟩ := stA t₀ h
  rcases hA with ⟨p, hp⟩ | hA
  · exact ⟨t1, ht1, p, hp⟩
  obtain ⟨t2, ht2, hB⟩ := stB 2 1 (fun x y τ h => stop1_close τ h)
    zero_le_one t1 hA (hYgap _ hA.1)
  rcases hB with ⟨p, hp⟩ | hB
  · exact ⟨t2, by omega, p, hp⟩
  obtain ⟨t3, ht3, hC⟩ := stC 1 t2 hB
  rcases hC with ⟨p, hp⟩ | hC
  · exact ⟨t3, by omega, p, hp⟩
  obtain ⟨t4, ht4, hD⟩ := stD 1 t3 hC
  rcases hD with ⟨p, hp⟩ | ⟨hD, hd4⟩
  · exact ⟨t4, by omega, p, hp⟩
  obtain ⟨t5, ht5, hB'⟩ := stB 1 0 (fun x y τ h => by
      rw [stop1_exact τ h]; simp) le_rfl t4 hD hd4
  rcases hB' with ⟨p, hp⟩ | hB'
  · exact ⟨t5, by omega, p, hp⟩
  obtain ⟨t6, ht6, hC'⟩ := stC 0 t5 hB'
  rcases hC' with ⟨p, hp⟩ | hC'
  · exact ⟨t6, by omega, p, hp⟩
  · exact ⟨t6, by omega, _, YI_zero_G hC'⟩

end YReach


/-! ## X ends gathered -/

/-- Some robot has terminated (mode Y). -/
def YAny (q : Fin 2 → ℝ) (l : LS) : Prop := ∃ a, Y q a l

/-- X with `B` at the midpoint. -/
def XM (q : Fin 2 → ℝ) (B : Fin 2) (l : LS) : Prop := X q B l ∧ l.pos B = mid q

theorem XB_target {q : Fin 2 → ℝ} {B : Fin 2} {l : LS} (h : XB q B l) {y : ℝ}
    (hy : l.ph B = .moving y) : y = mid q := by
  obtain ⟨-, ⟨h', -⟩ | ⟨-, h' | h' | ⟨τ, cf, h', -⟩⟩⟩ := h <;> rw [hy] at h'
  · simp only [LPh.moving.injEq] at h'; exact h'
  · cases h'
  · simp only [LPh.moving.injEq] at h'; exact h'
  · cases h'

/-- At the midpoint, the pending actions of `B` keep it there. -/
theorem XB_null {q : Fin 2 → ℝ} (hq : QOk q) {B : Fin 2} {l : LS} (hl : LInv l) (h : XB q B l)
    (hm : l.pos B = mid q) :
    (∀ τ cf, l.ph B = .looked τ cf → stop1 (cf B).1 (ldest cf B) τ = mid q) ∧
      (∀ y, l.ph B = .moving y → y = mid q) := by
  refine ⟨fun τ cf hph => ?_, fun y hy => XB_target h hy⟩
  have hcB : (cf B).1 = mid q := by rw [hl B τ cf hph, hm]
  obtain ⟨-, ⟨h', -⟩ | ⟨-, h' | h' | ⟨τ', cf', h', hR | hC⟩⟩⟩ := h <;> rw [hph] at h'
  · cases h'
  · cases h'
  · cases h'
  · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨-, ht, -⟩ := R_compute τ hR.1
    have hd : ¬ (1 < ld cf B ∧ ld cf B ≤ 2) := by
      rintro ⟨h1, -⟩
      have := abs_mid hq hR.2
      rw [ld, hcB] at h1
      linarith
    rw [ht, if_neg hd, hcB]
  · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨-, ht, -⟩ := C_compute_zero τ hC.1 (by rw [hC.2, hcB])
    rw [ht, hcB]

section XReach

variable {r : Run} {u₀ e : P} (hR : RunOk r u₀ e) (hI : ∀ t, LInv (lst r u₀ e t))
  {q : Fin 2 → ℝ} (hq : QOk q) {B : Fin 2}
include hR hI hq

theorem x_pres {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} (hl : LInv l) (hX : X q B l)
    (hn : ¬ YAny q (lstep u₀ e l adv ev)) : X q B (lstep u₀ e l adv ev) := by
  rcases x_step hR.he hq (adv := adv) (ev := ev) hl hX with h | h | h
  · exact h
  · exact absurd ⟨_, h⟩ hn
  · exact absurd ⟨_, h⟩ hn

theorem xb_pos_step {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} (hX : X q B l) :
    (lstep u₀ e l adv ev).pos B ∈ Set.uIcc (l.pos B) (mid q) := by
  rcases lstep_cases' hR.he l adv ev with h' | ⟨j, rfl, -, hj, h'⟩ | ⟨j, τ, cf, rfl, -, hj, h'⟩ |
    ⟨j, y, z, -, hj, hz, h'⟩ | ⟨j, y, rfl, -, hj, h'⟩ <;> rw [h']
  · exact Set.left_mem_uIcc
  · exact Set.left_mem_uIcc
  · exact Set.left_mem_uIcc
  · by_cases hjB : j = B
    · subst hjB; rw [XB_target hX.2.1 hj] at hz; simpa [progS] using hz
    · simp [progS, Function.update_of_ne (Ne.symm hjB)]
  · by_cases hjB : j = B
    · subst hjB; rw [XB_target hX.2.1 hj]; simp [arrS]
    · simp [arrS, Function.update_of_ne (Ne.symm hjB)]

theorem x_reach {t₀ : ℕ} (h : X q B (lst r u₀ e t₀)) :
    ∃ t ≥ t₀, GAny (lst r u₀ e t) ∨ YAny q (lst r u₀ e t) := by
  have he := hR.he
  have hBA : B ≠ other B := (other_ne B).symm
  have hoo : other (other B) = B := other_other B
  have hxm_pres : ∀ l adv ev, LInv l → XM q B l → ¬ YAny q (lstep u₀ e l adv ev) →
      XM q B (lstep u₀ e l adv ev) := by
    intro l adv ev hl ⟨hX, hm⟩ hn
    refine ⟨x_pres hR hI hq hl hX hn, ?_⟩
    have := xb_pos_step hR hI hq (adv := adv) (ev := ev) hX
    rw [hm, Set.uIcc_self] at this; exact this
  -- Stage 1: `B` reaches the midpoint
  obtain ⟨t1, ht1, h1⟩ : ∃ t ≥ t₀, YAny q (lst r u₀ e t) ∨ XM q B (lst r u₀ e t) := by
    by_cases hm : (lst r u₀ e t₀).pos B = mid q
    · exact ⟨t₀, le_rfl, Or.inr ⟨h, hm⟩⟩
    refine exit_arrive hR hI B (M := fun l => X q B l ∧ l.pos B ≠ mid q)
      (L := fun l => YAny q l ∨ XM q B l) ?_ (fun l h => h.1.1 B) ?_ ⟨h, hm⟩
    · intro l adv ev hl ⟨hX, hne⟩ hn
      refine ⟨x_pres hR hI hq hl hX (fun h => hn (Or.inl h)), fun hm' => ?_⟩
      exact hn (Or.inr ⟨x_pres hR hI hq hl hX (fun h => hn (Or.inl h)), hm'⟩)
    · intro l adv y hl ⟨hX, _⟩ hph
      rcases x_step he hq (adv := adv) (ev := .arrive B) hl hX with h' | h' | h'
      · right; refine ⟨h', ?_⟩
        rw [lstep_arrive_eq (u₀ := u₀) he (hX.1 B) hph, XB_target hX.2.1 hph]; simp [arrS]
      · exact Or.inl ⟨_, h'⟩
      · exact Or.inl ⟨_, h'⟩
  rcases h1 with hy | h1
  · exact ⟨t1, ht1, Or.inr hy⟩
  -- Stage 2: a fresh look of `A`
  have hAF : ∀ l, XM q B l → ¬ l.hal (other B) := fun l h => h.1.1 _
  obtain ⟨t2, ht2, h2⟩ : ∃ t ≥ t1, YAny q (lst r u₀ e t) ∨
      (XM q B (lst r u₀ e t) ∧ ∃ τ cf, (lst r u₀ e t).ph (other B) = .looked τ cf ∧
        cf B = (mid q, cC)) := by
    refine exit_look hR hI (other B) (M := XM q B)
      (L := fun l => YAny q l ∨ (XM q B l ∧ ∃ τ cf, l.ph (other B) = .looked τ cf ∧
        cf B = (mid q, cC))) ?_ (hAF) ?_ h1
    · intro l adv ev hl hM hn; exact hxm_pres l adv ev hl hM (fun h => hn (Or.inl h))
    · intro l adv hl hM hid
      rcases x_step he hq (adv := adv) (ev := .look (other B)) hl hM.1 with h' | h' | h'
      · right
        refine ⟨⟨h', ?_⟩, ?_⟩ <;> rw [lstep_look_eq (u₀ := u₀) he (hM.1.1 _) hid] at *
        · simpa [lookS] using hM.2
        · exact ⟨adv.travel (other B), lcur l, by simp [lookS], by simp [lcur, hM.2, hM.1.2.1.1]⟩
      · exact Or.inl ⟨_, h'⟩
      · exact Or.inl ⟨_, h'⟩
  rcases h2 with hy | h2
  · exact ⟨t2, by omega, Or.inr hy⟩
  -- Stage 3: `A` computes: to the midpoint, exactly
  obtain ⟨t3, ht3, h3⟩ : ∃ t ≥ t2, YAny q (lst r u₀ e t) ∨
      (XM q B (lst r u₀ e t) ∧ (lst r u₀ e t).ph (other B) = .moving (mid q)) := by
    have hT : ∀ l adv τ cf, LInv l → (XM q B l ∧ ∃ τ cf, l.ph (other B) = .looked τ cf ∧
        cf B = (mid q, cC)) → l.ph (other B) = .looked τ cf →
        YAny q (lstep u₀ e l adv (.compute (other B))) ∨
          (XM q B (lstep u₀ e l adv (.compute (other B))) ∧
            (lstep u₀ e l adv (.compute (other B))).ph (other B) = .moving (mid q)) := by
      intro l adv τ cf hl ⟨hM, τ', cf', hf, hcf⟩ hph
      rw [hph] at hf; simp only [LPh.looked.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
      by_cases hy : YAny q (lstep u₀ e l adv (.compute (other B)))
      · exact Or.inl hy
      right
      refine ⟨hxm_pres l adv _ hl hM hy, ?_⟩
      rw [lstep_compute_eq (u₀ := u₀) he (hM.1.1 _) hph]
      simp only [compS, Function.update_self, LPh.moving.injEq]
      have hcA : (cf (other B)).1 = l.pos (other B) := by rw [hl _ τ cf hph]
      have hC : (cf (other (other B))).2 = cC := by rw [hoo, hcf]
      by_cases h0 : (cf (other (other B))).1 = (cf (other B)).1
      · rw [ldest_same h0, stop1_exact _ (by simp)]
        rw [hoo, hcf] at h0; simp only at h0; exact h0.symm
      · obtain ⟨-, hdest, -⟩ := C_compute_pos τ hC h0
        rw [hdest, hoo, hcf]
        apply stop1_exact
        rw [hcA, abs_sub_comm]; exact abs_mid hq hM.1.2.2.1.2.1
    refine exit_compute hR hI (other B) (M := fun l => XM q B l ∧ ∃ τ cf,
      l.ph (other B) = .looked τ cf ∧ cf B = (mid q, cC))
      (L := fun l => YAny q l ∨ (XM q B l ∧ l.ph (other B) = .moving (mid q))) ?_
      (fun l h => hAF l h.1)
      (fun l adv τ cf hl hM hph => hT l adv τ cf hl hM hph) h2
    intro l adv ev hl ⟨hM, τ', cf', hf, hcf⟩ hn
    have hM' := hxm_pres l adv ev hl hM (fun h => hn (Or.inl h))
    by_cases htr : GTrans l ev (other B)
    · rcases htr with ⟨-, h2⟩ | ⟨rfl, -⟩ | ⟨-, y, h2⟩
      · rw [hf] at h2; cases h2
      · exact absurd (hT l adv τ' cf' hl ⟨hM, τ', cf', hf, hcf⟩ hf) hn
      · rw [hf] at h2; cases h2
    · exact ⟨hM', τ', cf', by rw [ph_stable (u₀ := u₀) he l adv ev (other B) htr, hf], hcf⟩
  rcases h3 with hy | h3
  · exact ⟨t3, by omega, Or.inr hy⟩
  -- Stage 4: `A` arrives at the midpoint: gathered
  have hT : ∀ l adv y, LInv l → (XM q B l ∧ l.ph (other B) = .moving (mid q)) →
      l.ph (other B) = .moving y → YAny q (lstep u₀ e l adv (.arrive (other B))) ∨
        GAny (lstep u₀ e l adv (.arrive (other B))) := by
    intro l adv y hl ⟨hM, hmv⟩ hph
    rw [hmv] at hph; simp only [LPh.moving.injEq] at hph; subst hph
    right
    refine ⟨mid q, fun i => ?_⟩
    rw [lstep_arrive_eq (u₀ := u₀) he (hM.1.1 _) hmv]
    by_cases hi : i = B
    · subst hi
      have hn := XB_null hq hl hM.1.2.1 hM.2
      refine ⟨by simpa [arrS, hBA] using hM.2, fun τ cf h => hn.1 τ cf (by simpa [arrS, hBA] using h),
        fun y h => hn.2 y (by simpa [arrS, hBA] using h)⟩
    · obtain rfl : i = other B := other_eq_iff.1 hi
      exact ⟨by simp [arrS], fun τ cf h => by simp [arrS] at h, fun y h => by simp [arrS] at h⟩
  have hP4 : Pres u₀ e (fun l => XM q B l ∧ l.ph (other B) = .moving (mid q))
      (fun l => YAny q l ∨ GAny l) := by
    intro l adv ev hl ⟨hM, hmv⟩ hn
    have hM' := hxm_pres l adv ev hl hM (fun h => hn (Or.inl h))
    by_cases htr : GTrans l ev (other B)
    · rcases htr with ⟨-, h2⟩ | ⟨-, τ, cf, h2⟩ | ⟨rfl, y, h2⟩
      · rw [hmv] at h2; cases h2
      · rw [hmv] at h2; cases h2
      · exact absurd (hT l adv y hl ⟨hM, hmv⟩ h2) hn
    · exact ⟨hM', by rw [ph_stable (u₀ := u₀) he l adv ev (other B) htr, hmv]⟩
  obtain ⟨t4, ht4, h4⟩ := exit_arrive hR hI (other B)
    (M := fun l => XM q B l ∧ l.ph (other B) = .moving (mid q))
    (L := fun l => YAny q l ∨ GAny l) hP4 (fun l h => hAF l h.1)
    (fun l adv y hl hM hph => hT l adv y hl hM hph) h3
  rcases h4 with hy | hg
  · exact ⟨t4, by omega, Or.inr hy⟩
  · exact ⟨t4, by omega, Or.inl hg⟩

end XReach


/-! ## HH ends in X, Y or gathered -/

/-- The exits of HH. -/
def HHExit (q : Fin 2 → ℝ) (l : LS) : Prop := GAny l ∨ YAny q l ∨ ∃ B, X q B l

theorem hh_target {q : Fin 2 → ℝ} {l : LS} (hH : HH q l) {i : Fin 2} {y : ℝ}
    (h : l.ph i = .moving y) : y = mid q := by
  rcases hH.2.1 i with ⟨-, -, τ, cf, h', -⟩ | ⟨-, h', -⟩ | ⟨-, -, h' | h' | ⟨τ, cf, h', -⟩⟩ <;>
    rw [h] at h'
  · cases h'
  · simp only [LPh.moving.injEq] at h'; exact h'
  · cases h'
  · simp only [LPh.moving.injEq] at h'; exact h'
  · cases h'

theorem hh_pos_ne_q {q : Fin 2 → ℝ} (hq : QOk q) (i : Fin 2) : mid q ≠ q i := by
  unfold QOk at hq; unfold mid
  rcases fin_two' i with rfl | rfl <;> intro h <;> linarith [hq.1]

theorem hh_at_m {q : Fin 2 → ℝ} (hq : QOk q) {l : LS} (hH : HH q l) {i : Fin 2}
    (hm : l.pos i = mid q) : AtmH q i l := by
  rcases hH.2.1 i with h | h | h
  · exact absurd (hm.symm.trans h.1) (hh_pos_ne_q hq i)
  · exact ⟨hm, h.1, Or.inr (Or.inl h.2.1)⟩
  · exact h

/-- Both at the midpoint with no snapshot of `Come` away from it: gathered. -/
theorem hh_G {q : Fin 2 → ℝ} (hq : QOk q) {l : LS} (hl : LInv l) (hH : HH q l)
    (hm : ∀ i, l.pos i = mid q) (hc : ∀ i, ¬ CnM q i l) : G (mid q) l := by
  intro i
  obtain ⟨-, -, hA⟩ := hh_at_m hq hH (hm i)
  refine ⟨hm i, fun τ cf hph => ?_, fun y hy => hh_target hH hy⟩
  have hcI : (cf i).1 = mid q := by rw [hl i τ cf hph, hm i]
  rcases hA with h' | h' | ⟨τ', cf', h', hR | ⟨hC, hs, -⟩⟩ <;> rw [hph] at h'
  · cases h'
  · cases h'
  · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨-, ht, -⟩ := R_compute τ hR.1
    have hd : ¬ (1 < ld cf i ∧ ld cf i ≤ 2) := by
      rintro ⟨h1, -⟩
      have := abs_mid hq hR.2
      rw [ld, hcI] at h1
      linarith
    rw [ht, if_neg hd, hcI]
  · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
    have h0 : (cf (other i)).1 = mid q := by
      by_contra hne; exact hc i ⟨τ, cf, hph, hC, hne⟩
    obtain ⟨-, ht, -⟩ := C_compute_zero τ hC (by rw [h0, hcI])
    rw [ht, hcI]

section HHReach

variable {r : Run} {u₀ e : P} (hR : RunOk r u₀ e) (hI : ∀ t, LInv (lst r u₀ e t))
  {q : Fin 2 → ℝ} (hq : QOk q)
include hR hI hq

theorem hh_pres {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} (hl : LInv l) (hH : HH q l)
    (hn : ¬ HHExit q (lstep u₀ e l adv ev)) : HH q (lstep u₀ e l adv ev) := by
  rcases hh_step hR.he hq (adv := adv) (ev := ev) hl hH with h | h | h
  · exact h
  · exact absurd (Or.inr (Or.inr h)) hn
  · exact absurd (Or.inr (Or.inl h)) hn

theorem hh_pos_step {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} (hH : HH q l) (i : Fin 2) :
    (lstep u₀ e l adv ev).pos i ∈ Set.uIcc (l.pos i) (mid q) := by
  rcases lstep_cases' hR.he l adv ev with h' | ⟨j, rfl, -, hj, h'⟩ | ⟨j, τ, cf, rfl, -, hj, h'⟩ |
    ⟨j, y, z, -, hj, hz, h'⟩ | ⟨j, y, rfl, -, hj, h'⟩ <;> rw [h']
  · exact Set.left_mem_uIcc
  · exact Set.left_mem_uIcc
  · exact Set.left_mem_uIcc
  · by_cases hji : j = i
    · subst hji; rw [hh_target hH hj] at hz; simpa [progS] using hz
    · simp [progS, Function.update_of_ne (Ne.symm hji)]
  · by_cases hji : j = i
    · subst hji; rw [hh_target hH hj]; simp [arrS]
    · simp [arrS, Function.update_of_ne (Ne.symm hji)]

/-- In HH a robot reaches the midpoint. -/
theorem hh_robot_at (i : Fin 2) (Q : LS → Prop)
    (hQ : ∀ l adv ev, LInv l → HH q l → Q l → ¬ HHExit q (lstep u₀ e l adv ev) →
      Q (lstep u₀ e l adv ev))
    {t₁ : ℕ} (h₁ : HH q (lst r u₀ e t₁)) (hq₁ : Q (lst r u₀ e t₁)) :
    ∃ t ≥ t₁, HHExit q (lst r u₀ e t) ∨
      (HH q (lst r u₀ e t) ∧ Q (lst r u₀ e t) ∧ (lst r u₀ e t).pos i = mid q) := by
  have he := hR.he
  have hstay : ∀ l adv ev, LInv l → HH q l → l.pos i = mid q →
      ¬ HHExit q (lstep u₀ e l adv ev) → (lstep u₀ e l adv ev).pos i = mid q := by
    intro l adv ev hl hH hm hn
    have := hh_pos_step hR hI hq (adv := adv) (ev := ev) hH i
    rw [hm, Set.uIcc_self] at this; exact this
  -- arrival from a move to the midpoint
  have harr : ∀ t₂, HH q (lst r u₀ e t₂) → Q (lst r u₀ e t₂) →
      (∃ y, (lst r u₀ e t₂).ph i = .moving y) →
      ∃ t ≥ t₂, HHExit q (lst r u₀ e t) ∨
        (HH q (lst r u₀ e t) ∧ Q (lst r u₀ e t) ∧ (lst r u₀ e t).pos i = mid q) := by
    intro t₂ h₂ hq₂ hmv
    by_cases hm : (lst r u₀ e t₂).pos i = mid q
    · exact ⟨t₂, le_rfl, Or.inr ⟨h₂, hq₂, hm⟩⟩
    refine exit_arrive hR hI i
      (M := fun l => HH q l ∧ Q l ∧ (∃ y, l.ph i = .moving y) ∧ l.pos i ≠ mid q)
      (L := fun l => HHExit q l ∨ (HH q l ∧ Q l ∧ l.pos i = mid q)) ?_
      (fun l h => h.1.1 i) ?_ ⟨h₂, hq₂, hmv, hm⟩
    · intro l adv ev hl ⟨hH, hQl, ⟨y, hy⟩, hne⟩ hn
      have hH' := hh_pres hR hI hq hl hH (fun h => hn (Or.inl h))
      have hQ' := hQ l adv ev hl hH hQl (fun h => hn (Or.inl h))
      by_cases htr : GTrans l ev i
      · rcases htr with ⟨-, h2⟩ | ⟨-, τ, cf, h2⟩ | ⟨rfl, y', h2⟩
        · rw [hy] at h2; cases h2
        · rw [hy] at h2; cases h2
        · exfalso; apply hn; right
          refine ⟨hH', hQ', ?_⟩
          rw [lstep_arrive_eq (u₀ := u₀) he (hH.1 i) h2, hh_target hH h2]; simp [arrS]
      · refine ⟨hH', hQ', ⟨y, by rw [ph_stable (u₀ := u₀) he l adv ev i htr, hy]⟩, fun hm' => ?_⟩
        exact hn (Or.inr ⟨hH', hQ', hm'⟩)
    · intro l adv y hl ⟨hH, hQl, _, _⟩ hph
      by_cases hx : HHExit q (lstep u₀ e l adv (.arrive i))
      · exact Or.inl hx
      · refine Or.inr ⟨hh_pres hR hI hq hl hH hx, hQ l adv _ hl hH hQl hx, ?_⟩
        rw [lstep_arrive_eq (u₀ := u₀) he (hH.1 i) hph, hh_target hH hph]; simp [arrS]
  rcases h₁.2.1 i with hp | hmv | ha
  · -- pending: its *Compute* sends it to the midpoint
    have hP : Pres u₀ e (fun l => HH q l ∧ Q l ∧ PendH q i l)
        (fun l => HHExit q l ∨ (HH q l ∧ Q l ∧ ∃ y, l.ph i = .moving y)) := by
      intro l adv ev hl ⟨hH, hQl, hP⟩ hn
      have hH' := hh_pres hR hI hq hl hH (fun h => hn (Or.inl h))
      have hQ' := hQ l adv ev hl hH hQl (fun h => hn (Or.inl h))
      obtain ⟨hp1, hp2, τ, cf, hph, hcf⟩ := hP
      by_cases htr : GTrans l ev i
      · rcases htr with ⟨-, h2⟩ | ⟨rfl, -⟩ | ⟨-, y', h2⟩
        · rw [hph] at h2; cases h2
        · exfalso; apply hn; right
          exact ⟨hH', hQ', _, by rw [lstep_compute_eq (u₀ := u₀) he (hH.1 i) hph]; simp [compS]; rfl⟩
        · rw [hph] at h2; cases h2
      · have hpos := pos_unchanged (u₀ := u₀) he (adv := adv) (ev := ev) (i := i)
          (fun y h => by rw [hph] at h; cases h)
        have hcol := col_stable (u₀ := u₀) he (adv := adv) (ev := ev) (i := i) htr
        exact ⟨hH', hQ', PendH_congr ⟨hp1, hp2, τ, cf, hph, hcf⟩ hpos hcol
          (ph_stable (u₀ := u₀) he l adv ev i htr)⟩
    have hT : ∀ l adv τ cf, LInv l → (HH q l ∧ Q l ∧ PendH q i l) → l.ph i = .looked τ cf →
        HHExit q (lstep u₀ e l adv (.compute i)) ∨
          (HH q (lstep u₀ e l adv (.compute i)) ∧ Q (lstep u₀ e l adv (.compute i)) ∧
            ∃ y, (lstep u₀ e l adv (.compute i)).ph i = .moving y) := by
      intro l adv τ cf hl ⟨hH, hQl, _⟩ hph
      by_cases hx : HHExit q (lstep u₀ e l adv (.compute i))
      · exact Or.inl hx
      · exact Or.inr ⟨hh_pres hR hI hq hl hH hx, hQ l adv _ hl hH hQl hx, _,
          by rw [lstep_compute_eq (u₀ := u₀) he (hH.1 i) hph]; simp [compS]; rfl⟩
    obtain ⟨t₂, ht₂, h₂⟩ := exit_compute hR hI i
      (M := fun l => HH q l ∧ Q l ∧ PendH q i l)
      (L := fun l => HHExit q l ∨ (HH q l ∧ Q l ∧ ∃ y, l.ph i = .moving y)) hP
      (fun l h => h.1.1 i) hT ⟨h₁, hq₁, hp⟩
    rcases h₂ with hx | ⟨hH, hQ₂, hmv⟩
    · exact ⟨t₂, ht₂, Or.inl hx⟩
    · obtain ⟨t, ht, h⟩ := harr t₂ hH hQ₂ hmv
      exact ⟨t, by omega, h⟩
  · exact harr t₁ h₁ hq₁ ⟨_, hmv.2.1⟩
  · exact ⟨t₁, le_rfl, Or.inr ⟨h₁, hq₁, ha.1⟩⟩

end HHReach


section HHReach2

variable {r : Run} {u₀ e : P} (hR : RunOk r u₀ e) (hI : ∀ t, LInv (lst r u₀ e t))
  {q : Fin 2 → ℝ} (hq : QOk q)
include hR hI hq

theorem hh_reach {t₀ : ℕ} (h : HH q (lst r u₀ e t₀)) : ∃ t ≥ t₀, HHExit q (lst r u₀ e t) := by
  have he := hR.he
  obtain ⟨t1, ht1, h1⟩ := hh_robot_at hR hI hq 0 (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) h trivial
  rcases h1 with hx | ⟨hH1, -, hm0⟩
  · exact ⟨t1, ht1, hx⟩
  obtain ⟨t2, ht2, h2⟩ := hh_robot_at hR hI hq 1 (fun l => l.pos 0 = mid q)
    (fun l adv ev hl hH hm hn => by
      have := hh_pos_step hR hI hq (adv := adv) (ev := ev) hH 0
      rw [hm, Set.uIcc_self] at this; exact this) hH1 hm0
  rcases h2 with hx | ⟨hH2, hm0', hm1⟩
  · exact ⟨t2, by omega, hx⟩
  have hboth : ∀ i, (lst r u₀ e t2).pos i = mid q := by
    intro i; rcases fin_two' i with rfl | rfl
    · exact hm0'
    · exact hm1
  by_cases hc : ∀ i, ¬ CnM q i (lst r u₀ e t2)
  · exact ⟨t2, by omega, Or.inl ⟨_, hh_G hq (hI t2) hH2 hboth hc⟩⟩
  push_neg at hc
  obtain ⟨i, hci⟩ := hc
  -- the robot with a stale snapshot of `Come` away from the midpoint leaves: X or Y
  have hstay : ∀ l adv ev, LInv l → HH q l → (∀ k, l.pos k = mid q) →
      ¬ HHExit q (lstep u₀ e l adv ev) → ∀ k, (lstep u₀ e l adv ev).pos k = mid q := by
    intro l adv ev hl hH hm hn k
    have := hh_pos_step hR hI hq (adv := adv) (ev := ev) hH k
    rw [hm k, Set.uIcc_self] at this; exact this
  have hT : ∀ l adv τ cf, LInv l → (HH q l ∧ (∀ k, l.pos k = mid q) ∧ CnM q i l) →
      l.ph i = .looked τ cf → HHExit q (lstep u₀ e l adv (.compute i)) := by
    intro l adv τ cf hl ⟨hH, hm, τ', cf', hf, hC, hz⟩ hph
    rw [hph] at hf; simp only [LPh.looked.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
    by_contra hx
    have hH' := hh_pres hR hI hq hl hH hx
    have hseg : inSeg q (other i) (cf (other i)).1 := by
      obtain ⟨-, -, hA⟩ := hh_at_m hq hH (hm i)
      rcases hA with h' | h' | ⟨τ'', cf'', h', ⟨hR', -⟩ | ⟨-, hs, -⟩⟩ <;> rw [hph] at h'
      · cases h'
      · cases h'
      · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; rw [hC] at hR'
        exact absurd hR' (by decide)
      · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact hs
    have hci' : (cf i).1 = mid q := by rw [hl i τ cf hph, hm i]
    obtain ⟨-, hdest, -⟩ := C_compute_pos τ hC (by rw [hci']; exact hz)
    have hmv : (lstep u₀ e l adv (.compute i)).ph i = .moving (cf (other i)).1 := by
      rw [lstep_compute_eq (u₀ := u₀) he (hH.1 i) hph]
      simp only [compS, Function.update_self, LPh.moving.injEq]
      rw [hdest]; apply stop1_exact
      rw [hci']; exact seg_close hq hseg (mid_seg _)
    exact hz (hh_target hH' hmv)
  have hP : Pres u₀ e (fun l => HH q l ∧ (∀ k, l.pos k = mid q) ∧ CnM q i l) (HHExit q) := by
    intro l adv ev hl ⟨hH, hm, hcn⟩ hn
    refine ⟨hh_pres hR hI hq hl hH hn, hstay l adv ev hl hH hm hn, ?_⟩
    obtain ⟨τ, cf, hph, hC, hz⟩ := hcn
    by_cases htr : GTrans l ev i
    · rcases htr with ⟨-, h2⟩ | ⟨rfl, -⟩ | ⟨-, y, h2⟩
      · rw [hph] at h2; cases h2
      · exact absurd (hT l adv τ cf hl ⟨hH, hm, τ, cf, hph, hC, hz⟩ hph) hn
      · rw [hph] at h2; cases h2
    · exact ⟨τ, cf, by rw [ph_stable (u₀ := u₀) he l adv ev i htr, hph], hC, hz⟩
  obtain ⟨t3, ht3, h3⟩ := exit_compute hR hI i
    (M := fun l => HH q l ∧ (∀ k, l.pos k = mid q) ∧ CnM q i l) (L := HHExit q) hP
    (fun l h => h.1.1 i) hT ⟨hH2, hboth, hci⟩
  exact ⟨t3, by omega, h3⟩

end HHReach2

/-! ## Band ends in the *Come* phase -/

/-- The *Come* phase has begun, with the band positions `q`. -/
def CE (l : LS) : Prop := ∃ q, QOk q ∧ (HH q l ∨ ∃ B, X q B l)

section BandReach

variable {r : Run} {u₀ e : P} (hR : RunOk r u₀ e) (hI : ∀ t, LInv (lst r u₀ e t))
include hR hI

theorem band_pres {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} (hl : LInv l) (hB : Band l)
    (hn : ¬ CE (lstep u₀ e l adv ev)) : Band (lstep u₀ e l adv ev) := by
  rcases band_step hR.he (adv := adv) (ev := ev) hl hB with h | ⟨j, τ, cf, rfl, hnj, hj, hRs⟩
  · exact h
  · exfalso; apply hn
    rw [lstep_compute_eq (u₀ := u₀) hR.he hnj hj]
    obtain ⟨hq, h⟩ := band_exit hl hB hj hRs
    rcases h with h | h
    · exact ⟨_, hq, Or.inl h⟩
    · exact ⟨_, hq, Or.inr ⟨j, h⟩⟩

theorem band_cexit {l : LS} {adv : PlaneAdv 2} {j : Fin 2} {τ : ℝ} {cf : LCF} (hl : LInv l)
    (hB : Band l) (hj : l.ph j = .looked τ cf) (hRs : (cf (other j)).2 = cR) :
    CE (lstep u₀ e l adv (.compute j)) := by
  rw [lstep_compute_eq (u₀ := u₀) hR.he (hB.1 j) hj]
  obtain ⟨hq, h⟩ := band_exit hl hB hj hRs
  rcases h with h | h
  · exact ⟨_, hq, Or.inl h⟩
  · exact ⟨_, hq, Or.inr ⟨j, h⟩⟩

/-- A band snapshot of robot `i`: `Start` in the band, or `Ready`. -/
def FB (i : Fin 2) (l : LS) : Prop :=
  ∃ τ cf, l.ph i = .looked τ cf ∧ (((cf (other i)).2 = cS ∧ 1 < sds cf i ∧ sds cf i ≤ 2) ∨
    (cf (other i)).2 = cR)

theorem col_keep (he : ‖e‖ = 1) {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} {i : Fin 2} :
    (lstep u₀ e l adv ev).col i = l.col i ∨ (∃ τ cf, ev = .compute i ∧ l.ph i = .looked τ cf) := by
  clear hR hI
  by_cases htr : GTrans l ev i
  · rcases htr with ⟨rfl, h2⟩ | ⟨h1, τ, cf, h2⟩ | ⟨rfl, y, h2⟩
    · left; exact col_unchanged he (fun τ cf h => by rw [h2] at h; cases h)
    · exact Or.inr ⟨τ, cf, h1, h2⟩
    · left; exact col_unchanged he (fun τ cf h => by rw [h2] at h; cases h)
  · exact Or.inl (col_stable he htr)

theorem band_reach {t₀ : ℕ} (h : Band (lst r u₀ e t₀)) : ∃ t ≥ t₀, CE (lst r u₀ e t) := by
  have he := hR.he
  -- a snapshot is kept until the robot's *Compute*
  have keep : ∀ (i : Fin 2) (S : LCF → Prop) (L : LS → Prop),
      (∀ l adv τ cf, LInv l → Band l → l.ph i = .looked τ cf → S cf →
        CE (lstep u₀ e l adv (.compute i)) ∨ L (lstep u₀ e l adv (.compute i))) →
      Pres u₀ e (fun l => Band l ∧ ∃ τ cf, l.ph i = .looked τ cf ∧ S cf) (fun l => CE l ∨ L l) := by
    intro i S L hT l adv ev hl ⟨hB, τ, cf, hph, hS⟩ hn
    refine ⟨band_pres hR hI hl hB (fun h => hn (Or.inl h)), ?_⟩
    by_cases htr : GTrans l ev i
    · rcases htr with ⟨-, h2⟩ | ⟨rfl, -⟩ | ⟨-, y, h2⟩
      · rw [hph] at h2; cases h2
      · exact absurd (hT l adv τ cf hl hB hph hS) hn
      · rw [hph] at h2; cases h2
    · exact ⟨τ, cf, by rw [ph_stable (u₀ := u₀) he l adv ev i htr, hph], hS⟩
  -- Stage 1: a fresh look of robot 0
  obtain ⟨t1, ht1, h1⟩ := exit_look hR hI 0 (M := Band)
    (L := fun l => CE l ∨ (Band l ∧ FB 0 l))
    (fun l adv ev hl hB hn => band_pres hR hI hl hB (fun h => hn (Or.inl h)))
    (fun l h => h.1 0)
    (fun l adv hl hB hid => by
      right
      rw [lstep_look_eq (u₀ := u₀) he (hB.1 0) hid]
      refine ⟨band_look _ hB hid, adv.travel 0, lcur l, by simp [lookS], ?_⟩
      rcases hB.2.1 (other 0) with hc | hc
      · exact Or.inl ⟨by simpa [lcur] using hc, by rw [sds_cur]; exact hB.2.2.1,
          by rw [sds_cur]; exact hB.2.2.2.1⟩
      · exact Or.inr (by simpa [lcur] using hc))
    h
  rcases h1 with hc | ⟨hB1, hf1⟩
  · exact ⟨t1, ht1, hc⟩
  -- Stage 2: its *Compute*: `Ready`, or the first `Come`
  have hT2 : ∀ l adv τ cf, LInv l → Band l → l.ph 0 = .looked τ cf →
      (((cf (other 0)).2 = cS ∧ 1 < sds cf 0 ∧ sds cf 0 ≤ 2) ∨ (cf (other 0)).2 = cR) →
      CE (lstep u₀ e l adv (.compute 0)) ∨
        (Band (lstep u₀ e l adv (.compute 0)) ∧ (lstep u₀ e l adv (.compute 0)).col 0 = cR) := by
    intro l adv τ cf hl hB hph hS
    rcases hS with hS | hRs
    · right
      rw [lstep_compute_eq (u₀ := u₀) he (hB.1 0) hph]
      refine ⟨band_compute_S hl hB hph hS.1, ?_⟩
      have := (compute_S_eff hl hph ⟨hS.1, by linarith [hS.2.1]⟩).2.2.2.1
      rw [this, scol_band hS.2.1 hS.2.2]
    · exact Or.inl (band_cexit hR hI hl hB hph hRs)
  obtain ⟨t2, ht2, h2⟩ := exit_compute hR hI 0
    (M := fun l => Band l ∧ FB 0 l)
    (L := fun l => CE l ∨ (Band l ∧ l.col 0 = cR))
    (keep 0 _ _ hT2) (fun l h => h.1.1 0)
    (fun l adv τ cf hl ⟨hB, τ', cf', hph', hS⟩ hph => by
      rw [hph] at hph'; simp only [LPh.looked.injEq] at hph'; obtain ⟨rfl, rfl⟩ := hph'
      exact hT2 l adv τ cf hl hB hph hS)
    ⟨hB1, hf1⟩
  rcases h2 with hc | ⟨hB2, hc2⟩
  · exact ⟨t2, by omega, hc⟩
  -- Stage 3: robot 1 looks and sees `Ready`
  have hP3 : Pres u₀ e (fun l => Band l ∧ l.col 0 = cR)
      (fun l => CE l ∨ (Band l ∧ ∃ τ cf, l.ph 1 = .looked τ cf ∧ (cf (other 1)).2 = cR)) := by
    intro l adv ev hl ⟨hB, hc0⟩ hn
    have hB' := band_pres hR hI hl hB (fun h => hn (Or.inl h))
    refine ⟨hB', ?_⟩
    rcases col_keep hR hI he (u₀ := u₀) (adv := adv) (ev := ev) (i := 0) with h' | ⟨τ, cf, rfl, hph⟩
    · rw [h', hc0]
    · rcases col_cases (cf (other 0)).2 with hS | hRs | hC
      · have hsds : 0 < sds cf 0 := by
          rcases hB.2.2.2.2.2.2.1 0 with h'' | ⟨y, h'', -⟩ | ⟨τ', cf', h'', ⟨-, hd⟩ | ⟨hR', -⟩⟩ <;>
            rw [hph] at h''
          · cases h''
          · cases h''
          · simp only [LPh.looked.injEq] at h''; obtain ⟨rfl, rfl⟩ := h''; exact hd
          · simp only [LPh.looked.injEq] at h''; obtain ⟨rfl, rfl⟩ := h''; rw [hS] at hR'
            exact absurd hR' (by decide)
        have hband : 1 < sds cf 0 ∧ sds cf 0 ≤ 2 := by
          by_contra hne; exact hB.2.2.2.2.2.2.2.2 0 hc0 (Or.inr ⟨τ, cf, hph, hS, hne⟩)
        rw [lstep_compute_eq (u₀ := u₀) he (hB.1 0) hph]
        have := (compute_S_eff hl hph ⟨hS, hsds⟩).2.2.2.1
        rw [this, scol_band hband.1 hband.2]
      · exact absurd (Or.inl (band_cexit hR hI hl hB hph hRs)) hn
      · exfalso
        rcases hB.2.2.2.2.2.2.1 0 with h'' | ⟨y, h'', -⟩ | ⟨τ', cf', h'', ⟨hS', -⟩ | ⟨hR', -⟩⟩ <;>
          rw [hph] at h''
        · cases h''
        · cases h''
        · simp only [LPh.looked.injEq] at h''; obtain ⟨rfl, rfl⟩ := h''; rw [hC] at hS'
          exact absurd hS' (by decide)
        · simp only [LPh.looked.injEq] at h''; obtain ⟨rfl, rfl⟩ := h''; rw [hC] at hR'
          exact absurd hR' (by decide)
  obtain ⟨t3, ht3, h3⟩ := exit_look hR hI 1 (M := fun l => Band l ∧ l.col 0 = cR)
    (L := fun l => CE l ∨ (Band l ∧ ∃ τ cf, l.ph 1 = .looked τ cf ∧ (cf (other 1)).2 = cR))
    hP3 (fun l h => h.1.1 1)
    (fun l adv hl ⟨hB, hc0⟩ hid => by
      right
      rw [lstep_look_eq (u₀ := u₀) he (hB.1 1) hid]
      exact ⟨band_look _ hB hid, adv.travel 1, lcur l, by simp [lookS], by simp [lcur, hc0]⟩)
    ⟨hB2, hc2⟩
  rcases h3 with hc | ⟨hB3, hf3⟩
  · exact ⟨t3, by omega, hc⟩
  -- Stage 4: robot 1 computes on its snapshot of `Ready`: the first `Come`
  obtain ⟨t4, ht4, h4⟩ := exit_compute hR hI 1
    (M := fun l => Band l ∧ ∃ τ cf, l.ph 1 = .looked τ cf ∧ (cf (other 1)).2 = cR)
    (L := fun l => CE l ∨ False)
    (keep 1 (fun cf => (cf (other 1)).2 = cR) (fun _ => False)
      (fun l adv τ cf hl hB hph hRs => Or.inl (band_cexit hR hI hl hB hph hRs)))
    (fun l h => h.1.1 1)
    (fun l adv τ cf hl ⟨hB, τ', cf', hph', hRs⟩ hph => by
      rw [hph] at hph'; simp only [LPh.looked.injEq] at hph'; obtain ⟨rfl, rfl⟩ := hph'
      exact Or.inl (band_cexit hR hI hl hB hph hRs))
    ⟨hB3, hf3⟩
  rcases h4 with hc | hf
  · exact ⟨t4, by omega, hc⟩
  · exact hf.elim

end BandReach


/-! ## PIn and PAway end in Band -/

section PReach

variable {r : Run} {u₀ e : P} (hR : RunOk r u₀ e) (hI : ∀ t, LInv (lst r u₀ e t))
include hR hI

theorem pin_iter : ∀ (n : ℕ) (t₁ : ℕ) (c : ℝ), PIn (lst r u₀ e t₁) → Fv (lst r u₀ e t₁) ≤ c →
    ∃ t ≥ t₁, Band (lst r u₀ e t) ∨ (PIn (lst r u₀ e t) ∧ Fv (lst r u₀ e t) ≤ c - n / 2) := by
  have he := hR.he
  intro n
  induction n with
  | zero => intro t₁ c h hc; exact ⟨t₁, le_rfl, Or.inr ⟨h, by simpa using hc⟩⟩
  | succ n ih =>
    intro t₁ c h hc
    obtain ⟨t', ht', h'⟩ := ih t₁ c h hc
    rcases h' with hb | ⟨hP, hF⟩
    · exact ⟨t', ht', Or.inl hb⟩
    obtain ⟨t, ht, hL⟩ := exit_look hR hI 0
      (M := fun l => PIn l ∧ Fv l ≤ c - n / 2)
      (L := fun l => Band l ∨ (PIn l ∧ Fv l ≤ c - ((n + 1 : ℕ) : ℝ) / 2))
      (fun l adv ev hl ⟨hP, hF⟩ hn => by
        rcases pin_step he (adv := adv) (ev := ev) hl hP with ⟨h1, h2⟩ | h1
        · exact ⟨h1, le_trans h2 hF⟩
        · exact absurd (Or.inl h1) hn)
      (fun l h => h.1.1 0)
      (fun l adv hl ⟨hP, hF⟩ hid => by
        rw [lstep_look_eq (u₀ := u₀) he (hP.1 0) hid]
        rcases pin_look (adv.travel 0) hP hid with ⟨h1, h2⟩ | h1
        · right; refine ⟨h1, ?_⟩; rw [h2]; push_cast; linarith
        · exact Or.inl h1)
      ⟨hP, hF⟩
    exact ⟨t, by omega, hL⟩

theorem pin_reach {t₀ : ℕ} (h : PIn (lst r u₀ e t₀)) : ∃ t ≥ t₀, Band (lst r u₀ e t) := by
  set c := Fv (lst r u₀ e t₀)
  obtain ⟨t, ht, hL⟩ := pin_iter hR hI (Nat.ceil (2 * c)) t₀ c h le_rfl
  rcases hL with hb | ⟨hP, hF⟩
  · exact ⟨t, ht, hb⟩
  · exfalso
    have h1 : 2 * c ≤ (Nat.ceil (2 * c) : ℝ) := Nat.le_ceil _
    linarith [hP.2.2.2.1]

theorem paw_iter : ∀ (n : ℕ) (t₁ : ℕ) (c : ℝ), PAway (lst r u₀ e t₁) → c ≤ Fv (lst r u₀ e t₁) →
    ∃ t ≥ t₁, Band (lst r u₀ e t) ∨ (PAway (lst r u₀ e t) ∧ c + n / 2 ≤ Fv (lst r u₀ e t)) := by
  have he := hR.he
  intro n
  induction n with
  | zero => intro t₁ c h hc; exact ⟨t₁, le_rfl, Or.inr ⟨h, by simpa using hc⟩⟩
  | succ n ih =>
    intro t₁ c h hc
    obtain ⟨t', ht', h'⟩ := ih t₁ c h hc
    rcases h' with hb | ⟨hP, hF⟩
    · exact ⟨t', ht', Or.inl hb⟩
    obtain ⟨t, ht, hL⟩ := exit_look hR hI 0
      (M := fun l => PAway l ∧ c + n / 2 ≤ Fv l)
      (L := fun l => Band l ∨ (PAway l ∧ c + ((n + 1 : ℕ) : ℝ) / 2 ≤ Fv l))
      (fun l adv ev hl ⟨hP, hF⟩ hn => by
        rcases paw_step he (adv := adv) (ev := ev) hl hP with ⟨h1, h2⟩ | h1
        · exact ⟨h1, le_trans hF h2⟩
        · exact absurd (Or.inl h1) hn)
      (fun l h => h.1.1 0)
      (fun l adv hl ⟨hP, hF⟩ hid => by
        rw [lstep_look_eq (u₀ := u₀) he (hP.1 0) hid]
        rcases paw_look (adv.travel 0) hP hid with ⟨h1, h2⟩ | h1
        · right; refine ⟨h1, ?_⟩; rw [h2]; push_cast; linarith
        · exact Or.inl h1)
      ⟨hP, hF⟩
    exact ⟨t, by omega, hL⟩

theorem Fv_pos_PAway {l : LS} (h : PAway l) : 0 < Fv l := by
  have h0 := rp_PAw (h.2.2.2.2 0)
  have h1 := rp_PAw (h.2.2.2.2 1)
  unfold Fv; linarith [h.2.2.1, h0.1, h1.1]

theorem paw_reach {t₀ : ℕ} (h : PAway (lst r u₀ e t₀)) : ∃ t ≥ t₀, Band (lst r u₀ e t) := by
  set c := Fv (lst r u₀ e t₀)
  have hc0 : 0 < c := Fv_pos_PAway hR hI h
  obtain ⟨t, ht, hL⟩ := paw_iter hR hI 4 t₀ c h le_rfl
  rcases hL with hb | ⟨hP, hF⟩
  · exact ⟨t, ht, hb⟩
  · exfalso
    push_cast at hF
    linarith [hP.2.2.2.1]

/-! ## Every run on the line gathers -/

theorem ce_reach {t₀ : ℕ} (h : CE (lst r u₀ e t₀)) : ReachG r u₀ e t₀ := by
  obtain ⟨q, hq, h | ⟨B, h⟩⟩ := h
  · obtain ⟨t, ht, hx⟩ := hh_reach hR hI hq h
    rcases hx with ⟨p, hp⟩ | ⟨a, ha⟩ | ⟨B, hX⟩
    · exact ⟨t, ht, p, hp⟩
    · exact reachG_of ht (y_reach hR hI hq ha)
    · obtain ⟨t', ht', hx'⟩ := x_reach hR hI hq hX
      rcases hx' with ⟨p, hp⟩ | ⟨a, ha⟩
      · exact ⟨t', by omega, p, hp⟩
      · exact reachG_of (le_trans ht ht') (y_reach hR hI hq ha)
  · obtain ⟨t', ht', hx'⟩ := x_reach hR hI hq h
    rcases hx' with ⟨p, hp⟩ | ⟨a, ha⟩
    · exact ⟨t', ht', p, hp⟩
    · exact reachG_of ht' (y_reach hR hI hq ha)

theorem reach_from_start (h0 : PIn (lst r u₀ e 0) ∨ PAway (lst r u₀ e 0) ∨ GAny (lst r u₀ e 0)) :
    ReachG r u₀ e 0 := by
  rcases h0 with h | h | ⟨p, hp⟩
  · obtain ⟨t, -, hb⟩ := pin_reach hR hI h
    obtain ⟨t', ht', hc⟩ := band_reach hR hI hb
    exact reachG_of (Nat.zero_le _) (ce_reach hR hI hc)
  · obtain ⟨t, -, hb⟩ := paw_reach hR hI h
    obtain ⟨t', ht', hc⟩ := band_reach hR hI hb
    exact reachG_of (Nat.zero_le _) (ce_reach hR hI hc)
  · exact ⟨0, le_rfl, p, hp⟩

/-- **Every run on the line gathers**: both robots are at one point from some time on. -/
theorem gathers_line (h0 : PIn (lst r u₀ e 0) ∨ PAway (lst r u₀ e 0) ∨ GAny (lst r u₀ e 0)) :
    ∃ p T, ∀ t ≥ T, ∀ i, r.pos t i = Lp u₀ e p := by
  obtain ⟨T, -, p, hG⟩ := reach_from_start hR hI h0
  refine ⟨p, T, fun t ht i => ?_⟩
  rw [pos_eq, (onLine_gst hR t).1 i]
  congr 1
  exact (g_forever hR hI hG t ht i).1

end PReach


end MobilityMatters.Survey.Gathering.FcomAlg5
