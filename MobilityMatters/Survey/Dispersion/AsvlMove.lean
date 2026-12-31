module

public import MobilityMatters.Survey.Dispersion.AsvlRoute

@[expose] public section

/-!
# Asvl: phases of the minimal virtual level (paper Lemma 7, frame) — 12 Nov 2026

`Good X t`: every non-settled agent that is not alone on its node shares its node with an agent
of level `≥ X` (virtual level `≥ X`).  `Good` is persistent (`good_step`), `Good 0` always holds,
and `Good X` with `2^X > k` means the agents are dispersed (`good_disp`), since every level is at
most `log₂ k` (`two_pow_lv_le`).  So a bound `Δ` on one phase (`Good i t → Good (i+1) (t + Δ)`)
gives dispersion by `(⌊log₂ k⌋ + 1) Δ` (`disp_of_phase`).
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound

namespace ARun

variable {n D k : ℕ} (R : ARun n D k)

/-- `a` is alone on its node. -/
def Alone (t : ℕ) (a : Fin k) : Prop := ∀ b, R.pos t b = R.pos t a → b = a

/-- Virtual level at least `X`. -/
def VLge (X t : ℕ) (a : Fin k) : Prop := ∃ b, R.pos t b = R.pos t a ∧ X ≤ (R.rc t b).lv

/-- **Phase predicate**: every non-settled agent not alone has virtual level `≥ X`. -/
def Good (X t : ℕ) : Prop := ∀ a, ¬ R.IsSet t a → R.Alone t a ∨ R.VLge X t a

variable {R}

/-- An agent alone on its node and not settled is a leader (C2: a zombie is covered by another
agent). -/
theorem alone_leader (hn : 2 ≤ n) {t : ℕ} {a : Fin k} (hS : ¬ R.IsSet t a)
    (hA : R.Alone t a) : (R.rc t a).mode = .L := by
  cases hm : (R.rc t a).mode with
  | L => rfl
  | S => exact absurd hm hS
  | Z =>
    obtain ⟨b, hbp, hbZ, -⟩ := (R.core_all hn t).c2 a hm
    have := hA b hbp
    subst this
    exact absurd hm hbZ

/-- **A waiting leader stays**: it does not move and stays a leader of the same level. -/
theorem alone_stays (hn : 2 ≤ n) {t : ℕ} {a : Fin k} (hS : ¬ R.IsSet t a)
    (hA : R.Alone t a) :
    R.pos (t + 1) a = R.pos t a ∧ (R.rc (t + 1) a).mode = .L ∧
      (R.rc (t + 1) a).lv = (R.rc t a).lv := by
  have hL := alone_leader hn hS hA
  have hmax : ∀ y, R.pos t y = R.pos t a → StrLe (R.sig t y) (R.sig t a) := by
    intro y hy; rw [hA y hy]; exact strLe_refl _
  obtain ⟨l, hl⟩ := R.amaxL_of_leader rfl hL hmax
  obtain ⟨A, hAp, rfl, -, -⟩ := R.amax_agent hl
  have hAa := hA A hAp
  subst hAa
  have hno : ∀ c, R.pos t c = R.pos t A → ¬ R.IsSet t c := fun c hc hcs => by
    rw [hA c hc] at hcs; exact hS hcs
  obtain ⟨f1, f2, -⟩ := R.amax_facts hl
  refine ⟨R.amax_stays hL hl hno, f1, ?_⟩
  rw [← R.sig_lv, f2]
  rcases newLv_cases (R.lab A, R.sig t A) (R.nodeE t (R.pos t A)) with h | ⟨-, z, hz, hz1, -⟩
  · rw [h, R.sig_lv]
  · obtain ⟨b, hb, rfl⟩ := R.mem_nodeE_sig.mp hz
    exact absurd (by rw [hA b hb]) hz1

/-- **`Good 0` always holds**: every agent has virtual level `≥ 0` (take the agent itself), so the
phase predicate is trivial at level `0`.  It is the base case of the induction in `disp_of_phase`. -/
theorem good_zero (t : ℕ) : R.Good 0 t := fun a _ => Or.inr ⟨a, rfl, Nat.zero_le _⟩

/-- **`Good` is persistent.** -/
theorem good_step (hn : 2 ≤ n) {X t : ℕ} (hG : R.Good X t) : R.Good X (t + 1) := by
  intro a ha1
  have ha0 : ¬ R.IsSet t a := R.notS_of_succ ha1
  have hC := R.core_all hn t
  rcases hG a ha0 with hA | hV
  · obtain ⟨hst, -, -⟩ := alone_stays hn ha0 hA
    by_cases hA1 : R.Alone (t + 1) a
    · exact Or.inl hA1
    · right
      unfold Alone at hA1; push_neg at hA1
      obtain ⟨b, hbp, hba⟩ := hA1
      have hb0 : ¬ R.IsSet t b := fun hbs => by
        have := (R.set_step hbs).2
        rw [hbp, hst] at this
        exact hba (hA b this.symm)
      have hbmoved : R.pos t b ≠ R.pos t a := fun h => hba (hA b h)
      rcases hG b hb0 with hbA | hbV
      · exact absurd (by rw [← (alone_stays hn hb0 hbA).1, hbp, hst]) hbmoved
      · obtain ⟨c, hcp, hcl⟩ := R.vl_mono hC hb0 hbV
        exact ⟨c, by rw [hcp, hbp], hcl⟩
  · exact Or.inr (R.vl_mono hC ha0 hV)

/-- **`Good` is monotone in time**: if `Good X` holds at round `t`, it holds at every round `s ≥ t`,
by induction on `s` with `good_step`.  Used in `disp_of_phase` to pass from the phase round
`(Nat.log 2 k + 1) * Δ` to every later round. -/
theorem good_mono (hn : 2 ≤ n) {X t : ℕ} (hG : R.Good X t) : ∀ s, t ≤ s → R.Good X s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact hG
  | succ s _ ih => exact good_step hn ih

/-- **`Good` beyond every level means dispersion.** -/
theorem good_disp {X t : ℕ} (hG : R.Good X t) (hX : k < 2 ^ X) :
    ∀ a b, a ≠ b → R.pos t a ≠ R.pos t b := by
  have hlow : ∀ a, ¬ R.VLge X t a := by
    rintro a ⟨c, -, hc⟩
    have h1 := R.two_pow_lv_le t c
    have h2 : 2 ^ X ≤ 2 ^ (R.rc t c).lv := Nat.pow_le_pow_right (by norm_num) hc
    omega
  intro a b hab hp
  by_cases ha : R.IsSet t a
  · by_cases hb : R.IsSet t b
    · exact hab (R.uniq t a b ha hb hp)
    · rcases hG b hb with hA | hV
      · exact hab (hA a hp)
      · exact hlow b hV
  · rcases hG a ha with hA | hV
    · exact hab (hA b hp.symm).symm
    · exact hlow a hV

/-- **Dispersion from a phase bound**: if every phase takes at most `Δ` rounds, the agents are
dispersed at every round from `(Nat.log 2 k + 1) Δ` on. -/
theorem disp_of_phase (hn : 2 ≤ n) {Δ : ℕ} (hph : ∀ i t, R.Good i t → R.Good (i + 1) (t + Δ)) :
    ∀ t, (Nat.log 2 k + 1) * Δ ≤ t → ∀ a b, a ≠ b → R.pos t a ≠ R.pos t b := by
  have hG : ∀ i, R.Good i (i * Δ) := by
    intro i
    induction i with
    | zero => exact good_zero _
    | succ i ih => rw [Nat.succ_mul]; exact hph i _ ih
  intro t ht
  apply good_disp (good_mono hn (hG (Nat.log 2 k + 1)) t ht)
  exact Nat.lt_pow_succ_log_self (by norm_num) k

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
