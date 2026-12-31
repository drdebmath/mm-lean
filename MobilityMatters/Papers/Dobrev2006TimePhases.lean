module

public import MobilityMatters.Papers.Dobrev2006TimeAgree

@[expose] public section

/-!
# The phases along the play (`proof/bhs-time-lower-bound.md`, §4)

The number of flips grows by at most one per step; the phase is determined by it; once the game
is over the schedule is fair; if the game is never over, the phase, then the decisions, are
eventually constant.
-/

namespace MobilityMatters.Papers.Dobrev2006TimeLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {M d : ℕ}

/-- A monotone bounded sequence of natural numbers is eventually constant. -/
lemma eventually_const (f : ℕ → ℕ) (hmono : Monotone f) (B : ℕ) (hB : ∀ t, f t ≤ B) :
    ∃ t₀, ∀ t, t₀ ≤ t → f t = f t₀ := by
  suffices ∀ n t, B - f t = n → ∃ t₀, ∀ t', t₀ ≤ t' → f t' = f t₀ from this _ 0 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht
    by_cases h : ∀ t', t ≤ t' → f t' = f t
    · exact ⟨t, h⟩
    · push Not at h
      obtain ⟨t', htt, hne⟩ := h
      have hlt : f t < f t' := lt_of_le_of_ne (hmono htt) (Ne.symm hne)
      have := hB t'
      exact ih (B - f t') (by omega) t' rfl

section Phases

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ) (hk : 0 < k)

/-- The phase after a step: unchanged, or flipped (when `d - 1` agents are blocked on links to
the open hub after the step, during the game). -/
lemma vstep_ph (t : ℕ) (st : VSt S W M d k) :
    (vstep hcF P F hk t st).ph = st.ph ∨
      ((vstep hcF P F hk t st).ph = st.ph.flip ∧ ¬ Ended F st.ph ∧
        d - 1 ≤ openCount st.ph (departDec hcF P F st.ph st.dec st.cfg (ev F hk t st))
          (vstep hcF P F hk t st).cfg) := by
  unfold vstep
  simp only
  split_ifs with h1 h2
  · exact Or.inr ⟨rfl, h1.1, h1.2⟩
  · exact Or.inr ⟨rfl, h1.1, h1.2⟩
  · exact Or.inl rfl

/-- The number of flips. -/
def nflips (ph : Ph) : ℕ := ph.a + ph.c

lemma nflips_succ (t : ℕ) :
    nflips (vrun hcF P F hk t).ph ≤ nflips (vrun hcF P F hk (t + 1)).ph ∧
      nflips (vrun hcF P F hk (t + 1)).ph ≤ nflips (vrun hcF P F hk t).ph + 1 := by
  have e : (vrun hcF P F hk (t + 1)).ph = (vstep hcF P F hk t (vrun hcF P F hk t)).ph := rfl
  rcases vstep_ph hcF P F hk t (vrun hcF P F hk t) with h | ⟨h, -⟩ <;> rw [e, h]
  · omega
  · unfold nflips; rw [Ph.flip_sum]; omega

lemma nflips_mono : Monotone (fun t => nflips (vrun hcF P F hk t).ph) :=
  monotone_nat_of_le_succ fun t => (nflips_succ hcF P F hk t).1

/-- A phase of the play is determined by its number of flips. -/
lemma ph_eq_of_nflips {ph ph' : Ph} (h : ph.Shape) (h' : ph'.Shape) (he : nflips ph = nflips ph') :
    ph = ph' := by
  obtain ⟨a, c, l⟩ := ph
  obtain ⟨a', c', l'⟩ := ph'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  simp only [nflips] at he h1 h2 h1' h2'
  cases l <;> cases l' <;> simp_all <;> omega

/-- Once the game is over, it stays over. -/
lemma ended_succ (t : ℕ) (h : Ended F (vrun hcF P F hk t).ph) : Ended F (vrun hcF P F hk (t + 1)).ph := by
  have := (nflips_succ hcF P F hk t).1
  unfold Ended nflips at *; omega

lemma ended_mono {t t' : ℕ} (htt : t ≤ t') (h : Ended F (vrun hcF P F hk t).ph) :
    Ended F (vrun hcF P F hk t').ph := by
  have := nflips_mono hcF P F hk htt
  unfold Ended nflips at *; simp only at this; omega

/-- **Once the game is over the schedule is fair** (the agents in turn, all delivered). -/
lemma fair_of_ended (t₀ : ℕ) (h : Ended F (vrun hcF P F hk t₀).ph) : Fair (σF hcF P F hk) := by
  intro i t
  refine ⟨k * (t + t₀) + i.val, ?_, ?_⟩
  · have : t ≤ k * (t + t₀) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hk)
    omega
  · have hE : Ended F (vrun hcF P F hk (k * (t + t₀) + i.val)).ph := by
      apply ended_mono hcF P F hk _ h
      have : t₀ ≤ k * (t + t₀) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hk)
      omega
    have hmod : (k * (t + t₀) + i.val) % k = i.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    show ev F hk _ _ = (i, true)
    unfold ev
    refine Prod.ext (Fin.ext hmod) ?_
    simp only [decide_eq_true_eq]
    exact fun h' => h'.1 hE

end Phases

end MobilityMatters.Papers.Dobrev2006TimeLower
