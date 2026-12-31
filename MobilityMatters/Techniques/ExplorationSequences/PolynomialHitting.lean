module

public import MobilityMatters.Techniques.ExplorationSequences.PolynomialPotential

@[expose] public section

/-! Finite averaging for the polynomial universal schedule. -/

namespace MobilityMatters.Survey.CollisionFreeExploration.PolynomialHitting

open scoped BigOperators
open PolynomialPotential

/-- Probability that a uniformly random word of `t` colours, applied through the transition tables `step c`, keeps the state away from the target `a` at all times `0..t` when started at `x`. It is zero at `a` and otherwise the average of the `(t-1)`-step values over the successors `step c x`. -/
noncomputable def survival {V A : Type*} [DecidableEq V] [Fintype A]
    (step : A → V → V) (a : V) : ℕ → V → ℚ
  | 0, x => if x = a then 0 else 1
  | t + 1, x => if x = a then 0 else
      (∑ c, survival step a t (step c x)) / Fintype.card A

/-- The survival value is nonnegative, for every table family, target, time and start state. -/
theorem survival_nonneg {V A : Type*} [DecidableEq V] [Fintype A] [Nonempty A]
    (step : A → V → V) (a : V) (t : ℕ) (x : V) : 0 ≤ survival step a t x := by
  induction t generalizing x with
  | zero => simp [survival]; split_ifs <;> norm_num
  | succ t ih =>
    rw [survival]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun c _ => ih _) (Nat.cast_nonneg _)

/-- The survival value is at most one, for every table family, target, time and start state. -/
theorem survival_le_one {V A : Type*} [DecidableEq V] [Fintype A] [Nonempty A]
    (step : A → V → V) (a : V) (t : ℕ) (x : V) : survival step a t x ≤ 1 := by
  induction t generalizing x with
  | zero => simp [survival]; split_ifs <;> norm_num
  | succ t ih =>
    rw [survival]
    split_ifs
    · norm_num
    · apply (div_le_one (by exact_mod_cast Fintype.card_pos)).2
      calc
        (∑ c, survival step a t (step c x)) ≤ ∑ _ : A, (1 : ℚ) :=
          Finset.sum_le_sum fun c _ => ih _
        _ = Fintype.card A := by simp

/-- The survival value is monotone: allowing one more step never increases it. -/
theorem survival_step_le {V A : Type*} [DecidableEq V] [Fintype A] [Nonempty A]
    (step : A → V → V) (a : V) (t : ℕ) (x : V) :
    survival step a (t + 1) x ≤ survival step a t x := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x = a
    · simp [survival, hx]
    · simpa [survival, hx] using survival_le_one step a 1 x
  | succ t ih =>
    by_cases hx : x = a
    · simp [survival, hx]
    · simp only [survival, hx, ↓reduceIte]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun c _ => ih _

/-- The truncated potential: the sum of the survival values of `x` over times `0..t-1`. -/
noncomputable def truncatedPotential {V A : Type*} [DecidableEq V] [Fintype A]
    (step : A → V → V) (a : V) (t : ℕ) (x : V) : ℚ :=
  ∑ i ∈ Finset.range t, survival step a i x

/-- At the target `a` itself the survival value is zero at every time. -/
theorem survival_target {V A : Type*} [DecidableEq V] [Fintype A]
    (step : A → V → V) (a : V) (t : ℕ) : survival step a t a = 0 := by
  cases t <;> simp [survival]

/-- For `x ≠ a`, summing over colours `c` the drop of the truncated potential from `x` to `step c x` equals `|A|` times `1 - survival step a t x` (a discrete Laplacian identity). -/
theorem potential_laplacian {V A : Type*} [DecidableEq V] [Fintype A] [Nonempty A]
    (step : A → V → V) (a : V) (t : ℕ) (x : V) (hx : x ≠ a) :
    (∑ c, (truncatedPotential step a t x - truncatedPotential step a t (step c x))) =
      (Fintype.card A : ℚ) * (1 - survival step a t x) := by
  have hd : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
  induction t with
  | zero => simp [truncatedPotential, survival, hx]
  | succ t ih =>
    have hrec : (∑ c, survival step a t (step c x)) =
        (Fintype.card A : ℚ) * survival step a (t + 1) x := by
      rw [survival, ite_eq_right hx]
      field_simp
    simp only [truncatedPotential, Finset.sum_range_succ] at ih ⊢
    simp_rw [show ∀ c, (∑ i ∈ Finset.range t, survival step a i x) + survival step a t x -
          ((∑ i ∈ Finset.range t, survival step a i (step c x)) + survival step a t (step c x)) =
          ((∑ i ∈ Finset.range t, survival step a i x) -
            (∑ i ∈ Finset.range t, survival step a i (step c x))) +
          (survival step a t x - survival step a t (step c x)) from fun _ => by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] at ⊢
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ih ⊢
    linarith

/-- The recursive finite average is at most one half after sufficiently many steps. -/
theorem survival_le_half {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Nonempty A]
    (step : A → V → V) (hstep : ∀ c, Function.Involutive (step c))
    (a x : V) (hx : stepReach step a x) (t : ℕ) (ht : 0 < t)
    (hsize : 2 * (Fintype.card A : ℚ) * (Fintype.card V - 1 : ℕ) ^ 2 ≤ t) :
    2 * survival step a t x ≤ 1 := by
  let f := truncatedPotential step a t
  have hfn : ∀ y, 0 ≤ f y := by
    intro y
    exact Finset.sum_nonneg fun i _ => survival_nonneg step a i y
  have hfa : f a = 0 := by simp [f, truncatedPotential, survival_target]
  have hlap : ∀ y, stepReach step a y → y ≠ a →
      (∑ c, (f y - f (step c y))) ≤ (Fintype.card A : ℚ) := by
    intro y _ hy
    rw [potential_laplacian step a t y hy]
    have hq := survival_nonneg step a t y
    have hd : 0 ≤ (Fintype.card A : ℚ) := Nat.cast_nonneg _
    nlinarith
  have hp := potential_le step hstep f a (Fintype.card A : ℚ) (Nat.cast_nonneg _) hfn hfa hlap x hx
  have hm : (t : ℚ) * survival step a t x ≤ f x := by
    have hmono : Antitone (fun i => survival step a i x) :=
      antitone_nat_of_succ_le (fun i => survival_step_le step a i x)
    have hs := Finset.sum_le_sum (s := Finset.range t)
      (f := fun _ => survival step a t x) (g := fun i => survival step a i x)
      (fun i hi => hmono (Nat.le_of_lt (Finset.mem_range.mp hi)))
    simpa [f, truncatedPotential, nsmul_eq_mul] using hs
  have hpos : 0 < (t : ℚ) := by exact_mod_cast ht
  have hq := survival_nonneg step a t x
  nlinarith

/-- A word avoids the target at every time, including time zero. -/
def avoids {V A : Type*} (step : A → V → V) (a : V) :
    (t : ℕ) → (Fin t → A) → V → Prop
  | 0, _, x => x ≠ a
  | t + 1, w, x => x ≠ a ∧ avoids step a t (Fin.tail w) (step (w 0) x)

/-- The finite set of words of length `t` over the colours that avoid the target `a` at every time (including time zero) when started at `x`. -/
noncomputable def badWords {V A : Type*} [Fintype A]
    (step : A → V → V) (a x : V) (t : ℕ) : Finset (Fin t → A) := by
  classical
  exact Finset.univ.filter (fun w => avoids step a t w x)

/-- For `x ≠ a`, the number of avoiding words of length `t+1` from `x` is the sum over the first colour `c` of the number of avoiding words of length `t` from `step c x`. -/
theorem badWords_card_succ {V A : Type*} [Fintype A]
    (step : A → V → V) (a x : V) (hx : x ≠ a) (t : ℕ) :
    (badWords step a x (t + 1)).card = ∑ c, (badWords step a (step c x) t).card := by
  classical
  let e : {w : Fin (t + 1) → A // avoids step a (t + 1) w x} ≃
      Σ c : A, {w : Fin t → A // avoids step a t w (step c x)} := {
    toFun := fun w => ⟨w.1 0, ⟨Fin.tail w.1, w.2.2⟩⟩
    invFun := fun w => ⟨Fin.cons w.1 w.2.1, by simpa [avoids, hx] using w.2.2⟩
    left_inv := fun w => by apply Subtype.ext; exact Fin.cons_self_tail w.1
    right_inv := fun w => by
      cases w with
      | mk c w =>
        apply Sigma.ext (by simp)
        apply heq_of_eq
        apply Subtype.ext
        simp }
  have hc := Fintype.card_congr e
  simpa [badWords, ← Fintype.card_subtype] using hc

/-- The only word of length zero avoids the target exactly when `x ≠ a`, so the count is `0` if `x = a` and `1` otherwise. -/
theorem badWords_card_zero {V A : Type*} [DecidableEq V] [Fintype A]
    (step : A → V → V) (a x : V) :
    (badWords step a x 0).card = if x = a then 0 else 1 := by
  classical
  by_cases h : x = a
  · simp [badWords, avoids, h]
  · simp [badWords, avoids, h]

/-- Started at the target itself, no word of any length avoids it: the count is zero. -/
theorem badWords_card_target {V A : Type*} [Fintype A]
    (step : A → V → V) (a : V) (t : ℕ) : (badWords step a a t).card = 0 := by
  classical
  cases t <;> simp [badWords, avoids]

/-- The recursive survival value equals the proportion of avoiding words: `|badWords| / |A|^t`. -/
theorem survival_eq_badWords {V A : Type*} [DecidableEq V] [Fintype A] [Nonempty A]
    (step : A → V → V) (a : V) (t : ℕ) (x : V) :
    survival step a t x = (badWords step a x t).card / (Fintype.card A : ℚ) ^ t := by
  classical
  have hd : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
  induction t generalizing x with
  | zero => simp [survival, badWords_card_zero]
  | succ t ih =>
    by_cases hx : x = a
    · subst x
      simp [survival_target, badWords_card_target]
    · rw [survival, ite_eq_right hx, badWords_card_succ step a x hx]
      simp only [Nat.cast_sum]
      simp_rw [ih]
      rw [← Finset.sum_div]
      rw [pow_succ]
      field_simp

/-- A single long block is avoided by at most half of the words. -/
theorem one_block_bad_le_half {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] (step : A → V → V)
    (hstep : ∀ c, Function.Involutive (step c)) (a x : V)
    (hx : stepReach step a x) (t : ℕ) (ht : 0 < t)
    (hsize : 2 * (Fintype.card A : ℚ) * (Fintype.card V - 1 : ℕ) ^ 2 ≤ t) :
    2 * (badWords step a x t).card ≤ Fintype.card A ^ t := by
  have hh := survival_le_half step hstep a x hx t ht hsize
  rw [survival_eq_badWords] at hh
  have hd : 0 < (Fintype.card A : ℚ) ^ t := pow_pos (by exact_mod_cast Fintype.card_pos) _
  have h : (2 : ℚ) * (badWords step a x t).card ≤ (Fintype.card A : ℚ) ^ t := by
    rw [← mul_div_assoc, div_le_one hd] at hh
    exact hh
  exact_mod_cast h

/-- Apply a uniform suffix bound after any surviving prefix. -/
theorem survival_add_le {V A : Type*} [DecidableEq V] [Fintype A] [Nonempty A]
    (step : A → V → V) (a : V) (s t : ℕ) (K : ℚ)
    (hK : ∀ y, stepReach step a y → survival step a s y ≤ K)
    (x : V) (hx : stepReach step a x) :
    survival step a (t + s) x ≤ K * survival step a t x := by
  induction t generalizing x with
  | zero =>
    by_cases he : x = a
    · subst x; simp [survival_target, survival]
    · simpa [survival, he] using hK x hx
  | succ t ih =>
    by_cases he : x = a
    · subst x; simp [survival_target]
    · have hsum : (∑ c, survival step a (t + s) (step c x)) ≤
          ∑ c, K * survival step a t (step c x) := by
        apply Finset.sum_le_sum
        intro c _
        exact ih _ (hx.tail ⟨c, rfl⟩)
      have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Fintype.card A) :
        (0 : ℚ) ≤ Fintype.card A)
      have hform : t + 1 + s = (t + s) + 1 := by omega
      rw [hform, survival, ite_eq_right he, survival, ite_eq_right he]
      rw [← Finset.mul_sum] at hdiv
      convert hdiv using 1 <;> ring

/-- If every reachable state has survival at most one half over a block of length `B`, then over `r` consecutive blocks the survival from a reachable state is at most `(1/2)^r`. -/
theorem survival_blocks_le {V A : Type*} [DecidableEq V] [Fintype A] [Nonempty A]
    (step : A → V → V) (a : V) (B : ℕ)
    (hblock : ∀ x, stepReach step a x → 2 * survival step a B x ≤ 1)
    (r : ℕ) (x : V) (hx : stepReach step a x) :
    survival step a (B * r) x ≤ (1 / 2 : ℚ) ^ r := by
  induction r generalizing x with
  | zero => simpa using survival_le_one step a 0 x
  | succ r ih =>
    have h := survival_add_le step a (B * r) B ((1 / 2 : ℚ) ^ r) ih x hx
    have hb := hblock x hx
    have hn : 0 ≤ (1 / 2 : ℚ) ^ r := pow_nonneg (by norm_num) _
    have he : B * (r + 1) = B + B * r := by simp [Nat.mul_add, Nat.add_comm]
    rw [he, pow_succ]
    nlinarith

/-- For involutive tables and a reachable pair `(a, x)`, with block length `B` large enough (`2|A|(|V|-1)^2 ≤ B`), the number of avoiding words of length `B*r` is at most `|A|^(B*r) / 2^r`, stated as `2^r * |badWords| ≤ |A|^(B*r)`. -/
theorem bad_blocks_le {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Nonempty A]
    (step : A → V → V) (hstep : ∀ c, Function.Involutive (step c))
    (a x : V) (hx : stepReach step a x) (B : ℕ) (hB : 0 < B)
    (hsize : 2 * (Fintype.card A : ℚ) * (Fintype.card V - 1 : ℕ) ^ 2 ≤ B)
    (r : ℕ) :
    2 ^ r * (badWords step a x (B * r)).card ≤ Fintype.card A ^ (B * r) := by
  have hblock : ∀ y, stepReach step a y → 2 * survival step a B y ≤ 1 := by
    intro y hy
    exact survival_le_half step hstep a y hy B hB hsize
  have h := survival_blocks_le step a B hblock r x hx
  rw [survival_eq_badWords, div_pow, one_pow] at h
  have hd : 0 < (Fintype.card A : ℚ) ^ (B * r) :=
    pow_pos (by exact_mod_cast Fintype.card_pos) _
  have htwo : 0 < (2 : ℚ) ^ r := pow_pos (by norm_num) _
  have hh := (div_le_div_iff₀ hd htwo).mp h
  have hq : (2 : ℚ) ^ r * (badWords step a x (B * r)).card ≤
      (Fintype.card A : ℚ) ^ (B * r) := by nlinarith
  exact_mod_cast hq

/-- One word works for all involutive tables and all reachable pairs. -/
theorem exists_universal_word {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] [Nonempty A] (B r : ℕ) (hB : 0 < B)
    (hsize : 2 * (Fintype.card A : ℚ) * (Fintype.card V - 1 : ℕ) ^ 2 ≤ B)
    (hindex : Fintype.card ((A → V → V) × V × V) < 2 ^ r) :
    ∃ w : Fin (B * r) → A, ∀ step : A → V → V,
      (∀ c, Function.Involutive (step c)) → ∀ a x,
      stepReach step a x → ¬ avoids step a (B * r) w x := by
  classical
  let bad (i : (A → V → V) × V × V) : Finset (Fin (B * r) → A) :=
    if (∀ c, Function.Involutive (i.1 c)) ∧ stepReach i.1 i.2.1 i.2.2 then
      badWords i.1 i.2.1 i.2.2 (B * r) else ∅
  have hb : ∀ i, 2 ^ r * (bad i).card ≤ Fintype.card (Fin (B * r) → A) := by
    intro i
    by_cases hi : (∀ c, Function.Involutive (i.1 c)) ∧ stepReach i.1 i.2.1 i.2.2
    · simpa [bad, hi, Fintype.card_fun] using
        bad_blocks_le i.1 hi.1 i.2.1 i.2.2 hi.2 B hB hsize r
    · simp [bad, hi]
  obtain ⟨w, hw⟩ := PolynomialCover.exists_avoiding_of_scaled_card_le bad (2 ^ r) hb hindex
  refine ⟨w, ?_⟩
  intro step hs a x hx havoid
  have hmem : w ∈ bad (step, a, x) := by simp [bad, hs, hx, badWords, havoid]
  exact hw (step, a, x) hmem

end MobilityMatters.Survey.CollisionFreeExploration.PolynomialHitting
