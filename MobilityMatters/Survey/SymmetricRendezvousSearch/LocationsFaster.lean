module

public import MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsRounds
public import MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsLetters
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Symmetric rendezvous search on `n` locations: correlated tours for every `n ≥ 4` (hub task #7287)

Source: [Cembrano2026Faster] (arXiv 2604.02058), Theorem 1: for every `n ≥ 4` and every waiting
probability `θ < 1`, the strategy First-Same-or-Different (`firstSameOrDifferent`) meets earlier in
expectation than the Anderson-Weber strategy with the same `θ`; by exactly
`8 (1 - θ)⁶ / (81 (8 - (3 θ² - 2 θ + 1)³))` for `n = 4` and by at least `483 (1 - θ)⁶ / (n - 1)⁸`
for `n ≥ 5`.

**The strategy.**  Blocks of three Anderson-Weber rounds.  A player who tours in all three rounds
draws the first two tours independently; the third is uniform among the tours that start at the
common first location of the first two, when these are equal, and otherwise uniform among the tours
that start at a location different from both.  In all other cases the rounds are independent.  Here
a block draws the three roles, then the three first letters (`letterWeight`), then the tours given
their first letters; the letters of a waiting round are drawn and not used.

**Our proof.**  The two strategies differ only by the correlation `corr` of the three first
letters.  Since any two letters are independent, only the event that both players tour in all three
rounds counts (`planP_eq`), and there the difference is the cubic form `gainForm`.  This gives a
larger gain than the paper's for large `n`: `fsd_gain_strong`, of order `n⁻⁵`.

| Statement | Lean | Status |
|---|---|---|
| the strategy FSD(θ), `n ≥ 4` | `firstSameOrDifferent` | DEFINED |
| Theorem 1, `n ≥ 5` | `cembrano2026Faster_theorem1` | PROVED |
| Theorem 1, `n = 4`, exact | `cembrano2026Faster_theorem1_four` | PROVED |
| a gain of order `n⁻⁵` (ours) | `fsd_gain_strong` | PROVED |
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.Locations

open MeasureTheory MobilityMatters.Formalization
open scoped ENNReal BigOperators

/-! ### One round with a given first letter -/

section Round

variable {m : ℕ} [NeZero m]

/-- The steps of a round with the role and the first letter `u` and the random order `τ`. -/
def roundStep (u : Role × Fin m) (τ : Equiv.Perm (Fin m)) (i : ℕ) : Label m :=
  awRound ⟨u.1, startAt u.2 τ⟩ i

/-- The probability that two rounds with the starts `u` and `v` do not meet in `s` steps. -/
noncomputable def stepMiss (π : Equiv.Perm (Label m)) (s : ℕ) (u v : Role × Fin m) : ℝ :=
  𝔼 τ, 𝔼 τ', ind (∀ i < s, roundStep u τ i ≠ π (roundStep v τ' i))

theorem stepMiss_nonneg (π : Equiv.Perm (Label m)) (s : ℕ) (u v : Role × Fin m) :
    0 ≤ stepMiss π s u v :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => ind_nonneg _

theorem stepMiss_zero (π : Equiv.Perm (Label m)) (u v : Role × Fin m) :
    stepMiss π 0 u v = 1 := by
  unfold stepMiss
  simp [ind_true]

theorem stepMiss_symm (π : Equiv.Perm (Label m)) (s : ℕ) (u v : Role × Fin m) :
    stepMiss π s u v = stepMiss π.symm s v u := by
  unfold stepMiss
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun τ _ => Finset.expect_congr rfl fun τ' _ => ?_
  congr 1
  refine propext (forall_congr' fun i => forall_congr' fun _ => not_congr ?_)
  rw [Equiv.eq_symm_apply, eq_comm]

omit [NeZero m] in
/-- The other player's letters in the player's own letters: a bijection `φ`, except that the
player's own home, which has no letter, is sent to the letter `p` of the other player's home. -/
theorem exists_match {π : Equiv.Perm (Label m)} (hπ : π 0 ≠ 0) :
    ∃ (p : Fin m) (φ : Equiv.Perm (Fin m)),
      (∀ a b, a.succ = π b.succ ↔ a = φ b ∧ a ≠ p) ∧ (∀ b, 0 = π b.succ ↔ φ b = p) := by
  obtain ⟨p, hp⟩ := exists_other hπ
  set φ := (Equiv.Perm.decomposeFin π).2 with hφ
  have hq : (Equiv.Perm.decomposeFin π).1 = π 0 := by
    conv_rhs => rw [← Equiv.symm_apply_apply Equiv.Perm.decomposeFin π]
    exact (Equiv.Perm.decomposeFin_symm_apply_zero _ _).symm
  have hs : ∀ b : Fin m, π b.succ = Equiv.swap 0 p.succ (φ b).succ := by
    intro b
    conv_lhs => rw [← Equiv.symm_apply_apply Equiv.Perm.decomposeFin π]
    rw [hp, ← hq]
    exact Equiv.Perm.decomposeFin_symm_apply_succ _ _ _
  refine ⟨p, φ, fun a b => ?_, fun b => ?_⟩
  · rw [hs]
    by_cases h : φ b = p
    · rw [h, Equiv.swap_apply_right]
      constructor
      · intro h'; exact absurd h' (Fin.succ_ne_zero a)
      · rintro ⟨h1, h2⟩; exact absurd h1 h2
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) fun h' => h (Fin.succ_injective _ h')]
      constructor
      · intro h'
        have := Fin.succ_injective _ h'
        exact ⟨this, this ▸ h⟩
      · rintro ⟨h1, _⟩; rw [h1]
  · rw [hs]
    by_cases h : φ b = p
    · simp [h]
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) fun h' => h (Fin.succ_injective _ h')]
      constructor
      · intro h'; exact absurd h'.symm (Fin.succ_ne_zero _)
      · intro h'; exact absurd h' h

variable {π : Equiv.Perm (Label m)} {p : Fin m} {φ : Equiv.Perm (Fin m)}

/-- Two touring rounds are the tours of `startMiss`. -/
theorem stepMiss_tour (h1 : ∀ a b, a.succ = π b.succ ↔ a = φ b ∧ a ≠ p) {s : ℕ} (hs : s ≤ m)
    (a b : Fin m) : stepMiss π s (.tour, a) (.tour, b) = startMiss p s a (φ b) := by
  refine Finset.expect_congr rfl fun τ _ => ?_
  refine Fintype.expect_equiv (Equiv.mulLeft φ) _ _ fun τ' => ?_
  congr 1
  rw [Equiv.coe_mulLeft, startAt_mul]
  refine propext ⟨fun h i hi he => ?_, fun h i hi he => ?_⟩
  · by_contra hp
    refine h i hi ?_
    simp only [roundStep, awRound, visit_fin]
    exact (h1 _ _).mpr ⟨he, hp⟩
  · have hi' : i < m := lt_of_lt_of_le hi hs
    simp only [roundStep, awRound, visit_of_lt _ hi'] at he
    obtain ⟨e1, e2⟩ := (h1 _ _).mp he
    exact e2 (h ⟨i, hi'⟩ hi e1)

/-- A complete tour finds a player who waits. -/
theorem stepMiss_tour_wait (hπ : π 0 ≠ 0) (a b : Fin m) :
    stepMiss π m (.tour, a) (.wait, b) = 0 := by
  obtain ⟨z, hz⟩ := exists_other hπ
  refine Finset.expect_eq_zero fun τ _ => Finset.expect_eq_zero fun τ' _ => ind_false fun h => ?_
  refine h ((startAt a τ).symm z) (Fin.is_lt _) ?_
  simp [roundStep, awRound, visit_fin, hz]

theorem stepMiss_wait_tour (hπ : π 0 ≠ 0) (a b : Fin m) :
    stepMiss π m (.wait, a) (.tour, b) = 0 := by
  rw [stepMiss_symm]; exact stepMiss_tour_wait (symm_ne hπ) b a

omit [NeZero m] in
/-- Against a complete uniform tour, all complete tours are alike. -/
theorem expect_tourMiss (p : Fin m) (e : Equiv.Perm (Fin m)) :
    𝔼 σ, ind (TourMiss p m e σ) = 𝔼 σ, ind (TourMiss p m 1 σ) := by
  refine Fintype.expect_equiv (Equiv.mulRight e⁻¹) _ _ fun σ => ?_
  congr 1
  refine propext ⟨fun h j _ hj => ?_, fun h i _ hi => ?_⟩
  · have := h (e⁻¹ j) (Fin.is_lt _) (by simpa using hj)
    simpa using this
  · refine h (e i) (Fin.is_lt _) ?_
    simpa using hi

theorem expect_startMiss_full (p a : Fin m) :
    𝔼 b, startMiss p m a b = 𝔼 σ, ind (TourMiss p m 1 σ) := by
  unfold startMiss
  rw [Finset.expect_comm]
  simp_rw [fun τ => expect_startAt fun σ => ind (TourMiss p m (startAt a τ) σ), expect_tourMiss]
  exact Fintype.expect_const _

/-- The weight of a role and a uniform letter. -/
noncomputable def startWeight (ω : ℝ) (u : Role × Fin m) : ℝ := roleWeight ω u.1 / m

omit [NeZero m] in
theorem sum_start (F : Role × Fin m → ℝ) :
    ∑ u, F u = ∑ a, F (.wait, a) + ∑ a, F (.tour, a) := by
  rw [Fintype.sum_prod_type, sum_role]

theorem cast_ne : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m

theorem sum_startWeight (ω : ℝ) : ∑ u : Role × Fin m, startWeight ω u = 1 := by
  have := cast_ne (m := m)
  rw [sum_start]
  simp [startWeight, roleWeight]
  field_simp
  ring

/-- The probability that a round with the start `u` misses an Anderson-Weber round. -/
noncomputable def startAvg (ω : ℝ) (π : Equiv.Perm (Label m)) (s : ℕ) (u : Role × Fin m) : ℝ :=
  ∑ v, startWeight ω v * stepMiss π s u v

theorem startAvg_zero (ω : ℝ) (π : Equiv.Perm (Label m)) (u : Role × Fin m) :
    startAvg ω π 0 u = 1 := by
  unfold startAvg
  simp_rw [stepMiss_zero, mul_one]
  exact sum_startWeight ω

/-- After a complete round this does not depend on the first letter of the tour. -/
theorem startAvg_full (ω : ℝ) (hπ : π 0 ≠ 0) :
    ∃ C, ∀ a, startAvg ω π m (.tour, a) = C := by
  obtain ⟨p, φ, h1, _⟩ := exists_match hπ
  refine ⟨(1 - ω) * 𝔼 σ, ind (TourMiss p m 1 σ), fun a => ?_⟩
  unfold startAvg
  rw [sum_start]
  simp_rw [stepMiss_tour_wait hπ, stepMiss_tour h1 le_rfl, mul_zero, Finset.sum_const_zero,
    zero_add, startWeight, roleWeight]
  rw [← Finset.mul_sum, Equiv.sum_comp φ (fun b => startMiss p m a b), ← expect_startMiss_full p a,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  ring

/-- The survival probability of an Anderson-Weber round, by first letters. -/
theorem roundP_eq_start (ω : ℝ) (π : Equiv.Perm (Label m)) (s : ℕ) :
    roundP (roleWeight ω) π (awRound (m := m)) s =
      ∑ u, startWeight ω u * startAvg ω π s u := by
  have m0 := cast_ne (m := m)
  have h : ∀ r r', pairMiss π (awRound (m := m)) r r' s =
      (∑ a, ∑ b, stepMiss π s (r, a) (r', b)) / m ^ 2 := by
    intro r r'
    have e : ∀ a, 𝔼 b, stepMiss π s (r, a) (r', b) =
        𝔼 τ, 𝔼 τ', ind (RoundMiss π awRound s ⟨r, startAt a τ⟩ ⟨r', τ'⟩) := by
      intro a
      unfold stepMiss
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun τ _ => ?_
      exact expect_startAt fun τ' => ind (RoundMiss π awRound s ⟨r, startAt a τ⟩ ⟨r', τ'⟩)
    have e2 : 𝔼 a, 𝔼 b, stepMiss π s (r, a) (r', b) = pairMiss π (awRound (m := m)) r r' s := by
      simp_rw [e]
      exact expect_startAt fun τ => 𝔼 τ', ind (RoundMiss π awRound s ⟨r, τ⟩ ⟨r', τ'⟩)
    rw [← e2]
    simp_rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← Finset.sum_div]
    rw [div_div, sq]
  unfold roundP startAvg
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [Fintype.sum_prod_type, startWeight, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  simp_rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  field_simp

end Round

/-! ### Blocks of three rounds -/

section Block

variable {m : ℕ}

/-- The probability of the first letters `a, b, c` of three tours in First-Same-or-Different:
`a, b` are uniform; `c = a` when `a = b`, and otherwise `c` is uniform among the locations different
from both. -/
noncomputable def letterWeight (a b c : Fin m) : ℝ :=
  if a = b then (if c = a then 1 / (m : ℝ) ^ 2 else 0)
  else if c = a ∨ c = b then 0 else 1 / ((m : ℝ) ^ 2 * (m - 2))

theorem letterWeight_eq (hm : 3 ≤ m) (a b c : Fin m) :
    letterWeight a b c = (1 + corr a b c) / (m : ℝ) ^ 3 := by
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (m : ℝ) ≠ 0 := by linarith
  have h2 : (m : ℝ) - 2 ≠ 0 := by linarith
  unfold letterWeight corr
  by_cases h1 : a = b
  · subst h1
    by_cases h3 : a = c
    · subst h3; simp; field_simp
    · simp [h3, Ne.symm h3]
  · by_cases h3 : a = c
    · subst h3; simp [h1]
    · by_cases h4 : b = c
      · subst h4; simp [h1]
      · simp only [h1, h3, h4, Ne.symm h3, Ne.symm h4, ite_false, or_self]
        field_simp
        ring

/-- The roles and the first letters of the three rounds of a block. -/
abbrev Plan (m : ℕ) : Type := (Role × Fin m) × (Role × Fin m) × (Role × Fin m)

/-- The three independent uniform orders of a block. -/
abbrev Tours (m : ℕ) : Type := Equiv.Perm (Fin m) × Equiv.Perm (Fin m) × Equiv.Perm (Fin m)

/-- The weights of First-Same-or-Different: independent roles; the letters are correlated exactly
when the player tours in all three rounds. -/
noncomputable def fsdWeight (ω : ℝ) (u : Plan m) : ℝ :=
  roleWeight ω u.1.1 * roleWeight ω u.2.1.1 * roleWeight ω u.2.2.1 *
    if u.1.1 = .tour ∧ u.2.1.1 = .tour ∧ u.2.2.1 = .tour then letterWeight u.1.2 u.2.1.2 u.2.2.2
    else 1 / (m : ℝ) ^ 3

/-- The difference to three independent rounds. -/
noncomputable def extraWeight (ω : ℝ) (u : Plan m) : ℝ :=
  if u.1.1 = .tour ∧ u.2.1.1 = .tour ∧ u.2.2.1 = .tour then
    ((1 - ω) / m) ^ 3 * corr u.1.2 u.2.1.2 u.2.2.2 else 0

theorem fsdWeight_eq (hm : 3 ≤ m) (ω : ℝ) (u : Plan m) :
    fsdWeight ω u =
      startWeight ω u.1 * startWeight ω u.2.1 * startWeight ω u.2.2 + extraWeight ω u := by
  have h0 : (m : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  unfold fsdWeight extraWeight startWeight
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    rw [h1, h2, h3, letterWeight_eq hm]
    simp only [roleWeight]
    field_simp
  · field_simp
    ring

theorem fsdWeight_nonneg (hm : 3 ≤ m) (ω : unitInterval) (u : Plan m) : 0 ≤ fsdWeight ω u := by
  have h2 : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  unfold fsdWeight letterWeight
  refine mul_nonneg (mul_nonneg (mul_nonneg (roleWeight_nonneg ω _) (roleWeight_nonneg ω _))
    (roleWeight_nonneg ω _)) ?_
  split_ifs <;> positivity

/-- A sum with the extra weights is a sum over the letters. -/
theorem sum_extraWeight (ω : ℝ) (F : (Role × Fin m) → (Role × Fin m) → (Role × Fin m) → ℝ) :
    ∑ u : Plan m, extraWeight ω u * F u.1 u.2.1 u.2.2 =
      ((1 - ω) / m) ^ 3 *
        ∑ a, ∑ b, ∑ c, corr a b c * F (.tour, a) (.tour, b) (.tour, c) := by
  simp only [Fintype.sum_prod_type, sum_role, extraWeight]
  simp [Finset.mul_sum, mul_assoc]

/-- A sum with three independent starts factors. -/
theorem sum_plan (f g h : Role × Fin m → ℝ) :
    ∑ u : Plan m, f u.1 * g u.2.1 * h u.2.2 = (∑ u, f u) * (∑ u, g u) * ∑ u, h u := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun x : (Role × Fin m) × (Role × Fin m) =>
    f _ * g x.1 * h x.2), ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  exact (Finset.sum_mul_sum _ _ _ _).symm

variable [NeZero m]

theorem fsdWeight_sum (hm : 3 ≤ m) (ω : ℝ) : ∑ u : Plan m, fsdWeight ω u = 1 := by
  simp_rw [fsdWeight_eq hm, Finset.sum_add_distrib]
  rw [sum_plan, sum_startWeight]
  have := sum_extraWeight (m := m) ω fun _ _ _ => 1
  simp only [mul_one] at this
  rw [this]
  simp [sum_corr hm]

/-- The steps of a block of three rounds of `n - 1` steps. -/
def fsdBlock (a : Choice (Plan m) (Tours m)) (s : ℕ) : Label m :=
  if s < m then roundStep a.opening.1 a.order.1 s
  else if s < 2 * m then roundStep a.opening.2.1 a.order.2.1 (s - m)
  else roundStep a.opening.2.2 a.order.2.2 (s - 2 * m)

theorem fsdBlock_miss (π : Equiv.Perm (Label m)) (t : ℕ) (a b : Choice (Plan m) (Tours m)) :
    RoundMiss π fsdBlock t a b ↔
      (∀ i < min t m, roundStep a.opening.1 a.order.1 i ≠
        π (roundStep b.opening.1 b.order.1 i)) ∧
      (∀ i < min (t - m) m, roundStep a.opening.2.1 a.order.2.1 i ≠
        π (roundStep b.opening.2.1 b.order.2.1 i)) ∧
      (∀ i < t - 2 * m, roundStep a.opening.2.2 a.order.2.2 i ≠
        π (roundStep b.opening.2.2 b.order.2.2 i)) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by omega)
      simpa only [fsdBlock, ite_eq_left (show i < m by omega)] using this
    · have := h (i + m) (by omega)
      simpa only [fsdBlock, ite_eq_right (show ¬ i + m < m by omega),
        ite_eq_left (show i + m < 2 * m by omega), Nat.add_sub_cancel] using this
    · have := h (i + 2 * m) (by omega)
      simpa only [fsdBlock, ite_eq_right (show ¬ i + 2 * m < m by omega),
        ite_eq_right (show ¬ i + 2 * m < 2 * m by omega), Nat.add_sub_cancel] using this
  · rintro ⟨h1, h2, h3⟩ s hs
    unfold fsdBlock
    split_ifs with c1 c2
    · exact h1 s (by omega)
    · exact h2 (s - m) (by omega)
    · exact h3 (s - 2 * m) (by omega)

theorem ind_and3 (P Q R : Prop) : ind (P ∧ Q ∧ R) = ind P * ind Q * ind R := by
  by_cases h1 : P <;> by_cases h2 : Q <;> by_cases h3 : R <;> simp [ind, h1, h2, h3]

omit [NeZero m] in
theorem expect_tours (f g h : Equiv.Perm (Fin m) → ℝ) :
    𝔼 τ : Tours m, f τ.1 * g τ.2.1 * h τ.2.2 = (𝔼 τ, f τ) * (𝔼 τ, g τ) * 𝔼 τ, h τ := by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp_rw [← Finset.univ_product_univ, Finset.expect_product, ← Finset.mul_expect,
    ← Finset.expect_mul]
  congr 1
  exact (Finset.expect_mul_expect _ _ _ _).symm

/-- The survival probability of `t` steps of a block with the weights `w`. -/
noncomputable def planP (w : Plan m → ℝ) (π : Equiv.Perm (Label m)) (t : ℕ) : ℝ :=
  ∑ u, ∑ v, w u * w v * (stepMiss π (min t m) u.1 v.1 * stepMiss π (min (t - m) m) u.2.1 v.2.1 *
    stepMiss π (t - 2 * m) u.2.2 v.2.2)

theorem planP_nonneg {w : Plan m → ℝ} (hw : ∀ u, 0 ≤ w u) (π : Equiv.Perm (Label m)) (t : ℕ) :
    0 ≤ planP w π t :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (hw u) (hw v))
    (mul_nonneg (mul_nonneg (stepMiss_nonneg _ _ _ _) (stepMiss_nonneg _ _ _ _))
      (stepMiss_nonneg _ _ _ _))

theorem planP_spec {w : Plan m → ℝ} (hw : ∀ u, 0 ≤ w u) (h1 : ∑ u, w u = 1)
    (π : Equiv.Perm (Label m)) (t : ℕ) :
    ((choiceLaw (T := Tours m) w).prod (choiceLaw w)) {q | RoundMiss π fsdBlock t q.1 q.2} =
      ENNReal.ofReal (planP w π t) := by
  rw [choiceLaw_prod_apply hw h1]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  simp_rw [fsdBlock_miss, ind_and3]
  have e : ∀ τ : Tours m, 𝔼 τ' : Tours m,
      ind (∀ i < min t m, roundStep u.1 τ.1 i ≠ π (roundStep v.1 τ'.1 i)) *
        ind (∀ i < min (t - m) m, roundStep u.2.1 τ.2.1 i ≠ π (roundStep v.2.1 τ'.2.1 i)) *
        ind (∀ i < t - 2 * m, roundStep u.2.2 τ.2.2 i ≠ π (roundStep v.2.2 τ'.2.2 i)) =
      (𝔼 τ', ind (∀ i < min t m, roundStep u.1 τ.1 i ≠ π (roundStep v.1 τ' i))) *
        (𝔼 τ', ind (∀ i < min (t - m) m, roundStep u.2.1 τ.2.1 i ≠ π (roundStep v.2.1 τ' i))) *
        𝔼 τ', ind (∀ i < t - 2 * m, roundStep u.2.2 τ.2.2 i ≠ π (roundStep v.2.2 τ' i)) :=
    fun τ => expect_tours
      (fun τ' => ind (∀ i < min t m, roundStep u.1 τ.1 i ≠ π (roundStep v.1 τ' i)))
      (fun τ' => ind (∀ i < min (t - m) m, roundStep u.2.1 τ.2.1 i ≠ π (roundStep v.2.1 τ' i)))
      (fun τ' => ind (∀ i < t - 2 * m, roundStep u.2.2 τ.2.2 i ≠ π (roundStep v.2.2 τ' i)))
  simp_rw [e]
  exact expect_tours
    (fun τ => 𝔼 τ', ind (∀ i < min t m, roundStep u.1 τ i ≠ π (roundStep v.1 τ' i)))
    (fun τ => 𝔼 τ', ind (∀ i < min (t - m) m, roundStep u.2.1 τ i ≠ π (roundStep v.2.1 τ' i)))
    (fun τ => 𝔼 τ', ind (∀ i < t - 2 * m, roundStep u.2.2 τ i ≠ π (roundStep v.2.2 τ' i)))

/-! ### The comparison with independent rounds -/

omit [NeZero m] in
/-- The correlation is not seen when one round does not depend on its letter. -/
theorem sum_corr_mul_eq_zero (hm : 3 ≤ m) {f g h : Fin m → ℝ}
    (hc : (∃ C, ∀ a, f a = C) ∨ ∃ C, ∀ a, h a = C) :
    ∑ a, ∑ b, ∑ c, corr a b c * (f a * g b * h c) = 0 := by
  rcases hc with ⟨C, hC⟩ | ⟨C, hC⟩
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp_rw [hC, ← Finset.sum_mul, sum_corr_first hm, zero_mul]
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp_rw [hC, ← Finset.sum_mul, sum_corr hm, zero_mul]

/-- One player with the extra weights against three independent rounds. -/
theorem cross_eq_zero (hm : 3 ≤ m) (ω : ℝ) {π : Equiv.Perm (Label m)} (hπ : π 0 ≠ 0) (t : ℕ) :
    ∑ u : Plan m, ∑ v : Plan m, extraWeight ω u *
      (startWeight ω v.1 * startWeight ω v.2.1 * startWeight ω v.2.2) *
      (stepMiss π (min t m) u.1 v.1 * stepMiss π (min (t - m) m) u.2.1 v.2.1 *
        stepMiss π (t - 2 * m) u.2.2 v.2.2) = 0 := by
  have e : ∀ u : Plan m, ∑ v : Plan m, extraWeight ω u *
      (startWeight ω v.1 * startWeight ω v.2.1 * startWeight ω v.2.2) *
      (stepMiss π (min t m) u.1 v.1 * stepMiss π (min (t - m) m) u.2.1 v.2.1 *
        stepMiss π (t - 2 * m) u.2.2 v.2.2) =
      extraWeight ω u * (startAvg ω π (min t m) u.1 * startAvg ω π (min (t - m) m) u.2.1 *
        startAvg ω π (t - 2 * m) u.2.2) := by
    intro u
    unfold startAvg
    rw [← sum_plan, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  simp_rw [e]
  rw [sum_extraWeight ω fun x y z => startAvg ω π (min t m) x * startAvg ω π (min (t - m) m) y *
    startAvg ω π (t - 2 * m) z]
  rw [sum_corr_mul_eq_zero hm (f := fun a => startAvg ω π (min t m) (.tour, a))
    (g := fun a => startAvg ω π (min (t - m) m) (.tour, a))
    (h := fun a => startAvg ω π (t - 2 * m) (.tour, a)), mul_zero]
  by_cases ht : m ≤ t
  · left
    rw [min_eq_right ht]; exact startAvg_full ω hπ
  · right
    rw [show t - 2 * m = 0 by omega]
    exact ⟨1, fun a => startAvg_zero ω π _⟩

omit [NeZero m] in
theorem triSum_eq (k₁ k₂ k₃ : Fin m → Fin m → ℝ) :
    ∑ a, ∑ b, ∑ c, corr a b c * (∑ a', ∑ b', ∑ c', corr a' b' c' *
      (k₁ a a' * k₂ b b' * k₃ c c')) = triSum k₁ k₂ k₃ := by
  unfold triSum
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  have s1 : ∀ F : Fin m → Fin m → Fin m → ℝ, ∑ b, ∑ c, ∑ a', F b c a' =
      ∑ a', ∑ b, ∑ c, F b c a' := by
    intro F
    simp_rw [fun b => Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun c a' => F b c a')]
    exact Finset.sum_comm
  rw [s1]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun c' _ => ?_
  ring

omit [NeZero m] in
theorem triSum_comp (φ : Equiv.Perm (Fin m)) (k₁ k₂ k₃ : Fin m → Fin m → ℝ) :
    triSum (fun a b => k₁ a (φ b)) (fun a b => k₂ a (φ b)) (fun a b => k₃ a (φ b)) =
      triSum k₁ k₂ k₃ := by
  unfold triSum
  refine Finset.sum_congr rfl fun a _ => Fintype.sum_equiv φ _ _ fun a' => ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ => Fintype.sum_equiv φ _ _ fun b' => ?_
  congr 1
  refine Finset.sum_congr rfl fun c _ => Fintype.sum_equiv φ _ _ fun c' => ?_
  rw [corr_perm]

/-- The survival probability `g_s` of `s` steps of an Anderson-Weber round. -/
noncomputable def awP (ω : ℝ) (π : Equiv.Perm (Label m)) (s : ℕ) : ℝ :=
  roundP (roleWeight ω) π (awRound (m := m)) s

/-- What the correlation gains after `s` steps of the third round. -/
noncomputable def gainAt (π : Equiv.Perm (Label m)) (s : ℕ) : ℝ :=
  -triSum (fun a b => stepMiss π m (.tour, a) (.tour, b))
    (fun a b => stepMiss π m (.tour, a) (.tour, b))
    (fun a b => stepMiss π s (.tour, a) (.tour, b))

/-- **The two strategies differ only when both players tour three times.** -/
theorem planP_eq (hm : 3 ≤ m) (ω : ℝ) {π : Equiv.Perm (Label m)} (hπ : π 0 ≠ 0) (t : ℕ) :
    planP (fsdWeight ω) π t =
      awP ω π (min t m) * awP ω π (min (t - m) m) * awP ω π (t - 2 * m) +
      ((1 - ω) / m) ^ 6 * triSum (fun a b => stepMiss π (min t m) (.tour, a) (.tour, b))
        (fun a b => stepMiss π (min (t - m) m) (.tour, a) (.tour, b))
        (fun a b => stepMiss π (t - 2 * m) (.tour, a) (.tour, b)) := by
  set W : Plan m → ℝ := fun u => startWeight ω u.1 * startWeight ω u.2.1 * startWeight ω u.2.2
    with hW
  set S : Plan m → Plan m → ℝ := fun u v => stepMiss π (min t m) u.1 v.1 *
    stepMiss π (min (t - m) m) u.2.1 v.2.1 * stepMiss π (t - 2 * m) u.2.2 v.2.2 with hS
  have h0 : planP (fsdWeight ω) π t = ∑ u, ∑ v, W u * W v * S u v +
      ∑ u, ∑ v, extraWeight ω u * W v * S u v + ∑ v, ∑ u, extraWeight ω v * W u * S u v +
      ∑ u, extraWeight ω u * ∑ v, extraWeight ω v * S u v := by
    rw [Finset.sum_comm (f := fun v u => extraWeight ω v * W u * S u v)]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [fsdWeight_eq hm, fsdWeight_eq hm]
    simp only [hW, hS]
    ring
  have h1 : ∑ u, ∑ v, W u * W v * S u v =
      awP ω π (min t m) * awP ω π (min (t - m) m) * awP ω π (t - 2 * m) := by
    unfold awP
    simp_rw [roundP_eq_start]
    rw [← sum_plan]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold startAvg
    have := sum_plan (fun v => startWeight ω v * stepMiss π (min t m) u.1 v)
      (fun v => startWeight ω v * stepMiss π (min (t - m) m) u.2.1 v)
      (fun v => startWeight ω v * stepMiss π (t - 2 * m) u.2.2 v)
    calc _ = W u * ∑ v : Plan m, startWeight ω v.1 * stepMiss π (min t m) u.1 v.1 *
          (startWeight ω v.2.1 * stepMiss π (min (t - m) m) u.2.1 v.2.1) *
          (startWeight ω v.2.2 * stepMiss π (t - 2 * m) u.2.2 v.2.2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [hW, hS]; ring
      _ = _ := by rw [this]; simp only [hW]; ring
  have h2 : ∑ u, ∑ v, extraWeight ω u * W v * S u v = 0 := cross_eq_zero hm ω hπ t
  have h3 : ∑ v, ∑ u, extraWeight ω v * W u * S u v = 0 := by
    rw [← cross_eq_zero hm ω (symm_ne hπ) t]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [hW, hS]
    rw [stepMiss_symm π _ u.1, stepMiss_symm π _ u.2.1, stepMiss_symm π _ u.2.2]
  have h4 : ∑ u, extraWeight ω u * ∑ v, extraWeight ω v * S u v =
      ((1 - ω) / m) ^ 6 * triSum (fun a b => stepMiss π (min t m) (.tour, a) (.tour, b))
        (fun a b => stepMiss π (min (t - m) m) (.tour, a) (.tour, b))
        (fun a b => stepMiss π (t - 2 * m) (.tour, a) (.tour, b)) := by
    have e : ∀ u : Plan m, ∑ v, extraWeight ω v * S u v = ((1 - ω) / m) ^ 3 *
        ∑ a, ∑ b, ∑ c, corr a b c * (stepMiss π (min t m) u.1 (.tour, a) *
          stepMiss π (min (t - m) m) u.2.1 (.tour, b) *
          stepMiss π (t - 2 * m) u.2.2 (.tour, c)) := fun u =>
      sum_extraWeight ω fun x y z => stepMiss π (min t m) u.1 x *
        stepMiss π (min (t - m) m) u.2.1 y * stepMiss π (t - 2 * m) u.2.2 z
    simp_rw [e]
    rw [sum_extraWeight ω fun x y z => ((1 - ω) / m) ^ 3 *
        ∑ a, ∑ b, ∑ c, corr a b c * (stepMiss π (min t m) x (.tour, a) *
          stepMiss π (min (t - m) m) y (.tour, b) * stepMiss π (t - 2 * m) z (.tour, c)),
      ← triSum_eq]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a' _ =>
      Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
    ring
  rw [h0, h1, h2, h3, h4]
  ring

omit [NeZero m] in
theorem triSum_one (hm : 3 ≤ m) (k₁ k₂ : Fin m → Fin m → ℝ) :
    triSum k₁ k₂ (fun _ _ => 1) = 0 := by
  unfold triSum
  have : ∀ a a' b b' : Fin m, ∑ c, ∑ c', corr a b c * corr a' b' c' * (1 : ℝ) = 0 := by
    intro a a' b b'
    simp_rw [mul_one, ← Finset.mul_sum, sum_corr hm, mul_zero, Finset.sum_const_zero]
  simp_rw [this]
  simp

theorem gainAt_zero (hm : 3 ≤ m) (π : Equiv.Perm (Label m)) : gainAt π 0 = 0 := by
  unfold gainAt
  simp_rw [stepMiss_zero]
  rw [triSum_one hm, neg_zero]

theorem awP_zero (ω : ℝ) (π : Equiv.Perm (Label m)) : awP ω π 0 = 1 := by
  unfold awP
  rw [roundP_eq_start]
  simp_rw [startAvg_zero, mul_one]
  exact sum_startWeight ω

/-- The first two rounds of a block survive as independent rounds do. -/
theorem planP_early (hm : 3 ≤ m) (ω : ℝ) {π : Equiv.Perm (Label m)} (hπ : π 0 ≠ 0) {t : ℕ}
    (ht : t ≤ 2 * m) :
    planP (fsdWeight ω) π t = awP ω π (min t m) * awP ω π (min (t - m) m) := by
  rw [planP_eq hm ω hπ, show t - 2 * m = 0 by omega, awP_zero]
  simp_rw [stepMiss_zero]
  rw [triSum_one hm]; ring

theorem planP_late (hm : 3 ≤ m) (ω : ℝ) {π : Equiv.Perm (Label m)} (hπ : π 0 ≠ 0) (s : ℕ) :
    planP (fsdWeight ω) π (m + m + s) =
      awP ω π m ^ 2 * awP ω π s - ((1 - ω) / m) ^ 6 * gainAt π s := by
  rw [planP_eq hm ω hπ, show m + m + s - 2 * m = s by omega, min_eq_right (by omega),
    min_eq_right (by omega)]
  unfold gainAt
  ring

/-- The time of a block, compared with three independent rounds. -/
theorem planP_sum (hm : 3 ≤ m) (ω : ℝ) {π : Equiv.Perm (Label m)} (hπ : π 0 ≠ 0) :
    ∑ t ∈ Finset.range (3 * m), planP (fsdWeight ω) π t =
      (1 + awP ω π m + awP ω π m ^ 2) * ∑ s ∈ Finset.range m, awP ω π s -
        ((1 - ω) / m) ^ 6 * ∑ s ∈ Finset.range m, gainAt π s := by
  rw [show 3 * m = m + m + m by ring, Finset.sum_range_add, Finset.sum_range_add]
  have e1 : ∑ t ∈ Finset.range m, planP (fsdWeight ω) π t = ∑ s ∈ Finset.range m, awP ω π s := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    rw [planP_early hm ω hπ (by omega), min_eq_left (by omega), show min (t - m) m = 0 by omega,
      awP_zero, mul_one]
  have e2 : ∑ t ∈ Finset.range m, planP (fsdWeight ω) π (m + t) =
      awP ω π m * ∑ s ∈ Finset.range m, awP ω π s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    rw [planP_early hm ω hπ (by omega), min_eq_right (by omega),
      show min (m + t - m) m = t by omega]
  rw [e1, e2]
  simp_rw [planP_late hm ω hπ, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Block

/-! ### The size of the gain -/

section Gain

variable {m : ℕ} [NeZero m] {π : Equiv.Perm (Label m)}

omit [NeZero m] in
theorem exists_letters (hm : 3 ≤ m) (p : Fin m) : ∃ c d : Fin m, c ≠ p ∧ d ≠ p ∧ c ≠ d := by
  have h : 1 < (Finset.univ.erase p).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp h
  exact ⟨c, d, Finset.ne_of_mem_erase hc, Finset.ne_of_mem_erase hd, hcd⟩

/-- The gain as the cubic form of three probabilities. -/
theorem gainAt_eq (hm : 3 ≤ m) {p c d : Fin m} {φ : Equiv.Perm (Fin m)}
    (h1 : ∀ a b, a.succ = π b.succ ↔ a = φ b ∧ a ≠ p) (hc : c ≠ p) (hd : d ≠ p) (hcd : c ≠ d)
    {s : ℕ} (hs : 0 < s) (hsm : s ≤ m) :
    gainAt π s = gainForm m
      (startMiss p m p p - 2 * startMiss p m p c + 2 * startMiss p m c d)
      (startMiss p m p p - 2 * startMiss p m p c + 2 * startMiss p m c d)
      (startMiss p s p p - 2 * startMiss p s p c + 2 * startMiss p s c d)
      (startMiss p m c d) (startMiss p m c d) (startMiss p s c d) := by
  unfold gainAt
  simp_rw [stepMiss_tour h1 le_rfl, stepMiss_tour h1 hsm]
  rw [triSum_comp φ (startMiss p m) (startMiss p m) (startMiss p s)]
  have k : ∀ s', 0 < s' → startMiss p s' = kern p (startMiss p s' p p) (startMiss p s' p c)
      (startMiss p s' c d) := fun s' hs' => by
    funext a b; exact startMiss_eq_kern hc hd hcd hs' a b
  have := triSum_kern hm p (startMiss p m p p) (startMiss p m p c) (startMiss p m c d)
    (startMiss p m p p) (startMiss p m p c) (startMiss p m c d)
    (startMiss p s p p) (startMiss p s p c) (startMiss p s c d)
  rw [← k m (by omega), ← k s hs] at this
  rw [this, neg_neg]

/-- The factor of the gain that depends only on `n`. -/
noncomputable def gainConst (m : ℕ) : ℝ :=
  4 * ((m : ℝ) ^ 3 - 2 * m ^ 2 - 16) / ((m - 1) * (m - 2))

omit [NeZero m] in
theorem gainConst_pos (hm : 4 ≤ m) : 0 < gainConst m := by
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  unfold gainConst
  have : (0 : ℝ) < (m : ℝ) ^ 3 - 2 * m ^ 2 - 16 := by nlinarith [sq_nonneg ((m : ℝ) - 4)]
  have h1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  positivity

/-- Every step of the third round gains, for `n ≥ 5`. -/
theorem gainAt_ge (hm : 4 ≤ m) (hπ : π 0 ≠ 0) :
    gainConst m ≤ gainAt π 1 ∧
      ∀ s, 0 < s → s ≤ m → gainConst m * (2 / ((m : ℝ) - 1)) ≤ gainAt π s := by
  obtain ⟨p, φ, h1, _⟩ := exists_match hπ
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_letters (by omega) p
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have m1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have m2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hq : (0 : ℝ) < (m : ℝ) ^ 3 - 2 * m ^ 2 - 16 := by nlinarith [sq_nonneg ((m : ℝ) - 4)]
  have hK : 0 ≤ ((m : ℝ) - 1) * ((m : ℝ) ^ 3 - 2 * m ^ 2 - 16) / (m - 2) := by positivity
  have key : ∀ s, 0 < s → s ≤ m → gainConst m * startMiss p s c d ≤ gainAt π s := by
    intro s hs hsm
    rw [gainAt_eq (by omega) h1 hc hd hcd hs hsm]
    have mono : ∀ s', 0 ≤ startMiss p s' p p ∧ startMiss p s' p p ≤ startMiss p s' p c ∧
        startMiss p s' p c ≤ startMiss p s' c d := fun s' =>
      ⟨startMiss_nonneg _ _ _ _, startMiss_mono s' hc.symm, by
        rw [startMiss_symm]; exact startMiss_mono s' hcd⟩
    obtain ⟨a1, a2, a3⟩ := mono m
    obtain ⟨b1, b2, b3⟩ := mono s
    refine le_trans ?_ (gainForm_ge hm (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith))
    have hy := two_div_le_startMiss hc hd hcd (by omega) m
    have hy2 : (2 / ((m : ℝ) - 1)) ^ 2 ≤ startMiss p m c d * startMiss p m c d := by
      rw [← sq]; exact pow_le_pow_left₀ (by positivity) hy 2
    have e : gainConst m = (2 / ((m : ℝ) - 1)) ^ 2 *
        (((m : ℝ) - 1) * ((m : ℝ) ^ 3 - 2 * m ^ 2 - 16) / (m - 2)) := by
      unfold gainConst; field_simp; ring
    rw [e, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy2 (by linarith)) hK
  refine ⟨?_, fun s hs hsm => ?_⟩
  · have := key 1 one_pos (by omega)
    rwa [startMiss_one hcd, mul_one] at this
  · exact le_trans (mul_le_mul_of_nonneg_left (two_div_le_startMiss hc hd hcd (by omega) s)
      (gainConst_pos hm).le) (key s hs hsm)

theorem sum_gainAt_ge (hm : 4 ≤ m) (hπ : π 0 ≠ 0) :
    3 * gainConst m ≤ ∑ s ∈ Finset.range (m + 1), gainAt π s := by
  obtain ⟨h1, h2⟩ := gainAt_ge hm hπ
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have k0 : (k : ℝ) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  rw [Finset.sum_range_succ', gainAt_zero (by omega), add_zero, Finset.sum_range_succ']
  have h3 : ∑ _s ∈ Finset.range k, gainConst (k + 1) * (2 / (((k + 1 : ℕ) : ℝ) - 1)) ≤
      ∑ s ∈ Finset.range k, gainAt π (s + 1 + 1) :=
    Finset.sum_le_sum fun s hs => h2 _ (by omega) (by have := Finset.mem_range.mp hs; omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  have e : (k : ℝ) * (gainConst (k + 1) * (2 / (((k + 1 : ℕ) : ℝ) - 1))) =
      2 * gainConst (k + 1) := by
    push_cast
    rw [add_sub_cancel_right]
    field_simp
  rw [e] at h3
  simp only [zero_add] at h1 ⊢
  linarith

end Gain

/-! ### The survival probability of an Anderson-Weber round -/

section Survival

variable {m : ℕ} [NeZero m] {π : Equiv.Perm (Label m)}

omit [NeZero m] in
theorem sum_sum_kern (p : Fin m) (x₁ x₂ x₃ : ℝ) :
    ∑ a, ∑ b, kern p x₁ x₂ x₃ a b =
      x₁ + 2 * ((m : ℝ) - 1) * x₂ + ((m : ℝ) - 1) * (m - 2) * x₃ := by
  simp_rw [kern_expand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have h1 : ∑ a, (if a = p then (1 : ℝ) else 0) = 1 := by simp
  ring_nf
  simp only [h1]
  ring

omit [NeZero m] in
theorem awP_nonneg (ω : unitInterval) (π : Equiv.Perm (Label m)) (s : ℕ) : 0 ≤ awP ω π s :=
  roundP_nonneg (roleWeight_nonneg ω) _ _ _

theorem stepMiss_wait_wait (hπ : π 0 ≠ 0) (s : ℕ) (a b : Fin m) :
    stepMiss π s (.wait, a) (.wait, b) = 1 := by
  unfold stepMiss
  have : ∀ τ τ', ∀ i < s, roundStep (.wait, a) τ i ≠ π (roundStep (.wait, b) τ' i) :=
    fun τ τ' i _ h => hπ h.symm
  simp [ind_true (this _ _)]

/-- `P(no meeting in a round) = ω² + (1 - ω)² · P(two complete tours do not meet)`. -/
theorem awP_full (ω : ℝ) (hπ : π 0 ≠ 0) {p : Fin m} {φ : Equiv.Perm (Fin m)}
    (h1 : ∀ a b, a.succ = π b.succ ↔ a = φ b ∧ a ≠ p) :
    awP ω π m = ω ^ 2 + (1 - ω) ^ 2 * ((∑ a, ∑ b, startMiss p m a b) / (m : ℝ) ^ 2) := by
  have m0 := cast_ne (m := m)
  unfold awP
  rw [roundP_eq_start]
  unfold startAvg
  simp_rw [sum_start, stepMiss_wait_wait hπ, stepMiss_wait_tour hπ, stepMiss_tour_wait hπ,
    stepMiss_tour h1 le_rfl, startWeight, roleWeight]
  simp_rw [← Finset.mul_sum, fun a => Equiv.sum_comp φ (fun b => startMiss p m a b)]
  simp
  field_simp
  rw [← Finset.sum_div, ← Finset.mul_sum]
  field_simp

theorem awP_full_lt (hm : 3 ≤ m) {ω : unitInterval} (hω : (ω : ℝ) < 1) (hπ : π 0 ≠ 0) :
    awP ω π m < 1 := by
  obtain ⟨p, φ, h1, _⟩ := exists_match hπ
  obtain ⟨c, _, hc, _, _⟩ := exists_letters hm p
  have m0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  rw [awP_full _ hπ h1]
  have hs : ∑ a, ∑ b, startMiss p m a b < (m : ℝ) ^ 2 := by
    have h2 : ∑ a : Fin m, ∑ _b : Fin m, (1 : ℝ) = (m : ℝ) ^ 2 := by simp [sq]
    rw [← h2]
    refine Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => startMiss_le_one _ _ _ _)
      ⟨c, Finset.mem_univ _, Finset.sum_lt_sum (fun b _ => startMiss_le_one _ _ _ _)
        ⟨c, Finset.mem_univ _, ?_⟩⟩
    rw [startMiss_same (by omega) hc]; exact one_pos
  have hP : (∑ a, ∑ b, startMiss p m a b) / (m : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hs
  have h0 : (0 : ℝ) ≤ ω := ω.2.1
  have h3 : (0 : ℝ) < (1 - ω) ^ 2 := by
    have : (0 : ℝ) < 1 - ω := by linarith
    positivity
  nlinarith

end Survival

/-! ### The strategy and its expected time -/

/-- **The strategy First-Same-or-Different** with waiting probability `ω`, on `n = m + 1 ≥ 4`
locations ([Cembrano2026Faster], Section 3). -/
noncomputable def firstSameOrDifferent (ω : unitInterval) (m : ℕ) (hm : 3 ≤ m) : Strategy m :=
  haveI : NeZero m := ⟨by omega⟩
  haveI : IsProbabilityMeasure (choiceLaw (T := Tours m) (fsdWeight (m := m) ω)) :=
    isProbabilityMeasure_choiceLaw (fsdWeight_nonneg hm ω) (fsdWeight_sum hm ω)
  ofSteps (repeatLaw (3 * m) fsdBlock (choiceLaw (T := Tours m) (fsdWeight (m := m) ω)))

/-- The expected time of independent rounds, exactly: `A / (1 - b)`. -/
theorem tsum_missProb_repeatLaw {Ω : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Countable Ω] {m : ℕ} (π : Equiv.Perm (Label m)) {L : ℕ} (hL : 0 < L)
    (B : Ω → ℕ → Label m) (ρ : Measure Ω) [IsProbabilityMeasure ρ] {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t)
    (h : ∀ t, (ρ.prod ρ) {q | RoundMiss π B t q.1 q.2} = ENNReal.ofReal (p t)) (hb : p L < 1) :
    ∑' t, missProb π (repeatLaw L B ρ) t =
      ENNReal.ofReal ((∑ t ∈ Finset.range L, p t) / (1 - p L)) := by
  have hA : 0 ≤ ∑ t ∈ Finset.range L, p t := Finset.sum_nonneg fun t _ => hp t
  have hb' : 0 < 1 - p L := by linarith
  have hle := tsum_missProb_repeatLaw_le π hL B ρ hp h
    (M := (∑ t ∈ Finset.range L, p t) / (1 - p L)) (by positivity) (by
      apply le_of_eq; field_simp; ring)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have heq := congrArg ENNReal.toReal (tsum_missProb_repeatLaw_eq π hL B ρ hp h)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal (hp L)] at heq
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [eq_div_iff hb'.ne']
  linarith

section Time

variable {m : ℕ} [NeZero m] {π : Equiv.Perm (Label m)}

theorem andersonWeber_timeAt (hm : 3 ≤ m) {ω : unitInterval} (hω : (ω : ℝ) < 1) (hπ : π 0 ≠ 0) :
    expectedTimeAt π (andersonWeber ω m) =
      ENNReal.ofReal ((∑ s ∈ Finset.range m, awP ω π s) / (1 - awP ω π m)) := by
  unfold andersonWeber
  rw [expectedTimeAt_ofSteps]
  exact tsum_missProb_repeatLaw π (by omega) awRound (awChoice m ω) (awP_nonneg ω π)
    (roundP_spec (roleWeight_nonneg ω) (roleWeight_sum ω) π awRound) (awP_full_lt hm hω hπ)

/-- The survival of a block: at most that of three independent rounds. -/
theorem planP_full (hm : 3 ≤ m) (ω : ℝ) (hπ : π 0 ≠ 0) :
    planP (fsdWeight ω) π (3 * m) =
      awP ω π m ^ 3 - ((1 - ω) / m) ^ 6 * gainAt π m := by
  rw [show 3 * m = m + m + m by ring, planP_late hm ω hπ]; ring

theorem fsd_timeAt (hm : 3 ≤ m) {ω : unitInterval} (hω : (ω : ℝ) < 1) (hπ : π 0 ≠ 0)
    (hg : 0 ≤ gainAt π m) :
    expectedTimeAt π (firstSameOrDifferent ω m hm) =
      ENNReal.ofReal ((∑ t ∈ Finset.range (3 * m), planP (fsdWeight ω) π t) /
        (1 - planP (fsdWeight ω) π (3 * m))) := by
  have : IsProbabilityMeasure (choiceLaw (T := Tours m) (fsdWeight (m := m) ω)) :=
    isProbabilityMeasure_choiceLaw (fsdWeight_nonneg hm ω) (fsdWeight_sum hm ω)
  unfold firstSameOrDifferent
  rw [expectedTimeAt_ofSteps]
  refine tsum_missProb_repeatLaw π (by omega) fsdBlock _
    (planP_nonneg (fsdWeight_nonneg hm ω) π)
    (planP_spec (fsdWeight_nonneg hm ω) (fsdWeight_sum hm ω) π) ?_
  rw [planP_full hm ω hπ]
  have h1 := pow_lt_one₀ (awP_nonneg ω π m) (awP_full_lt hm hω hπ) three_ne_zero
  have h2 : (0 : ℝ) ≤ ((1 - ω) / m) ^ 6 * gainAt π m :=
    mul_nonneg (by have := ω.2.2; have : (0 : ℝ) ≤ 1 - ω := by linarith
                   positivity) hg
  linarith

end Time

/-- The arithmetic of two renewal times: a gain in each round is a gain in the time. -/
theorem renewal_gain {A b κ G g : ℝ} (hA : 1 ≤ A) (hb0 : 0 ≤ b) (hb : b < 1) (hκ : 0 ≤ κ)
    (hG : 0 ≤ G) (hg : 0 ≤ g) (hbF : 0 ≤ b ^ 3 - κ * g) :
    ((1 + b + b ^ 2) * A - κ * G) / (1 - (b ^ 3 - κ * g)) + κ * (G + g) ≤ A / (1 - b) := by
  have h1 : 0 < 1 - b := by linarith
  have hb3 : b ^ 3 < 1 := pow_lt_one₀ hb0 hb three_ne_zero
  have hd : 0 < 1 - (b ^ 3 - κ * g) := by
    have := mul_nonneg hκ hg
    linarith
  set E := A / (1 - b) with hE
  have hEA : E * (1 - b) = A := div_mul_cancel₀ _ h1.ne'
  have hE1 : 1 ≤ E := by
    rw [hE, le_div_iff₀ h1]; linarith
  rw [← le_sub_iff_add_le, div_le_iff₀ hd]
  have hx := mul_nonneg hκ hg
  have hy : 0 ≤ κ * (G + g) := mul_nonneg hκ (by linarith)
  have e : (1 + b + b ^ 2) * A = E * (1 - b ^ 3) := by rw [← hEA]; ring
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.mpr hE1) hx, mul_nonneg hy hbF]

theorem expectedTime_add_le {m : ℕ} (hm : 0 < m) {σ σ' : Strategy m} {C : ℝ≥0∞}
    (h : ∀ π : Relabelling m, expectedTimeAt π.1 σ + C ≤ expectedTimeAt π.1 σ') :
    expectedTime σ + C ≤ expectedTime σ' := by
  have h0 : (Fintype.card (Relabelling m) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast card_relabelling_ne_zero hm
  have ht : (Fintype.card (Relabelling m) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have h1 : C = (∑ _π : Relabelling m, C) / (Fintype.card (Relabelling m) : ℝ≥0∞) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, ENNReal.mul_div_cancel_right h0 ht]
  unfold expectedTime
  conv_lhs => rw [h1]
  rw [← ENNReal.add_div, ← Finset.sum_add_distrib]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun π _ => h π) _

theorem expectedTime_add_eq {m : ℕ} (hm : 0 < m) {σ σ' : Strategy m} {C : ℝ≥0∞}
    (h : ∀ π : Relabelling m, expectedTimeAt π.1 σ + C = expectedTimeAt π.1 σ') :
    expectedTime σ + C = expectedTime σ' := by
  have h0 : (Fintype.card (Relabelling m) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast card_relabelling_ne_zero hm
  have ht : (Fintype.card (Relabelling m) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have h1 : C = (∑ _π : Relabelling m, C) / (Fintype.card (Relabelling m) : ℝ≥0∞) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, ENNReal.mul_div_cancel_right h0 ht]
  unfold expectedTime
  conv_lhs => rw [h1]
  rw [← ENNReal.add_div, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun π _ => h π]

/-- The expected time of the Anderson-Weber strategy is finite for every waiting probability below
one. -/
theorem andersonWeber_finite {m : ℕ} (hm : 3 ≤ m) {ω : unitInterval} (hω : (ω : ℝ) < 1) :
    expectedTime (andersonWeber ω m) < ∞ := by
  have : NeZero m := ⟨by omega⟩
  unfold expectedTime
  refine ENNReal.div_lt_top (ENNReal.sum_lt_top.mpr fun π _ => ?_).ne
    (by exact_mod_cast card_relabelling_ne_zero (show 0 < m by omega))
  rw [andersonWeber_timeAt hm hω π.2]
  exact ENNReal.ofReal_lt_top

/-- **A gain of order `n⁻⁵` for every `n ≥ 5`** (stronger than the paper's `n⁻⁸`):
`E[FSD(ω)] + 12 (m³ - 2 m² - 16) (1 - ω)⁶ / (m⁶ (m - 1) (m - 2)) ≤ E[AW(ω)]`, with `m = n - 1`. -/
theorem fsd_gain_strong {m : ℕ} (hm : 4 ≤ m) {ω : unitInterval} (hω : (ω : ℝ) < 1) :
    expectedTime (firstSameOrDifferent ω m (by omega)) +
        ENNReal.ofReal (((1 - ω) / m) ^ 6 * (3 * gainConst m)) ≤
      expectedTime (andersonWeber ω m) := by
  have : NeZero m := ⟨by omega⟩
  refine expectedTime_add_le (by omega) fun π => ?_
  obtain ⟨π, hπ⟩ := π
  have hK := gainConst_pos hm
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hg : ∀ s ≤ m, 0 ≤ gainAt π s := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · rw [gainAt_zero (by omega)]
    · refine le_trans (mul_nonneg hK.le ?_) ((gainAt_ge hm hπ).2 s h0 hs)
      apply div_nonneg <;> linarith
  have hω0 : (0 : ℝ) ≤ 1 - ω := by linarith
  have hκ : (0 : ℝ) ≤ ((1 - ω) / m) ^ 6 := by positivity
  have hG : 0 ≤ ∑ s ∈ Finset.range m, gainAt π s :=
    Finset.sum_nonneg fun s hs => hg s (Finset.mem_range.mp hs).le
  have hA : 1 ≤ ∑ s ∈ Finset.range m, awP ω π s := by
    have := Finset.single_le_sum (f := fun s => awP ω π s) (fun s _ => awP_nonneg ω π s)
      (Finset.mem_range.mpr (show 0 < m by omega))
    simpa only [awP_zero] using this
  have hbF : 0 ≤ awP ω π m ^ 3 - ((1 - (ω : ℝ)) / m) ^ 6 * gainAt π m := by
    rw [← planP_full (by omega) (ω : ℝ) hπ]
    exact planP_nonneg (fsdWeight_nonneg (by omega) ω) π _
  have hsum := sum_gainAt_ge hm hπ
  rw [Finset.sum_range_succ] at hsum
  have key := renewal_gain hA (awP_nonneg ω π m) (awP_full_lt (by omega) hω hπ) hκ hG
    (hg m le_rfl) hbF
  simp only
  rw [fsd_timeAt (by omega) hω hπ (hg m le_rfl), andersonWeber_timeAt (by omega) hω hπ,
    planP_full (by omega) _ hπ, planP_sum (by omega) _ hπ, ← ENNReal.ofReal_add _ (by positivity)]
  · refine ENNReal.ofReal_le_ofReal (le_trans ?_ key)
    have := mul_le_mul_of_nonneg_left hsum hκ
    linarith
  · rw [← planP_full (by omega) (ω : ℝ) hπ, ← planP_sum (by omega) (ω : ℝ) hπ]
    refine div_nonneg (Finset.sum_nonneg fun t _ =>
      planP_nonneg (fsdWeight_nonneg (by omega) ω) π _) ?_
    rw [planP_full (by omega) _ hπ]
    have h1 := pow_lt_one₀ (awP_nonneg ω π m) (awP_full_lt (by omega) hω hπ) three_ne_zero
    have := mul_nonneg hκ (hg m le_rfl)
    linarith

/-- **[Cembrano2026Faster], Theorem 1, for `n ≥ 5`**: with the same waiting probability `ω < 1`, the
strategy First-Same-or-Different meets earlier in expectation than the Anderson-Weber strategy, by
at least `483 (1 - ω)⁶ / (n - 1)⁸`.  Here `n = m + 1`. -/
theorem cembrano2026Faster_theorem1 {m : ℕ} (hm : 4 ≤ m) {ω : unitInterval} (hω : (ω : ℝ) < 1) :
    expectedTime (firstSameOrDifferent ω m (by omega)) +
        ENNReal.ofReal (483 * (1 - ω) ^ 6 / (m : ℝ) ^ 8) ≤
      expectedTime (andersonWeber ω m) := by
  refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) (fsd_gain_strong hm hω)
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have m1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have m2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have m0 : (0 : ℝ) < m := by linarith
  have hω0 : (0 : ℝ) ≤ 1 - ω := by linarith
  have h : 483 / (m : ℝ) ^ 2 ≤ 3 * gainConst m := by
    unfold gainConst
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, (m : ℝ) = x + 4 := ⟨m - 4, by ring⟩
    have x0 : 0 ≤ x := by linarith
    rw [hx]
    have : 3 * (4 * ((x + 4) ^ 3 - 2 * (x + 4) ^ 2 - 16)) * (x + 4) ^ 2 -
        483 * ((x + 4 - 1) * (x + 4 - 2)) =
        12 * x ^ 5 + 216 * x ^ 4 + 1536 * x ^ 3 + 4701 * x ^ 2 + 5265 * x + 174 := by ring
    have : (0 : ℝ) ≤ 12 * x ^ 5 + 216 * x ^ 4 + 1536 * x ^ 3 + 4701 * x ^ 2 + 5265 * x + 174 := by
      positivity
    linarith
  calc 483 * (1 - (ω : ℝ)) ^ 6 / (m : ℝ) ^ 8
      = ((1 - ω) / m) ^ 6 * (483 / (m : ℝ) ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- **[Cembrano2026Faster], Theorem 1, for `n = 4`**: the exact difference of the expected times,
`8 (1 - ω)⁶ / (81 (8 - (3 ω² - 2 ω + 1)³))`. -/
theorem cembrano2026Faster_theorem1_four {ω : unitInterval} (hω : (ω : ℝ) < 1) :
    expectedTime (firstSameOrDifferent ω 3 le_rfl) +
        ENNReal.ofReal (8 * (1 - ω) ^ 6 / (81 * (8 - (3 * (ω : ℝ) ^ 2 - 2 * ω + 1) ^ 3))) =
      expectedTime (andersonWeber ω 3) := by
  refine expectedTime_add_eq (by omega) fun π => ?_
  obtain ⟨π, hπ⟩ := π
  simp only
  obtain ⟨p, φ, h1, _⟩ := exists_match hπ
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_letters le_rfl p
  obtain ⟨v1, v2, v3, v4⟩ := startMiss_three hc
  have v5 : ∀ s, startMiss p s c d = 1 := fun s => le_antisymm (startMiss_le_one _ _ _ _) (by
    have := two_div_le_startMiss hc hd hcd le_rfl s
    norm_num at this
    exact this)
  have v6 : startMiss p 1 p c = 1 := startMiss_one hc.symm
  have v7 : startMiss p 1 p p = 1 := startMiss_one_self p
  have g1 : gainAt π 1 = 9 / 2 := by
    rw [gainAt_eq le_rfl h1 hc hd hcd one_pos (by omega), v3, v4, v5, v5, v6, v7]
    norm_num [gainForm]
  have g2 : gainAt π 2 = 9 / 2 := by
    rw [gainAt_eq le_rfl h1 hc hd hcd two_pos (by omega), v1, v2, v3, v4, v5, v5]
    norm_num [gainForm]
  have g3 : gainAt π 3 = 0 := by
    rw [gainAt_eq le_rfl h1 hc hd hcd three_pos le_rfl, v3, v4, v5]
    norm_num [gainForm]
  have hP : awP ω π 3 = (3 * (ω : ℝ) ^ 2 - 2 * ω + 1) / 2 := by
    rw [awP_full _ hπ h1]
    have hs : ∑ a, ∑ b, startMiss p 3 a b = 9 / 2 := by
      have hk : ∀ a b, startMiss p 3 a b = kern p (1 / 2) (1 / 2) 1 a b := fun a b => by
        rw [startMiss_eq_kern hc hd hcd three_pos a b, v3, v4, v5]
      simp_rw [hk]
      rw [sum_sum_kern]
      norm_num
    rw [hs]
    push_cast
    ring
  have hb0 := awP_nonneg ω π 3
  have hb := awP_full_lt le_rfl hω hπ
  have hb3 := pow_lt_one₀ hb0 hb three_ne_zero
  rw [fsd_timeAt le_rfl hω hπ (by rw [g3]), andersonWeber_timeAt le_rfl hω hπ,
    planP_full le_rfl _ hπ, planP_sum le_rfl _ hπ, g3, mul_zero, sub_zero]
  have hG : ∑ s ∈ Finset.range 3, gainAt π s = 9 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, g1, g2,
      gainAt_zero le_rfl]
    norm_num
  rw [hG]
  set b := awP ω π 3 with hbdef
  set A := ∑ s ∈ Finset.range 3, awP ω π s with hA
  have e8 : 8 - (3 * (ω : ℝ) ^ 2 - 2 * ω + 1) ^ 3 = 8 * (1 - b ^ 3) := by rw [hP]; ring
  have d1 : 0 < 1 - b ^ 3 := by linarith
  have d2 : 0 < 1 - b := by linarith
  have hω0 : (0 : ℝ) < 1 - ω := by linarith
  rw [e8, ← ENNReal.ofReal_add _ (by positivity)]
  · congr 1
    have hA' : A / (1 - b) = (1 + b + b ^ 2) * A / (1 - b ^ 3) := by
      rw [div_eq_div_iff d2.ne' d1.ne']; ring
    rw [hA']
    push_cast
    field_simp
    ring
  · have := planP_sum (m := 3) le_rfl (ω : ℝ) hπ
    rw [hG] at this
    rw [← this]
    exact div_nonneg (Finset.sum_nonneg fun t _ =>
      planP_nonneg (fsdWeight_nonneg le_rfl ω) π _) d1.le

end MobilityMatters.Survey.SymmetricRendezvousSearch.Locations
