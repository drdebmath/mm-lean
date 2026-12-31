module

public import MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsModel

@[expose] public section

/-!
# Rounds of the `n`-location rendezvous and the Anderson-Weber bound (hub task #7287)

The cost of a pair of openings (`pairCost`), averages over the position of a location in a uniform
tour, and the expected time of the Anderson-Weber strategy.

| Source | Lean | Status |
|---|---|---|
| [Cembrano2026Asymptotics] Lemma 2, p. 7: `E[T] ≤ c n + o(n)` for waiting probability `θ` | `andersonWeber_expectedTime_le` (with `O(1)` in place of `o(n)`) | PROVED |
| Lemma 2, p. 7: `E[T] ≥ c n - o(n)` for waiting probability `θ` | `le_andersonWeber_expectedTime` (with `O(1)`) | PROVED |
| Lemma 2, p. 7: no other waiting probability is better in the limit | none | NOT STATED |
| p. 7: one round with continuation cost `c` costs `c` at `θ` | `aw_balance` | PROVED |
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.Locations

open MeasureTheory MobilityMatters.Formalization
open scoped ENNReal BigOperators

/-! ### The cost of a pair of openings -/

section Pair

variable {U T : Type} [Fintype T] {m : ℕ}

theorem RoundMiss.mono {Ω : Type} {π : Equiv.Perm (Label m)} {B : Ω → ℕ → Label m} {t t' : ℕ}
    {a b : Ω} (h : RoundMiss π B t' a b) (ht : t ≤ t') : RoundMiss π B t a b :=
  fun s hs => h s (by omega)

theorem roundMiss_symm {Ω : Type} (π : Equiv.Perm (Label m)) (B : Ω → ℕ → Label m) (t : ℕ)
    (a b : Ω) : RoundMiss π B t a b ↔ RoundMiss π.symm B t b a := by
  refine forall_congr' fun s => forall_congr' fun _ => not_congr ?_
  rw [Equiv.eq_symm_apply, eq_comm]

/-- The time two players spend in the first `L` steps, plus `W` if they do not meet there. -/
noncomputable def pathCost {Ω : Type} (π : Equiv.Perm (Label m)) (B : Ω → ℕ → Label m) (L : ℕ)
    (W : ℝ) (a b : Ω) : ℝ :=
  ∑ t ∈ Finset.range L, ind (RoundMiss π B t a b) + ind (RoundMiss π B L a b) * W

/-- The probability that the openings `u` and `u'` do not meet in `t` steps. -/
noncomputable def pairMiss (π : Equiv.Perm (Label m)) (B : Choice U T → ℕ → Label m) (u u' : U)
    (t : ℕ) : ℝ := 𝔼 τ : T, 𝔼 τ' : T, ind (RoundMiss π B t ⟨u, τ⟩ ⟨u', τ'⟩)

/-- The expected cost of the openings `u` and `u'`. -/
noncomputable def pairCost (π : Equiv.Perm (Label m)) (B : Choice U T → ℕ → Label m) (L : ℕ)
    (W : ℝ) (u u' : U) : ℝ := 𝔼 τ : T, 𝔼 τ' : T, pathCost π B L W ⟨u, τ⟩ ⟨u', τ'⟩

theorem pairCost_eq (π : Equiv.Perm (Label m)) (B : Choice U T → ℕ → Label m) (L : ℕ) (W : ℝ)
    (u u' : U) : pairCost π B L W u u' =
      ∑ t ∈ Finset.range L, pairMiss π B u u' t + pairMiss π B u u' L * W := by
  unfold pairCost pathCost pairMiss
  simp only [Finset.expect_add_distrib, Finset.expect_sum_comm, Finset.expect_mul]

theorem pairCost_symm (π : Equiv.Perm (Label m)) (B : Choice U T → ℕ → Label m) (L : ℕ) (W : ℝ)
    (u u' : U) : pairCost π B L W u u' = pairCost π.symm B L W u' u := by
  unfold pairCost
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun τ _ => Finset.expect_congr rfl fun τ' _ => ?_
  unfold pathCost
  simp only [roundMiss_symm π]

theorem pairMiss_nonneg (π : Equiv.Perm (Label m)) (B : Choice U T → ℕ → Label m) (u u' : U)
    (t : ℕ) : 0 ≤ pairMiss π B u u' t :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => ind_nonneg _

theorem avg_mono {ι : Type} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    𝔼 i, f i ≤ 𝔼 i, g i := Finset.expect_le_expect fun i _ => h i

theorem avg_le {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) :
    𝔼 i, f i ≤ c := Finset.expect_le Finset.univ_nonempty fun i _ => h i

theorem pairMiss_le_one [Nonempty T] (π : Equiv.Perm (Label m)) (B : Choice U T → ℕ → Label m)
    (u u' : U) (t : ℕ) : pairMiss π B u u' t ≤ 1 :=
  avg_le fun _ => avg_le fun _ => ind_le_one _

theorem pairMiss_anti (π : Equiv.Perm (Label m)) (B : Choice U T → ℕ → Label m) (u u' : U)
    {t t' : ℕ} (h : t ≤ t') : pairMiss π B u u' t' ≤ pairMiss π B u u' t :=
  avg_mono fun _ => avg_mono fun _ => ind_mono fun hm => hm.mono h

/-- The survival probability of the first `t` steps of a round, for the weights `w`. -/
noncomputable def roundP [Fintype U] (w : U → ℝ) (π : Equiv.Perm (Label m))
    (B : Choice U T → ℕ → Label m) (t : ℕ) : ℝ :=
  ∑ u, ∑ u', w u * w u' * pairMiss π B u u' t

theorem roundP_nonneg [Fintype U] {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (π : Equiv.Perm (Label m))
    (B : Choice U T → ℕ → Label m) (t : ℕ) : 0 ≤ roundP w π B t :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun u' _ =>
    mul_nonneg (mul_nonneg (hw u) (hw u')) (pairMiss_nonneg _ _ _ _ _)

theorem roundP_spec [Fintype U] [Nonempty T] {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (h1 : ∑ u, w u = 1)
    (π : Equiv.Perm (Label m)) (B : Choice U T → ℕ → Label m) (t : ℕ) :
    ((choiceLaw w).prod (choiceLaw w)) {q | RoundMiss π B t q.1 q.2} =
      ENNReal.ofReal (roundP w π B t) := choiceLaw_prod_apply hw h1 _

theorem roundP_total [Fintype U] (w : U → ℝ) (π : Equiv.Perm (Label m))
    (B : Choice U T → ℕ → Label m) (L : ℕ) (W : ℝ) :
    ∑ t ∈ Finset.range L, roundP w π B t + roundP w π B L * W =
      ∑ u, ∑ u', w u * w u' * pairCost π B L W u u' := by
  unfold roundP
  rw [Finset.sum_comm, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [pairCost_eq, mul_add, Finset.mul_sum, mul_assoc]

variable {Ω : Type} {π : Equiv.Perm (Label m)} {B : Ω → ℕ → Label m} {L : ℕ} {W : ℝ} {a b : Ω}

theorem pathCost_le (hW : 0 ≤ W) : pathCost π B L W a b ≤ L + W := by
  unfold pathCost
  refine add_le_add ?_ (mul_le_of_le_one_left hW (ind_le_one _))
  refine (Finset.sum_le_sum fun t _ => ind_le_one _).trans ?_
  simp

/-- A meeting at step `s` (counted from `0`) costs at most `s + 1`. -/
theorem pathCost_le_of_meet {s : ℕ} (hs : s < L) (h : B a s = π (B b s)) :
    pathCost π B L W a b ≤ s + 1 := by
  have h0 : ∀ t, s + 1 ≤ t → ind (RoundMiss π B t a b) = 0 := fun t ht =>
    ind_false fun hm => hm s (by omega) h
  unfold pathCost
  rw [h0 L hs, zero_mul, add_zero]
  have h1 : ∑ t ∈ Finset.range (s + 1), ind (RoundMiss π B t a b) =
      ∑ t ∈ Finset.range L, ind (RoundMiss π B t a b) := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr hs) fun t _ ht => ?_
    exact h0 t (by simpa using ht)
  rw [← h1]
  refine (Finset.sum_le_sum fun t _ => ind_le_one _).trans ?_
  simp

/-- The cost after the first `k` steps is paid only when these are missed. -/
theorem pathCost_split {k : ℕ} (hk : k ≤ L) {R : ℝ}
    (h : RoundMiss π B k a b → pathCost π B L W a b ≤ k + R) :
    pathCost π B L W a b ≤
      ∑ t ∈ Finset.range k, ind (RoundMiss π B t a b) + ind (RoundMiss π B k a b) * R := by
  by_cases hm : RoundMiss π B k a b
  · refine (h hm).trans (le_of_eq ?_)
    rw [ind_true hm, one_mul, Finset.sum_congr rfl fun t ht =>
      ind_true (hm.mono (Finset.mem_range.mp ht).le)]
    simp
  · have h0 : ∀ t, k ≤ t → ind (RoundMiss π B t a b) = 0 := fun t ht =>
      ind_false fun h' => hm (h'.mono ht)
    unfold pathCost
    rw [h0 L hk, ind_false hm, zero_mul, zero_mul]
    refine le_of_eq (congrArg (· + (0 : ℝ)) (Finset.sum_subset
      (Finset.range_subset_range.mpr hk) fun t _ ht => ?_).symm)
    exact h0 t (by simpa using ht)

end Pair

/-! ### Averages over positions -/

theorem card_below {m t : ℕ} (ht : t ≤ m) :
    (Finset.univ.filter fun i : Fin m => (i : ℕ) < t).card = t := by
  rw [← Finset.card_range t]
  refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    have := Finset.mem_range.mp hj
    exact ⟨⟨j, by omega⟩, by simpa using this, rfl⟩

theorem expect_below {m a : ℕ} (ha : a ≤ m) :
    𝔼 i : Fin m, ind ((i : ℕ) < a) = (a : ℝ) / m := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  congr 1
  have h := card_below ha
  rw [Finset.card_filter] at h
  have h' := congrArg (Nat.cast (R := ℝ)) h
  push_cast at h'
  rw [← h']
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < a <;> simp [ind, hi]

theorem expect_above {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) :
    𝔼 i : Fin m, ind (a ≤ (i : ℕ)) = ((m : ℝ) - a) / m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h : 𝔼 i : Fin m, (ind ((i : ℕ) < a) + ind (a ≤ (i : ℕ))) = 1 := by
    rw [Finset.expect_congr rfl (g := fun _ => (1 : ℝ)), Fintype.expect_const]
    intro i _
    by_cases hi : (i : ℕ) < a
    · rw [ind_true hi, ind_false (not_le.mpr hi), add_zero]
    · rw [ind_false hi, ind_true (not_lt.mp hi), zero_add]
  rw [Finset.expect_add_distrib, expect_below ha] at h
  rw [sub_div, div_self m0.ne']
  linarith

theorem sum_first_ite {h : ℕ} (D : ℝ) {n : ℕ} (hn : h ≤ n) :
    ∑ p ∈ Finset.range n, (if p < h then (p : ℝ) + 1 else D) =
      (h : ℝ) * (h + 1) / 2 + ((n : ℝ) - h) * D := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_congr rfl fun p hp => ite_eq_left (Finset.mem_range.mp hp), sub_self, zero_mul,
      add_zero]
    induction h with
    | zero => simp
    | succ h ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_right (by omega)]
    push_cast; ring

theorem expect_first_ite {m h : ℕ} (hh : h ≤ m) (D : ℝ) :
    𝔼 i : Fin m, (if (i : ℕ) < h then ((i : ℕ) : ℝ) + 1 else D) =
      ((h : ℝ) * (h + 1) / 2 + ((m : ℝ) - h) * D) / m := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_first_ite D hh,
    ← Fin.sum_univ_eq_sum_range (fun p => if p < h then (p : ℝ) + 1 else D)]

theorem expect_pos_succ {m : ℕ} (hm : 1 ≤ m) :
    𝔼 i : Fin m, (((i : ℕ) : ℝ) + 1) = ((m : ℝ) + 1) / 2 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := expect_first_ite (le_refl m) 0
  rw [Finset.expect_congr rfl (g := fun i : Fin m => ((i : ℕ) : ℝ) + 1)
    fun i _ => ite_eq_left i.2] at h
  rw [h]; field_simp; ring

/-! ### The other player's tour, in the private labels of the player -/

section Target

variable {m : ℕ} (π : Equiv.Perm (Label m))

/-- The location that the other player visits at position `i` of the tour `e`, in the player's own
labels; `none` when it is the player's home. -/
def target (e : Equiv.Perm (Fin m)) (i : Fin m) : Option (Fin m) :=
  if h : π (e i).succ = 0 then none else some ((π (e i).succ).pred h)

theorem target_eq_some {e : Equiv.Perm (Fin m)} {i v : Fin m} :
    target π e i = some v ↔ v.succ = π (e i).succ := by
  unfold target
  by_cases h : π (e i).succ = 0
  · simp only [h, dite_true, reduceCtorEq, false_iff]
    exact Fin.succ_ne_zero v
  · simp only [h, dite_false, Option.some.injEq]
    constructor
    · rintro rfl; exact Fin.succ_pred _ h
    · intro hv
      apply Fin.succ_injective
      rw [Fin.succ_pred, hv]

theorem target_eq_none {e : Equiv.Perm (Fin m)} {i : Fin m} :
    target π e i = none ↔ π (e i).succ = 0 := by
  unfold target
  by_cases h : π (e i).succ = 0 <;> simp [h]

theorem isTour_target (e : Equiv.Perm (Fin m)) : IsTour (target π e) where
  inj i j v hi hj := by
    rw [target_eq_some] at hi hj
    exact e.injective (Fin.succ_injective _ (π.injective (hi.symm.trans hj)))
  home i j hi hj := by
    rw [target_eq_none] at hi hj
    exact e.injective (Fin.succ_injective _ (π.injective (hi.trans hj.symm)))

/-- The constant of one simultaneous tour. -/
noncomputable def missConst : ℝ := tourConst + 1

theorem missConst_ge : 26 ≤ missConst := by have := tourConst_ge; unfold missConst; linarith

/-- The bound on the survival of `t` steps of a simultaneous tour. -/
noncomputable def missBound (m t : ℕ) : ℝ := Real.exp (-((t : ℝ) / m)) + missConst / m

theorem joint_le {P : Equiv.Perm (Fin m) → Prop} (hm : 1 ≤ m) (κ e : Equiv.Perm (Fin m)) {t : ℕ}
    (ht : t ≤ m)
    (hP : ∀ σ, P σ → ∀ i : Fin m, (i : ℕ) < t → (σ (κ i)).succ ≠ π (e i).succ) :
    𝔼 σ, ind (P σ) ≤ missBound m t := by
  have := tour_miss_le (P := P) (I := Finset.univ.filter fun i : Fin m => (i : ℕ) < t) hm κ
    (isTour_target π e) fun σ hσ i hi h =>
      hP σ hσ i (Finset.mem_filter.mp hi).2 ((target_eq_some π).mp h)
  rwa [card_below ht] at this

theorem sum_missBound_le (hm : 1 ≤ m) :
    ∑ t ∈ Finset.range m, missBound m t ≤ m * (1 - Real.exp (-1)) + 1 + missConst := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold missBound
  have h := sum_exp_le hm m
  rw [div_self m0.ne'] at h
  rw [Finset.sum_add_distrib]
  have : ∑ _t ∈ Finset.range m, missConst / (m : ℝ) = missConst := by
    simp; field_simp
  linarith

theorem missBound_self (hm : 1 ≤ m) : missBound m m = Real.exp (-1) + missConst / m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold missBound; rw [div_self m0.ne']

variable {π}

theorem exists_home (hπ : π 0 ≠ 0) : ∃ z : Fin m, π z.succ = 0 := by
  obtain ⟨z, hz⟩ := Fin.exists_succ_eq.mpr (show π.symm 0 ≠ 0 from fun h =>
    hπ (by rw [← h, Equiv.apply_symm_apply, h]))
  exact ⟨z, by rw [hz, Equiv.apply_symm_apply]⟩

theorem exists_other (hπ : π 0 ≠ 0) : ∃ z : Fin m, z.succ = π 0 := Fin.exists_succ_eq.mpr hπ

theorem symm_ne (hπ : π 0 ≠ 0) : π.symm 0 ≠ 0 := fun h =>
  hπ (by rw [← h, Equiv.apply_symm_apply, h])

end Target

theorem visit_of_lt {m : ℕ} (e : Equiv.Perm (Fin m)) {i : ℕ} (h : i < m) :
    visit e i = (e ⟨i, h⟩).succ := dite_eq_left h

theorem visit_fin {m : ℕ} (e : Equiv.Perm (Fin m)) (i : Fin m) :
    visit e i = (e i).succ := visit_of_lt e i.2

/-! ### The Anderson-Weber strategy -/

section AW

variable {m : ℕ} {π : Equiv.Perm (Label m)} {W : ℝ}

theorem aw_wait_wait (hW : 0 ≤ W) (_hm : 1 ≤ m) :
    pairCost π (awRound (m := m)) m W .wait .wait ≤ m + W :=
  avg_le fun _ => avg_le fun _ => pathCost_le hW

theorem aw_wait_tour (hπ : π 0 ≠ 0) (hm : 1 ≤ m) :
    pairCost π (awRound (m := m)) m W .wait .tour ≤ ((m : ℝ) + 1) / 2 := by
  obtain ⟨z, hz⟩ := exists_home hπ
  refine avg_le fun σ => ?_
  rw [← expect_pos_succ hm, ← expect_position z]
  refine avg_mono fun σ' => pathCost_le_of_meet (σ'.symm z).2 ?_
  simp [awRound, visit_fin, hz]

theorem aw_tour_wait (hπ : π 0 ≠ 0) (hm : 1 ≤ m) :
    pairCost π (awRound (m := m)) m W .tour .wait ≤ ((m : ℝ) + 1) / 2 := by
  rw [pairCost_symm]; exact aw_wait_tour (symm_ne hπ) hm

theorem aw_tour_tour_miss (hm : 1 ≤ m) {t : ℕ} (ht : t ≤ m) :
    pairMiss π (awRound (m := m)) .tour .tour t ≤ missBound m t := by
  unfold pairMiss
  rw [Finset.expect_comm]
  refine avg_le fun σ' => joint_le π hm 1 σ' ht fun σ h i hi => ?_
  have := h i hi
  simpa [awRound, visit_fin] using this

theorem aw_tour_tour (hm : 1 ≤ m) (hW : 0 ≤ W) :
    pairCost π (awRound (m := m)) m W .tour .tour ≤
      m * (1 - Real.exp (-1)) + 1 + missConst + (Real.exp (-1) + missConst / m) * W := by
  rw [pairCost_eq]
  refine add_le_add ((Finset.sum_le_sum fun t ht =>
    aw_tour_tour_miss hm (Finset.mem_range.mp ht).le).trans (sum_missBound_le hm)) ?_
  exact mul_le_mul_of_nonneg_right ((aw_tour_tour_miss hm le_rfl).trans_eq (missBound_self hm)) hW

/-- The additive constant of the bound on the Anderson-Weber strategy. -/
noncomputable def awConst : ℝ := 40 * missConst

/-- The equation behind `c` and `θ` (p. 7): one round with continuation cost `c` costs `c`. -/
theorem aw_balance : awWaitR ^ 2 * (1 + awCoeff) + awWaitR * (1 - awWaitR) +
    (1 - awWaitR) ^ 2 * (1 - Real.exp (-1) + Real.exp (-1) * awCoeff) = awCoeff := by
  have h1 := awWaitR_mul
  have h2 := awCoeff_sq
  obtain ⟨h3, -⟩ := awCoeff_bounds
  have h4 : awCoeff + 1 / 2 ≠ 0 := by linarith
  have h5 : (awCoeff + 1 / 2) * (awWaitR ^ 2 * (1 + awCoeff) + awWaitR * (1 - awWaitR) +
    (1 - awWaitR) ^ 2 * (1 - Real.exp (-1) + Real.exp (-1) * awCoeff) - awCoeff) = 0 := by
    have e : Real.exp (-1) * awCoeff = awCoeff ^ 2 + Real.exp (-1) - 3 / 4 := by linarith
    rw [show 1 - Real.exp (-1) + Real.exp (-1) * awCoeff = awCoeff ^ 2 + 1 / 4 by linarith]
    have : awWaitR ^ 2 * (1 + awCoeff) + awWaitR * (1 - awWaitR) +
        (1 - awWaitR) ^ 2 * (awCoeff ^ 2 + 1 / 4) - awCoeff =
        (awWaitR * (awCoeff + 1 / 2) - (awCoeff - 1 / 2)) ^ 2 := by ring
    rw [this, h1]; ring
  have := (mul_eq_zero.mp h5).resolve_left h4
  linarith

theorem aw_arith {M K C c θ E x1 x2 x3 x4 : ℝ} (M1 : 1 ≤ M) (K0 : 26 ≤ K) (hC : C = 40 * K)
    (W0 : 0 ≤ c * M + C) (c1 : 0.8288 < c) (c2 : c < 0.829) (t1 : 0.247 < θ) (t2 : θ < 0.248)
    (e1 : 0.3678 < E) (e2 : E < 0.3679)
    (hbal : θ ^ 2 * (1 + c) + θ * (1 - θ) + (1 - θ) ^ 2 * (1 - E + E * c) = c)
    (a1 : x1 ≤ M + (c * M + C)) (a2 : x2 ≤ (M + 1) / 2) (a3 : x3 ≤ (M + 1) / 2)
    (a4 : x4 ≤ M * (1 - E) + 1 + K + (E + K / M) * (c * M + C))
    (a4' : x4 ≤ M + (c * M + C)) :
    θ * θ * x1 + θ * (1 - θ) * x2 + ((1 - θ) * θ * x3 + (1 - θ) * (1 - θ) * x4) ≤ c * M + C := by
  have θ0 : 0 ≤ θ := by linarith
  have θ1 : 0 ≤ 1 - θ := by linarith
  have b1 := mul_le_mul_of_nonneg_left a1 (mul_nonneg θ0 θ0)
  have b2 := mul_le_mul_of_nonneg_left a2 (mul_nonneg θ0 θ1)
  have b3 := mul_le_mul_of_nonneg_left a3 (mul_nonneg θ1 θ0)
  rcases le_total M (10 * K) with hs | hs
  · have b4 := mul_le_mul_of_nonneg_left a4' (mul_nonneg θ1 θ1)
    have b5 : θ * (1 - θ) * ((M + 1) / 2) ≤ θ * (1 - θ) * M :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg θ0 θ1)
    have b6 : (0.37 : ℝ) ≤ 2 * (θ * (1 - θ)) := by nlinarith
    have b7 : M ≤ 0.37 * (c * M + C) := by rw [hC]; nlinarith
    have b8 := mul_le_mul_of_nonneg_right b6 W0
    nlinarith
  · have b4 := mul_le_mul_of_nonneg_left a4 (mul_nonneg θ1 θ1)
    have hKM : K / M ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hKM0 : 0 ≤ K / M := div_nonneg (by linarith) (by linarith)
    have hKMM : K / M * M = K := div_mul_cancel₀ K (by linarith)
    have b5 : (E + K / M) * (c * M + C) = E * c * M + E * C + c * K +
        K / M * C := by
      have : (E + K / M) * (c * M + C) = E * c * M + E * C + c * (K / M * M) +
        K / M * C := by ring
      rw [this, hKMM]
    rw [b5] at b4
    have C0 : 0 ≤ C := by rw [hC]; linarith
    have b6 : K / M * C ≤ 1 / 10 * C := mul_le_mul_of_nonneg_right hKM C0
    have b7 : c * K ≤ 1 * K := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have s0 : (1 - θ) * (1 - θ) ≤ 0.568 := by
      have := mul_le_mul (show 1 - θ ≤ 0.753 by linarith) (show 1 - θ ≤ 0.753 by linarith) θ1
        (by norm_num)
      linarith
    have r0 : 0 ≤ E * C + c * K + K / M * C + 1 + K := by
      have h1 := mul_nonneg hKM0 C0
      have h2 := mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ K by linarith)
      have h3 := mul_nonneg (show 0 ≤ E by linarith) C0
      linarith
    have r1 : E * C + c * K + K / M * C + 1 + K ≤ 0.468 * C + 2 * K + 1 := by
      have := mul_le_mul_of_nonneg_right e2.le C0
      linarith
    have b8 : (1 - θ) * (1 - θ) * (E * C + c * K + K / M * C + 1 + K) ≤
        0.568 * (0.468 * C + 2 * K + 1) := mul_le_mul s0 r1 r0 (by norm_num)
    have s1 : θ * θ ≤ 0.0616 := by
      have := mul_le_mul t2.le t2.le θ0 (by norm_num)
      linarith
    have b9 : θ * θ * C ≤ 0.0616 * C := mul_le_mul_of_nonneg_right s1 C0
    have b10 : θ * (1 - θ) ≤ 1 := by
      have := mul_le_mul (show θ ≤ 1 by linarith) (show 1 - θ ≤ 1 by linarith) θ1 (by norm_num)
      linarith
    have b11 : (θ ^ 2 * (1 + c) + θ * (1 - θ) + (1 - θ) ^ 2 * (1 - E + E * c)) * M = c * M := by
      rw [hbal]
    linarith

theorem aw_total_le (hπ : π 0 ≠ 0) (hm : 1 ≤ m) :
    ∑ t ∈ Finset.range m, roundP (roleWeight awWait) π (awRound (m := m)) t +
      roundP (roleWeight awWait) π (awRound (m := m)) m * (awCoeff * m + awConst) ≤
        awCoeff * m + awConst := by
  have M1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have K0 := missConst_ge
  obtain ⟨c1, c2⟩ := awCoeff_bounds
  obtain ⟨t1, t2⟩ := awWaitR_bounds
  obtain ⟨e1, e2⟩ := exp_neg_one_bounds
  have hC : awConst = 40 * missConst := rfl
  have W0 : 0 ≤ awCoeff * m + awConst := by rw [hC]; positivity
  have hbal := aw_balance
  rw [roundP_total]
  simp only [sum_role, roleWeight]
  change awWaitR * awWaitR * _ + awWaitR * (1 - awWaitR) * _ +
    ((1 - awWaitR) * awWaitR * _ + (1 - awWaitR) * (1 - awWaitR) * _) ≤ _
  have a1 := aw_wait_wait (π := π) W0 hm
  have a2 := aw_wait_tour (W := awCoeff * m + awConst) hπ hm
  have a3 := aw_tour_wait (W := awCoeff * m + awConst) hπ hm
  have a4 := aw_tour_tour (π := π) hm W0
  have a4' : pairCost π (awRound (m := m)) m (awCoeff * m + awConst) .tour .tour ≤
      m + (awCoeff * m + awConst) :=
    avg_le fun _ => avg_le fun _ => pathCost_le W0
  exact aw_arith M1 K0 hC W0 c1 c2 t1 t2 e1 e2 hbal a1 a2 a3 a4 a4'

theorem aw_time_le (hπ : π 0 ≠ 0) (hm : 1 ≤ m) :
    ∑' t, missProb π (awSteps m awWait) t ≤ ENNReal.ofReal (awCoeff * m + awConst) := by
  have h0 : 0 ≤ awCoeff * m + awConst := by
    have := awCoeff_bounds.1
    have := missConst_ge
    unfold awConst; positivity
  exact tsum_missProb_repeatLaw_le π hm awRound (awChoice m awWait)
    (roundP_nonneg (roleWeight_nonneg awWait) π awRound)
    (roundP_spec (roleWeight_nonneg awWait) (roleWeight_sum _) π awRound) h0 (aw_total_le hπ hm)

/-- **[Anderson1990Rendezvous], the upper bound** ([Cembrano2026Asymptotics], Lemma 2, p. 7): for
every `n = m + 1 ≥ 2` the Anderson-Weber strategy with waiting probability `θ` meets in expected
time at most `c n + O(1)`. -/
theorem andersonWeber_expectedTime_le (hm : 1 ≤ m) :
    expectedTime (andersonWeber awWait m) ≤ ENNReal.ofReal (awCoeff * (m + 1) + awConst) := by
  refine expectedTime_le fun π => ?_
  unfold andersonWeber
  rw [expectedTimeAt_ofSteps]
  refine (aw_time_le π.2 hm).trans (ENNReal.ofReal_le_ofReal ?_)
  have := awCoeff_bounds.1
  linarith

/-! ### The matching lower bound for the Anderson-Weber strategy -/

theorem aw_wait_wait_eq (hπ : π 0 ≠ 0) :
    pairCost π (awRound (m := m)) m W .wait .wait = m + W := by
  have h : ∀ (σ σ' : Equiv.Perm (Fin m)) (t : ℕ),
      ind (RoundMiss π awRound t ⟨.wait, σ⟩ ⟨.wait, σ'⟩) = 1 := fun σ σ' t =>
    ind_true fun s _ h => hπ h.symm
  unfold pairCost pathCost
  simp only [h]
  simp

/-- The home of the waiting player is met exactly at its position in the tour. -/
theorem aw_wait_tour_miss (_hπ : π 0 ≠ 0) {z : Fin m} (hz : π z.succ = 0)
    (σ σ' : Equiv.Perm (Fin m)) {t : ℕ} (_ht : t ≤ m) :
    RoundMiss π awRound t ⟨.wait, σ⟩ ⟨.tour, σ'⟩ ↔ t ≤ (σ'.symm z : ℕ) := by
  constructor
  · intro h
    by_contra hc
    exact h (σ'.symm z) (not_le.mp hc) (by simp [awRound, visit_fin, hz])
  · intro h s hs he
    have hsm : s < m := by omega
    have e1 : π (σ' ⟨s, hsm⟩).succ = 0 := by
      have he' : (0 : Label m) = π (visit σ' s) := he
      rw [he', visit_of_lt σ' hsm]
    have e2 := Fin.succ_injective _ (π.injective (e1.trans hz.symm))
    rw [← e2, Equiv.symm_apply_apply] at h
    simp only at h
    omega

theorem aw_wait_tour_eq (hπ : π 0 ≠ 0) (hm : 1 ≤ m) :
    pairCost π (awRound (m := m)) m W .wait .tour = ((m : ℝ) + 1) / 2 := by
  refine le_antisymm (aw_wait_tour hπ hm) ?_
  obtain ⟨z, hz⟩ := exists_home hπ
  refine Finset.le_expect Finset.univ_nonempty fun σ _ => ?_
  rw [← expect_pos_succ hm, ← expect_position z]
  refine avg_mono fun σ' => ?_
  have hp := (σ'.symm z).2
  have h0 : ind (RoundMiss π awRound m ⟨.wait, σ⟩ ⟨.tour, σ'⟩) = 0 :=
    ind_false fun h => by have := (aw_wait_tour_miss hπ hz σ σ' le_rfl).mp h; omega
  unfold pathCost
  rw [h0, zero_mul, add_zero]
  have h1 : ∑ t ∈ Finset.range ((σ'.symm z : ℕ) + 1),
      ind (RoundMiss π awRound t ⟨.wait, σ⟩ ⟨.tour, σ'⟩) = ((σ'.symm z : ℕ) : ℝ) + 1 := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · simp
    · intro t ht
      have := Finset.mem_range.mp ht
      exact ind_true ((aw_wait_tour_miss hπ hz σ σ' (by omega)).mpr (by omega))
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
    fun _ _ _ => ind_nonneg _

theorem le_aw_tour_tour_miss (hm : 1 ≤ m) {t : ℕ} (ht : t ≤ m) :
    Real.exp (-((t : ℝ) / m)) - tourConst / m ≤ pairMiss π (awRound (m := m)) .tour .tour t := by
  unfold pairMiss
  rw [Finset.expect_comm]
  refine Finset.le_expect Finset.univ_nonempty fun σ' _ => ?_
  have := le_tour_miss (P := fun σ => RoundMiss π awRound t ⟨.tour, σ⟩ ⟨.tour, σ'⟩)
    (I := Finset.univ.filter fun i : Fin m => (i : ℕ) < t) hm 1 (isTour_target π σ')
    fun σ h s hs he => by
      have hsm : s < m := by omega
      refine h ⟨s, hsm⟩ (by simpa using hs) ((target_eq_some π).mpr ?_)
      have he' : visit σ s = π (visit σ' s) := he
      rwa [visit_of_lt σ hsm, visit_of_lt σ' hsm] at he'
  rwa [card_below ht] at this

theorem le_aw_tour_tour (hm : 1 ≤ m) (hW : 0 ≤ W) :
    m * (1 - Real.exp (-1)) - tourConst + (Real.exp (-1) - tourConst / m) * W ≤
      pairCost π (awRound (m := m)) m W .tour .tour := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [pairCost_eq]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (Finset.sum_le_sum fun t ht =>
      le_aw_tour_tour_miss (π := π) hm (Finset.mem_range.mp ht).le)
    rw [Finset.sum_sub_distrib]
    have h := le_sum_exp hm m
    rw [div_self m0.ne'] at h
    have : ∑ _t ∈ Finset.range m, tourConst / (m : ℝ) = tourConst := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    linarith
  · have := le_aw_tour_tour_miss (π := π) hm (le_refl m)
    rw [div_self m0.ne'] at this
    exact mul_le_mul_of_nonneg_right this hW

/-- The survival probability of one round is less than one. -/
theorem aw_roundP_le (hπ : π 0 ≠ 0) (_hm : 1 ≤ m) :
    roundP (roleWeight awWait) π (awRound (m := m)) m ≤ 0.7 := by
  have h1 := pairMiss_le_one π (awRound (m := m)) .wait .wait m
  have h2 := pairMiss_le_one π (awRound (m := m)) .tour .tour m
  have h3 : pairMiss π (awRound (m := m)) .wait .tour m = 0 := by
    obtain ⟨z, hz⟩ := exists_home hπ
    refine Finset.expect_eq_zero fun σ _ => Finset.expect_eq_zero fun σ' _ => ind_false fun h => ?_
    have := (aw_wait_tour_miss hπ hz σ σ' le_rfl).mp h
    have := (σ'.symm z).2
    omega
  have h4 : pairMiss π (awRound (m := m)) .tour .wait m = 0 := by
    obtain ⟨z, hz⟩ := exists_other hπ
    refine Finset.expect_eq_zero fun σ _ => Finset.expect_eq_zero fun σ' _ => ind_false fun h => ?_
    exact h (σ.symm z) (σ.symm z).2 (by simp [awRound, visit_fin, hz])
  obtain ⟨t1, t2⟩ := awWaitR_bounds
  unfold roundP
  simp only [sum_role, roleWeight, h3, h4]
  change awWaitR * awWaitR * _ + awWaitR * (1 - awWaitR) * 0 +
    ((1 - awWaitR) * awWaitR * 0 + (1 - awWaitR) * (1 - awWaitR) * _) ≤ _
  have a1 := mul_le_mul_of_nonneg_left h1 (mul_self_nonneg awWaitR)
  have a2 := mul_le_mul_of_nonneg_left h2 (mul_self_nonneg (1 - awWaitR))
  nlinarith

theorem le_aw_total (hπ : π 0 ≠ 0) (hm : 1 ≤ m) (hW : 0 ≤ awCoeff * m - 2 * tourConst) :
    awCoeff * m - 2 * tourConst ≤
      ∑ t ∈ Finset.range m, roundP (roleWeight awWait) π (awRound (m := m)) t +
        roundP (roleWeight awWait) π (awRound (m := m)) m * (awCoeff * m - 2 * tourConst) := by
  have M1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) < m := by linarith
  have T0 := tourConst_ge
  obtain ⟨c1, c2⟩ := awCoeff_bounds
  obtain ⟨t1, t2⟩ := awWaitR_bounds
  obtain ⟨e1, e2⟩ := exp_neg_one_bounds
  have hbal := aw_balance
  have hTM : tourConst / m * m = tourConst := div_mul_cancel₀ _ m0.ne'
  have hTM0 : 0 ≤ tourConst / m := div_nonneg (by linarith) m0.le
  have a3 : pairCost π (awRound (m := m)) m (awCoeff * m - 2 * tourConst) .tour .wait =
      ((m : ℝ) + 1) / 2 := by
    rw [pairCost_symm]; exact aw_wait_tour_eq (symm_ne hπ) hm
  rw [roundP_total]
  simp only [sum_role, roleWeight]
  change _ ≤ awWaitR * awWaitR * _ + awWaitR * (1 - awWaitR) * _ +
    ((1 - awWaitR) * awWaitR * _ + (1 - awWaitR) * (1 - awWaitR) * _)
  rw [aw_wait_wait_eq hπ, aw_wait_tour_eq hπ hm, a3]
  have a4 := le_aw_tour_tour (π := π) hm hW
  have b0 : (Real.exp (-1) - tourConst / m) * (awCoeff * m - 2 * tourConst) =
      Real.exp (-1) * awCoeff * m - 2 * (Real.exp (-1) * tourConst) -
        awCoeff * (tourConst / m * m) + 2 * (tourConst / m * tourConst) := by ring
  rw [b0, hTM] at a4
  have b1 : 0 ≤ tourConst / m * tourConst := mul_nonneg hTM0 (by linarith)
  have b2 : awCoeff * tourConst ≤ 0.829 * tourConst :=
    mul_le_mul_of_nonneg_right c2.le (by linarith)
  have b3 : Real.exp (-1) * tourConst ≤ 0.3679 * tourConst :=
    mul_le_mul_of_nonneg_right e2.le (by linarith)
  have a5 : m * (1 - Real.exp (-1) + Real.exp (-1) * awCoeff) - 2.5648 * tourConst ≤
      pairCost π (awRound (m := m)) m (awCoeff * m - 2 * tourConst) .tour .tour := by linarith
  have a6 := mul_le_mul_of_nonneg_left a5 (mul_self_nonneg (1 - awWaitR))
  have s0 : (1 - awWaitR) * (1 - awWaitR) ≤ 0.568 := by nlinarith
  have s1 : awWaitR * awWaitR ≤ 0.0616 := by nlinarith
  have a7 : (1 - awWaitR) * (1 - awWaitR) * (2.5648 * tourConst) ≤ 0.568 * (2.5648 * tourConst) :=
    mul_le_mul_of_nonneg_right s0 (by linarith)
  have a8 : awWaitR * awWaitR * (2 * tourConst) ≤ 0.0616 * (2 * tourConst) :=
    mul_le_mul_of_nonneg_right s1 (by linarith)
  have a9 : 0 ≤ awWaitR * (1 - awWaitR) := mul_nonneg (by linarith) (by linarith)
  have b11 : (awWaitR ^ 2 * (1 + awCoeff) + awWaitR * (1 - awWaitR) +
      (1 - awWaitR) ^ 2 * (1 - Real.exp (-1) + Real.exp (-1) * awCoeff)) * m = awCoeff * m := by
    rw [hbal]
  linarith

theorem le_aw_time (hπ : π 0 ≠ 0) (hm : 1 ≤ m) :
    ENNReal.ofReal (awCoeff * m - 2 * tourConst) ≤ ∑' t, missProb π (awSteps m awWait) t := by
  rcases le_total (awCoeff * m - 2 * tourConst) 0 with h | hW
  · rw [ENNReal.ofReal_of_nonpos h]; exact bot_le
  have hp := roundP_nonneg (roleWeight_nonneg awWait) π (awRound (m := m))
  have hs := roundP_spec (roleWeight_nonneg awWait) (roleWeight_sum _) π (awRound (m := m))
  have hX := tsum_missProb_repeatLaw_eq π hm awRound (awChoice m awWait) hp hs
  change ∑' t, missProb π (awSteps m awWait) t = _ + _ * ∑' t, missProb π (awSteps m awWait) t
    at hX
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (aw_time_le hπ hm)
  obtain ⟨X, hXdef⟩ : ∃ X, X = ∑' t, missProb π (awSteps m awWait) t := ⟨_, rfl⟩
  rw [← hXdef] at hX hfin ⊢
  have hX' := congrArg ENNReal.toReal hX
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun t _ => hp t),
    ENNReal.toReal_ofReal (hp m)] at hX'
  have h1 := le_aw_total hπ hm hW
  have h2 := aw_roundP_le hπ hm
  refine ENNReal.ofReal_le_of_le_toReal ?_
  by_contra hc
  push Not at hc
  nlinarith

/-- **The Anderson-Weber strategy is not faster than claimed** ([Cembrano2026Asymptotics], Lemma 2,
p. 7): with waiting probability `θ` its expected time is at least `c n - O(1)`. -/
theorem le_andersonWeber_expectedTime (hm : 1 ≤ m) :
    ENNReal.ofReal (awCoeff * (m + 1) - (2 * tourConst + 1)) ≤
      expectedTime (andersonWeber awWait m) := by
  refine le_expectedTime hm fun π => ?_
  unfold andersonWeber
  rw [expectedTimeAt_ofSteps]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (le_aw_time π.2 hm)
  have := awCoeff_bounds.2
  linarith

end AW

end MobilityMatters.Survey.SymmetricRendezvousSearch.Locations
