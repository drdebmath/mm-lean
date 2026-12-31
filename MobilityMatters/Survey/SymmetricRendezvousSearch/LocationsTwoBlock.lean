module

public import MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsRounds

@[expose] public section

/-!
# The two-block opening of [Cembrano2026Asymptotics] on `n` locations (hub task #7287)

The strategy `S_δ` of Section 2 (pp. 3-4, Table 1) and an upper bound on its expected time.  A
player cuts the tour of its `m = n - 1` other locations into a first part `B` of `m - a` locations
and a last part `A` of `a = ⌊δ m⌋` locations.  A player who tours in the second round visits `A`
first and `B` last.  The fifth opening `f` waits, tours `A`, waits and tours `B`.  After the opening
of `2 m` steps both players follow the Anderson-Weber strategy.

The program is the source's.  `Reorder m a` holds the orders of the second tour: the uniform
bijections of the positions that put the last part first, which is the same as independent uniform
orders of `A` and of `B`.  Since the first tour is uniform, `A` is a uniform set of `a` locations.

| Source | Lean | Status |
|---|---|---|
| Section 2, pp. 3-4, Table 1: the strategy `S_δ` | `Opening`, `openRound`, `openWeight`, `twoBlock` | DEFINED |
| Lemmas 3 and 4, pp. 8-9: cost of each pair of openings | `open_*` (upper bounds, `O(δ²)` terms rounded up) | PROVED (own form) |
| Theorem 1, p. 3, for `δ = 1/200` | `twoBlock_expectedTime_le` | PROVED |
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.Locations

open MeasureTheory MobilityMatters.Formalization
open scoped ENNReal BigOperators

/-! ### The strategy -/

/-- The five openings of Table 1 (p. 4). -/
inductive Opening where
  /-- wait for two rounds -/
  | ww
  /-- wait, then tour `A` and `B` -/
  | wm
  /-- tour `B` and `A`, then wait -/
  | mw
  /-- tour `B` and `A`, then `A` and `B` in new orders -/
  | mm
  /-- wait, tour `A`, wait, tour `B` -/
  | f
  deriving DecidableEq

instance : Fintype Opening := ⟨{.ww, .wm, .mw, .mm, .f}, fun u => by cases u <;> decide⟩

theorem sum_opening (g : Opening → ℝ) :
    ∑ u, g u = g .ww + (g .wm + (g .mw + (g .mm + g .f))) := by
  rw [show (Finset.univ : Finset Opening) = {.ww, .wm, .mw, .mm, .f} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]

/-- The reorderings of the `m` positions that put the last `a` positions first. -/
abbrev Reorder (m a : ℕ) : Type :=
  {τ : Equiv.Perm (Fin m) // ∀ i : Fin m, (i : ℕ) < a ↔ m - a ≤ (τ i : ℕ)}

/-- The orders a player draws for the opening: a tour, and a reordering for the second tour. -/
abbrev Orders (m a : ℕ) : Type := Equiv.Perm (Fin m) × Reorder m a

theorem nonempty_reorder {m a : ℕ} (ha : a ≤ m) : Nonempty (Reorder m a) := by
  refine ⟨⟨⟨fun i => ⟨if (i : ℕ) < a then i + (m - a) else i - a, ?_⟩,
    fun j => ⟨if (j : ℕ) < m - a then j + a else j - (m - a), ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · have := i.2; split_ifs <;> omega
  · have := j.2; split_ifs <;> omega
  · intro i
    have := i.2
    apply Fin.ext
    simp only
    split_ifs <;> omega
  · intro j
    have := j.2
    apply Fin.ext
    simp only
    split_ifs <;> omega
  · intro i
    have := i.2
    simp only [Equiv.coe_fn_mk]
    split_ifs <;> omega

/-- The order of the second tour: first `A`, then `B`. -/
def order2 {m a : ℕ} (x : Orders m a) : Equiv.Perm (Fin m) := x.2.1.trans x.1

/-- The first `2 m` steps for each opening (Table 1, p. 4). -/
def openRound {m : ℕ} (a : ℕ) (c : Choice Opening (Orders m a)) (s : ℕ) : Label m :=
  match c.opening with
  | .ww => 0
  | .wm => if s < m then 0 else visit (order2 c.order) (s - m)
  | .mw => if s < m then visit c.order.1 s else 0
  | .mm => if s < m then visit c.order.1 s else visit (order2 c.order) (s - m)
  | .f => if s < m - a then 0 else if s < m then visit (order2 c.order) (s - (m - a))
      else if s < m + a then 0 else visit (order2 c.order) (s - m)

/-- The probabilities of the openings (Table 1, p. 4). -/
noncomputable def openWeight (θ : ℝ) : Opening → ℝ
  | .ww => θ ^ 2
  | .wm => 2 / 3 * (θ * (1 - θ))
  | .mw => θ * (1 - θ)
  | .mm => (1 - θ) ^ 2
  | .f => 1 / 3 * (θ * (1 - θ))

theorem openWeight_nonneg (θ : unitInterval) (u : Opening) : 0 ≤ openWeight θ u := by
  have h0 : (0 : ℝ) ≤ θ := θ.2.1
  have h1 : (0 : ℝ) ≤ 1 - θ := sub_nonneg.mpr θ.2.2
  cases u <;> simp only [openWeight] <;> positivity

theorem openWeight_sum (θ : ℝ) : ∑ u, openWeight θ u = 1 := by
  rw [sum_opening]; simp only [openWeight]; ring

/-- The law of the opening and its orders. -/
noncomputable def openChoice (m a : ℕ) : Measure (Choice Opening (Orders m a)) :=
  choiceLaw (openWeight awWait)

theorem isProbabilityMeasure_openChoice {m a : ℕ} (ha : a ≤ m) :
    IsProbabilityMeasure (openChoice m a) := by
  have := nonempty_reorder ha
  exact isProbabilityMeasure_choiceLaw (openWeight_nonneg awWait) (openWeight_sum _)

/-- The steps of `S_δ`: the opening, then the Anderson-Weber strategy. -/
noncomputable def twoBlockSteps (m a : ℕ) : Measure (ℕ → Label m) :=
  glueLaw (2 * m) (openRound a) (openChoice m a) (awSteps m awWait)

theorem isProbabilityMeasure_twoBlockSteps {m a : ℕ} (ha : a ≤ m) :
    IsProbabilityMeasure (twoBlockSteps m a) := by
  have := isProbabilityMeasure_openChoice ha
  exact isProbabilityMeasure_glueLaw _ _ _ _

/-- **The strategy `S_δ`** of [Cembrano2026Asymptotics] (p. 3), with `a = ⌊δ (n - 1)⌋`. -/
noncomputable def twoBlock (m a : ℕ) (ha : a ≤ m) : Strategy m :=
  @ofSteps m (twoBlockSteps m a) (isProbabilityMeasure_twoBlockSteps ha)

/-! ### Averages over the orders -/

section Orders

variable {m a : ℕ}

theorem expect_orders (g : Orders m a → ℝ) :
    𝔼 x, g x = 𝔼 τ : Reorder m a, 𝔼 σ : Equiv.Perm (Fin m), g (σ, τ) := by
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]

variable [Nonempty (Reorder m a)]

theorem expect_order1 (z : Fin m) (g : Fin m → ℝ) :
    𝔼 x : Orders m a, g (x.1.symm z) = 𝔼 i, g i := by
  rw [expect_orders]
  simp only [expect_position z g]
  exact Fintype.expect_const _

theorem expect_order2 (z : Fin m) (g : Fin m → ℝ) :
    𝔼 x : Orders m a, g ((order2 x).symm z) = 𝔼 i, g i := by
  rw [expect_orders]
  have : ∀ τ : Reorder m a, 𝔼 σ : Equiv.Perm (Fin m), g ((order2 (σ, τ)).symm z) = 𝔼 i, g i := by
    intro τ
    have h := expect_position z (fun i => g (τ.1.symm i))
    have h2 : 𝔼 i, g (τ.1.symm i) = 𝔼 i, g i := Fintype.expect_equiv τ.1.symm _ _ fun _ => rfl
    rw [← h2, ← h]
    rfl
  simp only [this]
  exact Fintype.expect_const _

/-- A bound for every reordering is a bound for the orders. -/
theorem expect_orders_le {g : Orders m a → ℝ} {c : ℝ}
    (h : ∀ τ : Reorder m a, 𝔼 σ : Equiv.Perm (Fin m), g (σ, τ) ≤ c) : 𝔼 x, g x ≤ c := by
  rw [expect_orders]; exact avg_le h

/-- The image of a position under a uniform reordering is uniform in its part. -/
theorem expect_reorder_eq (_ha : a ≤ m) (ρ : Reorder m a) (i : Fin m) :
    (𝔼 τ : Reorder m a, ind (τ.1 i = ρ.1 i)) *
      ∑ v : Fin m, ind ((i : ℕ) < a ↔ m - a ≤ (v : ℕ)) ≤ 1 := by
  have hsym : ∀ v : Fin m, ((i : ℕ) < a ↔ m - a ≤ (v : ℕ)) →
      𝔼 τ : Reorder m a, ind (τ.1 i = v) = 𝔼 τ : Reorder m a, ind (τ.1 i = ρ.1 i) := by
    intro v hv
    have hρ := ρ.2 i
    have hcls : ∀ x : Fin m, m - a ≤ ((Equiv.swap (ρ.1 i) v) x : ℕ) ↔ m - a ≤ (x : ℕ) := by
      intro x
      rcases eq_or_ne x (ρ.1 i) with rfl | h1
      · rw [Equiv.swap_apply_left]; exact hv.symm.trans hρ
      rcases eq_or_ne x v with rfl | h2
      · rw [Equiv.swap_apply_right]; exact hρ.symm.trans hv
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine Fintype.expect_equiv (Equiv.subtypeEquiv (Equiv.mulLeft (Equiv.swap (ρ.1 i) v)) ?_)
      _ _ ?_
    · intro τ
      refine forall_congr' fun j => ?_
      rw [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, hcls]
    · intro τ
      have : ((Equiv.swap (ρ.1 i) v) (τ.1 i) = ρ.1 i) ↔ τ.1 i = v := by
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      change ind (τ.1 i = v) = ind ((Equiv.swap (ρ.1 i) v) (τ.1 i) = ρ.1 i)
      rw [this]
  have h1 : ∑ v : Fin m, 𝔼 τ : Reorder m a, ind (τ.1 i = v) = 1 := by
    rw [← Finset.expect_sum_comm]
    rw [Finset.expect_congr rfl (g := fun _ => (1 : ℝ)), Fintype.expect_const]
    intro τ _
    rw [Finset.sum_eq_single (τ.1 i) (fun v _ hv => ind_false (Ne.symm hv)) (by simp)]
    exact ind_true rfl
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hv : (i : ℕ) < a ↔ m - a ≤ (v : ℕ)
  · rw [hsym v hv, ind_true hv, mul_one]
  · rw [ind_false hv, mul_zero]
    exact Finset.expect_nonneg fun _ _ => ind_nonneg _

theorem sum_ind_below {t : ℕ} (hm : 1 ≤ m) (ht : t ≤ m) :
    ∑ v : Fin m, ind ((v : ℕ) < t) = t := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := expect_below ht
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin] at h
  exact (div_left_inj' m0.ne').mp h

theorem sum_ind_above {t : ℕ} (hm : 1 ≤ m) (ht : t ≤ m) :
    ∑ v : Fin m, ind (t ≤ (v : ℕ)) = (m : ℝ) - t := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := expect_above hm ht
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin] at h
  exact (div_left_inj' m0.ne').mp h

/-- Two reorderings agree on at most two positions, on average. -/
theorem expect_overlap_le (hm : 1 ≤ m) (ha : a ≤ m) (ρ : Reorder m a) :
    𝔼 τ : Reorder m a, ∑ i : Fin m, ind (τ.1 i = ρ.1 i) ≤ 2 := by
  rw [Finset.expect_sum_comm]
  have hcast : ((m - a : ℕ) : ℝ) = (m : ℝ) - a := by push_cast [ha]; ring
  have h1 : ∀ i : Fin m, 𝔼 τ : Reorder m a, ind (τ.1 i = ρ.1 i) ≤
      ind ((i : ℕ) < a) * (1 / a) + ind (a ≤ (i : ℕ)) * (1 / ((m : ℝ) - a)) := by
    intro i
    have h := expect_reorder_eq ha ρ i
    by_cases hi : (i : ℕ) < a
    · rw [ind_true hi, ind_false (not_le.mpr hi), one_mul, zero_mul, add_zero]
      have e : ∑ v : Fin m, ind ((i : ℕ) < a ↔ m - a ≤ (v : ℕ)) = a := by
        simp only [hi, true_iff]
        rw [sum_ind_above hm (Nat.sub_le m a), hcast]; ring
      rw [e] at h
      have a0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      rwa [le_div_iff₀ a0]
    · rw [ind_false hi, ind_true (not_lt.mp hi), one_mul, zero_mul, zero_add]
      have e : ∑ v : Fin m, ind ((i : ℕ) < a ↔ m - a ≤ (v : ℕ)) = (m : ℝ) - a := by
        simp only [hi, false_iff, not_le]
        rw [sum_ind_below hm (Nat.sub_le m a), hcast]
      rw [e] at h
      have a0 : (0 : ℝ) < (m : ℝ) - a := by
        have := i.2
        have : (a : ℝ) < m := by exact_mod_cast (show a < m by omega)
        linarith
      rwa [le_div_iff₀ a0]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_ind_below hm ha,
    sum_ind_above hm ha]
  have e1 : (a : ℝ) * (1 / a) ≤ 1 := by rw [mul_one_div]; exact div_self_le_one _
  have e2 : ((m : ℝ) - a) * (1 / ((m : ℝ) - a)) ≤ 1 := by
    rw [mul_one_div]; exact div_self_le_one _
  linarith

end Orders

/-! ### The steps of the openings -/

section Steps

variable {m a : ℕ} (x : Orders m a)

theorem visit_symm (e : Equiv.Perm (Fin m)) (z : Fin m) : visit e (e.symm z) = z.succ := by
  rw [visit_fin, Equiv.apply_symm_apply]

theorem step_ww (s : ℕ) : openRound a ⟨.ww, x⟩ s = 0 := rfl

theorem step_wm_lo {s : ℕ} (h : s < m) : openRound a ⟨.wm, x⟩ s = 0 := by
  simp [openRound, h]

theorem step_wm_hi (j : ℕ) : openRound a ⟨.wm, x⟩ (m + j) = visit (order2 x) j := by
  simp [openRound]

theorem step_mw_lo {s : ℕ} (h : s < m) : openRound a ⟨.mw, x⟩ s = visit x.1 s := by
  simp [openRound, h]

theorem step_mw_hi (j : ℕ) : openRound a ⟨.mw, x⟩ (m + j) = 0 := by
  simp [openRound]

theorem step_mm_lo {s : ℕ} (h : s < m) : openRound a ⟨.mm, x⟩ s = visit x.1 s := by
  simp [openRound, h]

theorem step_mm_hi (j : ℕ) : openRound a ⟨.mm, x⟩ (m + j) = visit (order2 x) j := by
  simp [openRound]

theorem step_f1 {s : ℕ} (h : s < m - a) : openRound a ⟨.f, x⟩ s = 0 := by
  simp [openRound, h]

theorem step_f2 (ha : a ≤ m) {j : ℕ} (h : j < a) :
    openRound a ⟨.f, x⟩ (m - a + j) = visit (order2 x) j := by
  have h1 : ¬ m - a + j < m - a := by omega
  have h2 : m - a + j < m := by omega
  simp [openRound, h2]

theorem step_f3 {j : ℕ} (h : j < a) : openRound a ⟨.f, x⟩ (m + j) = 0 := by
  have h1 : ¬ m + j < m - a := by omega
  simp [openRound, h1, h]

theorem step_f4 {j : ℕ} (h : a ≤ j) : openRound a ⟨.f, x⟩ (m + j) = visit (order2 x) j := by
  have h1 : ¬ m + j < m - a := by omega
  have h2 : ¬ j < a := by omega
  simp [openRound, h1, h2]

end Steps

/-! ### The cost of each pair of openings -/

section Costs

variable {m a : ℕ} [Nonempty (Reorder m a)] {π : Equiv.Perm (Label m)} {W : ℝ}

theorem sum_two_rounds (g : ℕ → ℝ) : ∑ t ∈ Finset.range (2 * m), g t =
    ∑ t ∈ Finset.range m, g t + ∑ j ∈ Finset.range m, g (m + j) := by
  rw [two_mul, Finset.sum_range_add]

theorem sum_range_split (g : ℕ → ℝ) {b c n : ℕ} (h : b + c = n) :
    ∑ t ∈ Finset.range n, g t =
      ∑ t ∈ Finset.range b, g t + ∑ j ∈ Finset.range c, g (b + j) := by
  subst h; exact Finset.sum_range_add _ _ _

theorem open_ww_ww (hW : 0 ≤ W) :
    pairCost π (openRound (m := m) a) (2 * m) W .ww .ww ≤ 2 * m + W := by
  refine avg_le fun _ => avg_le fun _ => (pathCost_le hW).trans (le_of_eq ?_)
  push_cast; ring

theorem expect_late (hm : 1 ≤ m) :
    𝔼 i : Fin m, ((m : ℝ) + (((i : ℕ) : ℝ) + 1)) = m + ((m : ℝ) + 1) / 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Finset.expect_add_distrib, Fintype.expect_const, expect_pos_succ hm]

theorem open_ww_wm (hπ : π 0 ≠ 0) (hm : 1 ≤ m) :
    pairCost π (openRound (m := m) a) (2 * m) W .ww .wm ≤ m + ((m : ℝ) + 1) / 2 := by
  obtain ⟨z, hz⟩ := exists_home hπ
  refine avg_le fun x => ?_
  rw [← expect_late hm, ← expect_order2 (a := a) z]
  refine avg_mono fun y => ?_
  have hp := ((order2 y).symm z).2
  have key := pathCost_le_of_meet (W := W) (π := π) (B := openRound (m := m) a) (L := 2 * m)
    (a := ⟨.ww, x⟩) (b := ⟨.wm, y⟩) (s := m + (order2 y).symm z) (by omega)
    (by rw [step_ww, step_wm_hi, visit_symm, hz])
  push_cast at key
  linarith

theorem open_ww_f (hπ : π 0 ≠ 0) (hm : 1 ≤ m) (ha : a ≤ m) :
    pairCost π (openRound (m := m) a) (2 * m) W .ww .f ≤ m + ((m : ℝ) + 1) / 2 := by
  obtain ⟨z, hz⟩ := exists_home hπ
  refine avg_le fun x => ?_
  rw [← expect_late hm, ← expect_order2 (a := a) z]
  refine avg_mono fun y => ?_
  have hp := ((order2 y).symm z).2
  by_cases h : ((order2 y).symm z : ℕ) < a
  · have key := pathCost_le_of_meet (W := W) (π := π) (B := openRound (m := m) a) (L := 2 * m)
      (a := ⟨.ww, x⟩) (b := ⟨.f, y⟩) (s := m - a + (order2 y).symm z) (by omega)
      (by rw [step_ww, step_f2 y ha h, visit_symm, hz])
    have : ((m - a + ((order2 y).symm z : ℕ) : ℕ) : ℝ) ≤ m + ((order2 y).symm z : ℕ) := by
      exact_mod_cast (show m - a + ((order2 y).symm z : ℕ) ≤ m + ((order2 y).symm z : ℕ) by omega)
    linarith
  · have key := pathCost_le_of_meet (W := W) (π := π) (B := openRound (m := m) a) (L := 2 * m)
      (a := ⟨.ww, x⟩) (b := ⟨.f, y⟩) (s := m + (order2 y).symm z) (by omega)
      (by rw [step_ww, step_f4 y (not_lt.mp h), visit_symm, hz])
    push_cast at key
    linarith

/-- One player waits in the first round and the other tours. -/
theorem open_wait_tour (hπ : π 0 ≠ 0) (hm : 1 ≤ m) {u u' : Opening}
    (hu : ∀ (x : Orders m a) (s : ℕ), s < m → openRound a ⟨u, x⟩ s = 0)
    (hu' : ∀ (x : Orders m a) (s : ℕ), s < m → openRound a ⟨u', x⟩ s = visit x.1 s) :
    pairCost π (openRound (m := m) a) (2 * m) W u u' ≤ ((m : ℝ) + 1) / 2 := by
  obtain ⟨z, hz⟩ := exists_home hπ
  refine avg_le fun x => ?_
  rw [← expect_pos_succ hm, ← expect_order1 (a := a) z]
  refine avg_mono fun y => ?_
  have hp := (y.1.symm z).2
  exact pathCost_le_of_meet (s := y.1.symm z) (by omega)
    (by rw [hu x _ hp, hu' y _ hp, visit_symm, hz])

theorem open_f_mm (hπ : π 0 ≠ 0) (ha : a ≤ m) :
    pairCost π (openRound (m := m) a) (2 * m) W .f .mm ≤
      (((m : ℝ) - a) * ((m : ℝ) - a + 1) / 2 + a * (m + a)) / m := by
  obtain ⟨z, hz⟩ := exists_home hπ
  have hcast : ((m - a : ℕ) : ℝ) = (m : ℝ) - a := by push_cast [ha]; ring
  have e := expect_first_ite (Nat.sub_le m a) ((m : ℝ) + a)
  rw [hcast, sub_sub_cancel] at e
  refine avg_le fun x => ?_
  rw [← e, ← expect_order1 (a := a) z]
  refine avg_mono fun y => ?_
  have hp := (y.1.symm z).2
  by_cases h : (y.1.symm z : ℕ) < m - a
  · rw [ite_eq_left h]
    exact pathCost_le_of_meet (s := y.1.symm z) (by omega)
      (by rw [step_f1 x h, step_mm_lo y hp, visit_symm, hz])
  · rw [ite_eq_right h]
    have hq : ((order2 y).symm z : ℕ) < a := by
      rw [y.2.2]
      have : y.2.1 ((order2 y).symm z) = y.1.symm z := by simp [order2]
      rw [this]; omega
    have key := pathCost_le_of_meet (W := W) (π := π) (B := openRound (m := m) a) (L := 2 * m)
      (a := ⟨.f, x⟩) (b := ⟨.mm, y⟩) (s := m + (order2 y).symm z) (by omega)
      (by rw [step_f3 x hq, step_mm_hi, visit_symm, hz])
    have : ((order2 y).symm z : ℕ) + (1 : ℝ) ≤ a := by exact_mod_cast hq
    push_cast at key
    linarith

theorem open_f_mw (hπ : π 0 ≠ 0) (hm : 1 ≤ m) (ha : a ≤ m) (hW : 0 ≤ W) :
    pairCost π (openRound (m := m) a) (2 * m) W .f .mw ≤
      (((m : ℝ) - a) * ((m : ℝ) - a + 1) / 2 +
        a * (m + ((m : ℝ) + 1) / 2 + a / m * (m + W))) / m := by
  obtain ⟨z, hz⟩ := exists_home hπ
  obtain ⟨z2, hz2⟩ := exists_other hπ
  have hcast : ((m - a : ℕ) : ℝ) = (m : ℝ) - a := by push_cast [ha]; ring
  have e := expect_first_ite (Nat.sub_le m a) ((m : ℝ) + ((m : ℝ) + 1) / 2 + a / m * (m + W))
  rw [hcast, sub_sub_cancel] at e
  unfold pairCost
  rw [Finset.expect_comm, ← e, ← expect_order1 (a := a) z]
  refine avg_mono fun y => ?_
  have hp := (y.1.symm z).2
  by_cases h : (y.1.symm z : ℕ) < m - a
  · rw [ite_eq_left h]
    refine avg_le fun x => ?_
    exact pathCost_le_of_meet (s := y.1.symm z) (by omega)
      (by rw [step_f1 x h, step_mw_lo y hp, visit_symm, hz])
  · rw [ite_eq_right h, ← expect_late hm, ← expect_below ha, Finset.expect_mul,
      ← Finset.expect_add_distrib, ← expect_order2 (a := a) z2]
    refine avg_mono fun x => ?_
    have hq := ((order2 x).symm z2).2
    by_cases h' : ((order2 x).symm z2 : ℕ) < a
    · rw [ind_true h', one_mul]
      refine (pathCost_le hW).trans ?_
      push_cast
      have : (0 : ℝ) ≤ ((order2 x).symm z2 : ℕ) := by positivity
      linarith
    · rw [ind_false h', zero_mul, add_zero]
      have key := pathCost_le_of_meet (W := W) (π := π) (B := openRound (m := m) a) (L := 2 * m)
        (a := ⟨.f, x⟩) (b := ⟨.mw, y⟩) (s := m + (order2 x).symm z2) (by omega)
        (by rw [step_f4 x (not_lt.mp h'), step_mw_hi, visit_symm, hz2])
      push_cast at key
      linarith

/-- Both players tour in the first round. -/
theorem round1_miss (hm : 1 ≤ m) {u u' : Opening}
    (hu : ∀ (x : Orders m a) (s : ℕ), s < m → openRound a ⟨u, x⟩ s = visit x.1 s)
    (hu' : ∀ (x : Orders m a) (s : ℕ), s < m → openRound a ⟨u', x⟩ s = visit x.1 s)
    (y : Orders m a) {t : ℕ} (ht : t ≤ m) :
    𝔼 x : Orders m a, ind (RoundMiss π (openRound a) t ⟨u, x⟩ ⟨u', y⟩) ≤ missBound m t := by
  refine expect_orders_le fun τ => joint_le π hm 1 y.1 ht fun σ h i hi => ?_
  have := h i hi
  rwa [hu _ _ i.2, hu' _ _ i.2, visit_fin, visit_fin] at this

theorem open_mw_mw (hm : 1 ≤ m) (hW : 0 ≤ W) :
    pairCost π (openRound (m := m) a) (2 * m) W .mw .mw ≤
      m * (1 - Real.exp (-1)) + 1 + missConst + (Real.exp (-1) + missConst / m) * (m + W) := by
  have h1 : ∀ t ≤ m, pairMiss π (openRound (m := m) a) .mw .mw t ≤ missBound m t := by
    intro t ht
    unfold pairMiss
    rw [Finset.expect_comm]
    exact avg_le fun y => round1_miss hm (fun x s => step_mw_lo x) (fun x s => step_mw_lo x) y ht
  have h2 : ∀ t, m ≤ t → pairMiss π (openRound (m := m) a) .mw .mw t ≤
      Real.exp (-1) + missConst / m := fun t ht =>
    ((pairMiss_anti _ _ _ _ ht).trans (h1 m le_rfl)).trans_eq (missBound_self hm)
  rw [pairCost_eq, sum_two_rounds]
  have s1 := (Finset.sum_le_sum fun t ht => h1 t (Finset.mem_range.mp ht).le).trans
    (sum_missBound_le hm)
  have s2 : ∑ j ∈ Finset.range m, pairMiss π (openRound (m := m) a) .mw .mw (m + j) ≤
      m * (Real.exp (-1) + missConst / m) := by
    refine (Finset.sum_le_sum fun j _ => h2 (m + j) (by omega)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have s3 := mul_le_mul_of_nonneg_right (h2 (2 * m) (by omega)) hW
  linarith

theorem open_mw_mm (hπ : π 0 ≠ 0) (hm : 1 ≤ m) :
    pairCost π (openRound (m := m) a) (2 * m) W .mw .mm ≤
      m * (1 - Real.exp (-1)) + 1 + missConst +
        (Real.exp (-1) + missConst / m) * (((m : ℝ) + 1) / 2) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨z, hz⟩ := exists_home hπ
  unfold pairCost
  rw [Finset.expect_comm, ← expect_pos_succ hm, Finset.mul_expect,
    ← Fintype.expect_const (ι := Fin m) (m * (1 - Real.exp (-1)) + 1 + missConst),
    ← Finset.expect_add_distrib, ← expect_order2 (a := a) z]
  refine avg_mono fun y => ?_
  have hq := ((order2 y).symm z).2
  have h1 : ∀ x : Orders m a, pathCost π (openRound a) (2 * m) W ⟨.mw, x⟩ ⟨.mm, y⟩ ≤
      ∑ t ∈ Finset.range m, ind (RoundMiss π (openRound a) t ⟨.mw, x⟩ ⟨.mm, y⟩) +
        ind (RoundMiss π (openRound a) m ⟨.mw, x⟩ ⟨.mm, y⟩) *
          ((((order2 y).symm z : ℕ) : ℝ) + 1) := by
    intro x
    refine pathCost_split (by omega) fun _ => ?_
    have key := pathCost_le_of_meet (W := W) (π := π) (B := openRound (m := m) a) (L := 2 * m)
      (a := ⟨.mw, x⟩) (b := ⟨.mm, y⟩) (s := m + (order2 y).symm z) (by omega)
      (by rw [step_mw_hi, step_mm_hi, visit_symm, hz])
    push_cast at key
    linarith
  refine (avg_mono h1).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_sum_comm, ← Finset.expect_mul]
  have h2 : ∀ t ≤ m, 𝔼 x : Orders m a, ind (RoundMiss π (openRound a) t ⟨.mw, x⟩ ⟨.mm, y⟩) ≤
      missBound m t := fun t ht =>
    round1_miss hm (fun x s => step_mw_lo x) (fun x s => step_mm_lo x) y ht
  refine add_le_add ((Finset.sum_le_sum fun t ht =>
    h2 t (Finset.mem_range.mp ht).le).trans (sum_missBound_le hm)) ?_
  exact mul_le_mul_of_nonneg_right ((h2 m le_rfl).trans_eq (missBound_self hm)) (by positivity)

omit [Nonempty (Reorder m a)] in
/-- The cells shared by the two tours of `mm` against `mm`. -/
theorem shared_cells_le (τ : Reorder m a) (y : Orders m a) (I I' : Finset (Fin m)) :
    (tourCells 1 (target π y.1) I ∩ tourCells τ.1 (target π (order2 y)) I').card ≤
      (Finset.univ.filter fun i : Fin m => τ.1 i = y.2.1 i).card := by
  refine Finset.card_le_card_of_injOn (fun p => τ.1.symm p.1) ?_ ?_
  · intro p hp
    have hp := Finset.mem_inter.mp (Finset.mem_coe.mp hp)
    have h1 := (Finset.mem_filter.mp hp.1).2.2
    have h2 := (Finset.mem_filter.mp hp.2).2.2
    rw [target_eq_some] at h1 h2
    have h3 := Fin.succ_injective _ (π.injective (h1.symm.trans h2))
    have h4 : p.1 = y.2.1 (τ.1.symm p.1) := y.1.injective h3
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rw [Equiv.apply_symm_apply]; exact h4
  · intro p hp q hq e
    have hp := Finset.mem_inter.mp (Finset.mem_coe.mp hp)
    have hq := Finset.mem_inter.mp (Finset.mem_coe.mp hq)
    have h1 := (Finset.mem_filter.mp hp.2).2.2
    have h2 := (Finset.mem_filter.mp hq.2).2.2
    have e' : p.1 = q.1 := τ.1.symm.injective e
    rw [e', h2] at h1
    exact Prod.ext e' (Option.some.inj h1).symm

theorem mm_mm_miss (hm : 1 ≤ m) (ha : a ≤ m) {t : ℕ} (ht : t ≤ 2 * m) :
    pairMiss π (openRound (m := m) a) .mm .mm t ≤
      Real.exp (-((t : ℝ) / m)) + (tourConst + 4) / m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold pairMiss
  rw [Finset.expect_comm]
  refine avg_le fun y => ?_
  rcases le_total t m with h | h
  · refine (round1_miss hm (fun x s => step_mm_lo x) (fun x s => step_mm_lo x) y h).trans ?_
    unfold missBound missConst
    have := div_le_div_of_nonneg_right (show tourConst + 1 ≤ tourConst + 4 by linarith) m0.le
    linarith
  obtain ⟨j, rfl⟩ : ∃ j, t = m + j := ⟨t - m, by omega⟩
  have hj : j ≤ m := by omega
  rw [expect_orders]
  have h1 : ∀ τ : Reorder m a, 𝔼 σ : Equiv.Perm (Fin m),
      ind (RoundMiss π (openRound a) (m + j) ⟨.mm, (σ, τ)⟩ ⟨.mm, y⟩) ≤
        Real.exp (-(((m + j : ℕ) : ℝ) / m)) +
          (tourConst + 2 + ∑ i : Fin m, ind (τ.1 i = y.2.1 i)) / m := by
    intro τ
    have key := two_tours_miss_le
      (P := fun σ => RoundMiss π (openRound a) (m + j) ⟨.mm, (σ, τ)⟩ ⟨.mm, y⟩)
      (I := Finset.univ.filter fun i : Fin m => (i : ℕ) < m)
      (I' := Finset.univ.filter fun i : Fin m => (i : ℕ) < j) hm 1 τ.1
      (isTour_target π y.1) (isTour_target π (order2 y)) (fun σ hσ => ⟨fun i _ h => ?_,
        fun i hi h => ?_⟩) (shared_cells_le τ y _ _)
    · refine key.trans (le_of_eq ?_)
      rw [card_below le_rfl, card_below hj]
      have : ∑ i : Fin m, ind (τ.1 i = y.2.1 i) =
          ((Finset.univ.filter fun i : Fin m => τ.1 i = y.2.1 i).card : ℝ) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : τ.1 i = y.2.1 i <;> simp [ind, hi]
      rw [this]
      push_cast
      congr 2
      ring
    · have h2 := hσ i (by have := i.2; omega)
      rw [step_mm_lo _ i.2, step_mm_lo _ i.2, visit_fin, visit_fin] at h2
      exact h2 ((target_eq_some π).mp h)
    · have hi := (Finset.mem_filter.mp hi).2
      have h2 := hσ (m + i) (by omega)
      rw [step_mm_hi, step_mm_hi, visit_fin, visit_fin] at h2
      exact h2 ((target_eq_some π).mp h)
  refine (avg_mono h1).trans ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.expect_div,
    Finset.expect_add_distrib, Fintype.expect_const]
  have h3 := expect_overlap_le hm ha y.2
  have := div_le_div_of_nonneg_right (add_le_add (le_refl (tourConst + 2)) h3) m0.le
  rw [show tourConst + 2 + 2 = tourConst + 4 by ring] at this
  linarith

theorem open_mm_mm (hm : 1 ≤ m) (ha : a ≤ m) (hW : 0 ≤ W) :
    pairCost π (openRound (m := m) a) (2 * m) W .mm .mm ≤
      m * (1 - Real.exp (-1) ^ 2) + 2 + 2 * (tourConst + 4) +
        (Real.exp (-1) ^ 2 + (tourConst + 4) / m) * W := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : ((2 * m : ℕ) : ℝ) / m = 2 := by push_cast; field_simp
  have he : Real.exp (-(((2 * m : ℕ) : ℝ) / m)) = Real.exp (-1) ^ 2 := by
    rw [hd, ← Real.exp_nat_mul]; congr 1; norm_num
  rw [pairCost_eq]
  have s1 := sum_exp_le hm (2 * m)
  rw [he, hd] at s1
  have s2 : ∑ t ∈ Finset.range (2 * m), pairMiss π (openRound (m := m) a) .mm .mm t ≤
      ∑ t ∈ Finset.range (2 * m), (Real.exp (-((t : ℝ) / m)) + (tourConst + 4) / m) :=
    Finset.sum_le_sum fun t ht => mm_mm_miss hm ha (Finset.mem_range.mp ht).le
  have s3 : ∑ _t ∈ Finset.range (2 * m), (tourConst + 4) / (m : ℝ) = 2 * (tourConst + 4) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
  rw [Finset.sum_add_distrib, s3] at s2
  have s4 := mm_mm_miss (π := π) (a := a) hm ha (le_refl (2 * m))
  rw [he] at s4
  have s5 := mul_le_mul_of_nonneg_right s4 hW
  linarith

/-- Both players tour with their second order: `wm` against `wm`. -/
theorem open_wm_wm (hm : 1 ≤ m) (hW : 0 ≤ W) :
    pairCost π (openRound (m := m) a) (2 * m) W .wm .wm ≤
      m + (m * (1 - Real.exp (-1)) + 1 + missConst) + (Real.exp (-1) + missConst / m) * W := by
  have h1 : ∀ j ≤ m, pairMiss π (openRound (m := m) a) .wm .wm (m + j) ≤ missBound m j := by
    intro j hj
    unfold pairMiss
    rw [Finset.expect_comm]
    refine avg_le fun y => expect_orders_le fun τ =>
      joint_le π hm τ.1 (order2 y) hj fun σ h i hi => ?_
    have := h (m + i) (by omega)
    rwa [step_wm_hi, step_wm_hi, visit_fin, visit_fin] at this
  rw [pairCost_eq, sum_two_rounds]
  have s0 : ∑ t ∈ Finset.range m, pairMiss π (openRound (m := m) a) .wm .wm t ≤ m := by
    refine (Finset.sum_le_sum fun t _ => pairMiss_le_one _ _ _ _ _).trans ?_
    simp
  have s1 := (Finset.sum_le_sum fun t ht => h1 t (Finset.mem_range.mp ht).le).trans
    (sum_missBound_le hm)
  have s2 := h1 m le_rfl
  rw [missBound_self hm, ← two_mul] at s2
  have s3 := mul_le_mul_of_nonneg_right s2 hW
  linarith

/-- `f` against `f`: one simultaneous tour, cut by two common waiting phases. -/
theorem open_f_f (hm : 1 ≤ m) (ha : a ≤ m) (hW : 0 ≤ W) :
    pairCost π (openRound (m := m) a) (2 * m) W .f .f ≤
      m + (m * (1 - Real.exp (-1)) + 1 + missConst) + (Real.exp (-1) + missConst / m) * W := by
  have h1 : ∀ j ≤ a, pairMiss π (openRound (m := m) a) .f .f (m - a + j) ≤ missBound m j := by
    intro j hj
    unfold pairMiss
    rw [Finset.expect_comm]
    refine avg_le fun y => expect_orders_le fun τ =>
      joint_le π hm τ.1 (order2 y) (hj.trans ha) fun σ h i hi => ?_
    have := h (m - a + i) (by omega)
    rwa [step_f2 _ ha (by omega), step_f2 _ ha (by omega), visit_fin, visit_fin] at this
  have h2 : ∀ j, a ≤ j → j ≤ m →
      pairMiss π (openRound (m := m) a) .f .f (m + j) ≤ missBound m j := by
    intro j haj hj
    unfold pairMiss
    rw [Finset.expect_comm]
    refine avg_le fun y => expect_orders_le fun τ =>
      joint_le π hm τ.1 (order2 y) hj fun σ h i hi => ?_
    by_cases hia : (i : ℕ) < a
    · have := h (m - a + i) (by omega)
      rwa [step_f2 _ ha hia, step_f2 _ ha hia, visit_fin, visit_fin] at this
    · have := h (m + i) (by omega)
      rwa [step_f4 _ (not_lt.mp hia), step_f4 _ (not_lt.mp hia), visit_fin, visit_fin] at this
  rw [pairCost_eq, sum_two_rounds]
  have hcast : ((m - a : ℕ) : ℝ) = (m : ℝ) - a := by push_cast [ha]; ring
  have s0 : ∑ t ∈ Finset.range m, pairMiss π (openRound (m := m) a) .f .f t ≤
      ((m : ℝ) - a) + ∑ j ∈ Finset.range a, missBound m j := by
    rw [sum_range_split _ (show (m - a) + a = m by omega)]
    refine add_le_add ?_ (Finset.sum_le_sum fun j hj => ?_)
    · refine (Finset.sum_le_sum fun t _ => pairMiss_le_one _ _ _ _ _).trans ?_
      simp [hcast]
    · exact h1 j (Finset.mem_range.mp hj).le
  have s1 : ∑ j ∈ Finset.range m, pairMiss π (openRound (m := m) a) .f .f (m + j) ≤
      a + ∑ j ∈ Finset.range (m - a), missBound m (a + j) := by
    rw [sum_range_split _ (show a + (m - a) = m by omega)]
    refine add_le_add ?_ (Finset.sum_le_sum fun j hj => ?_)
    · refine (Finset.sum_le_sum fun t _ => pairMiss_le_one _ _ _ _ _).trans ?_
      simp
    · have := Finset.mem_range.mp hj
      exact h2 (a + j) (by omega) (by omega)
  have s2 : ∑ j ∈ Finset.range a, missBound m j + ∑ j ∈ Finset.range (m - a), missBound m (a + j) =
      ∑ j ∈ Finset.range m, missBound m j := by
    rw [← Finset.sum_range_add, show a + (m - a) = m by omega]
  have s3 := sum_missBound_le hm
  have s4 := h2 m ha le_rfl
  rw [missBound_self hm, ← two_mul] at s4
  have s5 := mul_le_mul_of_nonneg_right s4 hW
  linarith

/-- A simultaneous tour of the last part, when the other player's home is in that part. -/
theorem late_tour_miss (hm : 1 ≤ m) (ha : a ≤ m) (z : Fin m) (y : Orders m a) {l : ℕ}
    (hl : l ≤ m - a) {P : Orders m a → Prop}
    (hP : ∀ x, P x → ∀ i : Fin m, a ≤ (i : ℕ) → (i : ℕ) < a + l →
      (order2 x i).succ ≠ π (order2 y i).succ) :
    𝔼 x : Orders m a, ind (a ≤ ((order2 x).symm z : ℕ) ∧ P x) ≤
      ((m : ℝ) - a) / m * (Real.exp (-((l : ℝ) / m)) + (2 * tourConst + 3) / m) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : (Finset.univ.filter fun i : Fin m => a ≤ (i : ℕ) ∧ (i : ℕ) < a + l).card = l := by
    refine Eq.trans ?_ (Finset.card_range l)
    refine Finset.card_bij (fun i _ => (i : ℕ) - a) ?_ ?_ ?_
    · intro i hi
      have := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_range]; omega
    · intro i hi j hj h
      have h1 := (Finset.mem_filter.mp hi).2
      have h2 := (Finset.mem_filter.mp hj).2
      exact Fin.ext (by omega)
    · intro j hj
      have := Finset.mem_range.mp hj
      exact ⟨⟨a + j, by omega⟩, by simp [this], by simp⟩
  have h1 : ∀ x : Orders m a, ind (a ≤ ((order2 x).symm z : ℕ) ∧ P x) ≤
      ∑ r : Fin m, ind (a ≤ (r : ℕ)) * ind (order2 x r = z ∧ P x) := by
    intro x
    by_cases h : a ≤ ((order2 x).symm z : ℕ) ∧ P x
    · rw [ind_true h]
      refine le_trans ?_ (Finset.single_le_sum (f := fun r : Fin m =>
        ind (a ≤ (r : ℕ)) * ind (order2 x r = z ∧ P x))
        (fun r _ => mul_nonneg (ind_nonneg _) (ind_nonneg _))
        (Finset.mem_univ ((order2 x).symm z)))
      rw [ind_true h.1, ind_true ⟨Equiv.apply_symm_apply _ _, h.2⟩, one_mul]
    · rw [ind_false h]
      exact Finset.sum_nonneg fun r _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  refine (avg_mono h1).trans ?_
  rw [Finset.expect_sum_comm]
  have h2 : ∀ r : Fin m, 𝔼 x : Orders m a, ind (a ≤ (r : ℕ)) * ind (order2 x r = z ∧ P x) ≤
      ind (a ≤ (r : ℕ)) *
        (1 / m * (Real.exp (-((l : ℝ) / m)) + (2 * tourConst + 3) / m)) := by
    intro r
    rw [← Finset.mul_expect]
    refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
    refine expect_orders_le fun τ => ?_
    have := tour_miss_at_le (P := fun σ => order2 (σ, τ) r = z ∧ P (σ, τ))
      (I := Finset.univ.filter fun i : Fin m => a ≤ (i : ℕ) ∧ (i : ℕ) < a + l) hm τ.1
      (isTour_target π (order2 y)) (τ.1 r) z fun σ hσ => ⟨hσ.1, fun i hi h => by
        have hi := (Finset.mem_filter.mp hi).2
        exact hP _ hσ.2 i hi.1 hi.2 ((target_eq_some π).mp h)⟩
    rwa [hcard] at this
  refine (Finset.sum_le_sum fun r _ => h2 r).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, sum_ind_above hm ha]
  ring

theorem open_f_wm (hπ : π 0 ≠ 0) (hm : 1 ≤ m) (ha : a ≤ m) (hW : 0 ≤ W) :
    pairCost π (openRound (m := m) a) (2 * m) W .f .wm ≤
      a / m * (m + a) + ((m : ℝ) - a) / m * (a / m * m + ((m : ℝ) - a) / m * (m + a +
        (m * (1 - Real.exp (-(((m : ℝ) - a) / m))) + 1 + (2 * tourConst + 3)) +
        (Real.exp (-(((m : ℝ) - a) / m)) + (2 * tourConst + 3) / m) * W)) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have T0 := tourConst_ge
  obtain ⟨z, hz⟩ := exists_home hπ
  obtain ⟨z2, hz2⟩ := exists_other hπ
  have hcast : ((m - a : ℕ) : ℝ) = (m : ℝ) - a := by push_cast [ha]; ring
  have ham : (a : ℝ) ≤ m := by exact_mod_cast ha
  obtain ⟨D, hD⟩ : ∃ D, D = a / m * m + ((m : ℝ) - a) / m * (m + a +
        (m * (1 - Real.exp (-(((m : ℝ) - a) / m))) + 1 + (2 * tourConst + 3)) +
        (Real.exp (-(((m : ℝ) - a) / m)) + (2 * tourConst + 3) / m) * W) := ⟨_, rfl⟩
  rw [← hD]
  unfold pairCost
  rw [Finset.expect_comm, ← expect_below ha, ← expect_above hm ha, Finset.expect_mul,
    Finset.expect_mul, ← Finset.expect_add_distrib, ← expect_order2 (a := a) z]
  refine avg_mono fun y => ?_
  have hp := ((order2 y).symm z).2
  by_cases h : ((order2 y).symm z : ℕ) < a
  · rw [ind_true h, ind_false (not_le.mpr h), one_mul, zero_mul, add_zero]
    refine avg_le fun x => ?_
    have key := pathCost_le_of_meet (W := W) (π := π) (B := openRound (m := m) a) (L := 2 * m)
      (a := ⟨.f, x⟩) (b := ⟨.wm, y⟩) (s := m + (order2 y).symm z) (by omega)
      (by rw [step_f3 x h, step_wm_hi, visit_symm, hz])
    have : ((order2 y).symm z : ℕ) + (1 : ℝ) ≤ a := by exact_mod_cast h
    push_cast at key
    linarith
  rw [ind_false h, ind_true (not_lt.mp h), one_mul, zero_mul, zero_add]
  -- the other player tours the player's home in the last phase
  let R : ℕ → Orders m a → Prop := fun t x =>
    RoundMiss π (openRound (m := m) a) t ⟨.f, x⟩ ⟨.wm, y⟩
  have h1 : ∀ x : Orders m a, pathCost π (openRound a) (2 * m) W ⟨.f, x⟩ ⟨.wm, y⟩ ≤
      ind (((order2 x).symm z2 : ℕ) < a) * m + (ind (a ≤ ((order2 x).symm z2 : ℕ)) * (m + a) +
        ∑ j ∈ Finset.range (m - a), ind (a ≤ ((order2 x).symm z2 : ℕ) ∧ R (m + a + j) x) +
        ind (a ≤ ((order2 x).symm z2 : ℕ) ∧ R (2 * m) x) * W) := by
    intro x
    have hq := ((order2 x).symm z2).2
    by_cases h' : ((order2 x).symm z2 : ℕ) < a
    · have n1 : ∀ Q : Prop, ind (a ≤ ((order2 x).symm z2 : ℕ) ∧ Q) = 0 := fun Q =>
        ind_false fun hc => by omega
      simp only [n1, ind_true h', ind_false (not_le.mpr h'), Finset.sum_const_zero, zero_mul,
        add_zero, one_mul]
      have key := pathCost_le_of_meet (W := W) (π := π) (B := openRound (m := m) a) (L := 2 * m)
        (a := ⟨.f, x⟩) (b := ⟨.wm, y⟩) (s := m - a + (order2 x).symm z2) (by omega)
        (by rw [step_f2 x ha h', step_wm_lo y (by omega), visit_symm, hz2])
      refine key.trans ?_
      exact_mod_cast (show m - a + ((order2 x).symm z2 : ℕ) + 1 ≤ m by omega)
    · have h'' := not_lt.mp h'
      have n1 : ∀ t, ind (a ≤ ((order2 x).symm z2 : ℕ) ∧ R t x) =
          ind (RoundMiss π (openRound (m := m) a) t ⟨.f, x⟩ ⟨.wm, y⟩) := by
        intro t
        simp only [h'', true_and, R]
      simp only [n1, ind_false h', ind_true h'', zero_mul, zero_add, one_mul]
      unfold pathCost
      refine add_le_add ?_ le_rfl
      have e : Finset.range (2 * m) = Finset.range ((m + a) + (m - a)) := by congr 1; omega
      rw [e, Finset.sum_range_add]
      refine add_le_add ?_ le_rfl
      refine (Finset.sum_le_sum fun t _ => ind_le_one _).trans ?_
      simp
  have hR : ∀ l ≤ m - a, 𝔼 x : Orders m a,
      ind (a ≤ ((order2 x).symm z2 : ℕ) ∧ R (m + a + l) x) ≤
        ((m : ℝ) - a) / m * (Real.exp (-((l : ℝ) / m)) + (2 * tourConst + 3) / m) := by
    intro l hl
    refine late_tour_miss (π := π) hm ha z2 y hl fun x hx i hi1 hi2 => ?_
    have := hx (m + i) (by omega)
    rwa [step_f4 x hi1, step_wm_hi, visit_fin, visit_fin] at this
  refine (avg_mono h1).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_add_distrib,
    Finset.expect_sum_comm, ← Finset.expect_mul, ← Finset.expect_mul, ← Finset.expect_mul,
    expect_order2 (a := a) z2 (fun i => ind ((i : ℕ) < a)),
    expect_order2 (a := a) z2 (fun i => ind (a ≤ (i : ℕ))), expect_below ha, expect_above hm ha,
    hD]
  have q0 : 0 ≤ ((m : ℝ) - a) / m := div_nonneg (by linarith) m0.le
  have r1 : ∑ j ∈ Finset.range (m - a), 𝔼 x : Orders m a,
      ind (a ≤ ((order2 x).symm z2 : ℕ) ∧ R (m + a + j) x) ≤ ((m : ℝ) - a) / m *
        (m * (1 - Real.exp (-(((m : ℝ) - a) / m))) + 1 + (2 * tourConst + 3)) := by
    refine (Finset.sum_le_sum fun j hj => hR j (Finset.mem_range.mp hj).le).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ q0
    rw [Finset.sum_add_distrib]
    have g1 := sum_exp_le hm (m - a)
    rw [hcast] at g1
    have g2 : ((m : ℝ) - a) / m ≤ 1 := by
      rw [div_le_one m0]; have : (0 : ℝ) ≤ a := by positivity
      linarith
    have g3 : ∑ _j ∈ Finset.range (m - a), (2 * tourConst + 3) / (m : ℝ) ≤ 2 * tourConst + 3 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcast]
      calc ((m : ℝ) - a) * ((2 * tourConst + 3) / m)
          = ((m : ℝ) - a) / m * (2 * tourConst + 3) := by ring
        _ ≤ 1 * (2 * tourConst + 3) := mul_le_mul_of_nonneg_right g2 (by linarith)
        _ = _ := one_mul _
    linarith
  have r2 := hR (m - a) le_rfl
  rw [show m + a + (m - a) = 2 * m by omega, hcast] at r2
  have r3 := mul_le_mul_of_nonneg_right r2 hW
  linarith

end Costs

/-! ### The normalised costs -/

section Table

/-- The coefficient of `n` in the cost of a pair of openings, for `a = d m` (compare Lemmas 3 and 4
of the source, pp. 8-9; the terms of order `d²` are rounded up). -/
noncomputable def openTable (c E d : ℝ) : Opening → Opening → ℝ
  | .ww, .ww => 2 + c
  | .ww, .wm => 3 / 2
  | .wm, .ww => 3 / 2
  | .ww, .f => 3 / 2
  | .f, .ww => 3 / 2
  | .mw, .mw => 1 + c * E
  | .mw, .mm => 1 - E / 2
  | .mm, .mw => 1 - E / 2
  | .mm, .mm => 1 - E ^ 2 + c * E ^ 2
  | .wm, .wm => 2 - (1 - c) * E
  | .f, .f => 2 - (1 - c) * E
  | .f, .wm => d * (1 + d) + (1 - d) * (d + (1 - d) * (2 + d - (1 - c) * E))
  | .wm, .f => d * (1 + d) + (1 - d) * (d + (1 - d) * (2 + d - (1 - c) * E))
  | .f, .mw => (1 - d) ^ 2 / 2 + d * (3 / 2 + d * (1 + c))
  | .mw, .f => (1 - d) ^ 2 / 2 + d * (3 / 2 + d * (1 + c))
  | .f, .mm => (1 - d) ^ 2 / 2 + d * (1 + d)
  | .mm, .f => (1 - d) ^ 2 / 2 + d * (1 + d)
  | .ww, .mw => 1 / 2
  | .ww, .mm => 1 / 2
  | .wm, .mw => 1 / 2
  | .wm, .mm => 1 / 2
  | .mw, .ww => 1 / 2
  | .mm, .ww => 1 / 2
  | .mw, .wm => 1 / 2
  | .mm, .wm => 1 / 2

set_option maxHeartbeats 1000000 in
/-- The cost of `S_δ` is that of two Anderson-Weber rounds and a correction. -/
theorem openTable_sum (c E θ d : ℝ) :
    ∑ u, ∑ u', openWeight θ u * openWeight θ u' * openTable c E d u u' =
      (θ ^ 2 * (1 + (θ ^ 2 * (1 + c) + θ * (1 - θ) + (1 - θ) ^ 2 * (1 - E + E * c))) + θ * (1 - θ) +
        (1 - θ) ^ 2 * (1 - E + E * (θ ^ 2 * (1 + c) + θ * (1 - θ) + (1 - θ) ^ 2 * (1 - E + E * c)))) + θ * (1 - θ) * (2 * (θ * (1 - θ)) * (2 / 9 * (d * (2 * ((1 - c) * E) - 1) - (1 - c) * E * d ^ 2 + d ^ 3) +
        1 / 3 * (d / 2 + d ^ 2 * (3 / 2 + c))) + (1 - θ) ^ 2 * d ^ 2) := by
  simp only [sum_opening, openWeight, openTable]
  ring

set_option maxHeartbeats 1000000 in
/-- **The first-order gain** (Section 2.3, p. 10): the coefficient of `S_δ` is below `c`. -/
theorem openTable_total {c E θ d : ℝ} (c1 : 0.8288 < c) (c2 : c < 0.829) (t1 : 0.247 < θ)
    (t2 : θ < 0.248) (e1 : 0.3678 < E) (e2 : E < 0.3679) (d0 : 0 ≤ d) (d1 : d ≤ 1 / 200)
    (hbal : θ ^ 2 * (1 + c) + θ * (1 - θ) + (1 - θ) ^ 2 * (1 - E + E * c) = c) :
    ∑ u, ∑ u', openWeight θ u * openWeight θ u' * openTable c E d u u' ≤ c - d / 2000 := by
  obtain ⟨F, hF⟩ : ∃ F, F = θ ^ 2 * (1 + c) + θ * (1 - θ) + (1 - θ) ^ 2 * (1 - E + E * c) :=
    ⟨_, rfl⟩
  have hFc : F = c := hF.trans hbal
  have hS : θ ^ 2 * (1 + F) + θ * (1 - θ) + (1 - θ) ^ 2 * (1 - E + E * F) = c := by
    rw [hFc]; exact hbal
  obtain ⟨q, hq⟩ : ∃ q, q = θ * (1 - θ) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (1 - c) * E := ⟨_, rfl⟩
  rw [openTable_sum, ← hF, hS, ← hq, ← hk]
  have q1 : 0.185 ≤ q := by rw [hq]; nlinarith
  have k0 : 0 ≤ k := by rw [hk]; exact mul_nonneg (by linarith) (by linarith)
  have k1 : k ≤ 0.063 := by
    rw [hk]
    have := mul_le_mul (show 1 - c ≤ 0.1712 by linarith) e2.le (by linarith) (by norm_num)
    linarith
  have dd : d ^ 2 ≤ d / 200 := by nlinarith
  have dd0 : 0 ≤ d ^ 2 := sq_nonneg d
  have ddd : d ^ 3 ≤ d ^ 2 / 200 := by nlinarith
  have g1 : d * (2 * k - 1) ≤ d * (-0.874) := mul_le_mul_of_nonneg_left (by linarith) d0
  have g2 : 0 ≤ k * d ^ 2 := mul_nonneg k0 dd0
  have g3 : d ^ 2 * (3 / 2 + c) ≤ d ^ 2 * 2.329 := mul_le_mul_of_nonneg_left (by linarith) dd0
  have g4 : 2 / 9 * (d * (2 * k - 1) - k * d ^ 2 + d ^ 3) +
      1 / 3 * (d / 2 + d ^ 2 * (3 / 2 + c)) ≤ -(0.023 * d) := by linarith
  have g5 : 2 * q * (2 / 9 * (d * (2 * k - 1) - k * d ^ 2 + d ^ 3) +
      1 / 3 * (d / 2 + d ^ 2 * (3 / 2 + c))) ≤ 2 * q * (-(0.023 * d)) :=
    mul_le_mul_of_nonneg_left g4 (by linarith)
  have g6 : 0.37 * (0.023 * d) ≤ 2 * q * (0.023 * d) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have g7 : (1 - θ) ^ 2 * d ^ 2 ≤ 0.568 * d ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) dd0
  have g8 : 2 * q * (2 / 9 * (d * (2 * k - 1) - k * d ^ 2 + d ^ 3) +
      1 / 3 * (d / 2 + d ^ 2 * (3 / 2 + c))) + (1 - θ) ^ 2 * d ^ 2 ≤ -(0.005 * d) := by linarith
  have g9 := mul_le_mul_of_nonneg_left g8 (show 0 ≤ q by linarith)
  have g10 : 0.185 * (0.005 * d) ≤ q * (0.005 * d) :=
    mul_le_mul_of_nonneg_right q1 (by positivity)
  linarith

/-- The additive constant of the bound on `S_δ`. -/
noncomputable def openConst : ℝ := 10 * (missConst * awConst)

variable {M K C c E d : ℝ}

theorem norm_f_mw (M1 : 1 ≤ M) (K0 : 26 ≤ K) (hC : C = 40 * K) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    ((M - d * M) * (M - d * M + 1) / 2 + d * M * (M + (M + 1) / 2 + d * M / M * (M + (c * M + C))))
      / M ≤ M * ((1 - d) ^ 2 / 2 + d * (3 / 2 + d * (1 + c))) + 10 * (K * C) := by
  have M0 : M ≠ 0 := by linarith
  have e : ((M - d * M) * (M - d * M + 1) / 2 +
      d * M * (M + (M + 1) / 2 + d * M / M * (M + (c * M + C)))) / M =
      M * ((1 - d) ^ 2 / 2 + d * (3 / 2 + d * (1 + c))) + (1 / 2 + d ^ 2 * C) := by
    field_simp; ring
  rw [e]
  have h1 : d ^ 2 * C ≤ 1 * C := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h2 : 26 * C ≤ K * C := mul_le_mul_of_nonneg_right K0 (by linarith)
  linarith

theorem norm_f_mm (M1 : 1 ≤ M) (K0 : 26 ≤ K) (hC : C = 40 * K) (d0 : 0 ≤ d) :
    ((M - d * M) * (M - d * M + 1) / 2 + d * M * (M + d * M)) / M ≤
      M * ((1 - d) ^ 2 / 2 + d * (1 + d)) + 10 * (K * C) := by
  have M0 : M ≠ 0 := by linarith
  have e : ((M - d * M) * (M - d * M + 1) / 2 + d * M * (M + d * M)) / M =
      M * ((1 - d) ^ 2 / 2 + d * (1 + d)) + (1 - d) / 2 := by
    field_simp; ring
  rw [e]
  have h2 : 26 * C ≤ K * C := mul_le_mul_of_nonneg_right K0 (by linarith)
  linarith

/-- `K / M` times the continuation cost is bounded. -/
theorem div_mul_cont (M1 : 1 ≤ M) (hK : 0 ≤ K) (hC : 0 ≤ C) (c2 : c < 0.829) :
    K / M * (c * M + C) ≤ K + K * C := by
  have hM : K / M * M = K := div_mul_cancel₀ K (by linarith)
  have h1 : K / M ≤ K := div_le_self hK M1
  have h2 : K / M * C ≤ K * C := mul_le_mul_of_nonneg_right h1 hC
  have h3 : c * K ≤ 1 * K := mul_le_mul_of_nonneg_right (by linarith) hK
  have : K / M * (c * M + C) = c * (K / M * M) + K / M * C := by ring
  rw [this, hM]; linarith

theorem norm_f_wm {X : ℝ} (M1 : 1 ≤ M) (K0 : 26 ≤ K) (hC : C = 40 * K) (d0 : 0 ≤ d)
    (d1 : d ≤ 1) (c2 : c < 0.829) (hX : E ≤ X) (hX1 : X ≤ 1) :
    d * M / M * (M + d * M) + (M - d * M) / M * (d * M / M * M + (M - d * M) / M * (M + d * M +
      (M * (1 - X) + 1 + (2 * K + 1)) + (X + (2 * K + 1) / M) * (c * M + C))) ≤
      M * (d * (1 + d) + (1 - d) * (d + (1 - d) * (2 + d - (1 - c) * E))) + 10 * (K * C) := by
  have M0 : M ≠ 0 := by linarith
  have C0 : 0 ≤ C := by linarith
  have e1 : d * M / M = d := by field_simp
  have e2 : (M - d * M) / M = 1 - d := by field_simp
  rw [e1, e2]
  have h1 := div_mul_cont (K := 2 * K + 1) (C := C) (c := c) M1 (by linarith) C0 c2
  have h2 : 26 * C ≤ K * C := mul_le_mul_of_nonneg_right K0 C0
  have h3 : X * C ≤ 1 * C := mul_le_mul_of_nonneg_right hX1 C0
  have h4 : (1 - c) * M * E ≤ (1 - c) * M * X :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg (by linarith) (by linarith))
  have h5 : M + d * M + (M * (1 - X) + 1 + (2 * K + 1)) +
      (X + (2 * K + 1) / M) * (c * M + C) ≤ M * (2 + d - (1 - c) * E) + 10 * (K * C) := by
    linarith
  have hd : 0 ≤ 1 - d := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hd
  have h7 := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (d * M)) h6) hd
  have h8 : (1 - d) * (1 - d) * (10 * (K * C)) ≤ 1 * (10 * (K * C)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith

end Table

/-! ### The expected time of `S_δ` -/

section Total

variable {m a : ℕ}

theorem pairCost_le_table (hm : 1 ≤ m) (ha : a ≤ m) {d : ℝ} (hd : (a : ℝ) = d * m)
    {π : Equiv.Perm (Label m)} (hπ : π 0 ≠ 0) (u u' : Opening) :
    pairCost π (openRound (m := m) a) (2 * m) (awCoeff * m + awConst) u u' ≤
      m * openTable awCoeff (Real.exp (-1)) d u u' + openConst := by
  have hne := nonempty_reorder ha
  have M1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) < m := by linarith
  have K0 := missConst_ge
  obtain ⟨c1, c2⟩ := awCoeff_bounds
  obtain ⟨e1, e2⟩ := exp_neg_one_bounds
  have hC : awConst = 40 * missConst := rfl
  have C0 : 0 ≤ awConst := by rw [hC]; linarith
  have hT : tourConst = missConst - 1 := by unfold missConst; ring
  have W0 : 0 ≤ awCoeff * m + awConst := by positivity
  have ham : (a : ℝ) ≤ m := by exact_mod_cast ha
  have d0 : 0 ≤ d := by
    by_contra h
    push Not at h
    have : d * m < 0 := mul_neg_of_neg_of_pos h m0
    have : (0 : ℝ) ≤ a := by positivity
    linarith
  have d1 : d ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 * (m : ℝ) < d * m := mul_lt_mul_of_pos_right h m0
    linarith
  have hQ : 26 * awConst ≤ missConst * awConst := mul_le_mul_of_nonneg_right K0 C0
  have hdiv := div_mul_cont (K := missConst) (c := awCoeff) M1 (by linarith) C0 c2
  have hEC : Real.exp (-1) * awConst ≤ 1 * awConst :=
    mul_le_mul_of_nonneg_right (by linarith) C0
  have hKM : missConst / m * m = missConst := div_mul_cancel₀ _ m0.ne'
  -- the pairs, for every relabelling
  have t_ww_wm : ∀ {π : Equiv.Perm (Label m)}, π 0 ≠ 0 →
      pairCost π (openRound (m := m) a) (2 * m) (awCoeff * m + awConst) .ww .wm ≤
        m * (3 / 2) + openConst := by
    intro π hπ
    have := open_ww_wm (a := a) (W := awCoeff * m + awConst) hπ hm
    unfold openConst; linarith
  have t_ww_f : ∀ {π : Equiv.Perm (Label m)}, π 0 ≠ 0 →
      pairCost π (openRound (m := m) a) (2 * m) (awCoeff * m + awConst) .ww .f ≤
        m * (3 / 2) + openConst := by
    intro π hπ
    have := open_ww_f (a := a) (W := awCoeff * m + awConst) hπ hm ha
    unfold openConst; linarith
  have t_wait : ∀ {π : Equiv.Perm (Label m)}, π 0 ≠ 0 → ∀ {u u' : Opening},
      (∀ (x : Orders m a) (s : ℕ), s < m → openRound a ⟨u, x⟩ s = 0) →
      (∀ (x : Orders m a) (s : ℕ), s < m → openRound a ⟨u', x⟩ s = visit x.1 s) →
      pairCost π (openRound (m := m) a) (2 * m) (awCoeff * m + awConst) u u' ≤
        m * (1 / 2) + openConst := by
    intro π hπ u u' hu hu'
    have := open_wait_tour (W := awCoeff * m + awConst) hπ hm hu hu'
    unfold openConst; linarith
  have t_mw_mm : ∀ {π : Equiv.Perm (Label m)}, π 0 ≠ 0 →
      pairCost π (openRound (m := m) a) (2 * m) (awCoeff * m + awConst) .mw .mm ≤
        m * (1 - Real.exp (-1) / 2) + openConst := by
    intro π hπ
    have := open_mw_mm (a := a) (W := awCoeff * m + awConst) hπ hm
    have h2 : missConst / m ≤ missConst := div_le_self (by linarith) M1
    have h3 : (Real.exp (-1) + missConst / m) * (((m : ℝ) + 1) / 2) =
        Real.exp (-1) * m / 2 + Real.exp (-1) / 2 + (missConst / m * m) / 2 +
          missConst / m / 2 := by ring
    rw [h3, hKM] at this
    unfold openConst; linarith
  have t_f_wm : ∀ {π : Equiv.Perm (Label m)}, π 0 ≠ 0 →
      pairCost π (openRound (m := m) a) (2 * m) (awCoeff * m + awConst) .f .wm ≤
        m * (d * (1 + d) + (1 - d) * (d + (1 - d) *
          (2 + d - (1 - awCoeff) * Real.exp (-1)))) + openConst := by
    intro π hπ
    have h := open_f_wm (a := a) (W := awCoeff * m + awConst) hπ hm ha W0
    rw [hd, show 2 * tourConst + 3 = 2 * missConst + 1 by rw [hT]; ring] at h
    refine h.trans (norm_f_wm M1 K0 hC d0 d1 c2 ?_ ?_)
    · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [div_le_one m0]
      have := mul_nonneg d0 m0.le
      linarith
    · refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ?_ m0.le))
      rw [← hd]; linarith
  have t_f_mw : ∀ {π : Equiv.Perm (Label m)}, π 0 ≠ 0 →
      pairCost π (openRound (m := m) a) (2 * m) (awCoeff * m + awConst) .f .mw ≤
        m * ((1 - d) ^ 2 / 2 + d * (3 / 2 + d * (1 + awCoeff))) + openConst := by
    intro π hπ
    have h := open_f_mw (a := a) (W := awCoeff * m + awConst) hπ hm ha W0
    rw [hd] at h
    exact h.trans (norm_f_mw M1 K0 hC d0 d1)
  have t_f_mm : ∀ {π : Equiv.Perm (Label m)}, π 0 ≠ 0 →
      pairCost π (openRound (m := m) a) (2 * m) (awCoeff * m + awConst) .f .mm ≤
        m * ((1 - d) ^ 2 / 2 + d * (1 + d)) + openConst := by
    intro π hπ
    have h := open_f_mm (a := a) (W := awCoeff * m + awConst) hπ ha
    rw [hd] at h
    exact h.trans (norm_f_mm M1 K0 hC d0)
  have t_joint : ∀ {x : ℝ}, x ≤ m + (m * (1 - Real.exp (-1)) + 1 + missConst) +
      (Real.exp (-1) + missConst / m) * (awCoeff * m + awConst) →
      x ≤ m * (2 - (1 - awCoeff) * Real.exp (-1)) + openConst := by
    intro x hx
    unfold openConst; linarith
  have hπ' := symm_ne hπ
  cases u <;> cases u' <;> simp only [openTable]
  · have := open_ww_ww (π := π) (a := a) W0
    unfold openConst; linarith
  · exact t_ww_wm hπ
  · exact t_wait hπ (fun x s _ => step_ww x s) (fun x s => step_mw_lo x)
  · exact t_wait hπ (fun x s _ => step_ww x s) (fun x s => step_mm_lo x)
  · exact t_ww_f hπ
  · rw [pairCost_symm]; exact t_ww_wm hπ'
  · exact t_joint (open_wm_wm hm W0)
  · exact t_wait hπ (fun x s => step_wm_lo x) (fun x s => step_mw_lo x)
  · exact t_wait hπ (fun x s => step_wm_lo x) (fun x s => step_mm_lo x)
  · rw [pairCost_symm]; exact t_f_wm hπ'
  · rw [pairCost_symm]; exact t_wait hπ' (fun x s _ => step_ww x s) (fun x s => step_mw_lo x)
  · rw [pairCost_symm]; exact t_wait hπ' (fun x s => step_wm_lo x) (fun x s => step_mw_lo x)
  · have := open_mw_mw (π := π) (a := a) hm W0
    unfold openConst; linarith
  · exact t_mw_mm hπ
  · rw [pairCost_symm]; exact t_f_mw hπ'
  · rw [pairCost_symm]; exact t_wait hπ' (fun x s _ => step_ww x s) (fun x s => step_mm_lo x)
  · rw [pairCost_symm]; exact t_wait hπ' (fun x s => step_wm_lo x) (fun x s => step_mm_lo x)
  · rw [pairCost_symm]; exact t_mw_mm hπ'
  · have h := open_mm_mm (π := π) (a := a) hm ha W0
    have h2 := div_mul_cont (K := tourConst + 4) (c := awCoeff) M1 (by linarith) C0 c2
    have h3 : Real.exp (-1) ^ 2 * awConst ≤ 1 * awConst :=
      mul_le_mul_of_nonneg_right (by nlinarith) C0
    rw [hT] at h h2
    unfold openConst; linarith
  · rw [pairCost_symm]; exact t_f_mm hπ'
  · rw [pairCost_symm]; exact t_ww_f hπ'
  · exact t_f_wm hπ
  · exact t_f_mw hπ
  · exact t_f_mm hπ
  · exact t_joint (open_f_f hm ha W0)

/-- The coefficient of `S_δ` for `δ = a / m ≤ 1/200`. -/
theorem twoBlock_time_le (hm : 1 ≤ m) (ha : 200 * a ≤ m) {π : Equiv.Perm (Label m)}
    (hπ : π 0 ≠ 0) : ∑' t, missProb π (twoBlockSteps m a) t ≤
      ENNReal.ofReal (awCoeff * m - a / 2000 + openConst) := by
  have ha' : a ≤ m := by omega
  have hne := nonempty_reorder ha'
  have := isProbabilityMeasure_openChoice ha'
  have M1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) < m := by linarith
  obtain ⟨c1, c2⟩ := awCoeff_bounds
  obtain ⟨t1, t2⟩ := awWaitR_bounds
  obtain ⟨e1, e2⟩ := exp_neg_one_bounds
  have W0 : 0 ≤ awCoeff * m + awConst := by
    have := missConst_ge
    unfold awConst; positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, (a : ℝ) = d * m := ⟨a / m, by field_simp⟩
  have har : 200 * (a : ℝ) ≤ m := by exact_mod_cast ha
  have a0 : (0 : ℝ) ≤ a := by positivity
  have d0 : 0 ≤ d := by
    have : d = a / m := by rw [hd]; field_simp
    rw [this]; positivity
  have d1 : d ≤ 1 / 200 := by
    have : d = a / m := by rw [hd]; field_simp
    rw [this, div_le_iff₀ m0]; linarith
  refine tsum_missProb_glueLaw_le π (2 * m) (openRound a) (openChoice m a) (awSteps m awWait)
    (roundP_nonneg (openWeight_nonneg awWait) π (openRound a))
    (roundP_spec (openWeight_nonneg awWait) (openWeight_sum _) π (openRound a)) W0
    (aw_time_le hπ hm) ?_
  rw [roundP_total]
  have hw : ∀ u u', 0 ≤ openWeight awWaitR u * openWeight awWaitR u' := fun u u' =>
    mul_nonneg (openWeight_nonneg awWait u) (openWeight_nonneg awWait u')
  change ∑ u, ∑ u', openWeight awWaitR u * openWeight awWaitR u' * _ ≤ _
  have h1 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
    Finset.sum_le_sum fun u' (_ : u' ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (pairCost_le_table hm ha' hd hπ u u') (hw u u')
  refine h1.trans ?_
  have h2 : ∑ u, ∑ u', openWeight awWaitR u * openWeight awWaitR u' *
      (m * openTable awCoeff (Real.exp (-1)) d u u' + openConst) =
      m * (∑ u, ∑ u', openWeight awWaitR u * openWeight awWaitR u' *
        openTable awCoeff (Real.exp (-1)) d u u') + openConst := by
    have h3 : ∑ u, ∑ u', openWeight awWaitR u * openWeight awWaitR u' * openConst =
        openConst := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [openWeight_sum]; ring
    rw [Finset.mul_sum]
    conv_rhs => rw [← h3]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u' _ => ?_
    ring
  rw [h2]
  have h4 := mul_le_mul_of_nonneg_left
    (openTable_total c1 c2 t1 t2 e1 e2 d0 d1 aw_balance) m0.le
  have h5 : (m : ℝ) * (awCoeff - d / 2000) = awCoeff * m - a / 2000 := by rw [hd]; ring
  rw [h5] at h4
  linarith

/-- **[Cembrano2026Asymptotics], Theorem 1 (p. 3)**, with explicit constants: for every
`n = m + 1 ≥ 2` the strategy `S_δ` with `δ = 1/200` meets in expected time at most
`(c - 1/400000) n + O(1)`. -/
theorem twoBlock_expectedTime_le (hm : 1 ≤ m) :
    expectedTime (twoBlock m (m / 200) (Nat.div_le_self _ _)) ≤
      ENNReal.ofReal ((awCoeff - 1 / 400000) * (m + 1) + (openConst + 1)) := by
  refine expectedTime_le fun π => ?_
  have := isProbabilityMeasure_twoBlockSteps (Nat.div_le_self m 200)
  unfold twoBlock
  rw [expectedTimeAt_ofSteps]
  refine (twoBlock_time_le hm (Nat.mul_div_le m 200) π.2).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : (m : ℝ) ≤ 200 * ((m / 200 : ℕ) : ℝ) + 200 := by
    exact_mod_cast (show m ≤ 200 * (m / 200) + 200 by omega)
  have := awCoeff_bounds.1
  linarith

end Total

end MobilityMatters.Survey.SymmetricRendezvousSearch.Locations
