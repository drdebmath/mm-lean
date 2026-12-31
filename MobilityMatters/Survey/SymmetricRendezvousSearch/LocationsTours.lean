module

public import Mathlib.Logic.Equiv.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform tours and forbidden cells (hub task #7287)

Lemma file of `symmetric-rendezvous-search/locations`.  Two players who tour the same locations in
independent uniform orders miss each other when one uniform bijection avoids a set of forbidden
cells.  `avoiding_prob` says that a uniform bijection of `N` positions avoids `m` cells, at most two
in each row and in each column, with probability `exp (-m / N)` up to `O(1 / N)`.  This takes the
place of Lemma 1 of [Cembrano2026Asymptotics] (p. 5), where the source uses inclusion-exclusion and
the concentration of a hypergeometric overlap.  The proof here is our own: delete one cell or fix
it, and compare the two smaller problems (`card_avoiding_erase`).

| Source | Lean | Status |
|---|---|---|
| [Cembrano2026Asymptotics] Lemma 1, p. 5: a simultaneous tour has exponential survival | `avoiding_prob`; `tour_miss_le`, `le_tour_miss` | PROVED (own form, with rate `O(1/N)`) |
| two tours of the same partition, p. 6 | `two_tours_miss_le` | PROVED (own form) |
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.Locations

open Finset
open scoped BigOperators

/-! ### Bijections that avoid a set of cells -/

section Cells

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The bijections that use no cell of `C`. -/
def avoiding (C : Finset (α × β)) : Finset (α ≃ β) :=
  Finset.univ.filter fun σ => ∀ x, (x, σ x) ∉ C

/-- The cells of `D` outside the row `a` and the column `b`. -/
def minorCells (a : α) (b : β) (D : Finset (α × β)) : Finset ({x // x ≠ a} × {y // y ≠ b}) :=
  Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ D

/-- At most two cells in each row and in each column. -/
def Thin (C : Finset (α × β)) : Prop :=
  (∀ a, (C.filter fun p => p.1 = a).card ≤ 2) ∧ ∀ b, (C.filter fun p => p.2 = b).card ≤ 2

/-- A bijection with `σ a = b` is a bijection of the rest. -/
def fixEquiv (a : α) (b : β) : {σ : α ≃ β // σ a = b} ≃ ({x // x ≠ a} ≃ {y // y ≠ b}) :=
  (Equiv.subtypeEquiv ((Equiv.optionSubtypeNe a).symm.equivCongr (Equiv.refl β))
    (by intro σ; simp [Equiv.equivCongr])).trans (Equiv.optionSubtype b)

omit [Fintype α] [Fintype β] in
theorem fixEquiv_apply (a : α) (b : β) (σ : {σ : α ≃ β // σ a = b}) (x : {x // x ≠ a}) :
    ((fixEquiv a b σ x : {y // y ≠ b}) : β) = σ.1 x.1 := by
  simp [fixEquiv, Equiv.equivCongr]

theorem card_fix (a : α) (b : β) (D : Finset (α × β)) (hD : (a, b) ∉ D) :
    (Finset.univ.filter fun σ : α ≃ β => σ a = b ∧ ∀ x, (x, σ x) ∉ D).card =
      (avoiding (minorCells a b D)).card := by
  refine Finset.card_bij (fun σ h => fixEquiv a b ⟨σ, (Finset.mem_filter.mp h).2.1⟩) ?_ ?_ ?_
  · intro σ h
    have h2 := (Finset.mem_filter.mp h).2.2
    simp only [avoiding, minorCells, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x
    rw [fixEquiv_apply]
    exact h2 x.1
  · intro σ h τ h' e
    exact congrArg Subtype.val ((fixEquiv a b).injective e)
  · intro e he
    obtain ⟨σ, rfl⟩ := (fixEquiv a b).surjective e
    simp only [avoiding, minorCells, Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨σ.1, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨σ.2, fun x => ?_⟩
    by_cases hx : x = a
    · subst hx; rw [σ.2]; exact hD
    · have := he ⟨x, hx⟩
      rwa [fixEquiv_apply] at this

theorem card_fix_le (a : α) (b : β) (D : Finset (α × β)) :
    (Finset.univ.filter fun σ : α ≃ β => σ a = b ∧ ∀ x, (x, σ x) ∉ D).card ≤
      (avoiding (minorCells a b D)).card := by
  by_cases hD : (a, b) ∈ D
  · have : (Finset.univ.filter fun σ : α ≃ β => σ a = b ∧ ∀ x, (x, σ x) ∉ D) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      rintro σ - ⟨h1, h2⟩
      exact h2 a (by rw [h1]; exact hD)
    rw [this]; simp
  · exact (card_fix a b D hD).le

/-- **Deletion and contraction** of one forbidden cell. -/
theorem card_avoiding_erase {C : Finset (α × β)} {a : α} {b : β} (h : (a, b) ∈ C) :
    (avoiding (C.erase (a, b))).card =
      (avoiding C).card + (avoiding (minorCells a b (C.erase (a, b)))).card := by
  rw [← card_fix a b _ (Finset.notMem_erase _ _), ← Finset.card_union_of_disjoint]
  · congr 1
    ext σ
    simp only [avoiding, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, not_and]
    constructor
    · intro hσ
      by_cases e : σ a = b
      · exact Or.inr ⟨e, hσ⟩
      · refine Or.inl fun x => hσ x fun hx => e ?_
        obtain ⟨h1, h2⟩ := Prod.mk.inj hx
        rw [← h1, h2]
    · rintro (hσ | hσ)
      · exact fun x _ => hσ x
      · exact hσ.2
  · rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [avoiding, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1 a (by rw [h2.1]; exact h)

theorem card_minorCells_le (a : α) (b : β) (D : Finset (α × β)) :
    (minorCells a b D).card ≤ D.card := by
  refine Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
  · intro p _ q _ e
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

theorem card_le_minorCells (a : α) (b : β) (D : Finset (α × β)) :
    D.card ≤ (minorCells a b D).card + (D.filter fun p => p.1 = a).card +
      (D.filter fun p => p.2 = b).card := by
  have hs : D ⊆ ((minorCells a b D).image fun p => (p.1.1, p.2.1)) ∪
      (D.filter fun p => p.1 = a) ∪ (D.filter fun p => p.2 = b) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : p.1 = a
    · exact Or.inl (Or.inr ⟨hp, h1⟩)
    by_cases h2 : p.2 = b
    · exact Or.inr ⟨hp, h2⟩
    · refine Or.inl (Or.inl (Finset.mem_image.mpr ⟨(⟨p.1, h1⟩, ⟨p.2, h2⟩), ?_, rfl⟩))
      simpa [minorCells] using hp
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _
  exact Nat.add_le_add_right Finset.card_image_le _

omit [Fintype α] [Fintype β] in
theorem Thin.mono {C D : Finset (α × β)} (h : Thin C) (hs : D ⊆ C) : Thin D :=
  ⟨fun a => (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (h.1 a),
    fun b => (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (h.2 b)⟩

theorem Thin.minor {D : Finset (α × β)} (h : Thin D) (a : α) (b : β) :
    Thin (minorCells a b D) := by
  constructor
  · intro x
    refine le_trans ?_ (h.1 x.1)
    refine Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_
    · intro p hp
      have := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp this.1).2, ?_⟩)
      exact congrArg Subtype.val this.2
    · intro p _ q _ e
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · intro y
    refine le_trans ?_ (h.2 y.1)
    refine Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_
    · intro p hp
      have := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp this.1).2, ?_⟩)
      exact congrArg Subtype.val this.2
    · intro p _ q _ e
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

omit [Fintype β] in
theorem Thin.card_le {C : Finset (α × β)} (h : Thin C) : C.card ≤ 2 * Fintype.card α := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => by simp)]
  refine (Finset.sum_le_sum fun a _ => h.1 a).trans ?_
  simp [mul_comm]

omit [Fintype α] [Fintype β] in
theorem card_erase_row {C : Finset (α × β)} (h : Thin C) {a : α} {b : β} (hc : (a, b) ∈ C) :
    ((C.erase (a, b)).filter fun p => p.1 = a).card ≤ 1 := by
  have : ((C.erase (a, b)).filter fun p => p.1 = a).card < (C.filter fun p => p.1 = a).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
      (Finset.filter_subset_filter _ (Finset.erase_subset _ _)) |>.mpr ⟨(a, b), ?_, ?_⟩)
    · simp [hc]
    · simp
  have := h.1 a
  omega

omit [Fintype α] [Fintype β] in
theorem card_erase_col {C : Finset (α × β)} (h : Thin C) {a : α} {b : β} (hc : (a, b) ∈ C) :
    ((C.erase (a, b)).filter fun p => p.2 = b).card ≤ 1 := by
  have : ((C.erase (a, b)).filter fun p => p.2 = b).card < (C.filter fun p => p.2 = b).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
      (Finset.filter_subset_filter _ (Finset.erase_subset _ _)) |>.mpr ⟨(a, b), ?_, ?_⟩)
    · simp [hc]
    · simp
  have := h.2 b
  omega

theorem card_avoiding_le {N : ℕ} (hα : Fintype.card α = N) (hβ : Fintype.card β = N)
    (C : Finset (α × β)) : (avoiding C).card ≤ N.factorial := by
  have e : α ≃ β := Fintype.equivOfCardEq (hα.trans hβ.symm)
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_equiv e, hα]

end Cells

/-! ### The analytic step -/

/-- `exp (-x)` is 1-Lipschitz on the nonnegative reals. -/
theorem exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.exp (-u) ≤ Real.exp (-v) + (v - u) := by
  have h1 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by
    have := Real.add_one_le_exp (-(v - u)); linarith
  have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 := Real.exp_pos (-u)
  rw [h1]
  nlinarith

theorem avoiding_comb {p p1 p2 t X Y r u : ℝ} (hp : p = p1 - p2 * t) (t0 : 0 < t) (X0 : 0 < X)
    (X1 : X ≤ 1) (XY : X ≤ Y + 3 * t ∧ Y ≤ X + 3 * t) (r1 : 1 - t ≤ r) (r2 : r ≤ 1 - t + t ^ 2)
    (u1 : 1 ≤ u) (e1 : |p1 - X| ≤ 25 * u * t) (e2 : |p2 - Y| ≤ 35 * u * t) :
    |p - X * r| ≤ 25 * (u * (1 + 3 * t)) * t := by
  rw [abs_le] at e1 e2 ⊢
  obtain ⟨e1a, e1b⟩ := e1
  obtain ⟨e2a, e2b⟩ := e2
  have q1 : (p2 - Y) * t ≤ 35 * u * t * t := mul_le_mul_of_nonneg_right e2b t0.le
  have q2 : -(35 * u * t) * t ≤ (p2 - Y) * t := mul_le_mul_of_nonneg_right e2a t0.le
  have q3 : (Y - X) * t ≤ 3 * t * t := mul_le_mul_of_nonneg_right (by linarith [XY.2]) t0.le
  have q4 : (X - Y) * t ≤ 3 * t * t := mul_le_mul_of_nonneg_right (by linarith [XY.1]) t0.le
  have q5 : X * r ≤ X * (1 - t + t ^ 2) := mul_le_mul_of_nonneg_left r2 X0.le
  have q6 : X * (1 - t) ≤ X * r := mul_le_mul_of_nonneg_left r1 X0.le
  have q7 : X * t ^ 2 ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right X1 (by positivity)
  have q8 : 1 * (t * t) ≤ u * (t * t) := mul_le_mul_of_nonneg_right u1 (by positivity)
  have q9 : 0 < t * t := mul_pos t0 t0
  rw [hp]
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem avoiding_step {n m k p p1 p2 : ℝ} (hn : 26 ≤ n) (hk0 : 0 ≤ k) (hkm : k ≤ m)
    (hmk : m ≤ k + 2) (hm : m + 1 ≤ 2 * n) (hp : p = p1 - p2 / n)
    (h1 : |p1 - Real.exp (-(m / n))| ≤ 25 * Real.exp (3 * (m / n)) / n)
    (h2 : |p2 - Real.exp (-(k / (n - 1)))| ≤ 25 * Real.exp (3 * (k / (n - 1))) / (n - 1)) :
    |p - Real.exp (-((m + 1) / n))| ≤ 25 * Real.exp (3 * ((m + 1) / n)) / n := by
  have n0 : 0 < n := by linarith
  have n1 : 0 < n - 1 := by linarith
  have m0 : 0 ≤ m := hk0.trans hkm
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / n := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t ≤ 1 / 26 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) hn
  have hs : 1 / (n - 1) ≤ 26 / 25 * t := by
    rw [ht, div_le_iff₀ n1]
    have : 26 / 25 * (1 / n) * (n - 1) = 26 / 25 - 26 / 25 * (1 / n) := by field_simp
    rw [this, ← ht]; linarith
  obtain ⟨x, hx⟩ : ∃ x, x = m / n := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = k / (n - 1) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have x2 : x ≤ 2 := by rw [hx, div_le_iff₀ n0]; linarith
  have yx : y ≤ x + 52 / 25 * t := by
    have a1 : y ≤ m / (n - 1) := by rw [hy]; exact div_le_div_of_nonneg_right hkm n1.le
    have a2 : m / (n - 1) = x + x * (1 / (n - 1)) := by rw [hx]; field_simp; ring
    have a3 : x * (1 / (n - 1)) ≤ 2 * (26 / 25 * t) :=
      mul_le_mul x2 hs (by positivity) (by norm_num)
    linarith
  have xy : x ≤ y + 2 * t := by
    have a1 : k / n ≤ y := by
      rw [hy]; exact div_le_div_of_nonneg_left hk0 n1 (by linarith)
    have a2 : x ≤ (k + 2) / n := by rw [hx]; exact div_le_div_of_nonneg_right hmk n0.le
    have a3 : (k + 2) / n = k / n + 2 * t := by rw [ht]; ring
    linarith
  -- the two exponentials are close
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-x) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Real.exp (-y) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-t) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact Real.exp_pos _
  have X1 : X ≤ 1 := by rw [hX]; exact Real.exp_le_one_iff.mpr (by linarith)
  have XY : X ≤ Y + 3 * t ∧ Y ≤ X + 3 * t := by
    rw [hX, hY]
    rcases le_total x y with h | h
    · have := exp_neg_sub_le x0 h
      have h' : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      constructor <;> linarith
    · have := exp_neg_sub_le y0 h
      have h' : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
      constructor <;> linarith
  have r1 : 1 - t ≤ r := by rw [hr]; have := Real.add_one_le_exp (-t); linarith
  have r2 : r ≤ 1 - t + t ^ 2 := by
    have a1 : r * Real.exp t = 1 := by rw [hr, ← Real.exp_add]; simp
    have a2 := Real.add_one_le_exp t
    have a3 : 0 < r := by rw [hr]; exact Real.exp_pos _
    have a4 : r * (1 + t) ≤ 1 := by nlinarith
    nlinarith [pow_pos t0 3]
  have target : Real.exp (-((m + 1) / n)) = X * r := by
    rw [hX, hr, ← Real.exp_add]; congr 1; rw [hx, ht]; ring
  -- the error terms
  obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (3 * x) := ⟨_, rfl⟩
  have u1 : 1 ≤ u := by rw [hu]; exact Real.one_le_exp (by linarith)
  have eq4 : Real.exp (1 / 4) ≤ 4 / 3 := by
    have a1 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by rw [← Real.exp_add]; simp
    have a2 := Real.add_one_le_exp (-(1 / 4) : ℝ)
    have a3 := Real.exp_pos (1 / 4 : ℝ)
    nlinarith
  have ey : Real.exp (3 * y) ≤ 4 / 3 * u := by
    calc Real.exp (3 * y) ≤ Real.exp (1 / 4 + 3 * x) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (1 / 4) * u := by rw [Real.exp_add, hu]
      _ ≤ 4 / 3 * u := mul_le_mul_of_nonneg_right eq4 (by linarith)
  have goalR : 25 * (u * (1 + 3 * t)) * t ≤ 25 * Real.exp (3 * ((m + 1) / n)) / n := by
    have a1 : Real.exp (3 * ((m + 1) / n)) = u * Real.exp (3 * t) := by
      rw [hu, ← Real.exp_add]; congr 1; rw [hx, ht]; ring
    have a2 := Real.add_one_le_exp (3 * t)
    rw [a1, div_eq_mul_one_div, ← ht]
    refine mul_le_mul_of_nonneg_right ?_ t0.le
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e1 : |p1 - X| ≤ 25 * u * t := by
    rw [hX, hx]; refine h1.trans (le_of_eq ?_); rw [hu, hx, ht]; ring
  have e2 : |p2 - Y| ≤ 35 * u * t := by
    rw [hY]
    have a0 : |p2 - Real.exp (-y)| ≤ 25 * Real.exp (3 * y) * (1 / (n - 1)) := by
      rw [hy]; refine h2.trans (le_of_eq ?_); ring
    refine a0.trans ?_
    have a1 : 25 * Real.exp (3 * y) * (1 / (n - 1)) ≤ 25 * (4 / 3 * u) * (26 / 25 * t) :=
      mul_le_mul (by linarith) hs (by positivity) (by positivity)
    have a2 : 0 ≤ u * t := by positivity
    nlinarith
  rw [target]
  refine le_trans ?_ goalR
  exact avoiding_comb (by rw [hp, ht]; ring) t0 X0 X1 XY r1 r2 u1 e1 e2

/-- **A uniform bijection of `N` positions avoids `m` cells**, at most two in each row and column,
with probability `exp (-m / N)` up to `O(1 / N)`. -/
theorem avoiding_prob (m : ℕ) : ∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (N : ℕ), Fintype.card α = N → Fintype.card β = N → 1 ≤ N →
    ∀ C : Finset (α × β), Thin C → C.card = m →
      |((avoiding C).card : ℝ) / (N.factorial : ℝ) - Real.exp (-((m : ℝ) / N))| ≤
        25 * Real.exp (3 * ((m : ℝ) / N)) / N := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro α β _ _ _ _ N hα hβ hN C hC hm
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  by_cases hsmall : N ≤ 25
  · have h25 : (N : ℝ) ≤ 25 := by exact_mod_cast hsmall
    have a1 : ((avoiding C).card : ℝ) / (N.factorial : ℝ) ≤ 1 := by
      rw [div_le_one hf]; exact_mod_cast card_avoiding_le hα hβ C
    have a2 : (0 : ℝ) ≤ ((avoiding C).card : ℝ) / (N.factorial : ℝ) := by positivity
    have a3 : Real.exp (-((m : ℝ) / N)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have a4 := Real.exp_pos (-((m : ℝ) / N))
    have a5 : (1 : ℝ) ≤ Real.exp (3 * ((m : ℝ) / N)) := Real.one_le_exp (by positivity)
    have a6 : (1 : ℝ) ≤ 25 * Real.exp (3 * ((m : ℝ) / N)) / N := by
      rw [le_div_iff₀ (by linarith)]; linarith
    refine le_trans ?_ a6
    rw [abs_le]; constructor <;> linarith
  push Not at hsmall
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    have : C = ∅ := Finset.card_eq_zero.mp hm
    subst this
    have hc : (avoiding (∅ : Finset (α × β))).card = N.factorial := by
      have e : α ≃ β := Fintype.equivOfCardEq (hα.trans hβ.symm)
      rw [← hα, ← Fintype.card_equiv e]
      simp [avoiding, Finset.card_univ]
    rw [hc, div_self hf.ne']
    simp
    positivity
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨⟨a, b⟩, hc⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  have hD : (C.erase (a, b)).card = m' := by rw [Finset.card_erase_of_mem hc]; omega
  have tD : Thin (C.erase (a, b)) := hC.mono (Finset.erase_subset _ _)
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have i1 := ih m' (by omega) α β (N' + 1) hα hβ hN _ tD hD
  have hk1 := card_minorCells_le a b (C.erase (a, b))
  have hk2 := card_le_minorCells a b (C.erase (a, b))
  have hk3 := card_erase_row hC hc
  have hk4 := card_erase_col hC hc
  have hα' : Fintype.card {x // x ≠ a} = N' := by
    rw [Fintype.card_subtype_compl, hα]; simp
  have hβ' : Fintype.card {y // y ≠ b} = N' := by
    rw [Fintype.card_subtype_compl, hβ]; simp
  have i2 := ih (minorCells a b (C.erase (a, b))).card (by omega) _ _ N' hα' hβ' (by omega) _
    (tD.minor a b) rfl
  have hle := hC.card_le
  have hcast : ((N' + 1 : ℕ) : ℝ) - 1 = (N' : ℝ) := by push_cast; ring
  have key := avoiding_step (n := ((N' + 1 : ℕ) : ℝ)) (m := (m' : ℝ))
    (k := ((minorCells a b (C.erase (a, b))).card : ℝ))
    (p := ((avoiding C).card : ℝ) / ((N' + 1).factorial : ℝ))
    (by exact_mod_cast hsmall) (by positivity)
    (by exact_mod_cast (show (minorCells a b (C.erase (a, b))).card ≤ m' by omega))
    (by exact_mod_cast (show m' ≤ (minorCells a b (C.erase (a, b))).card + 2 by omega))
    (by exact_mod_cast (show m' + 1 ≤ 2 * (N' + 1) by omega)) ?_ i1 (by rw [hcast]; exact i2)
  · rw [Nat.cast_succ m']; exact key
  · rw [card_avoiding_erase hc, Nat.factorial_succ]
    have : (0 : ℝ) < (N'.factorial : ℝ) := by exact_mod_cast N'.factorial_pos
    push_cast
    field_simp
    ring

/-- The constant of the error term. -/
noncomputable def tourConst : ℝ := 25 * Real.exp 6

theorem tourConst_ge : 25 ≤ tourConst := by
  have : (1 : ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  unfold tourConst; linarith

section Bounds

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem avoiding_near {N : ℕ} (hα : Fintype.card α = N) (hβ : Fintype.card β = N) (hN : 1 ≤ N)
    {C : Finset (α × β)} (hC : Thin C) :
    |((avoiding C).card : ℝ) / (N.factorial : ℝ) - Real.exp (-((C.card : ℝ) / N))| ≤
      tourConst / N := by
  refine (avoiding_prob _ α β N hα hβ hN C hC rfl).trans ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine div_le_div_of_nonneg_right ?_ hNr.le
  unfold tourConst
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have h1 : (C.card : ℝ) ≤ 2 * N := by
    have := hC.card_le; rw [hα] at this; exact_mod_cast this
  have : (C.card : ℝ) / N ≤ 2 := by rw [div_le_iff₀ hNr]; exact h1
  linarith

end Bounds

/-! ### Averages over uniform tours -/

/-- The indicator of a proposition, as a real number. -/
noncomputable def ind (P : Prop) : ℝ := open Classical in if P then 1 else 0

theorem ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]
theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · rw [ind_true hP, ind_true (h hP)]
  · rw [ind_false hP]; exact ind_nonneg Q

theorem expect_ind_eq {m : ℕ} (P : Equiv.Perm (Fin m) → Prop) [DecidablePred P] :
    𝔼 σ, ind (P σ) = ((Finset.univ.filter P).card : ℝ) / (m.factorial : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_perm, Fintype.card_fin]
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold ind
  by_cases h : P σ <;> simp [h]

/-- The position of a fixed location in a uniform tour is uniform. -/
theorem expect_position {m : ℕ} (z : Fin m) (f : Fin m → ℝ) :
    𝔼 σ : Equiv.Perm (Fin m), f (σ.symm z) = 𝔼 i, f i := by
  have : Nonempty (Fin m) := ⟨z⟩
  have h1 : ∀ z' : Fin m, 𝔼 σ : Equiv.Perm (Fin m), f (σ.symm z') =
      𝔼 σ : Equiv.Perm (Fin m), f (σ.symm z) := by
    intro z'
    refine Fintype.expect_equiv (Equiv.mulLeft (Equiv.swap z z')) _ _ fun σ => ?_
    congr 1
    symm
    rw [Equiv.symm_apply_eq]
    simp
  calc 𝔼 σ : Equiv.Perm (Fin m), f (σ.symm z)
      = 𝔼 _z' : Fin m, 𝔼 σ : Equiv.Perm (Fin m), f (σ.symm z) := (Fintype.expect_const _).symm
    _ = 𝔼 z' : Fin m, 𝔼 σ : Equiv.Perm (Fin m), f (σ.symm z') :=
        Finset.expect_congr rfl fun z' _ => (h1 z').symm
    _ = 𝔼 σ : Equiv.Perm (Fin m), 𝔼 z' : Fin m, f (σ.symm z') := Finset.expect_comm _ _ _
    _ = 𝔼 _σ : Equiv.Perm (Fin m), 𝔼 i, f i := by
        refine Finset.expect_congr rfl fun σ _ => ?_
        exact Fintype.expect_equiv σ.symm _ _ fun _ => rfl
    _ = 𝔼 i, f i := Fintype.expect_const _

/-! ### Forbidden cells of a tour against a known tour

`y i` is the location, in the player's own labels, that the other player visits at position `i` of
the tour, and `none` when this is the player's own home. -/

section Tour

variable {m : ℕ}

/-- The cells `(κ i, v)` with `y i = some v`, for the positions `i` in `I`. -/
def tourCells (κ : Equiv.Perm (Fin m)) (y : Fin m → Option (Fin m)) (I : Finset (Fin m)) :
    Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => κ.symm p.1 ∈ I ∧ y (κ.symm p.1) = some p.2

/-- A tour visits each location at most once, and the player's home at most once. -/
structure IsTour (y : Fin m → Option (Fin m)) : Prop where
  inj : ∀ i j v, y i = some v → y j = some v → i = j
  home : ∀ i j, y i = none → y j = none → i = j

variable {κ κ' : Equiv.Perm (Fin m)} {y y' : Fin m → Option (Fin m)} {I I' : Finset (Fin m)}

theorem tourCells_row (a : Fin m) :
    ((tourCells κ y I).filter fun p => p.1 = a).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  simp only [tourCells, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have h1 : p.1 = q.1 := hp.2.trans hq.2.symm
  have h2 : some p.2 = some q.2 := by rw [← hp.1.2, ← hq.1.2, h1]
  exact Prod.ext h1 (Option.some.inj h2)

theorem tourCells_col (hy : IsTour y) (b : Fin m) :
    ((tourCells κ y I).filter fun p => p.2 = b).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  simp only [tourCells, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have h2 : p.2 = q.2 := hp.2.trans hq.2.symm
  have := hy.inj _ _ q.2 (h2 ▸ hp.1.2) hq.1.2
  exact Prod.ext (κ.symm.injective this) h2

theorem tourCells_card_le : (tourCells κ y I).card ≤ I.card := by
  refine Finset.card_le_card_of_injOn (fun p => κ.symm p.1) ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.1
  · intro p hp q hq e
    have hp := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.2
    have hq := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.2
    have h1 : p.1 = q.1 := κ.symm.injective e
    rw [h1, hq] at hp
    exact Prod.ext h1 (Option.some.inj hp).symm

theorem le_tourCells_card (hy : IsTour y) : I.card ≤ (tourCells κ y I).card + 1 := by
  have hs : I ⊆ ((tourCells κ y I).image fun p => κ.symm p.1) ∪ I.filter fun i => y i = none := by
    intro i hi
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    cases h : y i with
    | none => exact Or.inr ⟨hi, rfl⟩
    | some v =>
      refine Or.inl ⟨(κ i, v), ?_, by simp⟩
      simp [tourCells, hi, h]
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add Finset.card_image_le (Finset.card_le_one.mpr fun i hi j hj => ?_)
  exact hy.home i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem tourCells_thin (hy : IsTour y) : Thin (tourCells κ y I) :=
  ⟨fun a => (tourCells_row a).trans one_le_two, fun b => (tourCells_col hy b).trans one_le_two⟩

theorem tourCells_union_thin (hy : IsTour y) (hy' : IsTour y') :
    Thin (tourCells κ y I ∪ tourCells κ' y' I') := by
  constructor
  · intro a
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (tourCells_row a) (tourCells_row a))
  · intro b
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (tourCells_col hy b) (tourCells_col hy' b))

theorem mem_avoiding_tourCells {σ : Equiv.Perm (Fin m)} :
    σ ∈ avoiding (tourCells κ y I) ↔ ∀ i ∈ I, y i ≠ some (σ (κ i)) := by
  simp only [avoiding, tourCells, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
  constructor
  · intro h i hi
    have := h (κ i)
    simpa using this (by simpa using hi)
  · intro h x hx
    have := h _ hx
    simpa using this

/-- An event that forces a uniform tour to avoid thin cells is unlikely. -/
theorem expect_ind_le {P : Equiv.Perm (Fin m) → Prop} (hm : 1 ≤ m) {C : Finset (Fin m × Fin m)}
    (hC : Thin C) (hP : ∀ σ, P σ → σ ∈ avoiding C) {s : ℝ} {k : ℕ}
    (hk : s ≤ C.card + k) :
    𝔼 σ, ind (P σ) ≤ Real.exp (-(s / m)) + (tourConst + k) / m := by
  classical
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : 𝔼 σ, ind (P σ) ≤ ((avoiding C).card : ℝ) / (m.factorial : ℝ) := by
    rw [expect_ind_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun σ hσ => hP σ (Finset.mem_filter.mp hσ).2
  have h2 := (abs_le.mp (avoiding_near (Fintype.card_fin m) (Fintype.card_fin m) hm hC)).2
  have h3 : Real.exp (-((C.card : ℝ) / m)) ≤ Real.exp (-(s / m)) + k / m := by
    have k0 : (0 : ℝ) ≤ k / m := by positivity
    rcases le_total ((C.card : ℝ) / m) (s / m) with h | h
    · have := exp_neg_sub_le (by positivity) h
      have h4 : s / m ≤ (C.card + k) / m := div_le_div_of_nonneg_right hk m0.le
      rw [add_div] at h4
      linarith
    · have : Real.exp (-((C.card : ℝ) / m)) ≤ Real.exp (-(s / m)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
  rw [add_div]
  linarith

/-- **One simultaneous tour**: the players miss each other at all positions of `I` with probability
at most `exp (-|I| / m) + O(1 / m)`. -/
theorem tour_miss_le {P : Equiv.Perm (Fin m) → Prop} (hm : 1 ≤ m) (κ : Equiv.Perm (Fin m))
    (hy : IsTour y) (hP : ∀ σ, P σ → ∀ i ∈ I, y i ≠ some (σ (κ i))) :
    𝔼 σ, ind (P σ) ≤ Real.exp (-((I.card : ℝ) / m)) + (tourConst + 1) / m := by
  have := expect_ind_le (P := P) hm (tourCells_thin (κ := κ) (I := I) hy)
    (fun σ h => mem_avoiding_tourCells.mpr (hP σ h)) (s := I.card) (k := 1)
    (by exact_mod_cast le_tourCells_card hy)
  simpa using this

/-- The matching lower bound. -/
theorem le_tour_miss {P : Equiv.Perm (Fin m) → Prop} (hm : 1 ≤ m) (κ : Equiv.Perm (Fin m))
    (hy : IsTour y) (hP : ∀ σ, (∀ i ∈ I, y i ≠ some (σ (κ i))) → P σ) :
    Real.exp (-((I.card : ℝ) / m)) - tourConst / m ≤ 𝔼 σ, ind (P σ) := by
  classical
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((avoiding (tourCells κ y I)).card : ℝ) / (m.factorial : ℝ) ≤ 𝔼 σ, ind (P σ) := by
    rw [expect_ind_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun σ hσ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP σ (mem_avoiding_tourCells.mp hσ)⟩
  have h2 := (abs_le.mp (avoiding_near (Fintype.card_fin m) (Fintype.card_fin m) hm
    (tourCells_thin (κ := κ) (I := I) hy))).1
  have h3 : Real.exp (-((I.card : ℝ) / m)) ≤ Real.exp (-(((tourCells κ y I).card : ℝ) / m)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ m0.le))
    exact_mod_cast tourCells_card_le
  linarith

/-- **Two simultaneous tours** whose orders are tied to each other: `o` bounds the number of cells
the two tours share. -/
theorem two_tours_miss_le {P : Equiv.Perm (Fin m) → Prop} (hm : 1 ≤ m)
    (κ κ' : Equiv.Perm (Fin m)) (hy : IsTour y) (hy' : IsTour y')
    (hP : ∀ σ, P σ → (∀ i ∈ I, y i ≠ some (σ (κ i))) ∧ ∀ i ∈ I', y' i ≠ some (σ (κ' i))) {o : ℕ}
    (ho : (tourCells κ y I ∩ tourCells κ' y' I').card ≤ o) :
    𝔼 σ, ind (P σ) ≤
      Real.exp (-(((I.card : ℝ) + I'.card) / m)) + (tourConst + (2 + o : ℕ)) / m := by
  refine expect_ind_le (P := P) hm
    (tourCells_union_thin (κ := κ) (κ' := κ') (I := I) (I' := I') hy hy') (fun σ h => ?_) ?_
  · have h1 := mem_avoiding_tourCells.mpr (hP σ h).1
    have h2 := mem_avoiding_tourCells.mpr (hP σ h).2
    simp only [avoiding, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      not_or] at h1 h2 ⊢
    exact fun x => ⟨h1 x, h2 x⟩
  · have h1 := le_tourCells_card (κ := κ) (I := I) hy
    have h2 := le_tourCells_card (κ := κ') (I := I') hy'
    have h3 := Finset.card_union_add_card_inter (tourCells κ y I) (tourCells κ' y' I')
    exact_mod_cast (show I.card + I'.card ≤
      (tourCells κ y I ∪ tourCells κ' y' I').card + (2 + o) by omega)

/-- **One simultaneous tour, with the position of one location prescribed.** -/
theorem tour_miss_at_le {P : Equiv.Perm (Fin m) → Prop} (hm : 1 ≤ m) (κ : Equiv.Perm (Fin m))
    (hy : IsTour y) (r z : Fin m)
    (hP : ∀ σ, P σ → σ r = z ∧ ∀ i ∈ I, y i ≠ some (σ (κ i))) :
    𝔼 σ, ind (P σ) ≤
      1 / m * (Real.exp (-((I.card : ℝ) / m)) + (2 * tourConst + 3) / m) := by
  classical
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have T0 := tourConst_ge
  rcases Nat.lt_or_ge 1 m with h1m | h1m
  swap
  · have : m = 1 := by omega
    have hle : 𝔼 σ, ind (P σ) ≤ 1 := Finset.expect_le Finset.univ_nonempty fun σ _ => ind_le_one _
    refine hle.trans ?_
    have := Real.exp_pos (-((I.card : ℝ) / m))
    have hm1 : (m : ℝ) = 1 := by exact_mod_cast ‹m = 1›
    rw [hm1] at this ⊢
    linarith
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set C := tourCells κ y I with hCdef
  have c1 : 𝔼 σ, ind (P σ) ≤
      ((avoiding (minorCells r z C)).card : ℝ) / ((n + 1).factorial : ℝ) := by
    rw [expect_ind_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr (le_trans (Finset.card_le_card fun σ hσ => ?_) (card_fix_le r z C))
    have h := hP σ (Finset.mem_filter.mp hσ).2
    have h' := mem_avoiding_tourCells.mpr h.2
    simp only [avoiding, Finset.mem_filter, Finset.mem_univ, true_and] at h' ⊢
    exact ⟨h.1, h'⟩
  have hα' : Fintype.card {x : Fin (n + 1) // x ≠ r} = n := by
    rw [Fintype.card_subtype_compl]; simp
  have hβ' : Fintype.card {x : Fin (n + 1) // x ≠ z} = n := by
    rw [Fintype.card_subtype_compl]; simp
  have c2 := (abs_le.mp (avoiding_near hα' hβ' hn
    ((tourCells_thin (κ := κ) (I := I) hy).minor r z))).2
  rw [← hCdef] at c2
  have k1 := card_le_minorCells r z C
  have k2 : (C.filter fun p => p.1 = r).card ≤ 1 := tourCells_row r
  have k3 : (C.filter fun p => p.2 = z).card ≤ 1 := tourCells_col hy z
  have k4 : I.card ≤ C.card + 1 := le_tourCells_card hy
  have k5 : (I.card : ℝ) ≤ (minorCells r z C).card + 3 := by
    exact_mod_cast (show I.card ≤ (minorCells r z C).card + 3 by omega)
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (minorCells r z C).card := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; positivity
  rw [← hg] at k5 c2
  have c3 : Real.exp (-(g / n)) ≤
      Real.exp (-((I.card : ℝ) / ((n + 1 : ℕ) : ℝ))) + 3 / ((n + 1 : ℕ) : ℝ) := by
    have a1 : g / ((n + 1 : ℕ) : ℝ) ≤ g / n :=
      div_le_div_of_nonneg_left g0 n0 (by push_cast; linarith)
    have a2 : Real.exp (-(g / n)) ≤ Real.exp (-(g / ((n + 1 : ℕ) : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    refine a2.trans ?_
    have a5 : (0 : ℝ) ≤ 3 / ((n + 1 : ℕ) : ℝ) := by positivity
    rcases le_total (g / ((n + 1 : ℕ) : ℝ)) ((I.card : ℝ) / ((n + 1 : ℕ) : ℝ)) with h | h
    · have a3 := exp_neg_sub_le (by positivity) h
      have a4 : (I.card : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (g + 3) / ((n + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right k5 m0.le
      rw [add_div] at a4
      linarith
    · have := Real.exp_le_exp.mpr (neg_le_neg h)
      linarith
  have c4 : tourConst / n ≤ 2 * tourConst / ((n + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ n0 m0]
    push_cast
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  refine c1.trans ?_
  have c5 : ((avoiding (minorCells r z C)).card : ℝ) / ((n + 1).factorial : ℝ) =
      1 / ((n + 1 : ℕ) : ℝ) * (((avoiding (minorCells r z C)).card : ℝ) / (n.factorial : ℝ)) := by
    have : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [c5]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_div]
  linarith

end Tour

/-! ### The sum of the survival probabilities -/

theorem sum_exp_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.exp (-((j : ℝ) / m)) ≤
      m * (1 - Real.exp (-((n : ℝ) / m))) + n / m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-((n : ℝ) / m)) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / m := ⟨_, rfl⟩
    have hmt : (m : ℝ) * t = 1 := by rw [ht]; field_simp
    have t0 : 0 < t := by rw [ht]; positivity
    have e : Real.exp (-(((n + 1 : ℕ) : ℝ) / m)) = X * Real.exp (-t) := by
      rw [hX, ← Real.exp_add]; congr 1; rw [ht]; push_cast; ring
    have X0 : 0 < X := by rw [hX]; exact Real.exp_pos _
    have X1 : X ≤ 1 := by
      rw [hX]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have r1 : Real.exp (-t) * (1 + t) ≤ 1 := by
      have a1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      have a2 := Real.add_one_le_exp t
      have a3 := Real.exp_pos (-t)
      nlinarith
    have r2 : Real.exp (-t) ≤ 1 - t + t ^ 2 := by
      have a3 := Real.exp_pos (-t)
      nlinarith [pow_pos t0 3]
    have e2 : ((n + 1 : ℕ) : ℝ) / m = n / m + t := by rw [ht]; push_cast; ring
    rw [e, e2, ← hX]
    rw [← hX] at ih
    have r3 : (m : ℝ) * (X * Real.exp (-t)) ≤ m * (X * (1 - t + t ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r2 X0.le) m0.le
    have r4 : (m : ℝ) * (X * (1 - t + t ^ 2)) = m * X - X * (m * t) + X * t * (m * t) := by ring
    rw [hmt] at r4
    have r5 : X * t ≤ 1 * t := mul_le_mul_of_nonneg_right X1 t0.le
    nlinarith

theorem le_sum_exp {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    m * (1 - Real.exp (-((n : ℝ) / m))) ≤ ∑ j ∈ Finset.range n, Real.exp (-((j : ℝ) / m)) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-((n : ℝ) / m)) := ⟨_, rfl⟩
    have e : Real.exp (-(((n + 1 : ℕ) : ℝ) / m)) = X * Real.exp (-(1 / m)) := by
      rw [hX, ← Real.exp_add]; congr 1; push_cast; ring
    have X0 : 0 < X := by rw [hX]; exact Real.exp_pos _
    rw [e, ← hX]
    rw [← hX] at ih
    have a1 : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / m)) := by
      have := Real.add_one_le_exp (-(1 / (m : ℝ))); linarith
    have a2 : (m : ℝ) * (X * (1 - 1 / m)) ≤ m * (X * Real.exp (-(1 / m))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 X0.le) m0.le
    have a3 : (m : ℝ) * (X * (1 - 1 / m)) = m * X - X := by field_simp
    linarith

end MobilityMatters.Survey.SymmetricRendezvousSearch.Locations
