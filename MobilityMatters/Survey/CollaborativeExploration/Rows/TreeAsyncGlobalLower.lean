module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.ModelToTraversal
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.TraversalLower
public import MobilityMatters.Formalization.Bound.CollaborativeExploration.TreeAsyncGlobal

@[expose] public section

/-!
# Lower bound, variant `tree_async_global`: [Cosson2025Asynchronous] Theorem 3.2 as `MoveRegretLower`

Hub task #1180 (contract and coordinator ruling of 7 Dec 2026). Cos25 v2 Thm 3.2 (p.9-10): an
asynchronous collective tree exploration algorithm with `c(k)(n + k D)` moves has `c(k) = Ω(log² k)`.
Proof (p.10): at `k = w³ 2^(w+5)`, Lemma 5.2 (`ModelToTraversal.model_to_traversal`, re-proved in the
model with the sentinel construction of rulings (a)-(d)) gives a fractional traversal with overhead
`(3c/k, 3c+3)`; either `3c/k ≥ 1/(w 2^(w+1))`, so `c ≥ 16 w²/3`, or Prop. 5.3 (`LayeredTree.prop53`)
gives a `(48 c + 64)`-competitive width-`w` algorithm and Cos25 Thm 2.2 gives `cst w² ≤ 48 c + 64`;
with `log₂ k < 5 w` both contradict `c = log²k / C` for `C = ⌈2400/cst⌉ + 5` and `w` large.

**The traversal bound.** Cos25 Thm 2.2, from [BCR23] Sec. 3.6, is the hypothesis `BCR23.FractionalTraversalLower` of the
main theorem (a `Prop` in the vocabulary of `Lemmas/LayeredTree.lean`). It is proved in `Lemmas/TraversalLower.lean`
(`fractionalTraversalLower`, hub task #7528), so the row `obligation_lb_Cosson2025Asynchronous_tree_async_global_0` is
proved without a hypothesis.

| Lean | content | status |
|---|---|---|
| `log2_team_lt` | `log₂ (w³ 2^(w+5)) < 5 w` for `w ≥ 5` | PROVED |
| `tree_async_global_moveRegretLower_of_BCR23` | `BCR23.FractionalTraversalLower → MoveRegretLower model_tree_async_global (measuresAt … true)` | PROVED (CONDITIONAL: `BCR23.FractionalTraversalLower`), from the pieces #2995-#2998 |
| `obligation_lb_Cosson2025Asynchronous_tree_async_global_0_at_model` | Cos25 Thm 3.2 at the variant's model | PROVED, no hypothesis |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.RowsTreeAsyncGlobalLower

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.LayeredTree
open MobilityMatters.Survey.CollaborativeExploration.ModelToTraversal

/-- `log₂ (w³ 2^(w+5)) < 5 w` for `w ≥ 5`. -/
theorem log2_team_lt (w : ℕ) (hw : 5 ≤ w) : Nat.log2 (w ^ 3 * 2 ^ (w + 5)) < 5 * w := by
  have hpos : w ^ 3 * 2 ^ (w + 5) ≠ 0 := by positivity
  rw [Nat.log2_lt hpos]
  have h1 : w ^ 3 < (2 ^ w) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by norm_num)
  calc w ^ 3 * 2 ^ (w + 5) < (2 ^ w) ^ 3 * 2 ^ (w + 5) :=
        Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 2 ^ (4 * w + 5) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ (5 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **[Cosson2025Asynchronous] Theorem 3.2 in the model `tree_async_global`, conditional on its
Theorem 2.2** (from BCR23 Sec. 3.6; proved as `fractionalTraversalLower`). -/
theorem tree_async_global_moveRegretLower_of_BCR23 (hBCR : BCR23.FractionalTraversalLower) :
    MoveRegretLower model_tree_async_global (measuresAt axes_tree_async_global (by decide) true) := by
  obtain ⟨cst, hcst, hlow⟩ := hBCR
  intro a _hsolve
  obtain ⟨C, hCdef⟩ : ∃ C : ℕ, C = ⌈2400 / cst⌉₊ + 5 := ⟨_, rfl⟩
  refine ⟨C, by omega, ?_⟩
  intro N
  -- the width
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ, w = N + ⌈128 / cst⌉₊ + 5 := ⟨_, rfl⟩
  have hw5 : 5 ≤ w := by omega
  have hw1 : 1 ≤ w := by omega
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = w ^ 3 * 2 ^ (w + 5) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rw [hkdef]; positivity)
  have hwk : w ≤ k := by
    have h1 : 1 ≤ w * w * 2 ^ (w + 5) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc w = w * 1 := (mul_one w).symm
      _ ≤ w * (w * w * 2 ^ (w + 5)) := Nat.mul_le_mul_left _ h1
      _ = k := by rw [hkdef]; ring
  by_contra hcon
  push Not at hcon
  -- every admitted instance with team `k` has a valid bound below `log²k / C · (n + k D)`
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℕ, Lg = Nat.log2 k := ⟨_, rfl⟩
  have hLg5 : Lg < 5 * w := by rw [hLg, hkdef]; exact log2_team_lt w hw5
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (Lg : ℝ) ^ 2 / C := ⟨_, rfl⟩
  have hCpos : (0 : ℝ) < C := by rw [hCdef]; positivity
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hbound : ∀ x : model_tree_async_global.World, model_tree_async_global.admits a x →
      model_tree_async_global.teamAt a x = k →
      ∃ b : ℕ, meas.movesAtMost a x b ∧
        (b : ℝ) ≤ c * ((model_tree_async_global.size x : ℝ) + (k : ℝ) * (meas.depth x : ℝ)) := by
    intro x hx hteam
    obtain ⟨b, hb, hlt⟩ := hcon x hx (by rw [hteam]; omega)
    refine ⟨b, hb, ?_⟩
    rw [hteam, ← hLg] at hlt
    have hlt' : (C : ℝ) * b + C < (Lg : ℝ) ^ 2 *
        ((model_tree_async_global.size x : ℝ) + (k : ℝ) * (meas.depth x : ℝ)) := by
      exact_mod_cast hlt
    rw [hcdef, div_mul_eq_mul_div, le_div_iff₀ hCpos]
    nlinarith
  obtain ⟨xalg, hxalg⟩ := model_to_traversal a w k hw1 hk1 c hc0 hbound
  have hcle : c ≤ 25 * (w : ℝ) ^ 2 / C := by
    rw [hcdef]
    apply div_le_div_of_nonneg_right _ hCpos.le
    have : (Lg : ℝ) ≤ 5 * w := by exact_mod_cast hLg5.le
    have h0 : (0 : ℝ) ≤ Lg := by positivity
    nlinarith
  have hwR : (5 : ℝ) ≤ w := by exact_mod_cast hw5
  have hkR : (k : ℝ) = (w : ℝ) ^ 3 * 2 ^ (w + 5) := by rw [hkdef]; push_cast; ring
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  by_cases hsmall : 3 * c / k < 1 / ((w : ℝ) * 2 ^ (w + 1))
  · -- case (1): Prop 5.3 and [BCR23]
    obtain ⟨z, hz⟩ := prop53 w hw1 (3 * c / k) (3 * c + 3) (by positivity) hsmall (by positivity)
      xalg hxalg
    obtain ⟨I, hIw, hID, hIcost⟩ := hlow w hw1 z hz.1
    have hzc := hz.2 I hIw
    have hD : (1 : ℝ) ≤ I.depth := by exact_mod_cast hID
    have key : cst * (w : ℝ) ^ 2 ≤ 16 * (3 * c + 3) + 16 := by
      have := hIcost.trans hzc
      have hDpos : (0 : ℝ) < I.depth := by linarith
      exact le_of_mul_le_mul_right (by linarith) hDpos
    -- `48 c ≤ 1200 w² / C ≤ cst w² / 2`
    have hC : 2400 / cst ≤ (C : ℝ) := by
      rw [hCdef]; push_cast
      have := Nat.le_ceil (2400 / cst); linarith
    have h48 : 48 * c ≤ cst * (w : ℝ) ^ 2 / 2 := by
      have h1 : 48 * c ≤ 1200 * (w : ℝ) ^ 2 / C := by
        have := mul_le_mul_of_nonneg_left hcle (by norm_num : (0 : ℝ) ≤ 48)
        calc 48 * c ≤ 48 * (25 * (w : ℝ) ^ 2 / C) := this
          _ = 1200 * (w : ℝ) ^ 2 / C := by ring
      have h2 : 1200 * (w : ℝ) ^ 2 / C ≤ cst * (w : ℝ) ^ 2 / 2 := by
        rw [div_le_div_iff₀ hCpos (by norm_num)]
        have : 2400 ≤ cst * C := by
          have := mul_le_mul_of_nonneg_left hC hcst.le
          rwa [mul_div_cancel₀ _ hcst.ne'] at this
        nlinarith [sq_nonneg (w : ℝ)]
      linarith
    have hw2 : cst * (w : ℝ) ^ 2 ≤ 128 := by linarith
    have hwbig : 128 / cst < (w : ℝ) := by
      have := Nat.le_ceil (128 / cst)
      have : ((⌈128 / cst⌉₊ : ℕ) : ℝ) + 5 ≤ w := by rw [hwdef]; push_cast; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)]
      linarith
    have : 128 < cst * w := by
      rw [div_lt_iff₀ hcst] at hwbig; linarith
    nlinarith
  · -- case (2): `c ≥ 16 w² / 3`, against `c ≤ 25 w² / C ≤ 5 w²`
    push Not at hsmall
    have h2pow : (2 : ℝ) ^ (w + 5) = 16 * 2 ^ (w + 1) := by
      rw [show w + 5 = (w + 1) + 4 by ring, pow_add]; norm_num; ring
    have hpos2 : (0 : ℝ) < 2 ^ (w + 1) := by positivity
    have hwpos : (0 : ℝ) < w := by linarith
    have hc16 : 16 * (w : ℝ) ^ 2 ≤ 3 * c := by
      rw [div_le_div_iff₀ (by positivity) hkpos] at hsmall
      rw [hkR, h2pow] at hsmall
      have : (w : ℝ) * 2 ^ (w + 1) * (16 * (w : ℝ) ^ 2) ≤ (w : ℝ) * 2 ^ (w + 1) * (3 * c) := by
        nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have hC5 : (5 : ℝ) ≤ C := by rw [hCdef]; push_cast; linarith [(Nat.cast_nonneg ⌈2400 / cst⌉₊ : (0:ℝ) ≤ _)]
    have hc5 : c ≤ 5 * (w : ℝ) ^ 2 := by
      calc c ≤ 25 * (w : ℝ) ^ 2 / C := hcle
        _ ≤ 25 * (w : ℝ) ^ 2 / 5 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hC5
        _ = 5 * (w : ℝ) ^ 2 := by ring
    nlinarith

/-- **[Cosson2025Asynchronous] Theorem 3.2 in the model `tree_async_global`**: every algorithm that explores every admitted
tree has a move regret of `Ω(log² k)`, on arbitrarily large teams. -/
theorem obligation_lb_Cosson2025Asynchronous_tree_async_global_0_at_model :
    Claims.collaborative_exploration.obligation_lb_Cosson2025Asynchronous_tree_async_global_0_at_model :=
  tree_async_global_moveRegretLower_of_BCR23 fractionalTraversalLower

end MobilityMatters.Survey.CollaborativeExploration.RowsTreeAsyncGlobalLower
