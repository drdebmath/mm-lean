module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesWide

@[expose] public section

/-!
# Online exploration, variant `estimates`: a mixed level, and a bound above `5/3` for every `ϑ > 5/3`

Hub task #7470, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Result.**  For every `ϑ ≥ 5/3`, no algorithm has a ratio below `min((5 + ϑ - √((ϑ + 1)² + 4))/2, √3)` (`ratio_ge_short`).
This is above `5/3` for every `ϑ > 5/3`; before, `5/3` was the best bound for `5/3 < ϑ ≤ 2`.  At `ϑ = 2` it is
`(7 - √13)/2 = 1.697…` (`ratio_ge_short_two`).  It is above `EstimatesWide.wideBound` for `5/3 < ϑ < 2 √3 - 1 = 2.464…`, and `√3`
from there on (`wideBound_le_shortBound`).  **Row E2 is not proved here**: it stays open for `5/3 < ϑ < 15/4`.

## The level

The graph is the two-port chain of `EstimatesLower`, with `K` components.  The adversary combines two earlier rules: components
are fixed one by one (`EstimatesReturn`), and a dear link costs more than a round trip of a component gains (`EstimatesWide`:
links weigh `ω` or `(1 + σ) ω` with `σ = ϑ - 1`; a round trip pays the floor `b` and `s ω`, with `s ≤ σ`).

* A share `s` of the even components is *free* (`ShortFree`): component `2 i` is free if `⌊s (i + 1)⌋ > ⌊s i⌋`.  Free components are
  never fixed.
* Every other component, odd or even, is *fixed* when its first link is seen, if `s` times the number of such components seen
  before, plus `5`, is at most `(2 - s)` times the number of unpaid cuts (`ShortFixed`).
* At a fixed component only links at its port `false` (on its left) or `true` (on its right) are cheap.  Apart from that, the
  links at the owner of a cut are cheap, and all of them if the owner is in a fixed component (`ShortCheap`).

## The argument

* *From port to port* (`short_any`).  A fixed component may pay nothing above its floor.  All unpaid cuts but two have different
  cuts that are crossed three times (`unpaid_le`).  Each of these costs `2 ω` more, which covers `s ω` for one component and
  `(2 - s) ω` for `(2 - s)/s` fixed ones.  So the walk costs at least `K (b + (1 + s) ω)`.
* *Round trips* (`short_gain`).  Let `t = min(s, σ - s)`.  A fixed component returns inside, for `s ω`, or a cut next to it has a
  dear crossing (`short_fixed_pays`).  Give fixed odd components the gain `s ω` and fixed even ones `t ω`.  Neighbours together
  have at most `σ ω`, so one dear crossing covers both (`short_shares`).  Before the last decision against fixing a component,
  a component that is not fixed but was paid for gains `s ω` itself, and the fixed component behind it pays again
  (`short_core`).  The rule and the density of the free components make this cover the unpaid cuts.  Together a round trip gains
  `(s + t (1 - s))/2 · ω` per component, but for eleven times `ω`.
* *Growth.*  The next links can weigh `K ω` if `K (2 s - 1) + 11 ≤ K (s + t (1 - s))/2`, so for large `K` if
  `2 s - 1 < (s + t (1 - s))/2`.  For `t = σ - s` this is `s² - (4 + σ) s + 2 + σ > 0`; for `t = s` it is `(1 + s)² < 3`.  The
  ratio tends to `1 + s`.

`short_cost`, `short_collect`, `short_any`, `short_core` and `short_tour` follow `ret_cost`, `collect`, `ret_any`, `pair_core` and
`ret_tour` of `EstimatesReturn`, whose statements are about the rule there and cannot be applied to this one.

**Why this rule stops at `√3`** (on paper only, not in Lean).  About a share `s/2` of the components is free, and a free
component that was left unpaid gains nothing in a round trip; the others gain at most `s ω`.

## Status

| source | Lean | status |
|---|---|---|
| (none) each cut pays for its two components | `short_shares`, `short_shares_dir` | PROVED (hypotheses: `0 < ω`, `0 ≤ s ≤ σ`, the gains `y` are in `[0, s]` and at most `σ` for two neighbours, `hq` (each `q j` is `0` or `1`), `hA`, `hX`, `h1`, `h2`, `h3` on payments and crossings, which `short_gain` proves for round trips) |
| (none) one more level with free and fixed components | `shortGadget`, `short_any`, `short_gain`, `short_loop`, `short_tour` | PROVED (hypotheses: `0 < ω`, `LoopPays G`, `WideFloor G b`, `a + σ ω = b + s ω`, `0 ≤ s ≤ 1`, `0 ≤ t ≤ s`, `s + t ≤ σ`, `0 < K`, `K (2 s - 1) + 11 ≤ K (s + t (1 - s))/2`) |
| (none) the recursive instance | `exists_shortLevel` | PROVED (hypotheses: those on `σ, s, t, K`) |
| (none) from the level to a ratio `1 + s` | `ratio_ge_of_short` | PROVED (hypotheses: the algorithm explores every instance; `0 ≤ s ≤ 1`, `0 ≤ t ≤ s`, `s + t ≤ σ`, `2 s - 1 < (s + t (1 - s))/2`, `1 + σ ≤ θ`, `0 < ε`) |
| [Gehnen2025Graph] Thm 3 p. 7 with `min((5 + ϑ - √((ϑ + 1)² + 4))/2, √3)` for `min(ϑ, 2)` | `ratio_ge_short` | PROVED (hypotheses: the algorithm explores every instance; `5/3 ≤ θ`; `0 < ε`) |
| the same at `ϑ = 2`: ratio `(7 - √13)/2` | `ratio_ge_short_two` | PROVED (hypotheses: the algorithm explores every instance; `0 < ε`) |
| (none) the best bound so far on `model_estimates`, for all `ϑ ≥ 1` | `needsAt_shortBound`, `wideBound_le_shortBound` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 15/4` |
| (none) this rule gives no bound above `√3` | none | NOT STATED: argument on paper only |

## What is not covered

* The bound `min(ϑ, 2)` for `5/3 < ϑ < 15/4`, and a bound above `√3` for `ϑ < 3`.
* A robot strategy with ratio `√3 + o(1)` on a class of two-port chains.
* Rows with missing links, offline tours with dear links, cycles and trees of components; randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesShort

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesExit (dear Own own_side chainGadget)
open MobilityMatters.Survey.OnlineExploration.EstimatesLevels
open MobilityMatters.Survey.OnlineExploration.EstimatesReturn
open MobilityMatters.Survey.OnlineExploration.EstimatesWide

/-! ## The free components -/

/-- **The free components**: a share `s` of the even ones.  They are never fixed. -/
def ShortFree (s : ℝ) (j : ℕ) : Prop :=
  j % 2 = 0 ∧ ⌊s * ((j / 2 : ℕ) : ℝ)⌋₊ < ⌊s * ((j / 2 + 1 : ℕ) : ℝ)⌋₊

open Classical in
/-- `1` for a free component, else `0`. -/
noncomputable def shortFr (s : ℝ) (j : ℕ) : ℝ := if ShortFree s j then 1 else 0

/-- What a fixed component gains in a round trip: `s` at odd places, `t` at even places. -/
noncomputable def shortY (s t : ℝ) (j : ℕ) : ℝ := if j % 2 = 1 then s else t

theorem shortFr_cases (s : ℝ) (j : ℕ) : (ShortFree s j ∧ shortFr s j = 1) ∨ (¬ ShortFree s j ∧ shortFr s j = 0) := by
  by_cases h : ShortFree s j
  · exact Or.inl ⟨h, ite_eq_left h⟩
  · exact Or.inr ⟨h, ite_eq_right h⟩

/-- The number of free components among the first `n`. -/
theorem short_free_sum {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, shortFr s j = (⌊s * (((n + 1) / 2 : ℕ) : ℝ)⌋₊ : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have e1 : (n + 1) / 2 = n / 2 := by omega
      have e2 : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
      rw [e1, e2]
      have k1 : ⌊s * ((n / 2 : ℕ) : ℝ)⌋₊ ≤ ⌊s * ((n / 2 + 1 : ℕ) : ℝ)⌋₊ :=
        Nat.floor_le_floor (by rw [Nat.cast_add, Nat.cast_one]; nlinarith)
      have k2 : ⌊s * ((n / 2 + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊s * ((n / 2 : ℕ) : ℝ)⌋₊ + 1 := by
        rw [← Nat.floor_add_one (by positivity)]
        exact Nat.floor_le_floor (by rw [Nat.cast_add, Nat.cast_one]; nlinarith)
      rcases shortFr_cases s n with ⟨hf, e⟩ | ⟨hf, e⟩
      · have : ⌊s * ((n / 2 + 1 : ℕ) : ℝ)⌋₊ = ⌊s * ((n / 2 : ℕ) : ℝ)⌋₊ + 1 := by have := hf.2; omega
        rw [e, this]; push_cast; ring
      · have : ⌊s * ((n / 2 + 1 : ℕ) : ℝ)⌋₊ = ⌊s * ((n / 2 : ℕ) : ℝ)⌋₊ := by
          have : ¬ (⌊s * ((n / 2 : ℕ) : ℝ)⌋₊ < ⌊s * ((n / 2 + 1 : ℕ) : ℝ)⌋₊) := fun h' => hf ⟨h, h'⟩
          omega
        rw [e, this, add_zero]
    · have e2 : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      have e : shortFr s n = 0 := ite_eq_right (fun h' => by have := h'.1; omega)
      rw [e, e2, add_zero]

theorem short_free_ge {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (n : ℕ) :
    s * n - 2 ≤ 2 * ∑ j ∈ Finset.range n, shortFr s j := by
  rw [short_free_sum h0 h1]
  have k1 := Nat.lt_floor_add_one (s * (((n + 1) / 2 : ℕ) : ℝ))
  have k2 : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
  nlinarith [mul_le_mul_of_nonneg_left k2 h0]

theorem short_free_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, shortFr s j ≤ s * (n + 1) := by
  rw [short_free_sum h0 h1]
  have k1 := Nat.floor_le (show 0 ≤ s * (((n + 1) / 2 : ℕ) : ℝ) by positivity)
  have k2 : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * ((n + 1) / 2) ≤ n + 1)
  nlinarith [mul_le_mul_of_nonneg_left k2 h0]

/-- What the components that are not free gain, if all of them are fixed. -/
theorem short_total {s t : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ s) (K : ℕ) :
    K * ((s + t * (1 - s)) / 2) - 1 ≤ ∑ j ∈ Finset.range K, shortY s t j * (1 - shortFr s j) := by
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range n, shortY s t j * (1 - shortFr s j) =
      s * ((n / 2 : ℕ) : ℝ) + t * (((n + 1) / 2 : ℕ) : ℝ) - t * ∑ j ∈ Finset.range n, shortFr s j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      unfold shortY
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have e1 : (n + 1) / 2 = n / 2 := by omega
        have e2 : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
        rw [ite_eq_right (by omega), e1, e2]; push_cast; ring
      · have e1 : (n + 1) / 2 = n / 2 + 1 := by omega
        have e2 : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
        have e : shortFr s n = 0 := ite_eq_right (fun h' => by have := h'.1; omega)
        rw [ite_eq_left h, e1, e2, e]; push_cast; ring
  rw [key]
  have k1 := short_free_le h0 h1 K
  have k2 : (K : ℝ) - 1 ≤ 2 * ((K / 2 : ℕ) : ℝ) := by
    have : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ 2 * (K / 2) + 1)
    linarith
  have k3 : (K : ℝ) ≤ 2 * (((K + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ 2 * ((K + 1) / 2))
  have k4 := mul_le_mul_of_nonneg_left k1 t0
  have k5 := mul_le_mul_of_nonneg_left k2 h0
  have k6 := mul_le_mul_of_nonneg_left k3 t0
  nlinarith [mul_le_mul t1 h1 h0 h0]

/-- On both sides of a component, about a share `s/2` of the components is free. -/
theorem short_free_side {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {K : ℕ} (b : Bool) {j₀ : ℕ} (hj : j₀ < K)
    [DecidablePred (fun j => Before b j j₀)] :
    s * ((Finset.range K).filter (fun j => Before b j j₀)).card - 3 ≤
      2 * ∑ j ∈ (Finset.range K).filter (fun j => Before b j j₀), shortFr s j := by
  cases b
  · have e : (Finset.range K).filter (fun j => Before false j j₀) = Finset.range j₀ := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      show (j < K ∧ j < j₀) ↔ j < j₀
      omega
    rw [e, Finset.card_range]
    linarith [short_free_ge h0 h1 j₀]
  · have e : (Finset.range K).filter (fun j => Before true j j₀) = Finset.Ico (j₀ + 1) K := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      show (j < K ∧ j₀ < j) ↔ (j₀ + 1 ≤ j ∧ j < K)
      omega
    rw [e, Finset.sum_Ico_eq_sub _ (show j₀ + 1 ≤ K from hj), Nat.card_Ico, Nat.cast_sub (show j₀ + 1 ≤ K from hj)]
    have k1 := short_free_ge h0 h1 K
    have k2 := short_free_le h0 h1 (j₀ + 1)
    push_cast at k2 ⊢
    nlinarith

/-! ## Sharing the dear links -/

/-- **Each cut pays for its two components.**  Along the walk, a fixed component `j` (`F j`) gains `y j`, a component
that is not fixed gains `s` if it was paid for (`q j = 0`); `Z j` are the components before the last decision. -/
theorem short_shares {K : ℕ} {σ s ω : ℝ} (hω : 0 < ω) (hs0 : 0 ≤ s) (hsσ : s ≤ σ) {A X y q : ℕ → ℝ} {D : ℕ → ℕ}
    {F Z : ℕ → Prop} [DecidablePred F] [DecidablePred Z] (hA : ∀ j < K, 0 ≤ A j) (hX : ∀ l ≤ K, σ * ω * D l ≤ X l)
    (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j ≤ s) (hy2 : ∀ j, j + 1 < K → y j + y (j + 1) ≤ σ)
    (hq : ∀ j, q j = 0 ∨ q j = 1)
    (h1 : ∀ j < K, ¬ F j → Z j → q j = 0 → s * ω ≤ A j + σ * ω * D (j + 1))
    (h2 : ∀ j < K, F j → s * ω ≤ A j ∨ 1 ≤ D j ∨ 1 ≤ D (j + 1))
    (h3 : ∀ j, j + 1 < K → ¬ F j → Z j → F (j + 1) → Z (j + 1) ∧ (q j = 0 → q (j + 1) = 0 →
      s * ω ≤ A j ∨ s * ω ≤ A (j + 1) ∨ 1 ≤ D (j + 1 + 1) ∨ 2 * (s * ω) ≤ X (j + 1))) :
    ∑ j ∈ Finset.range K, ω * (if F j then y j - s * (if Z j then q j else 0) else if Z j then s * (1 - q j) else 0) ≤
      ∑ j ∈ Finset.range K, A j + ∑ l ∈ Finset.range (K + 1), X l := by
  have hσ : 0 ≤ σ := hs0.trans hsσ
  have hsω : 0 ≤ s * ω := by positivity
  have hX0 : ∀ l ≤ K, 0 ≤ X l := fun l hl => le_trans (by positivity) (hX l hl)
  let w : ℕ → ℝ := fun j => ω * (if F j then y j - s * (if Z j then q j else 0) else if Z j then s * (1 - q j) else 0)
  let R : ℕ → ℝ := fun j => if F j then y j * ω * D (j + 1) else if Z j then max 0 (s * ω * (1 - q j) - A j) else 0
  have hyω : ∀ j, 0 ≤ y j * ω ∧ y j * ω ≤ s * ω := fun j =>
    ⟨mul_nonneg (hy0 j) hω.le, mul_le_mul_of_nonneg_right (hy1 j) hω.le⟩
  have one : ∀ {c : ℝ} {n : ℕ}, 0 ≤ c → 1 ≤ n → c ≤ c * n := fun {c n} hc hn => by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hR0 : ∀ j < K, 0 ≤ R j := by
    intro j _
    show 0 ≤ (if F j then _ else _)
    split_ifs
    · exact mul_nonneg (hyω j).1 (Nat.cast_nonneg _)
    · exact le_max_left _ _
    · exact le_rfl
  have hRX : ∀ j < K, R j ≤ X (j + 1) := by
    intro j hj
    have k1 := hX (j + 1) hj
    have k0 : (0 : ℝ) ≤ D (j + 1) := Nat.cast_nonneg _
    show (if F j then _ else _) ≤ _
    split_ifs with f z
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ k0) k1
      exact mul_le_mul_of_nonneg_right ((hy1 j).trans hsσ) hω.le
    · refine max_le (hX0 _ hj) ?_
      rcases hq j with e | e
      · have := h1 j hj f z e
        rw [e]; linarith
      · rw [e]; linarith [hA j hj, hX0 (j + 1) hj]
    · exact hX0 _ hj
  -- one component
  have step : ∀ j < K, ∀ L, 0 ≤ L → (F j → (Z j → q j = 0) → y j * ω ≤ A j + L + y j * ω * D (j + 1)) →
      w j ≤ A j + L + R j := by
    intro j hj L hL hF
    have a0 := hA j hj
    have r0 := hR0 j hj
    show ω * (if F j then _ else _) ≤ A j + L + (if F j then _ else _)
    by_cases f : F j
    · rw [ite_eq_left f, ite_eq_left f]
      by_cases z : Z j
      · rw [ite_eq_left z]
        rcases hq j with e | e
        · have := hF f (fun _ => e)
          rw [e]; linarith
        · have := mul_nonneg (hyω j).1 (Nat.cast_nonneg (α := ℝ) (D (j + 1)))
          have := (hyω j).2
          rw [e]; linarith
      · have := hF f (fun h => absurd h z)
        rw [ite_eq_right z]; linarith
    · rw [ite_eq_right f, ite_eq_right f]
      by_cases z : Z j
      · rw [ite_eq_left z, ite_eq_left z]
        have := le_max_right 0 (s * ω * (1 - q j) - A j)
        nlinarith
      · rw [ite_eq_right z, ite_eq_right z]; linarith
  have key : ∀ m, m < K → ∑ j ∈ Finset.range (m + 1), w j ≤
      ∑ j ∈ Finset.range (m + 1), A j + ∑ l ∈ Finset.range (m + 1), X l + R m := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp only [Nat.zero_add, Finset.sum_range_one]
      refine step 0 hm (X 0) (hX0 0 (Nat.zero_le _)) (fun f _ => ?_)
      have p0 := hyω 0
      have p1 := mul_nonneg p0.1 (Nat.cast_nonneg (α := ℝ) (D (0 + 1)))
      rcases h2 0 hm f with h | h | h
      · linarith [hX0 0 (Nat.zero_le _)]
      · have := one (mul_nonneg hσ hω.le) h
        have := hX 0 (Nat.zero_le _)
        have := mul_le_mul_of_nonneg_right hsσ hω.le
        linarith [hA 0 hm]
      · linarith [one p0.1 h, hA 0 hm, hX0 0 (Nat.zero_le _)]
    | succ m ih =>
      intro hm
      have hm' : m < K := by omega
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1)]
      have i1 := ih hm'
      have x0 := hX0 (m + 1) hm.le
      have xD := hX (m + 1) hm.le
      have r1 := hRX m hm'
      have a1 := hA (m + 1) hm
      have p0 := hyω (m + 1)
      have p1 := mul_nonneg p0.1 (Nat.cast_nonneg (α := ℝ) (D (m + 1 + 1)))
      have hsσω := mul_le_mul_of_nonneg_right hsσ hω.le
      suffices H : F (m + 1) → (Z (m + 1) → q (m + 1) = 0) →
          y (m + 1) * ω ≤ A (m + 1) + (X (m + 1) - R m) + y (m + 1) * ω * D (m + 1 + 1) by
        have := step (m + 1) hm (X (m + 1) - R m) (by linarith) H
        linarith
      intro f hz
      -- nothing was taken from the cut
      have easy : R m = 0 → y (m + 1) * ω ≤ A (m + 1) + (X (m + 1) - R m) + y (m + 1) * ω * D (m + 1 + 1) := by
        intro e
        rw [e]
        rcases h2 (m + 1) hm f with h | h | h
        · linarith
        · linarith [one (mul_nonneg hσ hω.le) h]
        · linarith [one p0.1 h]
      by_cases f' : F m
      · have e : R m = y m * ω * D (m + 1) := ite_eq_left f'
        rcases h2 (m + 1) hm f with h | h | h
        · linarith
        · have k1 := one p0.1 h
          have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hy2 m hm) hω.le)
            (Nat.cast_nonneg (α := ℝ) (D (m + 1)))
          rw [e]; nlinarith
        · linarith [one p0.1 h]
      by_cases z : Z m
      · have e : R m = max 0 (s * ω * (1 - q m) - A m) := by
          show (if F m then _ else _) = _
          rw [ite_eq_right f', ite_eq_left z]
        have a0 := hA m hm'
        obtain ⟨z', h⟩ := h3 m hm f' z f
        rcases hq m with e' | e'
        · rcases h e' (hz z') with h | h | h | h
          · refine easy ?_
            rw [e, e']; exact max_eq_left (by linarith)
          · linarith
          · linarith [one p0.1 h]
          · have : R m ≤ s * ω := by
              rw [e, e']; exact max_le hsω (by linarith)
            linarith
        · refine easy ?_
          rw [e, e']; exact max_eq_left (by linarith)
      · refine easy ?_
        show (if F m then _ else _) = _
        rw [ite_eq_right f', ite_eq_right z]
  cases K with
  | zero => simpa using hX0 0 le_rfl
  | succ K =>
    have k1 := key K (Nat.lt_succ_self _)
    have k2 := hRX K (Nat.lt_succ_self _)
    rw [Finset.sum_range_succ _ (K + 1)]
    show ∑ j ∈ Finset.range (K + 1), w j ≤ _
    linarith

/-- The cut over which a walk from the new port `b` reaches component `j`. -/
def shortIn (b : Bool) (j : ℕ) : ℕ := if b then j + 1 else j

/-- The cut behind component `j`, seen from the new port `b`. -/
def shortOut (b : Bool) (j : ℕ) : ℕ := if b then j else j + 1

/-- `short_shares` for walks from either new port. -/
theorem short_shares_dir {K : ℕ} (d : Bool) {σ s ω : ℝ} (hω : 0 < ω) (hs0 : 0 ≤ s) (hsσ : s ≤ σ) {A X y q : ℕ → ℝ}
    {D : ℕ → ℕ} {F Z : ℕ → Prop} [DecidablePred F] [DecidablePred Z] (hA : ∀ j < K, 0 ≤ A j)
    (hX : ∀ l ≤ K, σ * ω * D l ≤ X l) (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j ≤ s)
    (hy2 : ∀ j, y j + y (j + 1) ≤ σ) (hq : ∀ j, q j = 0 ∨ q j = 1)
    (h1 : ∀ j < K, ¬ F j → Z j → q j = 0 → s * ω ≤ A j + σ * ω * D (shortOut d j))
    (h2 : ∀ j < K, F j → s * ω ≤ A j ∨ 1 ≤ D (shortIn d j) ∨ 1 ≤ D (shortOut d j))
    (h3 : ∀ i j, i < K → j < K → shortOut d i = shortIn d j → ¬ F i → Z i → F j → Z j ∧ (q i = 0 → q j = 0 →
      s * ω ≤ A i ∨ s * ω ≤ A j ∨ 1 ≤ D (shortOut d j) ∨ 2 * (s * ω) ≤ X (shortIn d j))) :
    ∑ j ∈ Finset.range K, ω * (if F j then y j - s * (if Z j then q j else 0) else if Z j then s * (1 - q j) else 0) ≤
      ∑ j ∈ Finset.range K, A j + ∑ l ∈ Finset.range (K + 1), X l := by
  cases d
  · exact short_shares hω hs0 hsσ hA hX hy0 hy1 (fun j _ => hy2 j) hq h1 h2
      (fun j hj f z f' => h3 j (j + 1) (by omega) hj rfl f z f')
  · have r1 := fun f : ℕ → ℝ => Finset.sum_range_reflect f K
    have r2 := fun f : ℕ → ℝ => Finset.sum_range_reflect f (K + 1)
    rw [← r1, ← r1 A, ← r2 X]
    have c1 : ∀ j < K, shortIn true (K - 1 - j) = K + 1 - 1 - j := fun j hj => by simp only [shortIn, ite_true]; omega
    have c2 : ∀ j < K, shortOut true (K - 1 - j) = K + 1 - 1 - (j + 1) := fun j hj => by
      simp only [shortOut, ite_true]; omega
    refine short_shares (K := K) (σ := σ) (s := s) (ω := ω) (A := fun j => A (K - 1 - j)) (X := fun l => X (K + 1 - 1 - l))
      (y := fun j => y (K - 1 - j)) (q := fun j => q (K - 1 - j)) (D := fun l => D (K + 1 - 1 - l))
      (F := fun j => F (K - 1 - j)) (Z := fun j => Z (K - 1 - j)) hω hs0 hsσ (fun j hj => hA _ (by omega))
      (fun l hl => hX _ (by omega)) (fun j => hy0 _) (fun j => hy1 _) (fun j hj => ?_) (fun j => hq _)
      (fun j hj f z e => ?_) (fun j hj f => ?_) (fun j hj f z f' => ?_)
    · have := hy2 (K - 1 - (j + 1))
      rw [show K - 1 - (j + 1) + 1 = K - 1 - j by omega] at this
      show y (K - 1 - j) + y (K - 1 - (j + 1)) ≤ σ
      linarith
    · have := h1 _ (by omega) f z e
      rwa [c2 j hj] at this
    · have := h2 _ (by omega) f
      rwa [c1 j hj, c2 j hj] at this
    · have := h3 _ _ (by omega) (by omega) (by rw [c2 j (by omega), c1 (j + 1) hj]) f z f'
      rwa [c1 (j + 1) hj, c2 (j + 1) hj] at this

section level

variable {σ a p ω b s t : ℝ} (G : Gadget σ a p ω) {K : ℕ}

/-! ## The rule -/

open Classical in
/-- The components that are not free and of which a link was seen. -/
noncomputable def shortSeen (s : ℝ) {V : Type} (port : Bool → V) (g : List (Bool ⊕ (Fin K × V))) : Finset ℕ :=
  (Finset.range K).filter (fun j => ¬ ShortFree s j ∧ ∃ u ∈ g, Touch port j u)

/-- **The component `j` is fixed**: it is not free, and when its first link was seen, there were enough unpaid cuts for the
components seen before that are not free. -/
def ShortFixed (s : ℝ) (j : ℕ) (h : List (Bool ⊕ (Fin K × G.V))) : Prop :=
  ¬ ShortFree s j ∧ j < K ∧ ∃ g v, Decided G.port j h g v ∧
    s * ((shortSeen s G.port g).card : ℝ) + 5 ≤ (2 - s) * ((unpaid G g).card : ℝ)

/-- **The cheap links of the cut `l`**: the links at the owner, or all if the owner is in a fixed component; but at a fixed
component only links at its port `false` (cut on its left) or `true` (cut on its right). -/
def ShortCheap (s : ℝ) (l : ℕ) (h : List (Bool ⊕ (Fin K × G.V))) (u v : Bool ⊕ (Fin K × G.V)) : Prop :=
  ((owner G.port h l = some u ∨ owner G.port h l = some v) ∨
    ∃ i w, ShortFixed G s i h ∧ owner G.port h l = some w ∧ pos w = i + 1) ∧
  ∀ j (hj : j < K), ShortFixed G s j h →
    (l = j → u = Sum.inr (⟨j, hj⟩, G.port false) ∨ v = Sum.inr (⟨j, hj⟩, G.port false)) ∧
    (l = j + 1 → u = Sum.inr (⟨j, hj⟩, G.port true) ∨ v = Sum.inr (⟨j, hj⟩, G.port true))

open Classical in
/-- The weights of the links. -/
noncomputable def shortLink (s : ℝ) (h : List (Bool ⊕ (Fin K × G.V))) (u v : Bool ⊕ (Fin K × G.V)) : ℝ :=
  if ShortCheap G s (min (pos u) (pos v)) h u v then ω else (1 + σ) * ω

/-- The true weights of the new level after the walk `h`. -/
noncomputable def shortW (s : ℝ) (h : List (Bool ⊕ (Fin K × G.V))) :
    Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → ℝ :=
  glue (fun j => G.W (h.filterMap (comp j))) (shortLink G s h) ω

/-- The dear crossings of the cut `l`. -/
noncomputable def shortDear (s : ℝ) (l : ℕ) (Es : List (List (Bool ⊕ (Fin K × G.V)))) : ℕ :=
  tally G (fun u v => ¬ ShortCheap G s l Es.flatten u v) l Es.flatten

variable {G}

/-- Whether a component is fixed does not change after an end node of one of its links was visited. -/
theorem short_fixed_append {j : ℕ} {h : List (Bool ⊕ (Fin K × G.V))} {x} (hx : x ∈ h) (ht : Touch G.port j x) (v) :
    ShortFixed G s j (h ++ [v]) ↔ ShortFixed G s j h := by
  constructor
  · rintro ⟨h1, h2, g, u, ⟨h3, h4, h5⟩, h6⟩
    refine ⟨h1, h2, g, u, ⟨?_, h4, h5⟩, h6⟩
    rcases List.prefix_concat_iff.1 h3 with h7 | h7
    · obtain ⟨rfl, -⟩ := List.append_inj' h7 rfl
      exact absurd ht (h4 x hx)
    · exact h7
  · rintro ⟨h1, h2, g, u, ⟨h3, h4, h5⟩, h6⟩
    exact ⟨h1, h2, g, u, ⟨h3.trans (List.prefix_append _ _), h4, h5⟩, h6⟩

/-- **Few components are fixed**, measured by the unpaid cuts at some moment. -/
theorem short_fixed_card (hs0 : 0 ≤ s) {h : List (Bool ⊕ (Fin K × G.V))} (F : Finset ℕ)
    (hF : ∀ j ∈ F, ShortFixed G s j h) (hne : F.Nonempty) :
    ∃ g, g <+: h ∧ s * (F.card : ℝ) + 5 ≤ (2 - s) * ((unpaid G g).card : ℝ) + 3 * s := by
  classical
  have h2 := fun j hj => (hF j hj).2.2
  choose! gg vv hd using h2
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image F (fun j => (gg j).length) hne
  obtain ⟨⟨d1, d2, d3⟩, d4⟩ := hd m hm
  refine ⟨gg m, (List.prefix_append _ _).trans d1, ?_⟩
  have hsub : F ⊆ shortSeen s G.port (gg m) ∪ {pos (vv m), pos (vv m) - 1, pos (vv m) - 2} := by
    intro j hj
    obtain ⟨⟨e1, e2, e3⟩, -⟩ := hd j hj
    obtain ⟨o1, o2, -⟩ := hF j hj
    have hlen := hmax j hj
    rcases Nat.lt_or_ge (gg j).length (gg m).length with hlt | hge
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 o2, o1, vv j, ?_, e3⟩)
      have := List.prefix_of_prefix_length_le e1 ((List.prefix_append _ _).trans d1) (by simp; omega)
      exact this.subset (by simp)
    · have h5 : gg j ++ [vv j] = gg m ++ [vv m] :=
        (List.prefix_of_prefix_length_le e1 d1 (by simp; omega)).eq_of_length (by simp; omega)
      have h6 : vv j = vv m := by simpa using (List.append_inj' h5 rfl).2
      rw [h6] at e3
      refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases e3 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have k := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_le_three) _))
  have k : (F.card : ℝ) ≤ (shortSeen s G.port (gg m)).card + 3 := by exact_mod_cast k
  have := mul_le_mul_of_nonneg_left k hs0
  linarith

/-! ## The cost -/

variable {Es : List (List (Bool ⊕ (Fin K × G.V)))}

/-- The cost: inside the components, `ω` per crossing of a cut, and `σ ω` more per dear crossing. -/
theorem short_cost (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) :
    esum (shortW G s Es.flatten) Es = ∑ j ∈ Finset.range K, inside G Es j +
      ∑ l ∈ Finset.range (K + 1), (ω * cnt l Es + σ * ω * shortDear G s l Es) := by
  classical
  unfold shortW
  rw [esum_congr Es (fun E hE u v hs => glue_split _ _ ω (hs.rel (hV E hE).2.1)), esum_add, esum_sum, esum_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold inside
    rw [subs_flatten]
    refine subs_esum j _ ?_ ?_ Es
    · intro a b x y ha hb; simp only [ha, hb]
    · rintro a b (h | h)
      · simp only [h]
      · simp only [h]; split <;> simp_all
  · refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold shortDear
    rw [← tally_flat hK hV]
    unfold cnt
    rw [← esum_ite, ← esum_ite, ← esum_add]
    refine esum_congr Es (fun E hE u v hs => ?_)
    by_cases hx : cross l u v
    · have h1 := (hs.rel (hV E hE).2.1).pos
      have h2 := hx
      unfold cross at h2
      have h3 : min (pos u) (pos v) = l := by omega
      rw [ite_eq_left hx, ite_eq_left hx]
      unfold shortLink
      rw [h3]
      by_cases ho : ShortCheap G s l Es.flatten u v
      · rw [ite_eq_left ho, ite_eq_right (fun h => h.2 ho), add_zero]
      · rw [ite_eq_right ho, ite_eq_left ⟨hx, ho⟩]; ring
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right (fun h => hx h.1), add_zero]

/-- A crossing away from the owner is dear, if the owner is not in a fixed component. -/
theorem short_not_cheap {h : List (Bool ⊕ (Fin K × G.V))} {l j e : ℕ} (ho : Owns G.port h l j e)
    (hj : ¬ ShortFixed G s j h) {u v : Bool ⊕ (Fin K × G.V)}
    (hn : ¬ (owner G.port h l = some u ∨ owner G.port h l = some v)) : ¬ ShortCheap G s l h u v := by
  rintro ⟨h1 | ⟨i, w, h1, h2, h3⟩, -⟩
  · exact hn h1
  · obtain ⟨w', k1, k2, -⟩ := ho
    rw [k1] at h2
    obtain rfl := Option.some.inj h2
    obtain rfl : i = j := by omega
    exact hj h1

/-- The same for the numbers of crossings. -/
theorem short_dear_le (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) {l j e : ℕ}
    (ho : Owns G.port Es.flatten l j e) (hj : ¬ ShortFixed G s j Es.flatten) : dear G.port l Es ≤ shortDear G s l Es := by
  classical
  unfold dear shortDear
  rw [tally_flat hK hV]
  exact tally_le (fun u v _ _ h => short_not_cheap ho hj h)

/-- What paying owners pay above the floor `b` per component. -/
theorem short_collect (hF : WideFloor G b) (h0 : 0 ≤ σ) (hω : 0 < ω) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es)
    (hC : ∀ v, v ∈ Es.flatten) (S : Finset ℕ) (hS : ∀ l ∈ S, l ≤ K ∧ ∃ j e, Owns G.port Es.flatten l j e ∧
      b + s * ω ≤ inside G Es j + σ * ω * shortDear G s l Es) :
    K * b + s * ω * S.card ≤ ∑ j ∈ Finset.range K, inside G Es j +
      ∑ l ∈ Finset.range (K + 1), σ * ω * shortDear G s l Es := by
  classical
  obtain ⟨J, E, hJE⟩ := owner_maps G.port Es.flatten
  have hS' : ∀ l ∈ S, ∃ e, Owns G.port Es.flatten l (J l) e ∧
      b + s * ω ≤ inside G Es (J l) + σ * ω * shortDear G s l Es := by
    intro l hl
    obtain ⟨-, j, e, h1, h2⟩ := hS l hl
    rw [(hJE l j e h1).1]; exact ⟨e, h1, h2⟩
  have i1 := charge (a := b) (K := K) (X := inside G Es) (S := S) (Q := ∅) (J := J)
    (fun j hj => wide_inside hF hV hC (Finset.mem_range.1 hj)) (by
      intro l hl l' hl' h
      obtain ⟨e, h1, -⟩ := hS' l hl
      obtain ⟨e', h2, -⟩ := hS' l' hl'
      have h : J l = J l' := h
      rw [h] at h1
      exact owns_inj hV h1 h2) (by
      intro l hl
      obtain ⟨e, ⟨w, -, -, h, -⟩, -⟩ := hS' l hl
      exact Finset.mem_range.2 h) (by simp) (by simp)
  rw [Finset.sum_empty, add_zero] at i1
  have i2 : ∑ l ∈ S, σ * ω * (shortDear G s l Es : ℝ) ≤ ∑ l ∈ Finset.range (K + 1), σ * ω * (shortDear G s l Es : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => Finset.mem_range.2 (by have := (hS l hl).1; omega))
      (fun l _ _ => by positivity)
  have i3 : ∑ _l ∈ S, s * ω ≤ ∑ l ∈ S, ((inside G Es (J l) - b) + σ * ω * (shortDear G s l Es : ℝ)) :=
    Finset.sum_le_sum (fun l hl => by obtain ⟨e, -, h⟩ := hS' l hl; linarith)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at i3
  linarith

/-- **Every covering set of excursions** pays `b + (1 + s) ω` per component. -/
theorem short_any (hF : WideFloor G b) (h0 : 0 ≤ σ) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (hs : a + σ * ω = b + s * ω)
    (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es)
    (hC : ∀ v, v ∈ Es.flatten) : K * (b + (1 + s) * ω) ≤ esum (shortW G s Es.flatten) Es := by
  classical
  have hq : 0 ≤ s * ω := by positivity
  have hq' : 0 ≤ σ * ω := by positivity
  rw [short_cost hK hV, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcast : ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) = ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  obtain ⟨N, hN⟩ := cnt_parity hV
  rcases Nat.mod_two_eq_zero_or_one N with hN2 | hN2
  · have h2 := even_sum (K := K) (fun l => cnt l Es) (fun l hl => by rw [hN l hl, hN2])
      (fun l l' hl hl' h => cnt_zero hV hC (G.port false) hl' hl h.1 h.2)
    have h2 : (2 * K : ℝ) ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by exact_mod_cast h2
    have h3 := short_collect (s := s) hF h0 hω hV hC ∅ (by simp)
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 hω.le
    have h5 : 0 ≤ (1 - s) * (ω * K) := by
      have : 0 ≤ 1 - s := by linarith
      positivity
    nlinarith
  · have hodd : ∀ l, l ≤ K → cnt l Es % 2 = 1 := fun l hl => by rw [hN l hl, hN2]
    have h2 : (K + 1) + 2 * (thrice Es).card ≤ ∑ l ∈ Finset.range (K + 1), cnt l Es := by
      have : ∑ l ∈ Finset.range (K + 1), (1 + if 3 ≤ cnt l Es then 2 else 0) ≤ ∑ l ∈ Finset.range (K + 1), cnt l Es := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        have := hodd l (by have := Finset.mem_range.1 hl; omega)
        split_ifs <;> omega
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_range] at this
      simp only [smul_eq_mul, mul_one] at this
      unfold thrice
      omega
    have h2 : ((K : ℝ) + 1) + 2 * (thrice Es).card ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
      exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_left h2 hω.le
    obtain ⟨J, E, hJE⟩ := owner_maps G.port Es.flatten
    -- the fixed components
    let F := (Finset.range K).filter (fun j => ShortFixed G s j Es.flatten)
    have t0 : (0 : ℝ) ≤ (thrice Es).card := Nat.cast_nonneg _
    have hF' : s * (F.card : ℝ) ≤ (2 - s) * (thrice Es).card := by
      rcases F.eq_empty_or_nonempty with h | h
      · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
        exact mul_nonneg (by linarith) t0
      · obtain ⟨g, g1, g2⟩ := short_fixed_card hs0 F (fun j hj => (Finset.mem_filter.1 hj).2) h
        have hne : g ≠ [] := by
          rintro rfl
          have : (unpaid G ([] : List (Bool ⊕ (Fin K × G.V)))).card = 0 := by
            rw [Finset.card_eq_zero]
            unfold unpaid
            refine Finset.filter_eq_empty_iff.2 (fun l _ => ?_)
            rintro ⟨w, j, ho, -⟩
            simp [owner] at ho
          rw [this, Nat.cast_zero, mul_zero] at g2
          have : 0 ≤ s * (F.card : ℝ) := by positivity
          linarith
        have k : ((unpaid G g).card : ℝ) ≤ (thrice Es).card + 2 := by
          exact_mod_cast unpaid_le h0 hω hL hK hV hC hodd g1 hne
        have := mul_le_mul_of_nonneg_left k (by linarith : (0 : ℝ) ≤ 2 - s)
        linarith
    -- the cuts whose owner is not in a fixed component
    have hOw : ∀ l ∈ Finset.Ico 1 K, Owns G.port Es.flatten l (J l) (E l) := by
      intro l hl
      obtain ⟨h5, h6⟩ := Finset.mem_Ico.1 hl
      obtain ⟨j, e, h7⟩ := inner_owns hC h5 h6
      rw [(hJE l j e h7).1, (hJE l j e h7).2]; exact h7
    let B := (Finset.Ico 1 K).filter (fun l => ¬ ShortFixed G s (J l) Es.flatten)
    have hB : K ≤ B.card + F.card + 1 := by
      have k1 : ((Finset.Ico 1 K).filter (fun l => ShortFixed G s (J l) Es.flatten)).card ≤ F.card := by
        refine Finset.card_le_card_of_injOn J (fun l hl => ?_) (fun l hl l' hl' h => ?_)
        · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h6.2.1, h6⟩
        · have k3 := hOw l (Finset.mem_filter.1 hl).1
          have k4 := hOw l' (Finset.mem_filter.1 hl').1
          have h : J l = J l' := h
          rw [h] at k3
          exact owns_inj hV k3 k4
      have k2 := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 K) (fun l => ShortFixed G s (J l) Es.flatten)
      rw [Nat.card_Ico] at k2
      show K ≤ ((Finset.Ico 1 K).filter (fun l => ¬ ShortFixed G s (J l) Es.flatten)).card + F.card + 1
      omega
    have hB' : ∀ l ∈ B, ∃ j, Owns G.port Es.flatten l j (E l) := fun l hl => ⟨_, hOw l (Finset.mem_filter.1 hl).1⟩
    have k1 := card_once hV hC hodd B hB'
    have k2 := short_collect (s := s) hF h0 hω hV hC (B.filter (fun l => cnt (E l) Es = 1)) (by
      intro l hl
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
      obtain ⟨h7, h8⟩ := Finset.mem_filter.1 h5
      have h9 := hOw l h7
      refine ⟨by have := Finset.mem_Ico.1 h7; omega, _, _, h9, ?_⟩
      have h10 := owner_pays h0 hω hL hV hC h9 h6
      have h11 : (dear G.port l Es : ℝ) ≤ shortDear G s l Es := by exact_mod_cast short_dear_le hK hV h9 h8
      have := mul_le_mul_of_nonneg_left h11 hq'
      linarith)
    have k3 : (K : ℝ) ≤ (B.filter (fun l => cnt (E l) Es = 1)).card + (thrice Es).card + F.card + 1 := by
      exact_mod_cast (by omega : K ≤ (B.filter (fun l => cnt (E l) Es = 1)).card + (thrice Es).card + F.card + 1)
    have k4 := mul_le_mul_of_nonneg_left k3 hq
    have k5 : 0 ≤ 1 + 2 * ((thrice Es).card : ℝ) - s - s * F.card - s * (thrice Es).card := by linarith
    have k6 := mul_nonneg hω.le k5
    nlinarith

/-! ## Round trips -/

/-- **A fixed component** returns inside, or one of its two cuts has a dear crossing. -/
theorem short_fixed_pays (hL : LoopPays G) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    (hl : Loop Es) {j : ℕ} (hF : ShortFixed G s j Es.flatten) :
    a + σ * ω ≤ inside G Es j ∨ 1 ≤ shortDear G s j Es ∨ 1 ≤ shortDear G s (j + 1) Es := by
  have hj := hF.2.1
  by_cases h3 : 1 ≤ shortDear G s j Es
  · exact Or.inr (Or.inl h3)
  by_cases h4 : 1 ≤ shortDear G s (j + 1) Es
  · exact Or.inr (Or.inr h4)
  refine Or.inl (door_pays hL hV hC hl hj (fun u v hs h1 h2 => ?_) (fun u v hs h1 h2 => ?_))
  · by_contra hn
    exact h3 (tally_pos (P := fun u v => ¬ ShortCheap G s j Es.flatten u v) hs h1 h2
      (fun h => hn ((h.2 j hj hF).1 rfl)))
  · by_contra hn
    exact h4 (tally_pos (P := fun u v => ¬ ShortCheap G s (j + 1) Es.flatten u v) hs h1 h2
      (fun h => hn ((h.2 j hj hF).2 rfl)))

/-- **A fixed component pays again** after a component that was paid for on a dear link: if both were paid for when the
walk had crossed the cut `lA` between them once, one of them returns inside, or there is a dear crossing behind them, or a
second one between them. -/
theorem short_core (hL : LoopPays G) (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es)
    (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) {g : List (Bool ⊕ (Fin K × G.V))} (hg : g <+: Es.flatten) {d : Bool}
    (hb : g.head? = some (Sum.inl d)) {j : ℕ} (hF : ShortFixed G s j Es.flatten) {lA lB α eA : ℕ} {β : Bool}
    (hcase : (lA = j ∧ lB = j + 1 ∧ β = false) ∨ (lA = j + 1 ∧ lB = j ∧ β = true))
    (hα : ¬ ShortFixed G s α Es.flatten) (hA : Owns G.port g lA α eA) (hB : Owns G.port g lB j lA)
    (hone : fcnt G lA g ≤ 1) (pA : a + σ * ω ≤ pay G lA α g) (pB : a + σ * ω ≤ pay G lB j g) :
    a + σ * ω ≤ inside G Es α ∨ a + σ * ω ≤ inside G Es j ∨ 1 ≤ shortDear G s lB Es ∨ 2 ≤ shortDear G s lA Es := by
  classical
  have hj := hF.2.1
  have iA := inside_mono hK hV hg α
  have iB := inside_mono hK hV hg j
  have dA : ∀ {u v}, ShortCheap G s lA Es.flatten u v →
      u = Sum.inr (⟨j, hj⟩, G.port β) ∨ v = Sum.inr (⟨j, hj⟩, G.port β) := by
    intro u v h
    rcases hcase with ⟨h1, -, rfl⟩ | ⟨h1, -, rfl⟩
    · exact (h.2 j hj hF).1 h1
    · exact (h.2 j hj hF).2 h1
  have dB : ∀ {u v}, ShortCheap G s lB Es.flatten u v →
      u = Sum.inr (⟨j, hj⟩, G.port !β) ∨ v = Sum.inr (⟨j, hj⟩, G.port !β) := by
    intro u v h
    rcases hcase with ⟨-, h1, rfl⟩ | ⟨-, h1, rfl⟩
    · exact (h.2 j hj hF).2 h1
    · exact (h.2 j hj hF).1 h1
  unfold pay at pA pB
  rcases Nat.eq_zero_or_pos (fdear G lA g) with zA | zA
  · rw [zA, Nat.cast_zero, mul_zero, add_zero] at pA
    exact Or.inl (pA.trans iA)
  rcases Nat.eq_zero_or_pos (fdear G lB g) with zB | zB
  · rw [zB, Nat.cast_zero, mul_zero, add_zero] at pB
    exact Or.inr (Or.inl (pB.trans iB))
  by_cases eB : 1 ≤ shortDear G s lB Es
  · exact Or.inr (Or.inr (Or.inl eB))
  by_cases eA2 : 2 ≤ shortDear G s lA Es
  · exact Or.inr (Or.inr (Or.inr eA2))
  refine Or.inr (Or.inl ?_)
  -- the dear crossing of the cut between the two components
  obtain ⟨r, hr⟩ := id hg
  have hAf : Owns G.port Es.flatten lA α eA := by rw [← hr]; exact hA.append r
  obtain ⟨x, y, s1, s2, s3, s4⟩ := tally_step (G := G)
    (P := fun u v => ¬ (owner G.port g lA = some u ∨ owner G.port g lA = some v)) (l := lA) (g := g) (by rw [← fdear_eq]; exact zA)
  have sg : ∀ {u v}, Step g u v → Step Es.flatten u v := fun h => by rw [← hr]; exact step_left h
  have hoA : owner G.port Es.flatten lA = owner G.port g lA := by
    obtain ⟨w, h, -⟩ := hA
    rw [h, ← hr]; exact owner_append h r
  have s5 : ¬ ShortCheap G s lA Es.flatten x y := short_not_cheap hAf hα (by rw [hoA]; exact s4)
  -- all crossings of the second cut are at the door
  have cB : ∀ u v, Step Es.flatten u v → SAdj G.Adj G.port u v → cross lB u v →
      u = Sum.inr (⟨j, hj⟩, G.port !β) ∨ v = Sum.inr (⟨j, hj⟩, G.port !β) := by
    intro u v hs h1 h2
    by_contra hn
    exact eB (tally_pos (P := fun u v => ¬ ShortCheap G s lB Es.flatten u v) hs h1 h2 (fun h => hn (dB h)))
  -- so the owner is the other port
  obtain ⟨x', y', t1, t2, t3, t4⟩ := tally_step (G := G)
    (P := fun u v => ¬ (owner G.port g lB = some u ∨ owner G.port g lB = some v)) (l := lB) (g := g) (by rw [← fdear_eq]; exact zB)
  obtain ⟨z, w, w1, w2, w3, w4⟩ := entry_step ((flat_chain hV).prefix hg) hb hB
  have hw : w = Sum.inr (⟨j, hj⟩, G.port β) := by
    obtain ⟨w', k1, k2, -⟩ := hB
    rw [w1] at k1
    obtain rfl := Option.some.inj k1
    obtain ⟨-, k3, -⟩ := owner_some w1
    obtain ⟨q, hq'⟩ : ∃ q, comp j w = some q := Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h k2)
    obtain ⟨_, rfl⟩ := comp_eq_some.1 hq'
    obtain ⟨c, rfl⟩ := k3
    by_cases hc : c = β
    · rw [hc]
    · have hc : c = !β := (by decide : ∀ c β : Bool, ¬ c = β → c = !β) c β hc
      rw [w1, hc] at t4
      rcases cB x' y' (sg t1) t2 t3 with h | h
      · exact absurd (Or.inl (by rw [h])) t4
      · exact absurd (Or.inr (by rw [h])) t4
  -- all crossings of the first cut are at that port
  let P : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop := fun u v =>
    u = Sum.inr (⟨j, hj⟩, G.port β) ∨ v = Sum.inr (⟨j, hj⟩, G.port β)
  have n1 : 1 ≤ tally G (fun u v => True ∧ P u v) lA g := tally_pos w2 w3 w4 ⟨trivial, Or.inr hw⟩
  have n2 := tally_add (G := G) (fun _ _ => True) P lA g
  rw [← fcnt_eq] at n2
  have n3 : P x y := by
    by_contra hn
    have := tally_pos (P := fun u v => True ∧ ¬ P u v) s1 s2 s3 ⟨trivial, hn⟩
    omega
  have n4 : 1 ≤ tally G (fun u v => ¬ ShortCheap G s lA Es.flatten u v ∧ P u v) lA Es.flatten :=
    tally_pos (sg s1) s2 s3 ⟨s5, n3⟩
  have n5 := tally_add (G := G) (fun u v => ¬ ShortCheap G s lA Es.flatten u v) P lA Es.flatten
  have cA : ∀ u v, Step Es.flatten u v → SAdj G.Adj G.port u v → cross lA u v →
      u = Sum.inr (⟨j, hj⟩, G.port β) ∨ v = Sum.inr (⟨j, hj⟩, G.port β) := by
    intro u v hs h1 h2
    by_contra hn
    have := tally_pos (P := fun u v => ¬ ShortCheap G s lA Es.flatten u v ∧ ¬ P u v) hs h1 h2 ⟨fun h => hn (dA h), hn⟩
    unfold shortDear at eA2
    omega
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact door_pays hL hV hC hl hj cA cB
  · exact door_pays hL hV hC hl hj cB cA

/-- Before the decision on `j₀`, a component whose cut behind it lies before `j₀` owns that cut. -/
theorem short_owns (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hl : Loop Es) {d : Bool}
    (hb : Es.flatten.head? = some (Sum.inl d)) {j₀ : ℕ} {g : List (Bool ⊕ (Fin K × G.V))} {v}
    (hd : Decided G.port j₀ Es.flatten g v) {j : ℕ} (hj : j < K) (hbef : Before d (shortOut d j) (shortIn d j₀)) :
    Owns G.port g (shortOut d j) j (shortIn d j) := by
  obtain ⟨d1, d2, d3⟩ := hd
  have hc := con_chain hV hl
  have hg : g <+: Es.flatten := (List.prefix_append g [v]).trans d1
  have hhead : ∀ x, g.head? = some x → x = Sum.inl d := by
    intro x hx
    obtain ⟨r, hr⟩ := hg
    rw [← hr] at hb
    cases g with
    | nil => simp at hx
    | cons y g =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx hb
      rw [← hx, hb]
  have hhead' : (g ++ [v]).head? = some (Sum.inl d) := by
    obtain ⟨r, hr⟩ := d1
    rw [← hb, ← hr]; exact (List.head?_append_of_ne_nil _ (by simp)).symm
  have hcK : shortOut d j ≤ K := by unfold shortOut; split_ifs <;> omega
  have k3 : pos v = j₀ ∨ pos v = j₀ + 1 ∨ pos v = j₀ + 2 := by
    rcases d3 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  cases hw : owner G.port g (shortOut d j) with
  | none =>
    exfalso
    have k1 := owner_none.1 hw
    have k2 := side_next hcK (hc.prefix d1) hhead' (side_all hcK g (hc.prefix hg) hhead k1) k1
    cases d
    · have k2 : pos v ≤ j + 1 := k2
      have hbef : j + 1 < j₀ := hbef
      omega
    · have k2 : j < pos v := k2
      have hbef : j₀ + 1 < j := hbef
      omega
  | some w =>
    have k1 := (owner_some hw).2.2
    have k2 := owner_onSide hcK (hc.prefix hg) hhead hw
    cases d
    · have k2 : pos w ≤ j + 1 := k2
      have k1 : pos w = j + 1 ∨ pos w = j + 1 + 1 := k1
      exact ⟨w, hw, by omega, hj, Or.inr ⟨rfl, rfl⟩⟩
    · have k2 : j < pos w := k2
      have k1 : pos w = j ∨ pos w = j + 1 := k1
      exact ⟨w, hw, by omega, hj, Or.inl ⟨rfl, rfl⟩⟩

/-- An owner that is not in the set `unpaid` was paid for. -/
theorem short_paid {g : List (Bool ⊕ (Fin K × G.V))} {l j e : ℕ} (h : Owns G.port g l j e) (hl : l ≤ K)
    (hn : l ∉ unpaid G g) : a + σ * ω ≤ pay G l j g := by
  classical
  refine not_lt.1 (fun h' => hn ?_)
  obtain ⟨w, k1, k2, k3, -⟩ := h
  unfold unpaid
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), w, j, k1, k2, k3, h'⟩

/-- **What a round trip gains**: `(s + t (1 - s))/2 · ω` per component, but for eleven times `ω`. -/
theorem short_gain (hF : WideFloor G b) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (ht0 : 0 ≤ t) (hts : t ≤ s)
    (hst : s + t ≤ σ) (hs : a + σ * ω = b + s * ω) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) :
    ω * (K * ((s + t * (1 - s)) / 2) - 11) ≤ ∑ j ∈ Finset.range K, (inside G Es j - b) +
      ∑ l ∈ Finset.range (K + 1), (σ * ω * shortDear G s l Es + ω * ((cnt l Es : ℝ) - 2)) := by
  classical
  have hsσ : s ≤ σ := by linarith
  have h0 : 0 ≤ σ := hs0.trans hsσ
  have hq : 0 ≤ σ * ω := by positivity
  have hsω : 0 ≤ s * ω := by positivity
  have hsσω : s * ω ≤ σ * ω := mul_le_mul_of_nonneg_right hsσ hω.le
  obtain ⟨d, hb, -⟩ := loop_ends hV hC hl
  have htot := short_total hs0 h1 ht0 hts K
  have hA : ∀ j < K, 0 ≤ inside G Es j - b := fun j hj => sub_nonneg.2 (wide_inside hF hV hC hj)
  have hX : ∀ l ≤ K, σ * ω * (shortDear G s l Es : ℝ) ≤ σ * ω * shortDear G s l Es + ω * ((cnt l Es : ℝ) - 2) := by
    intro l hlK
    have : (2 : ℝ) ≤ cnt l Es := by exact_mod_cast loop_two hK hV hC hl hlK
    have := mul_nonneg hω.le (sub_nonneg.2 this)
    linarith
  have hy0 : ∀ j, 0 ≤ shortY s t j := fun j => by unfold shortY; split_ifs <;> assumption
  have hy1 : ∀ j, shortY s t j ≤ s := fun j => by unfold shortY; split_ifs <;> linarith
  have hy2 : ∀ j, shortY s t j + shortY s t (j + 1) ≤ σ := fun j => by
    unfold shortY
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; linarith
    · rw [ite_eq_left h, ite_eq_right (by omega)]; linarith
  have h2 : ∀ j < K, ShortFixed G s j Es.flatten →
      s * ω ≤ inside G Es j - b ∨ 1 ≤ shortDear G s (shortIn d j) Es ∨ 1 ≤ shortDear G s (shortOut d j) Es := by
    intro j _ f
    have := short_fixed_pays hL hV hC hl f
    cases d
    · exact this.imp (fun h => by linarith) id
    · exact this.imp (fun h => by linarith) Or.symm
  let N := (Finset.range K).filter (fun j => ¬ ShortFree s j ∧ ¬ ShortFixed G s j Es.flatten)
  rcases N.eq_empty_or_nonempty with hN | hN
  · have k := short_shares_dir (K := K) d hω hs0 hsσ (A := fun j => inside G Es j - b)
      (X := fun l => σ * ω * shortDear G s l Es + ω * ((cnt l Es : ℝ) - 2)) (y := shortY s t) (q := fun _ => 0)
      (D := fun l => shortDear G s l Es) (F := fun j => ShortFixed G s j Es.flatten) (Z := fun _ => False)
      hA hX hy0 hy1 hy2 (fun _ => Or.inl rfl) (fun _ _ _ z => z.elim) h2 (fun _ _ _ _ _ _ z => z.elim)
    refine le_trans ?_ k
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hω.le
    refine le_trans (by linarith) (htot.trans (Finset.sum_le_sum (fun j hj => ?_)))
    rcases shortFr_cases s j with ⟨f, e⟩ | ⟨f, e⟩
    · rw [e, ite_eq_right (fun h : ShortFixed G s j Es.flatten => h.1 f), ite_eq_right not_false]; simp
    · have : ShortFixed G s j Es.flatten := by
        by_contra hn
        have : j ∈ N := Finset.mem_filter.2 ⟨hj, f, hn⟩
        rw [hN] at this; simp at this
      rw [e, ite_eq_left this, ite_eq_right not_false]; simp
  -- the last component that is neither free nor fixed
  obtain ⟨j₀, hj₀, hlast⟩ : ∃ j₀ ∈ N, ∀ j ∈ N, ¬ Before d j₀ j := by
    cases d
    · obtain ⟨m, hm, h⟩ := Finset.exists_max_image N id hN
      exact ⟨m, hm, fun j hj => not_lt.2 (h j hj)⟩
    · obtain ⟨m, hm, h⟩ := Finset.exists_min_image N id hN
      exact ⟨m, hm, fun j hj => not_lt.2 (h j hj)⟩
  obtain ⟨hjK, hfr₀, hfx₀⟩ := Finset.mem_filter.1 hj₀
  have hjK := Finset.mem_range.1 hjK
  obtain ⟨g, v, hd⟩ := decided_exists (port := G.port) (j := j₀) (h := Es.flatten)
    ⟨Sum.inr (⟨j₀, hjK⟩, G.port false), hC _, Or.inl ⟨⟨false, rfl⟩, Or.inr rfl⟩⟩
  have hun : (2 - s) * ((unpaid G g).card : ℝ) < s * ((shortSeen s G.port g).card : ℝ) + 5 := by
    by_contra h
    exact hfx₀ ⟨hfr₀, hjK, g, v, hd, not_lt.1 h⟩
  obtain ⟨d1, d2, d3⟩ := id hd
  have hg : g <+: Es.flatten := (List.prefix_append g [v]).trans d1
  have hgc := (con_chain hV hl).prefix hg
  obtain ⟨r, hr⟩ := id hg
  have hhead : ∀ x, g.head? = some x → x = Sum.inl d := by
    intro x hx
    have hb := hb
    rw [← hr] at hb
    cases g with
    | nil => simp at hx
    | cons y g =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx hb
      rw [← hx, hb]
  -- the nodes of `g` are before `j₀`
  have hside : ∀ u ∈ g, if d then j₀ + 1 < pos u else pos u ≤ j₀ := by
    intro u hu
    cases d
    · exact side_all hjK.le g hgc hhead (fun u hu h => d2 u hu (Or.inl h)) u hu
    · exact side_all (show j₀ + 1 ≤ K from hjK) g hgc hhead (fun u hu h => d2 u hu (Or.inr h)) u hu
  have hfar : (Sum.inl (!d) : Bool ⊕ (Fin K × G.V)) ∈ r := by
    have k1 := hC (Sum.inl !d)
    rw [← hr] at k1
    refine (List.mem_append.1 k1).resolve_left (fun k2 => ?_)
    have k3 := hside _ k2
    cases d
    · have k3 : K + 1 ≤ j₀ := k3
      omega
    · have k3 : j₀ + 1 < 0 := k3
      omega
  let Z : ℕ → Prop := fun j => Before d j j₀
  let q : ℕ → ℝ := fun j => if shortOut d j = shortIn d j₀ ∨ shortOut d j ∈ unpaid G g then 1 else 0
  have hq1 : ∀ j, q j = 0 ∨ q j = 1 := fun j => by show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _; split_ifs <;> simp
  have hq0 : ∀ j, Z j → q j = 0 → Before d (shortOut d j) (shortIn d j₀) ∧ shortOut d j ∉ unpaid G g := by
    intro j z e
    have hn : ¬ (shortOut d j = shortIn d j₀ ∨ shortOut d j ∈ unpaid G g) := by
      intro h
      have : q j = 1 := ite_eq_left h
      rw [this] at e; norm_num at e
    push Not at hn
    refine ⟨?_, hn.2⟩
    have hn1 := hn.1
    cases d
    · have z : j < j₀ := z
      have hn1 : j + 1 ≠ j₀ := hn1
      show j + 1 < j₀
      omega
    · have z : j₀ < j := z
      have hn1 : j ≠ j₀ + 1 := hn1
      show j₀ + 1 < j
      omega
  have hoK : ∀ j < K, shortOut d j ≤ K := fun j hj => by unfold shortOut; split_ifs <;> omega
  have k := short_shares_dir (K := K) d hω hs0 hsσ (A := fun j => inside G Es j - b)
    (X := fun l => σ * ω * shortDear G s l Es + ω * ((cnt l Es : ℝ) - 2)) (y := shortY s t) (q := q)
    (D := fun l => shortDear G s l Es) (F := fun j => ShortFixed G s j Es.flatten) (Z := Z)
    hA hX hy0 hy1 hy2 hq1 (by
      intro j hj f z e
      obtain ⟨z1, z2⟩ := hq0 j z e
      have ho := short_owns hV hl hb hd hj z1
      have hp := short_paid ho (hoK j hj) z2
      obtain ⟨w, k1, -⟩ := id ho
      have k2 := pay_mono h0 hω (r := r) (j := j) ((flat_chain hV).prefix hg) k1
      rw [hr, pay_flat hK hV] at k2
      have k3 := ho.append r
      rw [hr] at k3
      have k4 : (dear G.port (shortOut d j) Es : ℝ) ≤ shortDear G s (shortOut d j) Es := by
        exact_mod_cast short_dear_le hK hV k3 f
      have := mul_le_mul_of_nonneg_left k4 hq
      show s * ω ≤ inside G Es j - b + _
      linarith) h2 (by
      intro i j hi hj hij f z f'
      have hne : j ≠ j₀ := by rintro rfl; exact hfx₀ f'
      have z' : Z j := by
        cases d
        · have z : i < j₀ := z
          have hij : i + 1 = j := hij
          show j < j₀
          omega
        · have z : j₀ < i := z
          have hij : i = j + 1 := hij
          show j₀ < j
          omega
      refine ⟨z', fun e e' => ?_⟩
      obtain ⟨z1, z2⟩ := hq0 i z e
      obtain ⟨z3, z4⟩ := hq0 j z' e'
      have ho := short_owns hV hl hb hd hi z1
      have ho' := short_owns hV hl hb hd hj z3
      have hp := short_paid ho (hoK i hi) z2
      have hp' := short_paid ho' (hoK j hj) z4
      have hne : g ≠ [] := by
        rintro rfl
        obtain ⟨w, h, -⟩ := ho
        simp [owner] at h
      have hgb : g.head? = some (Sum.inl d) := by
        cases g with
        | nil => exact absurd rfl hne
        | cons y g => exact congrArg some (hhead y rfl)
      have hiK : shortIn d j ≤ K := by unfold shortIn; split_ifs <;> omega
      rw [hij] at ho hp
      have hD0 : (0 : ℝ) ≤ shortDear G s (shortIn d j) Es := Nat.cast_nonneg _
      by_cases h2 : 2 ≤ fcnt G (shortIn d j) g
      · have h4 : 4 ≤ cnt (shortIn d j) Es := by
          refine cross_four hK hV hC hl hb hr hne hfar ?_ hiK h2
          cases d
          · show ¬ (K + 1 ≤ shortIn false j)
            omega
          · show ¬ (shortIn true j < 0)
            omega
        have h4 : (4 : ℝ) ≤ cnt (shortIn d j) Es := by exact_mod_cast h4
        refine Or.inr (Or.inr (Or.inr ?_))
        show 2 * (s * ω) ≤ σ * ω * shortDear G s (shortIn d j) Es + ω * ((cnt (shortIn d j) Es : ℝ) - 2)
        have := mul_nonneg hq hD0
        have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ (cnt (shortIn d j) Es : ℝ) - 2) hω.le
        nlinarith
      · rcases short_core (β := d) hL hK hV hC hl hg hgb f' (by
            cases d
            · exact Or.inl ⟨rfl, rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl, rfl⟩) f ho ho' (by omega) hp hp' with h | h | h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (Or.inl h))
        · refine Or.inr (Or.inr (Or.inr ?_))
          have h : (2 : ℝ) ≤ shortDear G s (shortIn d j) Es := by exact_mod_cast h
          have k1 := mul_le_mul_of_nonneg_left h hq
          have k2 := hX _ hiK
          show 2 * (s * ω) ≤ σ * ω * shortDear G s (shortIn d j) Es + ω * ((cnt (shortIn d j) Es : ℝ) - 2)
          linarith)
  refine le_trans ?_ k
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hω.le
  -- counting
  set B := (Finset.range K).filter (fun j => Before d j j₀) with hBdef
  have c1 : s * (B.card : ℝ) - 3 ≤ 2 * ∑ j ∈ B, shortFr s j := short_free_side hs0 h1 d hjK
  have c2 : ((shortSeen s G.port g).card : ℝ) ≤ B.card - ∑ j ∈ B, shortFr s j := by
    have k1 : shortSeen s G.port g ⊆ B.filter (fun j => ¬ ShortFree s j) := by
      intro j hj
      obtain ⟨k1, k2, u, k3, k4⟩ := Finset.mem_filter.1 hj
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨k1, ?_⟩, k2⟩
      have hp : isPort G.port u := k4.elim (fun h => h.1) (fun h => h.1)
      have hpos : pos u = j ∨ pos u = j + 1 ∨ pos u = j + 2 := by
        rcases k4 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      have hn1 : ¬ (pos u = j₀ ∨ pos u = j₀ + 1) := fun h => d2 u k3 (Or.inl ⟨hp, h⟩)
      have hn2 : ¬ (pos u = j₀ + 1 ∨ pos u = j₀ + 1 + 1) := fun h => d2 u k3 (Or.inr ⟨hp, h⟩)
      have k5 := hside u k3
      cases d
      · have k5 : pos u ≤ j₀ := k5
        show j < j₀
        omega
      · have k5 : j₀ + 1 < pos u := k5
        show j₀ < j
        omega
    have k2 : ((B.filter (fun j => ¬ ShortFree s j)).card : ℝ) = B.card - ∑ j ∈ B, shortFr s j := by
      have : ∑ j ∈ B, shortFr s j = ((B.filter (fun j => ShortFree s j)).card : ℝ) := by
        unfold shortFr; rw [Finset.sum_boole]
      rw [this, ← Finset.card_filter_add_card_filter_not (s := B) (fun j => ShortFree s j)]
      push_cast; ring
    rw [← k2]; exact_mod_cast Finset.card_le_card k1
  have c3 : ∑ j ∈ B, q j ≤ (unpaid G g).card + 1 := by
    have : ∑ j ∈ B, q j = ((B.filter (fun j => shortOut d j = shortIn d j₀ ∨ shortOut d j ∈ unpaid G g)).card : ℝ) :=
      Finset.sum_boole _ _
    rw [this]
    have k1 : (B.filter (fun j => shortOut d j = shortIn d j₀ ∨ shortOut d j ∈ unpaid G g)).card ≤
        (insert (shortIn d j₀) (unpaid G g)).card := by
      refine Finset.card_le_card_of_injOn (shortOut d) (fun j hj => ?_) (fun x _ y _ h => ?_)
      · exact Finset.mem_insert.2 (Finset.mem_filter.1 hj).2
      · cases d
        · exact Nat.succ_injective h
        · exact h
    exact_mod_cast k1.trans (Finset.card_insert_le _ _)
  have c4 : ((unpaid G g).card : ℝ) ≤ ∑ j ∈ B, shortFr s j + 8 := by
    by_contra hn
    push Not at hn
    have k1 := mul_le_mul_of_nonneg_left c2 hs0
    nlinarith
  have c5 : ∑ j ∈ Finset.range K, (shortY s t j * (1 - shortFr s j) + (if Before d j j₀ then s * shortFr s j - s * q j else 0) -
      (if j = j₀ then s else 0)) ≤ ∑ j ∈ Finset.range K, (if ShortFixed G s j Es.flatten then
        shortY s t j - s * (if Z j then q j else 0) else if Z j then s * (1 - q j) else 0) := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    have y0 := hy0 j
    have y1 := hy1 j
    have e0 : 0 ≤ (if j = j₀ then s else 0) := by split_ifs <;> linarith
    by_cases f : ShortFixed G s j Es.flatten
    · have e : shortFr s j = 0 := ite_eq_right f.1
      rw [ite_eq_left f, e]
      by_cases z : Before d j j₀
      · rw [ite_eq_left z, ite_eq_left (show Z j from z)]; linarith
      · rw [ite_eq_right z, ite_eq_right (show ¬ Z j from z)]; linarith
    · rw [ite_eq_right f]
      by_cases z : Before d j j₀
      · rw [ite_eq_left z, ite_eq_left (show Z j from z)]
        rcases shortFr_cases s j with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> linarith
      · rw [ite_eq_right z, ite_eq_right (show ¬ Z j from z)]
        rcases shortFr_cases s j with ⟨-, e⟩ | ⟨f', e⟩
        · rw [e]; linarith
        · have : j = j₀ := by
            have k1 := hlast j (Finset.mem_filter.2 ⟨hj, f', f⟩)
            cases d
            · have k1 : ¬ j₀ < j := k1
              have z : ¬ j < j₀ := z
              omega
            · have k1 : ¬ j < j₀ := k1
              have z : ¬ j₀ < j := z
              omega
          rw [e, ite_eq_left this]; linarith
  refine le_trans ?_ c5
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_ite_eq' (Finset.range K) j₀ (fun _ => s), ite_eq_left (Finset.mem_range.2 hjK)]
  have c6 := mul_le_mul_of_nonneg_left (c3.trans (add_le_add_left c4 1)) hs0
  have c7 : s * (∑ j ∈ B, q j) ≤ s * ∑ j ∈ B, shortFr s j + 9 * s := by linarith
  linarith

/-- **A round trip pays `s K ω` more.** -/
theorem short_loop (hF : WideFloor G b) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (ht0 : 0 ≤ t) (hts : t ≤ s)
    (hst : s + t ≤ σ) (hs : a + σ * ω = b + s * ω) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K)
    (hk : K * (2 * s - 1) + 11 ≤ K * ((s + t * (1 - s)) / 2))
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) :
    K * (b + (1 + s) * ω) + s * (K * ω) ≤ esum (shortW G s Es.flatten) Es := by
  have k := short_gain hF hs0 h1 ht0 hts hst hs hω hL hK hV hC hl
  have e1 : ∑ j ∈ Finset.range K, (inside G Es j - b) = ∑ j ∈ Finset.range K, inside G Es j - K * b := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e2 : ∑ l ∈ Finset.range (K + 1), (ω * cnt l Es + σ * ω * shortDear G s l Es) =
      ∑ l ∈ Finset.range (K + 1), (σ * ω * shortDear G s l Es + ω * ((cnt l Es : ℝ) - 2)) + (K + 1) * (2 * ω) := by
    have : ∑ _l ∈ Finset.range (K + 1), 2 * ω = (K + 1) * (2 * ω) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [← this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  rw [short_cost hK hV, e2]
  rw [e1] at k
  have := mul_le_mul_of_nonneg_left hk hω.le
  nlinarith

/-! ## The offline tour -/

/-- **The offline tour of the new level uses cheap links only.** -/
theorem short_tour (s : ℝ) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) :
    ∃ P, P.head? = some (Sum.inl false) ∧ P.getLast? = some (Sum.inl true) ∧
      P.IsChain (SAdj G.Adj G.port) ∧ (∀ v, v ∈ P) ∧
        stepSum (shortW G s Es.flatten) P ≤ K * p + (K + 1) * ω := by
  classical
  have hd : ∀ j, ∃ d : Bool, (ShortFixed G s j Es.flatten → d = false) ∧ (¬ ShortFixed G s j Es.flatten →
      (∀ (h : j < K) b, owner G.port Es.flatten j = some (Sum.inr (⟨j, h⟩, G.port b)) → d = b) ∧
      (∀ (h : j < K) b, owner G.port Es.flatten (j + 1) = some (Sum.inr (⟨j, h⟩, G.port b)) → (!d) = b)) := by
    intro j
    by_cases h : ShortFixed G s j Es.flatten
    · exact ⟨false, fun _ => rfl, fun h' => (h' h).elim⟩
    · obtain ⟨d, d1, d2⟩ := choose_ports G hV j
      exact ⟨d, fun h' => (h h').elim, fun _ => ⟨d1, d2⟩⟩
  choose d hd1 hd2 using hd
  have hT : ∀ j, ∃ P : List G.V, j < K → P.head? = some (G.port (d j)) ∧
      P.getLast? = some (G.port (!d j)) ∧ P.IsChain G.Adj ∧ (∀ v, v ∈ P) ∧
        stepSum (G.W (Es.flatten.filterMap (comp j))) P ≤ p := by
    intro j
    by_cases hj : j < K
    · obtain ⟨P, hP⟩ := tour_dir G (subs_valid hV j) (subs_cover hC hj) (d j)
      rw [subs_flatten] at hP
      exact ⟨P, fun _ => hP⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose T hT using hT
  refine level_walk (shortW G s Es.flatten) p ω d T (fun j hj => ?_) (fun k hk => ?_)
  · obtain ⟨t1, t2, t3, t4, t5⟩ := hT j hj
    refine ⟨t1, t2, t3, t4, ?_⟩
    rw [stepSum_map]
    refine le_trans (le_of_eq (stepSum_congr _ (fun x y _ => ?_))) t5
    simp [shortW, glue, pos]
  · obtain ⟨a1, a2⟩ := stand_pos (K := K) G.port (fun j => !d j) (show k ≤ K + 1 by omega)
    obtain ⟨b1, b2⟩ := stand_pos (K := K) G.port d (show k + 1 ≤ K + 1 by omega)
    have hne : pos (stand K G.port (fun j => !d j) k) ≠ pos (stand K G.port d (k + 1)) := by omega
    have e : shortW G s Es.flatten (stand K G.port (fun j => !d j) k) (stand K G.port d (k + 1)) =
        shortLink G s Es.flatten (stand K G.port (fun j => !d j) k) (stand K G.port d (k + 1)) := by
      unfold shortW glue; rw [ite_eq_right hne]
    rw [e]
    unfold shortLink
    rw [a1, b1, min_eq_left (Nat.le_succ k), ite_eq_left]
    constructor
    · obtain ⟨w, hw⟩ : ∃ w, owner G.port Es.flatten k = some w :=
        Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hC (stand K G.port d (k + 1)),
          decide_eq_true (⟨b2, Or.inr b1⟩ : atCut G.port k _)⟩)
      by_cases hF : ∃ i, ShortFixed G s i Es.flatten ∧ pos w = i + 1
      · obtain ⟨i, h1, h2⟩ := hF
        exact Or.inr ⟨i, w, h1, hw, h2⟩
      left
      have hwc : atCut G.port k w := (owner_some hw).2
      have hnF : ∀ i, pos w = i + 1 → ¬ ShortFixed G s i Es.flatten := fun i hi hFi => hF ⟨i, hFi, hi⟩
      rw [hw]
      rcases w with b | ⟨i, x⟩
      · cases b with
        | false =>
          have : k = 0 := by have := hwc.2; simp only [pos] at this; omega
          subst this; exact Or.inl rfl
        | true =>
          have : k = K := by have := hwc.2; simp only [pos] at this; omega
          subst this; right; simp [stand]
      · obtain ⟨⟨b, rfl⟩, h⟩ := hwc
        have hi := i.2
        have hd3 := hd2 i.val (hnF i.val rfl)
        rcases h with h | h
        · left
          simp only [pos] at h
          subst h
          have := hd3.2 hi b hw
          simp [stand, hi, this]
        · right
          simp only [pos] at h
          obtain rfl : i.val = k := by omega
          have := hd3.1 hi b hw
          simp [stand, hi, this]
    · intro j hj hF
      have hdF := hd1 j hF
      refine ⟨?_, ?_⟩
      · rintro rfl
        right; simp [stand, hj, hdF]
      · rintro rfl
        left; simp [stand, hj, hdF]

/-! ## The new level and the recursion -/

/-- **The level**: a chain of `K` components in which all but the free components are fixed one by one.  Its links weigh `ω`
or `(1 + σ) ω`; a round trip of a component pays `s ω` more than its floor `b`. -/
noncomputable def shortGadget (hω : 0 < ω) (G : Gadget σ a p ω) (hL : LoopPays G) (hF : WideFloor G b)
    (hs : a + σ * ω = b + s * ω) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (ht0 : 0 ≤ t) (hts : t ≤ s) (hst : s + t ≤ σ)
    {K : ℕ} (hK : 0 < K) (hk : K * (2 * s - 1) + 11 ≤ K * ((s + t * (1 - s)) / 2)) :
    Gadget σ (K * (b + (1 + s) * ω) + (s - σ) * (K * ω)) (K * p + (K + 1) * ω) (K * ω) :=
  have h0 : 0 ≤ σ := by linarith
  { V := Bool ⊕ (Fin K × G.V)
    fin := by have := G.fin; infer_instance
    Adj := SAdj G.Adj G.port
    adj_symm := (chainGadget h0 hω hω.le G K).adj_symm
    adj_irrefl := (chainGadget h0 hω hω.le G K).adj_irrefl
    port := Sum.inl
    port_ne := by simp
    conn := (chainGadget h0 hω hω.le G K).conn
    lo := glue (fun _ => G.lo) (fun _ _ => ω) ω
    lo_symm := (chainGadget h0 hω hω.le G K).lo_symm
    lo_pos := (chainGadget h0 hω hω.le G K).lo_pos
    W := shortW G s
    W_symm := fun h => glue_symm (fun _ => G.W_symm _) (fun u v => by
      have e : ∀ l u v, ShortCheap G s l h u v → ShortCheap G s l h v u := fun l u v c =>
        ⟨c.1.imp Or.symm id, fun j hj hF => ⟨fun h => ((c.2 j hj hF).1 h).symm, fun h => ((c.2 j hj hF).2 h).symm⟩⟩
      unfold shortLink
      rw [min_comm (pos u) (pos v)]
      by_cases hp : ShortCheap G s (min (pos v) (pos u)) h u v
      · rw [ite_eq_left hp, ite_eq_left (e _ _ _ hp)]
      · rw [ite_eq_right hp, ite_eq_right (fun c => hp (e _ _ _ c))])
    lo_le := fun h => glue_le (fun _ => G.lo_le _) (fun u v => by
      unfold shortLink
      split_ifs
      · exact le_rfl
      · nlinarith) le_rfl
    le_hi := fun h u v => by
      rw [← glue_mul]
      refine glue_le (fun _ => G.le_hi _) (fun u v => ?_) (by nlinarith) u v
      unfold shortLink
      split_ifs <;> nlinarith
    stable := fun h v x y hxy hm => by
      classical
      rcases hxy with ⟨i, x, y, rfl, rfl, h'⟩ | ⟨p1, p2, p3⟩
      · have key : ∀ h' : List (Bool ⊕ (Fin K × G.V)), shortW G s h' (Sum.inr (i, x)) (Sum.inr (i, y)) =
            G.W (h'.filterMap (comp i.val)) x y := fun h' => ite_eq_left rfl
        rw [key, key, List.filterMap_append]
        refine W_append h' ?_ _
        rcases hm with hm | hm
        · exact Or.inl (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
        · exact Or.inr (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
      · have hne : pos x ≠ pos y := by omega
        obtain ⟨z, hz, hzc⟩ : ∃ z ∈ h, atCut G.port (min (pos x) (pos y)) z := by
          rcases hm with hm | hm
          · exact ⟨x, hm, p1, by omega⟩
          · exact ⟨y, hm, p2, by omega⟩
        have key : ∀ h' : List (Bool ⊕ (Fin K × G.V)), shortW G s h' x y = shortLink G s h' x y := by
          intro h'; unfold shortW glue; rw [ite_eq_right hne]
        have ho : owner G.port (h ++ [v]) (min (pos x) (pos y)) = owner G.port h (min (pos x) (pos y)) := by
          cases hc : owner G.port h (min (pos x) (pos y)) with
          | none => exact absurd hzc (owner_none.1 hc z hz)
          | some w => exact owner_append hc [v]
        rw [key, key]
        obtain ⟨l, hl⟩ : ∃ l, l = min (pos x) (pos y) := ⟨_, rfl⟩
        rw [← hl] at hzc ho
        have hfx : ∀ j, l = j ∨ l = j + 1 → (ShortFixed G s j (h ++ [v]) ↔ ShortFixed G s j h) := by
          rintro j (rfl | rfl)
          · exact short_fixed_append hz (Or.inl hzc) v
          · exact short_fixed_append hz (Or.inr hzc) v
        have hiff : ShortCheap G s l (h ++ [v]) x y ↔ ShortCheap G s l h x y := by
          unfold ShortCheap
          rw [ho]
          refine and_congr (or_congr Iff.rfl ?_) ?_
          · refine exists_congr (fun i => exists_congr (fun w => ?_))
            constructor
            · rintro ⟨k1, k2, k3⟩
              have := (owner_some k2).2.2
              exact ⟨(hfx i (by omega)).1 k1, k2, k3⟩
            · rintro ⟨k1, k2, k3⟩
              have := (owner_some k2).2.2
              exact ⟨(hfx i (by omega)).2 k1, k2, k3⟩
          · refine forall_congr' (fun j => forall_congr' (fun hj => ?_))
            constructor
            · intro c f
              exact ⟨fun e => (c ((hfx j (Or.inl e)).2 f)).1 e, fun e => (c ((hfx j (Or.inr e)).2 f)).2 e⟩
            · intro c f
              exact ⟨fun e => (c ((hfx j (Or.inl e)).1 f)).1 e, fun e => (c ((hfx j (Or.inr e)).1 f)).2 e⟩
        unfold shortLink
        rw [← hl]
        by_cases hp : ShortCheap G s l h x y
        · rw [ite_eq_left hp, ite_eq_left (hiff.2 hp)]
        · rw [ite_eq_right hp, ite_eq_right (fun c => hp (hiff.1 c))]
    any := fun _ hV hC => by
      refine le_trans ?_ (short_any hF h0 hs0 h1 hs hω hL hK hV hC)
      have : 0 ≤ (σ - s) * (K * ω) := mul_nonneg (by linarith) (by positivity)
      linarith
    closed := fun E hV hC hE => by
      have := short_loop (Es := [E]) hF hs0 h1 ht0 hts hst hs hω hL hK hk hV (by simpa using hC)
        ⟨by simp, by simpa using hE⟩
      rw [List.flatten_singleton] at this
      simp only [esum_cons, esum_nil, add_zero] at this
      linarith
    tour := fun _ hV hC => short_tour s hV hC }

end level

/-- The component of depth `0`, with a round trip that pays only `s`. -/
theorem short_base {σ s : ℝ} (hs0 : 0 ≤ s) (h1 : s ≤ 1) (hsσ : s ≤ σ) :
    ∃ G : Gadget σ (s - σ) 1 1, LoopPays G ∧ WideFloor G 0 := by
  obtain ⟨G, hG⟩ := exists_base hs0 h1
  have hc : (s - σ) + σ * 1 = 0 + s * 1 := by ring
  exact ⟨{
    V := G.V
    fin := G.fin
    Adj := G.Adj
    adj_symm := G.adj_symm
    adj_irrefl := G.adj_irrefl
    port := G.port
    port_ne := G.port_ne
    conn := G.conn
    lo := G.lo
    lo_symm := G.lo_symm
    lo_pos := G.lo_pos
    W := G.W
    W_symm := G.W_symm
    lo_le := G.lo_le
    le_hi := fun h x y => (G.le_hi h x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (G.lo_pos x y).le)
    stable := G.stable
    any := fun Es hV hC => (sub_nonpos.2 hsσ).trans (G.any Es hV hC)
    closed := fun E hV hC hE => hc.le.trans (G.closed E hV hC hE)
    tour := G.tour }, fun Es hV hC hl => hc.le.trans (hG Es hV hC hl), fun Es hV hC => G.any Es hV hC⟩

/-- **The recursive instance** of depth `n`: the robot pays `(1 + s) K ^ n` per level, the offline tour about `K ^ n`. -/
theorem exists_shortLevel {σ s t : ℝ} (hs0 : 0 ≤ s) (h1 : s ≤ 1) (ht0 : 0 ≤ t) (hts : t ≤ s) (hst : s + t ≤ σ) {K : ℕ}
    (hK : 0 < K) (hk : K * (2 * s - 1) + 11 ≤ K * ((s + t * (1 - s)) / 2)) : ∀ n : ℕ, ∃ a b p ω : ℝ,
      b = n * (1 + s) * K ^ n ∧ p = K ^ n * (1 + n * ((K + 1) / K)) ∧ ω = K ^ n ∧ a + σ * ω = b + s * ω ∧
        ∃ G : Gadget σ a p ω, LoopPays G ∧ WideFloor G b
  | 0 => by
    obtain ⟨G, hG⟩ := short_base hs0 h1 (show s ≤ σ by linarith)
    exact ⟨s - σ, 0, 1, 1, by simp, by simp, by simp, by ring, G, hG⟩
  | n + 1 => by
    obtain ⟨a, b, p, ω, hb, hp, hw, hs, G, hL, hF⟩ := exists_shortLevel hs0 h1 ht0 hts hst hK hk n
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hω : 0 < ω := by rw [hw]; positivity
    refine ⟨_, K * (b + (1 + s) * ω), _, _, ?_, ?_, ?_, ?_,
      shortGadget hω G hL hF hs hs0 h1 ht0 hts hst hK hk, fun Es hV hC hl => ?_, fun Es hV hC =>
        short_any hF (by linarith) hs0 h1 hs hω hL hK hV hC⟩
    · rw [hb, hw]; push_cast; ring
    · rw [hp, hw]; push_cast; field_simp; ring
    · rw [hw]; ring
    · ring
    · refine le_trans (le_of_eq ?_) (short_loop hF hs0 h1 ht0 hts hst hs hω hL hK hk hV hC hl)
      ring

/-! ## The bound for all algorithms -/

/-- **From one level to a bound**: if `2 s - 1 < (s + t (1 - s))/2` with `t ≤ s` and `s + t ≤ σ`, then for every algorithm
that explores all instances and every `θ ≥ 1 + σ`, some instance with `ϑ = θ` has ratio at least `1 + s - ε`. -/
theorem ratio_ge_of_short (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) {σ s t θ : ℝ} (hs0 : 0 ≤ s) (h1 : s ≤ 1)
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hst : s + t ≤ σ) (hgap : 2 * s - 1 < (s + t * (1 - s)) / 2) (hθ : 1 + σ ≤ θ)
    (ε : ℝ) (hε : 0 < ε) : ∃ I : Instance, I.known.vartheta = θ ∧ 1 + s - ε ≤ ratio A I := by
  have h0 : 0 ≤ σ := by linarith
  have hδ : 0 < (s + t * (1 - s)) / 2 - (2 * s - 1) := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (11 / ((s + t * (1 - s)) / 2 - (2 * s - 1))) (4 / ε))
  have n1 := (le_max_left _ _).trans_lt hN
  have n2 := (le_max_right _ _).trans_lt hN
  rw [div_lt_iff₀ hδ] at n1
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 4 / ε).trans n2
  rw [div_lt_iff₀ hε] at n2
  have hN0' : 0 < N := by exact_mod_cast hN0
  obtain ⟨a, b, p, ω, hb, hp, -, -, G, -, hF⟩ := exists_shortLevel hs0 h1 ht0 hts hst hN0' (by linarith) N
  -- the same component, with its floor for `a`
  let G' : Gadget σ b p 0 := {
    V := G.V
    fin := G.fin
    Adj := G.Adj
    adj_symm := G.adj_symm
    adj_irrefl := G.adj_irrefl
    port := G.port
    port_ne := G.port_ne
    conn := G.conn
    lo := G.lo
    lo_symm := G.lo_symm
    lo_pos := G.lo_pos
    W := G.W
    W_symm := G.W_symm
    lo_le := G.lo_le
    le_hi := G.le_hi
    stable := G.stable
    any := hF
    closed := fun E hV hC _ => by simpa [esum_cons, esum_nil] using hF [E] hV (by simpa using hC)
    tour := G.tour }
  obtain ⟨I, i1, i2, i3, i4⟩ := gadget_instance A hsol (θ := θ) h0 hθ G'
  refine ⟨I, i1, ?_⟩
  unfold ratio
  rw [le_div_iff₀ i3]
  have hpow : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have e1 : (N : ℝ) ^ N * (1 + N * ((N + 1) / N)) = (N : ℝ) ^ N * (N + 2) := by
    field_simp; ring
  rw [hp, e1] at i4
  rw [hb] at i2
  rcases le_total (1 + s - ε) 0 with hc | hc
  · refine (mul_nonpos_of_nonpos_of_nonneg hc i3.le).trans (le_trans ?_ i2)
    positivity
  · refine (mul_le_mul_of_nonneg_left i4 hc).trans (le_trans ?_ i2)
    have key : (1 + s - ε) * (N + 2) ≤ N * (1 + s) := by nlinarith
    calc (1 + s - ε) * ((N : ℝ) ^ N * (N + 2)) = (N : ℝ) ^ N * ((1 + s - ε) * (N + 2)) := by ring
      _ ≤ (N : ℝ) ^ N * (N * (1 + s)) := mul_le_mul_of_nonneg_left key hpow.le
      _ = _ := by ring

/-- The new bound: `(5 + θ - √((θ + 1)² + 4))/2`, but at most `√3`. -/
noncomputable def shortRoot (θ : ℝ) : ℝ := min ((5 + θ - √((θ + 1) ^ 2 + 4)) / 2) (√3)

/-- **The lower bound `min((5 + θ - √((θ + 1)² + 4))/2, √3)`**: for every algorithm that explores all instances, every
`θ ≥ 5/3` and every `ε > 0`, some instance with `ϑ = θ` has at least this ratio, up to `ε`. -/
theorem ratio_ge_short (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 5 / 3 ≤ θ)
    (ε : ℝ) (hε : 0 < ε) : ∃ I : Instance, I.known.vartheta = θ ∧ shortRoot θ - ε ≤ ratio A I := by
  have r1 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 ≤ √3 := Real.sqrt_nonneg _
  have r2 : √3 < 2 := by nlinarith
  have r3 : 1 < √3 := by nlinarith
  have q1 : √((θ + 1) ^ 2 + 4) * √((θ + 1) ^ 2 + 4) = (θ + 1) ^ 2 + 4 := Real.mul_self_sqrt (by positivity)
  have q0 : 0 ≤ √((θ + 1) ^ 2 + 4) := Real.sqrt_nonneg _
  have q2 : √((θ + 1) ^ 2 + 4) < 3 + θ := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have q3 : 5 - θ ≤ √((θ + 1) ^ 2 + 4) := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold shortRoot
  set ρ := √((θ + 1) ^ 2 + 4)
  set τ := min ((5 + θ - ρ) / 2) (√3) with hτ
  have t1 : 1 < τ := lt_min (by linarith) r3
  have t2 : τ ≤ (5 + θ - ρ) / 2 := min_le_left _ _
  have t3 : τ ≤ √3 := min_le_right _ _
  -- a slightly smaller `s`
  obtain ⟨s, h0, h1, h2⟩ : ∃ s : ℝ, 0 ≤ s ∧ 1 + s < τ ∧ τ - ε / 2 ≤ 1 + s := by
    refine ⟨max 0 (τ - 1 - ε / 2), le_max_left _ _, ?_, ?_⟩
    · have : max 0 (τ - 1 - ε / 2) < τ - 1 := max_lt (by linarith) (by linarith)
      linarith
    · have := le_max_right 0 (τ - 1 - ε / 2); linarith
  have h3 : ρ < 5 + θ - 2 * (1 + s) := by linarith
  have h3' : (θ + 1) ^ 2 + 4 < (5 + θ - 2 * (1 + s)) * (5 + θ - 2 * (1 + s)) := by
    rw [← q1]; exact mul_self_lt_mul_self q0 h3
  have h4 : 1 + s < √3 := h1.trans_le t3
  have h5 : (1 + s) * (1 + s) < 3 := by nlinarith
  have h6 : s ≤ θ - 1 := by linarith
  have hgap : 2 * s - 1 < (s + min s (θ - 1 - s) * (1 - s)) / 2 := by
    rcases min_cases s (θ - 1 - s) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith
  obtain ⟨I, i1, i2⟩ := ratio_ge_of_short A hsol (σ := θ - 1) (s := s) (t := min s (θ - 1 - s)) h0 (by linarith)
    (le_min h0 (by linarith)) (min_le_left _ _) (by linarith [min_le_right s (θ - 1 - s)]) hgap
    (show 1 + (θ - 1) ≤ θ by linarith) (ε / 2) (by linarith)
  exact ⟨I, i1, by linarith⟩

/-- At `θ = 2` the bound is `(7 - √13)/2 = 1.6972…`. -/
theorem ratio_ge_short_two (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (ε : ℝ) (hε : 0 < ε) :
    ∃ I : Instance, I.known.vartheta = 2 ∧ (7 - √13) / 2 - ε ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := ratio_ge_short A hsol 2 (by norm_num) ε hε
  refine ⟨I, h1, le_trans (le_of_eq ?_) h2⟩
  have r1 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r2 : (17 / 10 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have r3 : (36 / 10 : ℝ) < √13 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have e : ((2 : ℝ) + 1) ^ 2 + 4 = 13 := by norm_num
  unfold shortRoot
  rw [e, min_eq_left (by linarith)]
  ring

/-! ## Over the survey's model -/

/-- The best bound proved so far: `shortRoot` for `θ ≥ 5/3`, or `EstimatesWide.wideBound` where that is larger. -/
noncomputable def shortBound (θ : ℝ) : ℝ := if 5 / 3 ≤ θ then max (shortRoot θ) (wideBound θ) else wideBound θ

/-- `returnBound` is `5/3` at most, for `5/3 ≤ θ < 5/2`. -/
theorem short_returnBound_le {θ : ℝ} (h2 : θ < 5 / 2) : returnBound θ ≤ 5 / 3 := by
  have s1 : √13 < 11 / 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have e1 : EstimatesLanes.lanesBound θ = EstimatesMiddle.bound θ := by
    unfold EstimatesLanes.lanesBound
    exact ite_eq_right (fun h => by linarith [h.1])
  have e2 : EstimatesMiddle.bound θ ≤ 5 / 3 := by
    unfold EstimatesMiddle.bound
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    split_ifs
    · norm_num
    · norm_num
    · norm_num
    · exact (min_le_right _ _).trans (by norm_num)
  have e3 : EstimatesExit.exitBound θ ≤ 5 / 3 := by
    unfold EstimatesExit.exitBound
    split_ifs
    · norm_num
    · rw [e1]; exact e2
  unfold returnBound levelsBound
  exact max_le (min_le_right _ _) (max_le ((min_le_right _ _).trans (by linarith)) e3)

/-- `shortBound` is nowhere below `EstimatesWide.wideBound`; for `5/3 < θ < 2 √3 - 1 = 2.464…` it is above it, and
above `5/3`. -/
theorem wideBound_le_shortBound (θ : ℝ) : wideBound θ ≤ shortBound θ ∧
    (5 / 3 < θ → θ < 2 * √3 - 1 → wideBound θ < shortBound θ ∧ 5 / 3 < shortBound θ) := by
  constructor
  · unfold shortBound
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  intro h1 h2
  have r1 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r2 : (17 / 10 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have r3 : √3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : (θ + 1) ^ 2 < 12 := by nlinarith
  have k1 : 5 / 3 < shortRoot θ := by
    refine lt_min ?_ (by linarith)
    have : √((θ + 1) ^ 2 + 4) < θ + 5 / 3 := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
    linarith
  have k2 : (9 + 3 * θ) / (7 + θ) < shortRoot θ := by
    refine lt_min ?_ ((div_lt_iff₀ (by linarith)).2 (by nlinarith))
    have e : 5 + θ - 2 * ((9 + 3 * θ) / (7 + θ)) = (θ ^ 2 + 6 * θ + 17) / (7 + θ) := by
      have : 7 + θ ≠ 0 := by linarith
      field_simp; ring
    have : √((θ + 1) ^ 2 + 4) < (θ ^ 2 + 6 * θ + 17) / (7 + θ) := by
      refine (Real.sqrt_lt' (by have : 0 < 7 + θ := by linarith
                                positivity)).2 ?_
      rw [div_pow, lt_div_iff₀ (by have : 0 < 7 + θ := by linarith
                                   positivity)]
      have : 0 < 4 * (θ + 1) * (12 - (θ + 1) ^ 2) := by
        have : 0 < 12 - (θ + 1) ^ 2 := by linarith
        have : 0 < θ + 1 := by linarith
        positivity
      nlinarith
    linarith
  have k3 := short_returnBound_le (show θ < 5 / 2 by linarith)
  have k4 : wideBound θ < shortRoot θ := by
    unfold wideBound
    split_ifs
    · exact max_lt ((min_le_left _ _).trans_lt k2) (k3.trans_lt k1)
    · exact k3.trans_lt k1
  have e : shortBound θ = max (shortRoot θ) (wideBound θ) := ite_eq_left h1.le
  rw [e]
  exact ⟨k4.trans_le (le_max_left _ _), k1.trans_le (le_max_left _ _)⟩

/-- **The lower bound `shortBound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is weaker than row E2 for
`5/3 < ϑ < 15/4`. -/
theorem needsAt_shortBound :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => shortBound (model_estimates.q w)) := by
  intro alg hsol w₀ hw₀ hw ε hε
  by_cases h : 5 / 3 ≤ model_estimates.q w₀ ∧ wideBound (model_estimates.q w₀) ≤ shortRoot (model_estimates.q w₀)
  · obtain ⟨I, h1, h2⟩ := ratio_ge_short alg (fun I => hsol I trivial) (model_estimates.q w₀) h.1 ε hε
    have e : shortBound (model_estimates.q w₀) = shortRoot (model_estimates.q w₀) := by
      unfold shortBound; rw [ite_eq_left h.1, max_eq_left h.2]
    exact ⟨I, trivial, h1, by simp only [e]; exact h2⟩
  · obtain ⟨w, a1, a2, a3⟩ := needsAt_wideBound alg hsol w₀ hw₀ hw ε hε
    have e : shortBound (model_estimates.q w₀) = wideBound (model_estimates.q w₀) := by
      unfold shortBound
      split_ifs with h2
      · exact max_eq_right (le_of_not_ge (fun h3 => h ⟨h2, h3⟩))
      · rfl
    exact ⟨w, a1, a2, by simp only [e]; exact a3⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesShort
