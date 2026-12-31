module

public import MobilityMatters.Formalization.Bound.OnlineExploration.CyclesRandomized
public import MobilityMatters.Survey.OnlineExploration.CycleWalks
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Online exploration, variant `cycles_randomized`: the ratio `1 + (3 - √2)²/8`

The upper bound of [Baligacs2026Randomization] Theorem 2 (p. 3, Section 3, pp. 7-12) over the model
`model_cycles_randomized`: a randomized agent on a weighted cycle revealed on visiting, against an
adversary that fixes the cycle in advance, cost `E[ALG]/OPT` on the cycles with `OPT > 0`.

## The proof

* `rHeavy` is RandHeavyTest (Definition 6, p. 6) for `α = 1/2`, in single steps along edges: it
  starts with the lighter edge, draws a direction at every newly visited node (`pdir`), and keeps
  its direction at the nodes visited before.
* `Ends R I h V`: from the walk `h` the agent is done after a bounded number of steps with
  probability `1`, with the expected weight `V` of the whole walk.  `Ends.branch` is the rule for one
  random choice; it takes the place of the optional stopping theorem (Lemma 8, p. 8).
* `pot` is the function `g` of the paper (p. 9); the potential is `C - a - pot a d`.
  `drift` is Lemma 11 (p. 10), `last_bound` and `heavy_bound` are the two cases of Lemma 10 (p. 9).
* `ends_crossed`, `ends_behind`: after the decision at the heavy edge the agent goes straight on
  (Observation 7, p. 7).
* `ends_open`: the induction over the number of unvisited nodes, from `drift` before the stopping
  time and Lemma 10 at the stopping time.

## Declared deviations

* `rHeavy` is not the definition `randHeavyTest` of `Assemble/OnlineExploration/WeightedCycles.lean`.
  The probability at a new node before the last one is the same.  On the way back `randHeavyTest`
  chooses again at every node the neighbour on a shortest explored path with the least label, so an
  edge of weight `0` may be crossed back and forth; `rHeavy` chooses the direction once.  No theorem
  about `randHeavyTest` is claimed here.  The row asks for some algorithm with this ratio.
* The stopping time and the filtration of the paper are not defined; the case distinction is part of
  the induction.  The remark on adaptive adversaries (pp. 8-9) is not formalised.

## Table

| Source | Lean name | Status |
|---|---|---|
| [Baligacs2026Randomization] Theorem 2, p. 3 | `rHeavy_competitive`, `obligation_Baligacs2026Randomization_cycles_randomized_0` | PROVED |
| [Baligacs2026Randomization] Observation 7, p. 7 | `ends_crossed`, `ends_behind` | PROVED for `rHeavy` |
| [Baligacs2026Randomization] Lemma 10, p. 9 | `last_bound`, `heavy_bound` | PROVED (the inequalities) |
| [Baligacs2026Randomization] Lemma 11, p. 10 | `drift` | PROVED (the inequality) |
| [Baligacs2026Randomization] Lemma 8 as a statement on processes, p. 8 | none | NOT STATED |
| [Baligacs2026Randomization] adaptive adversaries, pp. 8-9 | none | NOT STATED |
-/

namespace MobilityMatters.Survey.OnlineExploration.Rows.CyclesRandomizedUpper

open MobilityMatters.Formalization
open MobilityMatters.Assemble.OnlineExploration.WeightedCycles
open MobilityMatters.Survey.OnlineExploration.VisitingModels
open MobilityMatters.Survey.OnlineExploration.CycleWalks
open SimpleGraph
open Classical

/-! ## Expected values over the law of the walk -/

section Law

variable (R : RAlgorithm) (I : Instance)

/-- The expected value of `φ` after one more decision. -/
noncomputable def avg (φ : List (Fin I.n) → ℝ) (h : List (Fin I.n)) : ℝ :=
  ((R.next (I.view h)).map fun qc => qc.1 * φ (move I qc.2 h)).sum

/-- The sum over a flattened list splits into a sum of inner sums: for `g : α → List β`, `F : β → ℝ` and `l : List α`, summing `F` over `l.flatMap g` gives the same result as summing, over `x ∈ l`, the sum of `F` over `g x`. There are no hypotheses. -/
theorem sum_flat {α β : Type} (g : α → List β) (F : β → ℝ) (l : List α) :
    ((l.flatMap g).map F).sum = (l.map fun x => ((g x).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

/-- The probability-weighted sum of `φ` over `law R I k`, the law of the walk of `R` on `I` after `k` steps, equals the `k`-fold iterate `(avg R I)^[k]` of the one-step expectation operator `avg` applied to `φ` at the start walk `[I.s]`. This holds for every `k` and every `φ : List (Fin I.n) → ℝ`. -/
theorem law_avg : ∀ (k : ℕ) (φ : List (Fin I.n) → ℝ),
    ((law R I k).map fun ph => ph.1 * φ ph.2).sum = (avg R I)^[k] φ [I.s]
  | 0, φ => by simp [law]
  | k + 1, φ => by
    rw [Function.iterate_succ_apply, ← law_avg k (avg R I φ)]
    simp only [law]
    rw [sum_flat]
    congr 1
    apply List.map_congr_left
    intro ph _
    rw [List.map_map, avg, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro qc _
    simp only [Function.comp]
    ring

/-- `1` on the finished walks. -/
noncomputable def dn (h : List (Fin I.n)) : ℝ := if Done I h then 1 else 0

/-- The weight of a finished walk, `0` on the others. -/
noncomputable def ct (h : List (Fin I.n)) : ℝ := if Done I h then walkWeight I.w h else 0

/-- The probability `doneMass R I k` that the walk is done by step `k` equals the `k`-fold iterate `(avg R I)^[k]` of `avg` applied to `dn I`, the indicator of `Done I`, at the start walk `[I.s]`. -/
theorem doneMass_avg (k : ℕ) : doneMass R I k = (avg R I)^[k] (dn I) [I.s] := by
  rw [← law_avg]; unfold doneMass dn
  congr 1
  apply List.map_congr_left
  intro ph _
  split_ifs <;> simp

/-- The expected cost `partialCost R I k` of the walks done by step `k` equals the `k`-fold iterate `(avg R I)^[k]` of `avg` applied to `ct I`, the weight `walkWeight I.w` of a finished walk and `0` otherwise, at the start walk `[I.s]`. -/
theorem partialCost_avg (k : ℕ) : partialCost R I k = (avg R I)^[k] (ct I) [I.s] := by
  rw [← law_avg]; unfold partialCost ct
  congr 1
  apply List.map_congr_left
  intro ph _
  split_ifs <;> simp

variable {R I}

/-- If `hD : Done I h`, then one step of `avg` leaves `φ` unchanged at `h`: `avg R I φ h = φ h`. Every choice moves a done walk to itself, and the probabilities in `R.next (I.view h)` sum to `1`. -/
theorem avg_done {h : List (Fin I.n)} (hD : Done I h) (φ : List (Fin I.n) → ℝ) :
    avg R I φ h = φ h := by
  have h1 : ∀ c, move I c h = h := fun c => by unfold move; rw [ite_eq_left hD]
  simp only [avg, h1]
  rw [List.sum_map_mul_right]
  have := R.sum_one (I.view h)
  rw [show (List.map (fun qc : ℝ × Option ℕ => qc.1) (R.next (I.view h))).sum = 1 from this, one_mul]

/-- If `hD : Done I h`, then every iterate of `avg` leaves `φ` unchanged at `h`: `(avg R I)^[k] φ h = φ h` for every `k` and every `φ : List (Fin I.n) → ℝ`. -/
theorem iter_done {h : List (Fin I.n)} (hD : Done I h) :
    ∀ (k : ℕ) (φ : List (Fin I.n) → ℝ), (avg R I)^[k] φ h = φ h
  | 0, _ => rfl
  | k + 1, φ => by rw [Function.iterate_succ_apply, iter_done hD k, avg_done hD]

/-- Monotonicity of one step of `avg`: if `φ l ≤ ψ l` for every walk `l`, then `avg R I φ l ≤ avg R I ψ l` for every walk `l`. The argument uses the nonnegativity of the probabilities in `R.next`. -/
theorem avg_mono {φ ψ : List (Fin I.n) → ℝ} (h : ∀ l, φ l ≤ ψ l) (l : List (Fin I.n)) :
    avg R I φ l ≤ avg R I ψ l :=
  List.sum_le_sum fun qc hqc => mul_le_mul_of_nonneg_left (h _) (R.nonneg _ qc hqc)

/-- `ct I h` is nonnegative: if `Done I h` it is `walkWeight I.w h`, which is nonnegative by `I.w_nonneg`; otherwise it is `0`. -/
theorem ct_nonneg (h : List (Fin I.n)) : 0 ≤ ct I h := by
  unfold ct; split_ifs
  · exact walkWeight_nonneg I.w_nonneg _
  · exact le_rfl

/-- The iterates of `avg` applied to `ct I` are monotone in the number of steps: for every `k` and every walk `h`, `(avg R I)^[k] (ct I) h ≤ (avg R I)^[k + 1] (ct I) h`. -/
theorem ct_step : ∀ (k : ℕ) (h : List (Fin I.n)),
    (avg R I)^[k] (ct I) h ≤ (avg R I)^[k + 1] (ct I) h
  | 0, h => by
    show ct I h ≤ avg R I (ct I) h
    by_cases hD : Done I h
    · rw [avg_done hD]
    · have h0 : ct I h = 0 := by unfold ct; rw [ite_eq_right hD]
      rw [h0]
      apply List.sum_nonneg
      intro x hx
      obtain ⟨qc, hqc, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (R.nonneg _ qc hqc) (ct_nonneg _)
  | k + 1, h => by
    rw [Function.iterate_succ_apply' _ k, Function.iterate_succ_apply' _ (k + 1)]
    exact avg_mono (ct_step k) h

variable (R I)

/-- **From the walk `h` the agent is done after a bounded number of steps**, with the expected
weight `V` of the whole walk. -/
def Ends (h : List (Fin I.n)) (V : ℝ) : Prop :=
  ∃ K, ∀ k ≥ K, (avg R I)^[k] (dn I) h = 1 ∧ (avg R I)^[k] (ct I) h = V

variable {R I}

/-- A walk that is already done satisfies `Ends` with bound `K = 0` and expected weight `walkWeight I.w h`: if `hD : Done I h`, then `Ends R I h (walkWeight I.w h)`. -/
theorem Ends.done {h : List (Fin I.n)} (hD : Done I h) : Ends R I h (walkWeight I.w h) :=
  ⟨0, fun k _ => by
    rw [iter_done hD, iter_done hD]; unfold dn ct
    rw [ite_eq_left hD, ite_eq_left hD]; exact ⟨rfl, rfl⟩⟩

/-- Scaling an `Ends` conclusion by a factor `p`: if `H` gives `Ends R I h V` whenever `p ≠ 0`, then for some `K` and every `k ≥ K`, `p * (avg R I)^[k] (dn I) h = p` and `p * (avg R I)^[k] (ct I) h = p * V`. The case `p = 0` holds with `K = 0` without using `H`. -/
theorem Ends.scale {h : List (Fin I.n)} {p V : ℝ} (H : p ≠ 0 → Ends R I h V) :
    ∃ K, ∀ k ≥ K, p * (avg R I)^[k] (dn I) h = p ∧ p * (avg R I)^[k] (ct I) h = p * V := by
  by_cases hp : p = 0
  · exact ⟨0, fun k _ => by simp [hp]⟩
  · obtain ⟨K, hK⟩ := H hp
    exact ⟨K, fun k hk => by rw [(hK k hk).1, (hK k hk).2, mul_one]; exact ⟨rfl, rfl⟩⟩

/-- One random choice. -/
theorem Ends.branch {h : List (Fin I.n)} {p V₁ V₂ : ℝ} {c₁ c₂ : Option ℕ}
    (hn : R.next (I.view h) = [(p, c₁), (1 - p, c₂)])
    (H₁ : p ≠ 0 → Ends R I (move I c₁ h) V₁) (H₂ : 1 - p ≠ 0 → Ends R I (move I c₂ h) V₂) :
    Ends R I h (p * V₁ + (1 - p) * V₂) := by
  obtain ⟨K₁, h₁⟩ := Ends.scale H₁
  obtain ⟨K₂, h₂⟩ := Ends.scale H₂
  refine ⟨max K₁ K₂ + 1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj₁ := h₁ j (by omega)
  have hj₂ := h₂ j (by omega)
  have key : ∀ φ, avg R I φ h = p * φ (move I c₁ h) + (1 - p) * φ (move I c₂ h) := by
    intro φ; simp [avg, hn]
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', key, key, hj₁.1, hj₁.2, hj₂.1,
    hj₂.2]
  exact ⟨by ring, rfl⟩

/-- One step without a choice. -/
theorem Ends.step {h : List (Fin I.n)} {V : ℝ} {c : Option ℕ}
    (hn : R.next (I.view h) = [(1, c)]) (H : Ends R I (move I c h) V) : Ends R I h V := by
  obtain ⟨K, hK⟩ := H
  refine ⟨K + 1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have key : ∀ φ, avg R I φ h = φ (move I c h) := by intro φ; simp [avg, hn]
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', key, key]
  exact hK j (by omega)

/-- An `Ends` bound from the start walk solves the instance and bounds its expected cost: if `H : Ends R I [I.s] V`, then `RSolves R I` (the done mass tends to `1` and the partial costs are bounded above, by `V`) and `expected R I ≤ V`. Monotonicity of the partial costs comes from `ct_step`. -/
theorem Ends.solves {V : ℝ} (H : Ends R I [I.s] V) : RSolves R I ∧ expected R I ≤ V := by
  obtain ⟨K, hK⟩ := H
  have hb : ∀ k, partialCost R I k ≤ V := by
    intro k
    have hm : Monotone (partialCost R I) := monotone_nat_of_le_succ fun k => by
      rw [partialCost_avg, partialCost_avg]; exact ct_step k _
    refine (hm (le_max_left k K)).trans (le_of_eq ?_)
    rw [partialCost_avg]; exact (hK _ (le_max_right k K)).2
  refine ⟨⟨?_, V, by rintro _ ⟨k, rfl⟩; exact hb k⟩, ciSup_le hb⟩
  apply tendsto_const_nhds.congr'
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  exact ⟨K, fun k hk => by rw [doneMass_avg]; exact (hK k hk).1.symm⟩

end Law

/-! ## The inequalities of the paper -/

/-- The constant `r` of the paper: the ratio is `1 + r`. -/
noncomputable def r : ℝ := (3 - Real.sqrt 2) ^ 2 / 8

/-- The function `g` of the paper (p. 9). -/
noncomputable def pot (a d : ℝ) : ℝ := max (2 * r * d) (((4 * r - 1) * a + d) / 2)

/-- `r` in terms of `e = 3/√2 - 1`, for which `4r = e²`. -/
theorem r_facts : ∃ e : ℝ, r = 7 / 8 - e / 2 ∧ e ^ 2 = 7 / 2 - 2 * e ∧ 1 < e ∧ e < 6 / 5 := by
  have h1 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : 1.4 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨3 / 2 * Real.sqrt 2 - 1, ?_, ?_, ?_, ?_⟩
  · unfold r; nlinarith
  · nlinarith
  · norm_num at h2 ⊢; linarith
  · norm_num at h3 ⊢; linarith

/-- Monotonicity of `pot` in its first argument: if `a ≤ a'`, then `pot a d ≤ pot a' d`, for the same `d`. No sign hypothesis on `a`, `a'` or `d` is needed; the first term `2 * r * d` of `pot` does not depend on its first argument. -/
theorem pot_mono {a a' d : ℝ} (h : a ≤ a') : pot a d ≤ pot a' d := by
  obtain ⟨e, h1, -, h3, h4⟩ := r_facts
  apply max_le_max le_rfl
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * r - 1 by linarith)
  linarith

/-- Nonnegativity of `pot`: if `0 ≤ d`, then `0 ≤ pot a d`, for every `a`. Only the second argument `d` needs a sign hypothesis; the first term `2 * r * d` of `pot` is then nonnegative. -/
theorem pot_nonneg {a d : ℝ} (hd : 0 ≤ d) : 0 ≤ pot a d := by
  obtain ⟨e, h1, -, h3, h4⟩ := r_facts
  exact le_max_of_le_left (mul_nonneg (by linarith) hd)

/-- **[Baligacs2026Randomization] Lemma 11**: the potential `C - a - g(a, d)` does not grow in
expectation.  `p` is the probability to go ahead over the edge of weight `b`. -/
theorem drift {a b d p C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h1 : b ≤ a / 2 + (a + d) → p = 1) (h2 : a / 2 + (a + d) < b → p * (b - (a + d)) = a / 2) :
    p * (C + b - (a + b) - pot (a + b) d) + (1 - p) * (C + a + d - d - pot d (a + b)) ≤
      C - a - pot a d := by
  rcases le_or_gt b (a / 2 + (a + d)) with h | h
  · rw [h1 h]
    have := pot_mono (d := d) (show a ≤ a + b by linarith)
    linarith
  · obtain ⟨u, rfl⟩ : ∃ u, b = u + (a + d) := ⟨b - (a + d), by ring⟩
    have hu : 0 < u := by linarith
    have hpu : a = 2 * p * u := by
      have := h2 h
      rw [add_sub_cancel_right] at this; linarith
    obtain ⟨e, r1, r2, r3, r4⟩ := r_facts
    have g1 : ((4 * r - 1) * (a + (u + (a + d))) + d) / 2 ≤ pot (a + (u + (a + d))) d :=
      le_max_right _ _
    have g2 : 2 * r * (a + (u + (a + d))) ≤ pot d (a + (u + (a + d))) := le_max_left _ _
    have g3 : pot a d ≤ 2 * r * d + (4 * r - 1) * a / 2 := by
      apply max_le
      · have := mul_nonneg (show 0 ≤ 4 * r - 1 by linarith) ha; linarith
      · have := mul_nonneg (show 0 ≤ 4 * r - 1 by linarith) hd; linarith
    have m1 := mul_le_mul_of_nonneg_left g1 hp0
    have m2 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ 1 - p by linarith)
    have key : 0 ≤ u * (e - 2 * p) ^ 2 := mul_nonneg hu.le (sq_nonneg _)
    have key2 : u * (e - 2 * p) ^ 2 = u * (7 / 2 - 2 * e) - 4 * e * p * u + 4 * p ^ 2 * u := by
      rw [← r2]; ring
    rw [key2] at key
    generalize pot (a + (u + (a + d))) d = G1 at *
    generalize pot d (a + (u + (a + d))) = G2 at *
    generalize pot a d = G3 at *
    rw [r1] at m1 m2 g3
    subst hpu
    nlinarith

/-- **[Baligacs2026Randomization] Lemma 10, Case 1**: the way home from the last node. -/
theorem last_bound {a d C : ℝ} :
    (a ≤ d → C + a ≤ (1 + r) * (a + d) + (C - a - pot a d)) ∧
    (d ≤ a → C + d ≤ (1 + r) * (a + d) + (C - a - pot a d)) := by
  obtain ⟨e, r1, -, r3, r4⟩ := r_facts
  constructor <;> intro h
  · have : pot a d ≤ 2 * r * d := by
      apply max_le le_rfl
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * r - 1 by linarith)
      linarith
    nlinarith [mul_nonneg (show 0 ≤ 1 - r by linarith) (sub_nonneg.2 h)]
  · have : pot a d ≤ r * (a + d) := by
      apply max_le
      · nlinarith [mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.2 h)]
      · nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - r by linarith) (sub_nonneg.2 h)]
    linarith

/-- **[Baligacs2026Randomization] Lemma 10, Case 2**: the decision in front of the heavy edge.
`l` is the weight of the edges not yet seen. -/
theorem heavy_bound {a b d l p C : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hl : 0 ≤ l) (hp0 : 0 ≤ p)
    (h1 : b ≤ a / 2 + (a + d) → p = 1) (h2 : a / 2 + (a + d) < b → p * (b - (a + d)) = a / 2) :
    p * (C + b + l + d) + (1 - p) * (C + a + 2 * (l + d)) ≤
      (1 + r) * (2 * (a + d + l)) + (C - a - pot a d) := by
  obtain ⟨e, r1, -, r3, r4⟩ := r_facts
  have hpb : p * (b - (a + d)) ≤ a / 2 := by
    rcases le_or_gt b (a / 2 + (a + d)) with h | h
    · rw [h1 h]; linarith
    · exact (h2 h).le
  have hg : a / 2 + pot a d ≤ 2 * r * (a + d) := by
    have : pot a d ≤ 2 * r * (a + d) - a / 2 := by
      apply max_le
      · nlinarith [mul_nonneg (show 0 ≤ 4 * r - 1 by linarith) ha]
      · nlinarith [mul_nonneg (show 0 ≤ 4 * r - 1 by linarith) hd]
    linarith
  nlinarith [mul_nonneg hp0 hl, mul_nonneg (show 0 ≤ r by linarith) hl]

/-! ## The algorithm -/

/-- The probability to go ahead at a newly visited node, before it is cut to `[0, 1]`: with
`a = behind toStart`, `a + d = behind toNew` and `b` the weight of the edge ahead, `1` if
`b ≤ 3a/2 + d` and `a/(2(b - a - d))` otherwise; at the last node `0` if `a ≤ d` and `1` if not. -/
noncomputable def praw (v : View) : ℝ :=
  if chain v v.cur v.prev (toNew v) = v.cur then
    if 2 * behind v (toStart v) ≤ behind v (toNew v) then 0 else 1
  else if v.wt v.cur (other v v.cur v.prev) ≤ behind v (toStart v) / 2 + behind v (toNew v) then 1
  else behind v (toStart v) / (2 * (v.wt v.cur (other v v.cur v.prev) - behind v (toNew v)))

/-- **The probability to go ahead** at a newly visited node ([Baligacs2026Randomization]
Definition 6, p. 6, `α = 1/2`).  The cut to `[0, 1]` changes nothing on the views of a cycle. -/
noncomputable def pdir (v : View) : ℝ := max 0 (min 1 (praw v))

/-- **RandHeavyTest for `α = 1/2`, one edge at a time**: start with the lighter edge; at a newly
visited node go ahead with probability `pdir` and turn back otherwise; at the other nodes keep the
direction of travel. -/
noncomputable def rHeavy : RAlgorithm where
  next v :=
    if v.walk.length ≤ 1 then [(1, v.lighter)]
    else if v.cur ∈ v.walk.dropLast then [(1, some (other v v.cur v.prev))]
    else [(pdir v, some (other v v.cur v.prev)), (1 - pdir v, some v.prev)]
  nonneg v x hx := by
    have h0 : 0 ≤ pdir v := le_max_left _ _
    have h1 : pdir v ≤ 1 := max_le zero_le_one (min_le_left _ _)
    split_ifs at hx
    · rw [List.mem_singleton] at hx; subst hx; exact zero_le_one
    · rw [List.mem_singleton] at hx; subst hx; exact zero_le_one
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h0
      · exact sub_nonneg.2 h1
  sum_one v := by split_ifs <;> simp

section Ring

open Fin.NatCast Fin.CommRing

variable {m : ℕ} {w : Sym2 (Fin (m + 3)) → ℝ} {s c : Fin (m + 3)} {label : Fin (m + 3) → ℕ}
  {hinj : Function.Injective label} {hw : ∀ e, 0 ≤ w e}

/-! ## One decision -/

section Facts

set_option linter.unusedSectionVars false

variable {q t : ℕ} {h : List (Fin (m + 3))} (H : St s c q t h)

include H

/-- The probability at the last node. -/
theorem pdir_last (hq : t = q + 2) : pdir ((cyc label hinj w hw s).view h) =
    if 2 * S w s c (q + 1) ≤ S w s c (m + 3) then 0 else 1 := by
  have h2 := H.le
  have h1 : praw ((cyc label hinj w hw s).view h) =
      if 2 * S w s c (q + 1) ≤ S w s c (m + 3) then 0 else 1 := by
    unfold praw
    rw [ite_eq_left, H.toStart, H.toNew, H.behind_start, H.behind_new,
      show t - 1 = q + 1 by omega, add_sub_cancel]
    · rw [H.toNew, H.chain _ le_rfl, H.cur, bpos' s c (by omega) (by omega)]
      congr 2; omega
  unfold pdir
  rw [h1]
  split_ifs <;> simp

/-- The probability at the other nodes. -/
theorem pdir_mid (hq : q + 2 < t) {a D : ℝ} (ha : a = S w s c (q + 1))
    (hD : D = S w s c (q + 1) + (S w s c (m + 3) - S w s c (t - 1))) :
    0 ≤ pdir ((cyc label hinj w hw s).view h) ∧ pdir ((cyc label hinj w hw s).view h) ≤ 1 ∧
    (f w s c (q + 1) ≤ a / 2 + D → pdir ((cyc label hinj w hw s).view h) = 1) ∧
    (a / 2 + D < f w s c (q + 1) →
      pdir ((cyc label hinj w hw s).view h) * (f w s c (q + 1) - D) = a / 2) := by
  have h2 := H.le
  have ha0 : 0 ≤ a := by
    have := S_mono w s c hw (Nat.zero_le (q + 1)); rw [S_zero] at this; rw [ha]; exact this
  have h1 : praw ((cyc label hinj w hw s).view h) =
      if f w s c (q + 1) ≤ a / 2 + D then 1 else a / (2 * (f w s c (q + 1) - D)) := by
    unfold praw
    rw [ite_eq_right, H.toStart, H.toNew, H.behind_start, H.behind_new, H.ahead, H.cur,
      wt_view w label hinj hw H.hc h _ H.mem_cur, ← hD, ← ha]
    · rw [H.toNew, H.chain _ le_rfl, H.cur, bpos' s c (by omega) (by omega)]
      intro h3
      have := pos_inj' H.hc (by omega) (by omega) (by omega) (hinj h3)
      omega
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _), fun h3 => ?_, fun h3 => ?_⟩
  · unfold pdir; rw [h1, ite_eq_left h3]; simp
  · have hu : 0 < f w s c (q + 1) - D := by linarith
    have h4 : a / (2 * (f w s c (q + 1) - D)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h5 : 0 ≤ a / (2 * (f w s c (q + 1) - D)) := div_nonneg ha0 (by linarith)
    unfold pdir
    rw [h1, ite_eq_right (not_le.2 h3), min_eq_right h4, max_eq_right h5]
    field_simp

/-- **One decision at a new node.** -/
theorem ends_at {p V₁ V₂ : ℝ} (hp : p = pdir ((cyc label hinj w hw s).view h))
    (H₁ : p ≠ 0 → Ends rHeavy (cyc label hinj w hw s) (h ++ way s c (q + 1) 1) V₁)
    (H₂ : 1 - p ≠ 0 → Ends rHeavy (cyc label hinj w hw s)
      (h ++ way s (-c) (m + 3 - (q + 1)) 1) V₂) :
    Ends rHeavy (cyc label hinj w hw s) h (p * V₁ + (1 - p) * V₂) := by
  have h1 := H.lt
  have h2 := H.le
  have hnD : ¬ Done (cyc label hinj w hw s) h := by
    rintro ⟨h3, -⟩
    have h3 : h.getLastD s = s := h3
    rw [H.last] at h3
    exact pos_ne_start H.hc (by omega) (by omega) h3
  have hn : rHeavy.next ((cyc label hinj w hw s).view h) =
      [(p, some (label (pos s c (q + 1 + 1)))),
        (1 - p, some (label (pos s (-c) (m + 3 - (q + 1) + 1))))] := by
    simp only [rHeavy]
    rw [ite_eq_right H.long, ite_eq_right H.new, H.ahead, H.prev, ← hp,
      bpos s c (by omega) (by omega)]
    rfl
  have m1 : move (cyc label hinj w hw s) (some (label (pos s c (q + 1 + 1)))) h =
      h ++ way s c (q + 1) 1 := by
    rw [way_one]
    refine move_some (I := cyc label hinj w hw s) hnD ?_
    show (cycleGraph (m + 3)).Adj (h.getLastD s) _
    rw [H.last]; exact adj_pos H.hc (q + 1)
  have m2 : move (cyc label hinj w hw s) (some (label (pos s (-c) (m + 3 - (q + 1) + 1)))) h =
      h ++ way s (-c) (m + 3 - (q + 1)) 1 := by
    rw [way_one]
    refine move_some (I := cyc label hinj w hw s) hnD ?_
    show (cycleGraph (m + 3)).Adj (h.getLastD s) _
    rw [H.last_neg]; exact adj_pos (neg_dir H.hc) _
  exact Ends.branch hn (fun hh => by rw [m1]; exact H₁ hh) (fun hh => by rw [m2]; exact H₂ hh)

end Facts

/-- **The way through visited nodes**: the agent keeps its direction. -/
theorem ends_way {i J : ℕ} {h : List (Fin (m + 3))} {d : Fin (m + 3)} {V : ℝ}
    (hd : d = 1 ∨ d = -1) (hh : ∃ l, h = s :: l) (hl : h.getLastD s = pos s d i)
    (hold : ∀ x, 1 ≤ x → x < J + 1 → pos s d (i + x) ∈ h)
    (hnd : ∀ x < J + 1, pos s d (i + x) ≠ s ∨ ∃ v, v ∉ h)
    (HE : Ends rHeavy (cyc label hinj w hw s) (h ++ way s d i (J + 1)) V) :
    Ends rHeavy (cyc label hinj w hw s) (h ++ way s d i 1) V := by
  have key : ∀ y ≤ J, Ends rHeavy (cyc label hinj w hw s) (h ++ way s d i (J - y + 1)) V := by
    intro y
    induction y with
    | zero => intro _; exact HE
    | succ y ih =>
      intro hy
      obtain ⟨x, hx⟩ : ∃ x, x = J - (y + 1) := ⟨_, rfl⟩
      have h1 := ih (by omega)
      rw [← hx]
      rw [show J - y + 1 = x + 1 + 1 by omega] at h1
      have hmem : pos s d (i + x + 1) ∈ h := hold (x + 1) (by omega) (by omega)
      obtain ⟨v1, v2, v3⟩ := way_view (w := w) (hw := hw) (hinj := hinj) hd hh hl hmem
      have hnD := way_not_done (w := w) (hw := hw) (hinj := hinj) hl hold hnd (x + 1) (by omega)
      have hn : rHeavy.next ((cyc label hinj w hw s).view (h ++ way s d i (x + 1))) =
          [(1, some (label (pos s d (i + x + 2))))] := by
        simp only [rHeavy]
        rw [ite_eq_right v1, ite_eq_left v2, v3]
      refine Ends.step hn ?_
      have hm : move (cyc label hinj w hw s) (some (label (pos s d (i + x + 2))))
          (h ++ way s d i (x + 1)) = h ++ way s d i (x + 1 + 1) := by
        rw [way_succ d i (x + 1), ← List.append_assoc]
        refine move_some (I := cyc label hinj w hw s) hnD ?_
        show (cycleGraph (m + 3)).Adj ((h ++ way s d i (x + 1)).getLastD s) _
        rw [way_last hl]
        exact adj_pos hd (i + (x + 1))
      rw [hm]; exact h1
  have := key J le_rfl
  rwa [Nat.sub_self] at this

section Moves

variable {q t : ℕ} {h : List (Fin (m + 3))} (H : St s c q t h)

include H

/-- Turning back at a node before the last one. -/
theorem ends_back (hq : q + 2 < t) {V : ℝ} (HE : Ends rHeavy (cyc label hinj w hw s)
      (h ++ way s (-c) (m + 3 - (q + 1)) (q + 1 + (m + 3 - t) + 1)) V) :
    Ends rHeavy (cyc label hinj w hw s) (h ++ way s (-c) (m + 3 - (q + 1)) 1) V := by
  have hle := H.le
  exact ends_way (neg_dir H.hc) H.head H.last_neg (fun x _ hx => H.old x (by omega))
    (fun x _ => Or.inr ⟨pos s c (t - 1), by rw [H.vis _ (by omega)]; omega⟩) HE

/-- At the last node, every vertex has been seen: if `H : St s c q t h` and `t = q + 2`, then every `v : Fin (m + 3)` lies in `h`. In the state `H`, `h` contains the positions `0, …, q + 1` and `t, …, m + 3`, and `t = q + 2` leaves no position between them. -/
theorem all_seen (hq : t = q + 2) (v : Fin (m + 3)) : v ∈ h := by
  obtain ⟨j, hj, rfl⟩ := exists_pos (s := s) H.hc v
  rw [H.vis j hj.le]; omega

/-- From the last node home, going ahead. -/
theorem home_ahead (hq : t = q + 2) : Ends rHeavy (cyc label hinj w hw s)
    (h ++ way s c (q + 1) 1) (walkWeight w h + (S w s c (m + 3) - S w s c (q + 1))) := by
  have hle := H.le
  have hlast := H.last
  obtain ⟨l, hhl⟩ := H.head
  have hw' := ww_way (w := w) l (by rw [← hhl]; exact hlast) (m + 1 - q + 1)
  rw [← hhl, sum_shift, show q + 1 + (m + 1 - q + 1) = m + 3 by omega] at hw'
  refine ends_way (J := m + 1 - q) H.hc H.head hlast (fun x _ _ => all_seen H hq _)
    (fun x hx => Or.inl (pos_ne_start H.hc (by omega) (by omega))) ?_
  rw [← hw']
  refine Ends.done (I := cyc label hinj w hw s) ⟨?_, fun v => List.mem_append_left _ (all_seen H hq v)⟩
  show (h ++ way s c (q + 1) (m + 1 - q + 1)).getLastD s = s
  rw [way_last hlast, show q + 1 + (m + 1 - q + 1) = m + 3 by omega, tour_done_last]

/-- From the last node home, turning back. -/
theorem home_back (hq : t = q + 2) : Ends rHeavy (cyc label hinj w hw s)
    (h ++ way s (-c) (m + 3 - (q + 1)) 1) (walkWeight w h + S w s c (q + 1)) := by
  have hle := H.le
  have hlast := H.last_neg
  obtain ⟨l, hhl⟩ := H.head
  have hw' := ww_way (w := w) l (by rw [← hhl]; exact hlast) (q + 1)
  have hb := back_sum w s c (show q + 1 ≤ m + 3 by omega) 0
  rw [S_zero, add_zero, add_zero] at hb
  rw [← hhl, hb] at hw'
  refine ends_way (J := q) (neg_dir H.hc) H.head hlast (fun x _ _ => all_seen H hq _)
    (fun x hx => Or.inl (by
      rw [bpos s c (by omega) (by omega)]
      exact pos_ne_start H.hc (by omega) (by omega))) ?_
  rw [← hw']
  refine Ends.done (I := cyc label hinj w hw s) ⟨?_, fun v => List.mem_append_left _ (all_seen H hq v)⟩
  show (h ++ way s (-c) (m + 3 - (q + 1)) (q + 1)).getLastD s = s
  rw [way_last hlast, bpos s c (by omega) le_rfl, Nat.sub_self, pos_zero]

end Moves

/-! ## After the heavy edge has been seen -/

/-- **The heavy edge has been crossed**: the agent goes on round the cycle. -/
theorem ends_crossed {z : ℕ} (hz : S w s c (m + 3) < 2 * f w s c z) : ∀ (g q t : ℕ)
    (h : List (Fin (m + 3))), t = q + 2 + g → St s c q t h → z < q + 1 →
    Ends rHeavy (cyc label hinj w hw s) h
      (walkWeight w h + (S w s c (m + 3) - S w s c (q + 1))) := by
  intro g
  induction g with
  | zero =>
    intro q t h ht H hzq
    have h1 := f_le_S (s := s) (c := c) hw hzq
    have hp : (1 : ℝ) = pdir ((cyc label hinj w hw s).view h) := by
      rw [pdir_last H ht, ite_eq_right (by linarith)]
    have := ends_at H hp (V₂ := 0) (fun _ => home_ahead H ht) (fun h => absurd (sub_self _) h)
    simpa using this
  | succ g ih =>
    intro q t h ht H hzq
    have hle := H.le
    obtain ⟨H1, hw1⟩ := H.step_ahead (w := w) (by omega)
    have h1 := f_le_S (s := s) (c := c) hw hzq
    have h2 := S_succ w s c (q + 1)
    have h3 := S_mono w s c hw (show q + 1 + 1 ≤ m + 3 by omega)
    have h4 := S_mono w s c hw (show t - 1 ≤ m + 3 by omega)
    have h5 := S_mono w s c hw (Nat.zero_le (q + 1))
    rw [S_zero] at h5
    have hp : (1 : ℝ) = pdir ((cyc label hinj w hw s).view h) :=
      ((pdir_mid H (by omega) rfl rfl).2.2.1 (by linarith)).symm
    have h6 := ih (q + 1) t _ (by omega) H1 (by omega)
    rw [hw1] at h6
    have := ends_at H hp (V₂ := 0) (fun _ => h6) (fun h => absurd (sub_self _) h)
    rw [one_mul, sub_self, zero_mul, add_zero, h2] at this
    convert this using 1; ring

/-- **The heavy edge is the boundary edge behind the agent**: the agent goes on up to that edge and
then returns. -/
theorem ends_behind : ∀ (g q t : ℕ) (h : List (Fin (m + 3))), t = q + 2 + g → St s c q t h →
    S w s c (m + 3) < 2 * f w s c (t - 1) →
    Ends rHeavy (cyc label hinj w hw s) h
      (walkWeight w h + (2 * S w s c (t - 1) - S w s c (q + 1))) := by
  intro g
  induction g with
  | zero =>
    intro q t h ht H hz
    have hle := H.le
    have e : t - 1 = q + 1 := by omega
    rw [e] at hz ⊢
    have h2 := S_succ w s c (q + 1)
    have h3 := S_mono w s c hw (show q + 1 + 1 ≤ m + 3 by omega)
    have hp : (0 : ℝ) = pdir ((cyc label hinj w hw s).view h) := by
      rw [pdir_last H ht, ite_eq_left (by linarith)]
    have := ends_at H hp (V₁ := 0) (fun h => absurd rfl h) (fun _ => home_back H ht)
    rw [zero_mul, sub_zero, one_mul, zero_add] at this
    convert this using 1; ring
  | succ g ih =>
    intro q t h ht H hz
    have hle := H.le
    obtain ⟨H1, hw1⟩ := H.step_ahead (w := w) (by omega)
    have h2 := S_succ w s c (q + 1)
    have h3 := S_mono w s c hw (show q + 1 + 1 ≤ t - 1 by omega)
    have h4 := S_mono w s c hw (show t - 1 + 1 ≤ m + 3 by omega)
    rw [S_succ] at h4
    have h5 := S_mono w s c hw (Nat.zero_le (q + 1))
    rw [S_zero] at h5
    have hp : (1 : ℝ) = pdir ((cyc label hinj w hw s).view h) :=
      ((pdir_mid H (by omega) rfl rfl).2.2.1 (by linarith)).symm
    have h6 := ih (q + 1) t _ (by omega) H1 hz
    rw [hw1] at h6
    have := ends_at H hp (V₂ := 0) (fun _ => h6) (fun h => absurd (sub_self _) h)
    rw [one_mul, sub_self, zero_mul, add_zero, h2] at this
    convert this using 1; ring

/-! ## The induction -/

/-- The lower bound `O` on the optimum, with the heavy edge, if there is one, still ahead: at the
current node or not yet seen. -/
def Open (w : Sym2 (Fin (m + 3)) → ℝ) (s c : Fin (m + 3)) (q t : ℕ) (O : ℝ) : Prop :=
  (O = S w s c (m + 3) ∧ ∀ z < m + 3, 2 * f w s c z ≤ S w s c (m + 3)) ∨
  ∃ z, S w s c (m + 3) < 2 * f w s c z ∧ O = 2 * (S w s c (m + 3) - f w s c z) ∧
    q + 1 ≤ z ∧ z < t - 1

/-- **[Baligacs2026Randomization] Section 3**: from every newly visited node, before the heavy edge
has been left, the expected cost is at most `(1 + r)·O` plus the potential. -/
theorem ends_open {O : ℝ} : ∀ (g : ℕ) (c : Fin (m + 3)) (q t : ℕ) (h : List (Fin (m + 3))),
    t = q + 2 + g → St s c q t h → Open w s c q t O →
    ∃ V, Ends rHeavy (cyc label hinj w hw s) h V ∧
      V ≤ (1 + r) * O + (walkWeight w h - S w s c (q + 1) -
        pot (S w s c (q + 1)) (S w s c (m + 3) - S w s c (t - 1))) := by
  intro g
  induction g with
  | zero =>
    intro c q t h ht H hO
    have hle := H.le
    have e : t - 1 = q + 1 := by omega
    rcases hO with ⟨rfl, -⟩ | ⟨z, -, -, h1, h2⟩
    · rw [e]
      obtain ⟨b1, b2⟩ := last_bound (a := S w s c (q + 1))
        (d := S w s c (m + 3) - S w s c (q + 1)) (C := walkWeight w h)
      rw [add_sub_cancel] at b1 b2
      by_cases hT : 2 * S w s c (q + 1) ≤ S w s c (m + 3)
      · have hp : (0 : ℝ) = pdir ((cyc label hinj w hw s).view h) := by
          rw [pdir_last H ht, ite_eq_left hT]
        have := ends_at H hp (V₁ := 0) (fun h => absurd rfl h) (fun _ => home_back H ht)
        rw [zero_mul, sub_zero, one_mul, zero_add] at this
        exact ⟨_, this, b1 (by linarith)⟩
      · have hp : (1 : ℝ) = pdir ((cyc label hinj w hw s).view h) := by
          rw [pdir_last H ht, ite_eq_right hT]
        have := ends_at H hp (V₂ := 0) (fun _ => home_ahead H ht)
          (fun h => absurd (sub_self _) h)
        rw [one_mul, sub_self, zero_mul, add_zero] at this
        exact ⟨_, this, b2 (by linarith)⟩
    · omega
  | succ g ih =>
    intro c q t h ht H hO
    have hle := H.le
    obtain ⟨H1, hw1⟩ := H.step_ahead (w := w) (by omega)
    obtain ⟨H2, hw2⟩ := H.step_back (w := w) (by omega)
    have hS2 := S_succ w s c (q + 1)
    have h3 := S_mono w s c hw (show q + 1 + 1 ≤ t - 1 by omega)
    have h4 := S_mono w s c hw (show t - 1 ≤ m + 3 by omega)
    have h5 := S_mono w s c hw (Nat.zero_le (q + 1))
    rw [S_zero] at h5
    have hb0 : 0 ≤ f w s c (q + 1) := hw _
    have e1 : S w s (-c) (m + 3 - t + 1) = S w s c (m + 3) - S w s c (t - 1) := by
      rw [S_neg w s c (by omega), show m + 3 - (m + 3 - t + 1) = t - 1 by omega]
    have e2 : S w s (-c) (m + 2 - q - 1) = S w s c (m + 3) - S w s c (q + 1 + 1) := by
      rw [S_neg w s c (by omega), show m + 3 - (m + 2 - q - 1) = q + 1 + 1 by omega]
    obtain ⟨p, hp⟩ : ∃ p, p = pdir ((cyc label hinj w hw s).view h) := ⟨_, rfl⟩
    obtain ⟨p0, p1, p2, p3⟩ := pdir_mid (w := w) (hw := hw) (hinj := hinj) H (by omega) rfl rfl
    rw [← hp] at p0 p1 p2 p3
    by_cases hstop : ∃ z, S w s c (m + 3) < 2 * f w s c z ∧
        O = 2 * (S w s c (m + 3) - f w s c z) ∧ z = q + 1
    · -- the heavy edge is ahead
      obtain ⟨z, hz, rfl, rfl⟩ := hstop
      have E1 := ends_crossed (hinj := hinj) (hw := hw) hz g (q + 1) t _ (by omega) H1 (by omega)
      have fe : f w s (-c) (m + 2 - q - 1) = f w s c (q + 1) := by
        rw [f_neg w s c (by omega), show m + 2 - (m + 2 - q - 1) = q + 1 by omega]
      have E2 := ends_back H (by omega) (ends_behind (hinj := hinj) (hw := hw) g (m + 3 - t)
        (m + 2 - q) _ (by omega) H2 (by rw [fe, S_total]; exact hz))
      refine ⟨_, ends_at H hp (fun _ => E1) (fun _ => E2), ?_⟩
      rw [hw1, hw2, e1, e2, hS2]
      have := heavy_bound (l := S w s c (t - 1) - S w s c (q + 1 + 1)) (C := walkWeight w h)
        h5 (sub_nonneg.2 h4) (sub_nonneg.2 h3) p0 p2 p3
      rw [hS2] at this
      convert this using 1 <;> ring
    · -- the heavy edge, if any, has not been seen
      have O1 : Open w s c (q + 1) t O := by
        rcases hO with hO | ⟨z, a1, a2, a3, a4⟩
        · exact Or.inl hO
        · have : z ≠ q + 1 := fun h => hstop ⟨z, a1, a2, h⟩
          exact Or.inr ⟨z, a1, a2, by omega, a4⟩
      have O2 : Open w s (-c) (m + 3 - t) (m + 2 - q) O := by
        unfold Open
        rw [S_total]
        rcases hO with ⟨a1, a2⟩ | ⟨z, a1, a2, a3, a4⟩
        · refine Or.inl ⟨a1, fun z hz => ?_⟩
          rw [f_neg w s c hz]; exact a2 _ (by omega)
        · have : z ≠ q + 1 := fun h => hstop ⟨z, a1, a2, h⟩
          refine Or.inr ⟨m + 2 - z, ?_, ?_, by omega, by omega⟩ <;>
            rw [f_neg w s c (by omega), show m + 2 - (m + 2 - z) = z by omega]
          · exact a1
          · exact a2
      obtain ⟨V1, E1, B1⟩ := ih c (q + 1) t _ (by omega) H1 O1
      obtain ⟨V2, E2, B2⟩ := ih (-c) (m + 3 - t) (m + 2 - q) _ (by omega) H2 O2
      refine ⟨_, ends_at H hp (fun _ => E1) (fun _ => ends_back H (by omega) E2), ?_⟩
      rw [hw1, hS2] at B1
      rw [hw2, e1, e2, S_total, sub_sub_cancel, hS2] at B2
      have D := drift (C := walkWeight w h) h5 hb0 (sub_nonneg.2 h4) p0 p1 p2 p3
      have m1 := mul_le_mul_of_nonneg_left B1 p0
      have m2 := mul_le_mul_of_nonneg_left B2 (sub_nonneg.2 p1)
      rw [← add_sub_assoc (walkWeight w h + S w s c (q + 1))] at m2
      linarith

/-! ## The first step and the optimum -/

/-- The weights of two distinct edges do not exceed the total weight of the cycle: if every edge weight is nonnegative (`hw`), `z ≠ z'`, and `z < m + 3` and `z' < m + 3`, then `f w s c z + f w s c z' ≤ S w s c (m + 3)`, where `f w s c j` is the weight of the `j`-th edge in direction `c` and `S w s c (m + 3)` is the sum of all edge weights in that direction. -/
theorem two_edges (hw : ∀ e, 0 ≤ w e) {z z' : ℕ} (h : z ≠ z') (hz : z < m + 3) (hz' : z' < m + 3) :
    f w s c z + f w s c z' ≤ S w s c (m + 3) := by
  have key : ∀ x y, x < y → y < m + 3 → f w s c x + f w s c y ≤ S w s c (m + 3) := by
    intro x y hxy hy
    have h1 := f_le_S (s := s) (c := c) hw hxy
    have h2 := S_mono w s c hw (show y + 1 ≤ m + 3 from hy)
    rw [S_succ] at h2; linarith
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact key _ _ h hz'
  · have := key _ _ h hz; linarith

variable (w s label hinj hw)

/-- A lower bound on the optimum from two one-direction bounds: if `c = 1 ∨ c = -1`, `O ≤ S w s c (m + 3)`, and `O ≤ 2 * (S w s c (m + 3) - f w s c z)` for every `z < m + 3`, then `O ≤ opt (cyc label hinj w hw s)`. Here `S w s c (m + 3)` is the total edge weight in direction `c` and `f w s c z` is the weight of the `z`-th edge in that direction. -/
theorem le_opt {O : ℝ} (hc : c = 1 ∨ c = -1) (h1 : O ≤ S w s c (m + 3))
    (h2 : ∀ z < m + 3, O ≤ 2 * (S w s c (m + 3) - f w s c z)) :
    O ≤ opt (cyc label hinj w hw s) := by
  obtain ⟨P0, hP0⟩ := exists_tour (cyc label hinj w hw s)
  refine le_csInf ⟨_, P0, hP0, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨l, rfl, hl⟩ := tour_cons_form hP
  change O ≤ walkWeight w (s :: l)
  rcases tour_lower w hw hc l hl hP.2.2.1 hP.2.2.2 with h | ⟨z, hz, h⟩
  · exact h1.trans h
  · exact (h2 z hz).trans h

/-- The randomized algorithm terminates from the start with an expected cost bounded by the ratio times the optimum: there is a `V` with `Ends rHeavy (cyc label hinj w hw s) [s] V` and `V ≤ (1 + r) * opt (cyc label hinj w hw s)`. `Ends` gives the bounded-time completion and the expected weight `V` of the whole walk from the start walk `[s]`; `opt` is the optimum for the cycle `cyc label hinj w hw s`. -/
theorem rHeavy_ends : ∃ V, Ends rHeavy (cyc label hinj w hw s) [s] V ∧
    V ≤ (1 + r) * opt (cyc label hinj w hw s) := by
  obtain ⟨c, hc, hadj, hpick, hf⟩ := lighter_first w s label hinj hw
  obtain ⟨e, r1, -, r3, r4⟩ := r_facts
  have hr : 0 ≤ 1 + r := by linarith
  have H : St s c 0 (m + 3) [s, pos s c 1] := St.init hc
  have hn : rHeavy.next ((cyc label hinj w hw s).view [s]) = [(1, some (label (pos s c 1)))] := by
    simp only [rHeavy]
    rw [ite_eq_left (by simp [Instance.view])]
    rw [hpick]
  have hm : move (cyc label hinj w hw s) (some (label (pos s c 1))) [s] = [s, pos s c 1] :=
    move_some (I := cyc label hinj w hw s) (h := [s]) not_done_start hadj
  have first : ∀ V, Ends rHeavy (cyc label hinj w hw s) [s, pos s c 1] V →
      Ends rHeavy (cyc label hinj w hw s) [s] V :=
    fun V hV => Ends.step hn (by rw [hm]; exact hV)
  have h1 : S w s c (0 + 1) = f w s c 0 := by rw [S_succ, S_zero, zero_add]
  have h2 : walkWeight w [s, pos s c 1] = f w s c 0 := by simp [walkWeight, f, pos_zero]
  have h3 : S w s c (m + 3) = S w s c (m + 2) + f w s c (m + 2) := S_succ w s c (m + 2)
  have h4 : 0 ≤ f w s c (m + 2) := hw _
  have main : ∀ O, Open w s c 0 (m + 3) O → O ≤ opt (cyc label hinj w hw s) →
      ∃ V, Ends rHeavy (cyc label hinj w hw s) [s] V ∧
        V ≤ (1 + r) * opt (cyc label hinj w hw s) := by
    intro O hO hle
    obtain ⟨V, E, B⟩ := ends_open (hinj := hinj) (hw := hw) (m + 1) c 0 (m + 3) _ (by omega) H hO
    refine ⟨V, first V E, ?_⟩
    rw [h1, h2, show m + 3 - 1 = m + 2 from rfl, h3, add_sub_cancel_left] at B
    have := pot_nonneg (a := f w s c 0) h4
    have := mul_le_mul_of_nonneg_left hle hr
    linarith
  by_cases hh : ∃ z < m + 3, S w s c (m + 3) < 2 * f w s c z
  · obtain ⟨z, hzn, hz⟩ := hh
    have hopt : 2 * (S w s c (m + 3) - f w s c z) ≤ opt (cyc label hinj w hw s) := by
      refine le_opt w s label hinj hw hc (by linarith) fun z' hz' => ?_
      by_cases hzz : z = z'
      · rw [hzz]
      · have := two_edges (s := s) (c := c) hw hzz hzn hz'; linarith
    rcases (by omega : z = 0 ∨ (0 + 1 ≤ z ∧ z < m + 3 - 1) ∨ z = m + 2) with rfl | h | rfl
    · exfalso
      have := two_edges (s := s) (c := c) hw (show 0 ≠ m + 2 by omega) hzn (by omega)
      linarith
    · exact main _ (Or.inr ⟨z, hz, rfl, h.1, h.2⟩) hopt
    · refine ⟨_, first _ (ends_behind (hinj := hinj) (hw := hw) (m + 1) 0 (m + 3) _ (by omega) H
        hz), ?_⟩
      rw [h1, h2, show m + 3 - 1 = m + 2 from rfl]
      have h5 := opt_nonneg (cyc label hinj w hw s)
      have := mul_nonneg (show 0 ≤ r by linarith) h5
      linarith
  · push Not at hh
    exact main _ (Or.inl ⟨rfl, hh⟩)
      (le_opt w s label hinj hw hc le_rfl fun z hz => by linarith [hh z hz])

end Ring

/-! ## The row -/

/-- **RandHeavyTest explores every weighted cycle, with an expected cost of at most
`1 + (3 - √2)²/8` times the optimum** ([Baligacs2026Randomization] Theorem 2). -/
theorem rHeavy_competitive (I : Instance) (hI : IsCycle I) :
    RSolves rHeavy I ∧ expected rHeavy I ≤ (1 + r) * opt I := by
  obtain ⟨n, G, hconn, label, hinj, w, hw, s⟩ := I
  obtain ⟨hn, hG⟩ := hI
  simp only at hn hG
  subst hG
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨V, E, B⟩ := rHeavy_ends w s label hinj hw
  obtain ⟨h1, h2⟩ := Ends.solves (I := cyc label hinj w hw s) E
  exact ⟨h1, h2.trans B⟩

/-- **[Baligacs2026Randomization] Theorem 2**: a randomized agent explores every weighted cycle with
the ratio `1 + (3 - √2)²/8` against an adversary that fixes the cycle in advance. -/
theorem obligation_Baligacs2026Randomization_cycles_randomized_0 :
    Claims.online_exploration.obligation_Baligacs2026Randomization_cycles_randomized_0_at_model := by
  refine ⟨rHeavy, trivial, trivial, trivial, ?_, ⟨triangle, admitted_unitCycle 0⟩, ?_⟩
  · intro I
    show (if Admitted I then eratio rHeavy I else 0) ≤ 1 + r
    split_ifs with h
    · exact (div_le_iff₀ h.2).2 (rHeavy_competitive I h.1).2
    · obtain ⟨e, r1, -, r3, r4⟩ := r_facts
      linarith
  · intro I h
    exact (rHeavy_competitive I h.1).1

end MobilityMatters.Survey.OnlineExploration.Rows.CyclesRandomizedUpper
