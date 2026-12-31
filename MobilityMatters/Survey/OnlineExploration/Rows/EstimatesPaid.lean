module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesRule

@[expose] public section

/-!
# Online exploration, variant `estimates`: counting the cost already paid does not help a rule that follows shortest plans

Hub task #7416, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `3/2 < ϑ < 15/4` (`EstimatesMiddle.lean`).  This file
proves its bound, for every `ϑ > 1`, for rules that keep a plan and may count what they have already paid.
`EstimatesRule.lean` (#7402) covered only rules that make a new plan at every step.

## The class

`Keeps A`: as long as the exploration is not over, the robot's next node is the next node of a plan made at this or an
earlier step.  A plan is a cheapest completion (a walk from the robot's node through all unvisited nodes to `t`) at the
moment when it is made; a revealed weight counts as it is, an unrevealed one as `c` times its lower end, with
`c ∈ [1, min(ϑ, 2)]`, possibly another `c` for each plan.  **When and why the robot makes a new plan is left open.**

The explicit rule is `budget β c`: keep the plan as long as *cost already paid + value of the rest of the plan* is at most
`β` times `low`, a lower bound on the optimum (`low_le_opt`); otherwise take a cheapest completion as the new plan.
`keepRule fc T` is the same with any trigger `T`.

## The argument

The instance is the one of `EstimatesRule.lean`: a line with steps of length one and two, `t` joined to both ends.  There
every *whole* plan is forced, not only its first step: with the values known at step `j`, a completion from the robot's
node at any later step `k` follows the robot's walk to `t` or is dearer (`forced`; `old_strict` for `j < k`, `strict` of
`EstimatesRule.lean` for `j = k`).  So the old plan and the new plan are the same walk, and no trigger changes anything.
The robot pays `6M + b + 1 + ε`; the offline walk pays at most `2M (1 + 2ε) + b + 5 + ε`.

## Numerical test of the budget rule (not used in the proofs)

Worst ratio found for `budget β c` on complete graphs with `n` nodes: linear programs for the weights, over the plans, the
offline orders and the steps at which the trigger fires; ties go against the robot.  Each value was checked by a separate
simulation of the rule on the instance found.

| `ϑ`, `c` | `n = 5`, `β = 5/4, 3/2, 7/4` | `n = 6`, `β = 5/4, 3/2, 7/4` |
|---|---|---|
| `8/5`, `1` | 1.519, 1.577, 1.600 | 1.724, 1.600, 1.600 |
| `8/5`, `8/5` | 1.575, 1.575, 1.600 | 1.594, 1.594, 1.600 |
| `2`, `1` | 1.750, 1.833, 1.917 | 2.076, 2.109, 2.000 |
| `2`, `2` | 1.923, 1.923, 1.923 | 1.973, 1.973, 1.973 |

These are not upper limits: the search takes only robots that visit a new node at each step, asks for a cheapest plan at
the last steps, and tries only some pairs of witnesses when the trigger fires twice.  With `c = 1` the rule can be worse
than `min(ϑ, 2)`.

## Status

| source | Lean | status |
|---|---|---|
| (none) one instance against the whole class, ratio at least `min(θ, 2) - δ` | `exists_instance` | PROVED (hypotheses: `1 < θ`, `0 < δ`; for the rule: `Keeps A`) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9, for the class only | `keeps_bound` | PROVED (hypotheses: `Keeps A`, `1 < θ`) |
| (none) the same for the budget rule, for every real `β` | `budget_bound` | PROVED (hypotheses: `1 ≤ c K ≤ min(ϑ, 2)` for all `K`, `1 < θ`) |
| (none) its cases `c = 1` and `c = min(ϑ, 2)` | `budget_lower_bound`, `budget_upper_bound` | PROVED (hypothesis: `1 < θ`) |
| (none) the class contains the replanning rules and every rule with a trigger | `keeps_of_replans`, `keepRule_keeps` | PROVED (hypothesis of the second: factors in `[1, min(ϑ, 2)]`) |
| (none) `low` is a lower bound on the optimum | `low_le_opt` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all algorithms and all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `3/2 < ϑ < 15/4` |
| an algorithm with ratio below `min(ϑ, 2)` for some `ϑ` | none | NOT STATED: neither found nor excluded |

## What is not covered

* Rules whose plan is not a cheapest completion when it is made: for example a plan with the least worst-case ratio, a plan
  that goes back to the cheapest tour from `s`, or a plan chosen by the upper ends of the intervals of each edge.
* Factors above `2` when `ϑ > 2`, factors below `1`, and factors that differ from edge to edge in the same plan.
* Complete graphs: the graph of the instance is not complete.
* That the rules of the class explore every instance: `exists_instance` proves it for its own instance only.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesPaid

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesRule

/-! ## A plan made earlier is forced as well -/

section forced
variable {M b : ℕ} {κ ε c : ℝ}

/-- The rest of the robot's walk on the way out. -/
theorem left_out {k : ℕ} (hk : k ≤ M) : left M b ε k = 6 * M + b + 1 - 2 * k + ε := by
  unfold left; rw [ite_eq_left hk]; ring

/-- The rest of the robot's walk on the way back. -/
theorem left_back {k : ℕ} (hk : M < k) (hk2 : k ≤ 2 * M + 1) :
    left M b ε k = 6 * M + b + 2 - 2 * k := by
  unfold left; rw [ite_eq_right (by omega), ite_eq_left hk2]; ring

/-- The rest of the robot's walk from step `k`, valued at an earlier step `j`: no edge of it is revealed. -/
theorem val_rest_old {j k : ℕ} (hM : 1 ≤ M) (hjk : j < k) (hk : k ≤ 2 * M + 2) :
    stepSum (val M b κ ε j c) (rest M k) = c * κ * left M b ε k := by
  refine sum_rest (j₀ := k) (fun i hi hi2 => ?_) (2 * M + 2 - k) k le_rfl (by omega)
  unfold val
  rw [ite_eq_right (by rw [vis_p (by omega) (by omega), vis_p (by omega) (by omega)]; omega),
    (step_p hM hi2).2]
  ring

/-- Completions with the edge `2M+1, t`, on the way out, valued at an earlier step: counting. -/
theorem old_count (H : Good M b κ ε c) {j k : ℕ} (hjk : j < k) (hk : k ≤ M) {F : List ℕ}
    (hF : Walk M (p M k) F) (hcov : ∀ i, k < i → i ≤ 2 * M + 2 → p M i ∈ F)
    (hB : 1 ≤ stepSum (isB M) (p M k :: F)) :
    stepSum (val M b κ ε j c) (rest M k) < stepSum (val M b κ ε j c) (p M k :: F) := by
  obtain ⟨hM, hκ, hε, hε1, hb, hc, hcκ⟩ := id H
  have hc2 := H.c_le
  have hr := H.r_ge
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hrε : 0 ≤ c * κ * ε := mul_nonneg (by linarith) hε.le
  have hrε1 : c * κ * ε ≤ ε := by nlinarith
  have hcε : ε ≤ c * ε := by nlinarith
  have hA : 2 * (c * κ) ≤ c * κ * (2 * M + b) := by nlinarith
  have hA2 : c * κ * (2 * M + b) ≤ 2 * M + b := by nlinarith
  set U : Finset ℕ := ((Finset.Ioc k (2 * M + 2)).image (p M)).erase (2 * M + 1) with hU
  have pN : p M (M + 1) = 2 * M + 1 := by unfold p; split_ifs <;> omega
  have hUv : ∀ x, x ∈ U ↔ x ≤ 2 * M + 2 ∧ ¬ Vis M k x ∧ x ≠ 2 * M + 1 := by
    intro x
    simp only [hU, Finset.mem_erase, Finset.mem_image, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, i, hi, rfl⟩
      rw [vis_p (by omega) (by omega)]
      refine ⟨by unfold p; split_ifs <;> omega, by omega, h1⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hi, rfl⟩ := exists_p h1
      rw [vis_p hi (by omega)] at h2
      exact ⟨h3, i, by omega, rfl⟩
  have hcard : U.card = 2 * M + 1 - k := by
    rw [hU, Finset.card_erase_of_mem, Finset.card_image_of_injOn, Nat.card_Ioc]
    · omega
    · intro i hi i' hi' h
      rw [Finset.mem_coe, Finset.mem_Ioc] at hi hi'
      exact p_inj (by omega) (by omega) h
    · exact Finset.mem_image.2 ⟨M + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩, pN⟩
  have ht : 2 * M + 2 ∈ U := (hUv _).2 ⟨le_rfl, by unfold Vis; omega, by omega⟩
  have hvis : Vis M k (p M k) := (vis_p (by omega) (by omega)).2 le_rfl
  have hv : p M k ∉ U := fun h => ((hUv _).1 h).2.1 hvis
  have hvN : p M k ≠ 2 * M + 1 := by unfold p; split_ifs; omega
  have hsub : (F.toFinset ∩ U).erase (p M k) = U := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_inter, List.mem_toFinset]
    constructor
    · exact fun h => h.2.2
    · intro h
      obtain ⟨h1, h2, h3⟩ := (hUv x).1 h
      obtain ⟨i, hi, rfl⟩ := exists_p h1
      rw [vis_p hi (by omega)] at h2
      exact ⟨fun h2 => hv (h2 ▸ h), hcov i (by omega) hi, h⟩
  set π : ℕ → ℝ := fun x => if x = 2 * M + 1 then c - 1 - c * κ else if x ∈ U then c - 1 else 0 with hπ
  have πU : ∀ x, x ∈ U → π x = c - 1 := fun x h => by
    simp only [hπ]; rw [ite_eq_right ((hUv x).1 h).2.2, ite_eq_left h]
  have πO : ∀ x, x ≠ 2 * M + 1 → x ∉ U → π x = 0 := fun x h h' => by
    simp only [hπ]; rw [ite_eq_right h, ite_eq_right h']
  -- the three kinds of nodes
  have tri : ∀ x, x ≤ 2 * M + 2 →
      (x = 2 * M + 1 ∧ (if x ∈ U then c else 0) = 0 ∧ π x = c - 1 - c * κ ∧ ¬ Vis M j x) ∨
      (x ≠ 2 * M + 1 ∧ (if x ∈ U then c else 0) = c ∧ π x = c - 1 ∧ ¬ Vis M j x) ∨
      (x ≠ 2 * M + 1 ∧ (if x ∈ U then c else 0) = 0 ∧ π x = 0 ∧ Vis M k x) := by
    intro x hx
    by_cases h1 : x = 2 * M + 1
    · refine Or.inl ⟨h1, ite_eq_right fun h => ((hUv x).1 h).2.2 h1, ?_, by unfold Vis; omega⟩
      simp only [hπ]; exact ite_eq_left h1
    · by_cases h2 : Vis M k x
      · have h3 : x ∉ U := fun h => ((hUv x).1 h).2.1 h2
        exact Or.inr (Or.inr ⟨h1, ite_eq_right h3, πO x h1 h3, h2⟩)
      · have h3 : x ∈ U := (hUv x).2 ⟨hx, h2, h1⟩
        exact Or.inr (Or.inl ⟨h1, ite_eq_left h3, πU x h3, by unfold Vis at h2 ⊢; omega⟩)
  set d : ℕ → ℕ → ℝ := fun x y => val M b κ ε j c x y - c * (b + 3) * isB M x y with hd
  have h1 : ∀ x y, Edge M x y → (if y ∈ U then c else 0) + π x - π y ≤ d x y := by
    intro x y e
    have hx : x ≤ 2 * M + 2 := by unfold Edge at e; omega
    have hy : y ≤ 2 * M + 2 := by unfold Edge at e; omega
    simp only [hd]
    rcases weight_cases (b := b) (κ := κ) (ε := ε) hM e with h | h | h | h | ⟨h0, h⟩
    · obtain ⟨e0, -, h3, -, -, h6, h7⟩ := h
      have v1 : 1 + 2 * ε ≤ val M b κ ε j c x y := by
        unfold val; rw [h6, h7]; split_ifs <;> linarith
      have v2 : ¬ Vis M j x → ¬ Vis M j y → c * (1 + 2 * ε) ≤ val M b κ ε j c x y := fun X Y => by
        unfold val; rw [ite_eq_right (not_or.2 ⟨X, Y⟩), h6]
      rw [h3]
      rcases tri x hx with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
        rcases tri y hy with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
        rw [b2, a3, b3] <;> push_cast <;>
        first
          | (exfalso; omega)
          | linarith
          | linarith [v2 a4 b4]
    · obtain ⟨e0, -, h3, -, -, h6, h7⟩ := h
      have v1 : c * κ * (1 + ε) ≤ val M b κ ε j c x y := by
        unfold val; rw [h6, h7]; split_ifs <;> linarith
      rw [h3]
      rcases tri x hx with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
        rcases tri y hy with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
        rw [b2, a3, b3] <;> push_cast <;>
        first
          | (exfalso; omega)
          | linarith
    · obtain ⟨-, ⟨h3, -, -, e0⟩, -, -, h6, h7⟩ := h
      have v1 : 2 * (c * κ) ≤ val M b κ ε j c x y := by
        unfold val; rw [h6, h7]; split_ifs <;> linarith
      rw [h3]
      rcases tri x hx with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
        rcases tri y hy with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
        rw [b2, a3, b3] <;> push_cast <;>
        first
          | (exfalso; omega)
          | linarith
    · obtain ⟨-, ⟨h3, hxy⟩, -, -, h6, h7⟩ := h
      have v1 : c * κ * (2 * M + b) ≤ val M b κ ε j c x y := by
        unfold val; rw [h6, h7]; split_ifs <;> linarith
      rw [h3]
      rcases tri x hx with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
        rcases tri y hy with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
        rw [b2, a3, b3] <;> push_cast <;>
        first
          | (exfalso; omega)
          | linarith
    · obtain ⟨-, h3, -, -, h6, h7⟩ := h
      have v1 : c * (b + 4) ≤ val M b κ ε j c x y := by
        unfold val; rw [ite_eq_right (by unfold Vis; omega), h6]
      rw [h3]
      rcases tri x hx with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
        rcases tri y hy with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
        rw [b2, a3, b3] <;> push_cast <;>
        first
          | (exfalso; omega)
          | linarith
  have h2 := count U π d (by linarith) h1 F _ hF
  rw [hsub, hcard, πO _ hvN hv, πU _ ht, Nat.cast_sub (by omega)] at h2
  have h3 := sum_ge (R := Edge M) (f := fun x y => val M b κ ε j c x y - d x y) (g := isB M)
    (h := fun _ _ => 0) (r := c * (b + 3)) (s := 0) (fun x y _ => by simp only [hd]; linarith) _ hF.1
  have h4 : stepSum (val M b κ ε j c) (p M k :: F) =
      stepSum (fun x y => val M b κ ε j c x y - d x y) (p M k :: F) + stepSum d (p M k :: F) := by
    rw [← stepSum_add]; congr 1; funext x y; ring
  have h5 : (1 : ℝ) ≤ (stepSum (isB M) (p M k :: F) : ℕ) := by exact_mod_cast hB
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (by linarith : 0 ≤ c) (by linarith : (0:ℝ) ≤ b + 3))
  rw [val_rest_old hM hjk (by omega), left_out hk, h4]
  have h7 := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ c)
  have h8 := mul_le_mul_of_nonneg_right hr hk0
  have h9 := mul_le_mul_of_nonneg_left hε1 (by linarith : 0 ≤ c * κ)
  push_cast at h2
  nlinarith

/-- **A step of an old plan is forced**: from the robot's node after `k` steps, every completion with another first step
has a larger value than the robot's own, also with the values of an earlier step `j`. -/
theorem old_strict (H : Good M b κ ε c) {j k u : ℕ} (hjk : j < k) (hk : k ≤ 2 * M + 1) {F : List ℕ}
    (hF : Walk M (p M k) (u :: F)) (hcov : ∀ i, k < i → i ≤ 2 * M + 2 → p M i ∈ u :: F)
    (hu : u ≠ p M (k + 1)) :
    stepSum (val M b κ ε j c) (rest M k) < stepSum (val M b κ ε j c) (p M k :: u :: F) := by
  obtain ⟨hM, hκ, hε, hε1, hb, hc, hcκ⟩ := id H
  have hr := H.r_ge
  have hr0 : 0 < c * κ := by linarith
  have hrε1 : c * κ * ε ≤ ε := by nlinarith
  obtain ⟨e, hF'⟩ := walk_cons hF
  have hsum := sum_ge (fun x y => H.val_len (k := j) (x := x) (y := y)) _ hF.1
  have hnf0 : (0 : ℝ) < 1 + 2 * ε - c * κ := by linarith
  have he := edge_cases (b := b) hM e
  -- longer, or as long with an edge that changes sides
  have fin : ∀ L : ℝ, (L + 1 ≤ (stepSum (len M b) (p M k :: u :: F) : ℕ) ∨
      (L ≤ (stepSum (len M b) (p M k :: u :: F) : ℕ) ∧ 1 ≤ stepSum (nf M) (p M k :: u :: F))) →
      c * κ * (L + ε) < stepSum (val M b κ ε j c) (p M k :: u :: F) := by
    intro L h
    rcases h with h | ⟨h, h'⟩
    · have h1 := mul_le_mul_of_nonneg_left h hr0.le
      have h2 := mul_nonneg hnf0.le (Nat.cast_nonneg (α := ℝ) (stepSum (nf M) (p M k :: u :: F)))
      have h3 := mul_le_mul_of_nonneg_left hε1 hr0.le
      linarith
    · have h1 := mul_le_mul_of_nonneg_left h hr0.le
      have h2 := mul_le_mul_of_nonneg_left (by exact_mod_cast h' :
        (1 : ℝ) ≤ (stepSum (nf M) (p M k :: u :: F) : ℕ)) hnf0.le
      linarith
  rcases Nat.lt_or_ge M k with hkM | hkM
  · -- on the way back
    have pk : p M k + 2 * k = 4 * M + 3 := by unfold p; split_ifs <;> omega
    have pk1 : k ≤ 2 * M → p M (k + 1) + 2 = p M k := by intro h; unfold p; split_ifs <;> omega
    have pk2 : k = 2 * M + 1 → p M (k + 1) = 2 * M + 2 := by intro h; unfold p; split_ifs <;> omega
    have p1 : p M (2 * M + 1) = 1 := by unfold p; split_ifs <;> omega
    have key : 6 * M + b + 3 ≤ stepSum (len M b) (p M k :: u :: F) + 2 * k ∨
        (6 * M + b + 2 ≤ stepSum (len M b) (p M k :: u :: F) + 2 * k ∧
          1 ≤ stepSum (nf M) (p M k :: u :: F)) := by
      by_cases hB : stepSum (isB M) (p M k :: u :: F) = 0
      · have h1 := len_home (b := b) hM (u :: F) _ hF hB (by omega)
        by_cases hN : stepSum (nf M) (p M k :: u :: F) = 0
        · left
          simp only [stepSum] at hB hN h1 ⊢
          have h2 := len_home (b := b) hM F u hF' (by omega)
          have h3 := len_even (b := b) hM F u hF' (by omega) (by omega)
          omega
        · right; omega
      · left
        rcases Nat.lt_or_ge k (2 * M + 1) with h | h
        · have := len_round (b := b) hM (u :: F) (p M k) hF
            (List.mem_cons_of_mem _ (p1 ▸ hcov (2 * M + 1) (by omega) (by omega))) (by omega) (by omega)
          omega
        · have := (len_exit (b := b) hM (u :: F) _ hF (by omega)).1 (by omega)
          omega
    rw [val_rest_old hM hjk (by omega), left_back hkM hk]
    refine lt_of_le_of_lt ?_ (fin (6 * M + b + 2 - 2 * k) ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith) hr0.le
    · rcases key with h | ⟨h, h'⟩
      · left
        have : (6 * M + b + 3 : ℝ) ≤ (stepSum (len M b) (p M k :: u :: F) : ℕ) + 2 * k := by exact_mod_cast h
        linarith
      · right
        have : (6 * M + b + 2 : ℝ) ≤ (stepSum (len M b) (p M k :: u :: F) : ℕ) + 2 * k := by exact_mod_cast h
        exact ⟨by linarith, h'⟩
  · -- on the way out
    by_cases hB : stepSum (isB M) (p M k :: u :: F) = 0
    · have pk : p M k = 2 * k := by simp [p, hkM]
      have pk1 : k < M → p M (k + 1) = 2 * k + 2 := by intro h; unfold p; rw [ite_eq_left (by omega)]; ring
      have pN : p M (M + 1) = 2 * M + 1 := by unfold p; split_ifs <;> omega
      have pk2 : k = M → p M (k + 1) = 2 * M + 1 := by rintro rfl; exact pN
      have h1 := (len_far (b := b) hM (u :: F) _ hF hB
        (List.mem_cons_of_mem _ (pN ▸ hcov (M + 1) (by omega) (by omega)))).1 (by omega)
      have key : 6 * M + b + 2 ≤ stepSum (len M b) (p M k :: u :: F) + 2 * k ∨
          (6 * M + b + 1 ≤ stepSum (len M b) (p M k :: u :: F) + 2 * k ∧
            1 ≤ stepSum (nf M) (p M k :: u :: F)) := by
        by_cases hN : stepSum (nf M) (p M k :: u :: F) = 0
        · left
          simp only [stepSum] at hB hN h1 ⊢
          have h3 := len_even (b := b) hM F u hF' (by omega) (by omega)
          omega
        · right; omega
      rw [val_rest_old hM hjk (by omega), left_out hkM]
      refine fin (6 * M + b + 1 - 2 * k) ?_
      rcases key with h | ⟨h, h'⟩
      · left
        have : (6 * M + b + 2 : ℝ) ≤ (stepSum (len M b) (p M k :: u :: F) : ℕ) + 2 * k := by exact_mod_cast h
        linarith
      · right
        have : (6 * M + b + 1 : ℝ) ≤ (stepSum (len M b) (p M k :: u :: F) : ℕ) + 2 * k := by exact_mod_cast h
        exact ⟨by linarith, h'⟩
    · exact old_count H hjk hkM hF hcov (by omega)

/-- **The whole plan is forced**: with the values of step `j`, a completion from the robot's node after `k ≥ j` steps
either follows the robot's walk to `t`, or has a larger value. -/
theorem forced (H : Good M b κ ε c) {j : ℕ} : ∀ n k, k + n = 2 * M + 2 → j ≤ k → ∀ F : List ℕ,
    Walk M (p M k) F → (∀ i, k < i → i ≤ 2 * M + 2 → p M i ∈ F) →
      rest M k <+: p M k :: F ∨
        stepSum (val M b κ ε j c) (rest M k) < stepSum (val M b κ ε j c) (p M k :: F)
  | 0, k, hk, _, F, _, _ => by
    obtain rfl : k = 2 * M + 2 := by omega
    rw [rest_succ le_rfl, rest_end]
    exact Or.inl ⟨F, rfl⟩
  | n + 1, k, hk, hj, F, hF, hcov => by
    match F, hF, hcov with
    | [], hF, _ =>
      exfalso
      have := walk_nil hF
      unfold p at this
      split_ifs at this <;> omega
    | u :: F, hF, hcov =>
      by_cases hu : u = p M (k + 1)
      · subst hu
        have ih := forced H (j := j) n (k + 1) (by omega) (by omega) F (walk_cons hF).2 (fun i hi hi2 => by
          rcases List.mem_cons.1 (hcov i (by omega) hi2) with h | h
          · have := p_inj hi2 (by omega) h
            omega
          · exact h)
        rw [rest_succ (by omega : k ≤ 2 * M + 2)]
        rcases ih with h | h
        · exact Or.inl ((List.prefix_cons_inj _).2 h)
        · right
          rw [rest_succ (by omega : k + 1 ≤ 2 * M + 2)] at h ⊢
          simp only [stepSum] at h ⊢
          linarith
      · right
        rcases Nat.eq_or_lt_of_le hj with rfl | h
        · exact strict H (by omega) hF hcov hu
        · exact old_strict H h (by omega) hF hcov hu

end forced

/-! ## The class: rules that keep a plan and replan at any moment they like -/

/-- **A rule that keeps or renews its plan**: as long as the exploration is not over, the robot's next node is the next
node of a plan made at this or an earlier step `j`.  A plan is a completion of least value at the moment when it is made,
where every unrevealed weight counts as `c` times its lower end, for some `c ∈ [1, min(ϑ, 2)]`.  Nothing is asked about
when and why the robot makes a new plan: it may count what it has already paid. -/
def Keeps (A : Algorithm) : Prop :=
  ∀ (I : Instance) (k : ℕ), (∀ i ≤ k, ¬ Done I.known (run A I i)) →
    ∃ j ≤ k, ∃ c, 1 ≤ c ∧ c ≤ min I.known.vartheta 2 ∧ ∃ F, IsBest I.known (view I (run A I j)) c F ∧
      F[k - j + 1]? = some (A.next I.known (view I (run A I k)))

/-- A replanning rule makes a new plan at every step. -/
theorem keeps_of_replans {A : Algorithm} (hA : Replans A) : Keeps A := by
  intro I k hk
  obtain ⟨c, h1, h2, F, hF, h3⟩ := hA I k (hk k le_rfl)
  exact ⟨k, le_rfl, c, h1, h2, F, hF, by rw [Nat.sub_self]; exact h3⟩

section inst
variable {M b : ℕ} {κ ε θ : ℝ}

/-- **Every rule of the class follows the walk** over the even nodes, back over the odd ones, and to `t`. -/
theorem run_keeps (H : Fits M b κ ε θ) (hε1 : ε ≤ 1 / 2) (hb : κ * (6 * M + b + 4) ≤ 2 * M + b + 4)
    (hκ2 : min θ 2 * κ ≤ 1) {A : Algorithm} (hA : Keeps A) :
    ∀ k, k ≤ 2 * M + 2 → ∀ i ≤ k, run A (fam H) i = (List.range (i + 1)).map (pF M)
  | 0, _, i, hi => by
    obtain rfl : i = 0 := by omega
    simp only [run]
    rfl
  | k + 1, hk, i, hi => by
    have ih := run_keeps H hε1 hb hκ2 hA k (by omega)
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact ih i (by omega)
    obtain rfl : i = k + 1 := by omega
    have hnd : ∀ i ≤ k, ¬ Done (fam H).known (run A (fam H) i) := by
      intro i hi
      rw [ih i hi]
      rintro ⟨-, h⟩
      have := (mem_walk (by omega)).1 (h ⟨2 * M + 2, by show _ < 2 * M + 3; omega⟩)
      unfold Vis at this
      dsimp only at this
      omega
    obtain ⟨j, hj, c, hc1, hc2, F, ⟨hF, hmin⟩, hnext⟩ := hA (fam H) k hnd
    rw [fam_vartheta H] at hc2
    have G : Good M b κ ε c := ⟨H.hM, H.hκ, H.hε, hε1, hb, hc1,
      (mul_le_mul_of_nonneg_right hc2 (by linarith [H.hκ])).trans hκ2⟩
    have hval : ∀ x y : Fin (2 * M + 3),
        value (view (fam H) (run A (fam H) j)) c s(x, y) = val M b κ ε j c x y := by
      intro x y
      have hiff : (∃ z ∈ run A (fam H) j, z ∈ s(x, y)) ↔ Vis M j x ∨ Vis M j y := by
        rw [ih j hj, ← mem_walk (by omega), ← mem_walk (by omega)]
        constructor
        · rintro ⟨z, hz, h⟩
          rcases Sym2.mem_iff.1 h with rfl | rfl
          · exact Or.inl hz
          · exact Or.inr hz
        · rintro (h | h)
          · exact ⟨x, h, Sym2.mem_mk_left x y⟩
          · exact ⟨y, h, Sym2.mem_mk_right x y⟩
      unfold value view revealed val
      dsimp only
      by_cases h : Vis M j x ∨ Vis M j y
      · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; rfl
      · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]; rfl
    have hstep : A.next (fam H).known (view (fam H) (run A (fam H) k)) = pF M (k + 1) := by
      obtain ⟨h1, h2, h3, h4⟩ := hF
      have h1' : F.head? = some (pF M j) := by
        rw [h1]; show (run A (fam H) j).getLast? = _; rw [ih j hj, last_walk]
      match F, h1', h2, h3, h4, hnext, hmin with
      | [], h, _, _, _, _, _ => simp at h
      | x :: F, h, h2, h3, h4, hnext, hmin =>
        have hx : x = pF M j := by simpa using h
        subst hx
        have hw : Walk M (p M j) (F.map Fin.val) := walk_map h3 h2
        have hs := forced G (2 * M + 2 - j) j (by omega) le_rfl _ hw (fun i hi hi2 => by
          rcases h4 (pF M i) with h | h
          · exfalso
            have h' : pF M i ∈ run A (fam H) j := h
            rw [ih j hj, mem_walk (by omega)] at h'
            have := (vis_p hi2 (by omega)).1 h'
            omega
          · rcases List.mem_cons.1 h with h | h
            · have := p_inj hi2 (by omega) (congrArg Fin.val h)
              omega
            · exact List.mem_map_of_mem (f := Fin.val) h)
        have hr : Completes (fam H).known (view (fam H) (run A (fam H) j)).walk
            ((List.range' j (2 * M + 3 - j)).map (pF M)) := by
          show Completes _ (run A (fam H) j) _
          rw [ih j hj]; exact completes_rest H (by omega)
        have h5 := hmin _ hr
        rw [weight_map hval, weight_map hval, List.map_map] at h5
        rcases hs with ⟨T, hT⟩ | hs
        · have h6 := congrArg (fun l : List ℕ => l[k - j + 1]?) hT
          have h7 : (rest M j)[k - j + 1]? = some (p M (k + 1)) := by
            unfold rest
            rw [List.getElem?_map, List.getElem?_range' (by omega)]
            simp only [Option.map_some, Option.some.injEq]
            congr 1; omega
          have h8 : ((pF M j :: F).map Fin.val)[k - j + 1]? =
              some (A.next (fam H).known (view (fam H) (run A (fam H) k))).val := by
            rw [List.getElem?_map, hnext]; rfl
          have h9 : ((pF M j :: F).map Fin.val) = p M j :: F.map Fin.val := rfl
          rw [h9] at h8
          dsimp only at h6
          rw [List.getElem?_append_left (by simp only [rest, List.length_map, List.length_range']; omega),
            h7, h8] at h6
          exact Fin.ext (Option.some.inj h6).symm
        · exact absurd hs (not_lt.2 h5)
    have hlast : (run A (fam H) k).getLastD (fam H).known.s = pF M k := by
      rw [ih k le_rfl, List.getLastD_eq_getLast?, last_walk]; rfl
    simp only [run]
    rw [hstep, hlast, ite_eq_left (show (graph M).Adj (pF M k) (pF M (k + 1)) from p_edge (by omega)),
      ih k le_rfl, List.range_succ (n := k + 1), List.map_append, List.map_singleton]

/-- What a rule of the class travels on the instance. -/
theorem travelled_keeps (H : Fits M b κ ε θ) (hε1 : ε ≤ 1 / 2)
    (hb : κ * (6 * M + b + 4) ≤ 2 * M + b + 4) (hκ2 : min θ 2 * κ ≤ 1) {A : Algorithm} (hA : Keeps A) :
    Solves A (fam H) ∧ travelled A (fam H) = 6 * M + b + 1 + ε := by
  have hR := replan_replans (fun _ _ => 1) fun K _ => ⟨le_rfl, le_min (one_le_vartheta K) one_le_two⟩
  obtain ⟨⟨k₀, h₀⟩, h2⟩ := travelled_fam H hε1 hb hκ2 hR
  have hrun := run_keeps H hε1 hb hκ2 hA (2 * M + 2) le_rfl
  have hrun' := run_fam H hε1 hb hκ2 hR
  have hlate : ∀ i ≤ 2 * M + 1, ¬ Done (fam H).known ((List.range (i + 1)).map (pF M)) := by
    rintro i hi ⟨-, h⟩
    have := (mem_walk (by omega)).1 (h ⟨2 * M + 2, by show _ < 2 * M + 3; omega⟩)
    unfold Vis at this
    dsimp only at this
    omega
  have hdone : Done (fam H).known ((List.range (2 * M + 2 + 1)).map (pF M)) := by
    constructor
    · rw [List.getLastD_eq_getLast?, last_walk]
      apply Fin.ext
      show p M (2 * M + 2) = 2 * M + 2
      unfold p; split_ifs <;> omega
    · intro v
      have hv : v.1 < 2 * M + 3 := v.2
      exact (mem_walk le_rfl).2 (by unfold Vis; omega)
  have find : ∀ {B : Algorithm}, (∀ i ≤ 2 * M + 2, run B (fam H) i = (List.range (i + 1)).map (pF M)) →
      Solves B (fam H) ∧ travelled B (fam H) =
        walkWeight (fam H).w ((List.range (2 * M + 2 + 1)).map (pF M)) := by
    classical
    intro B hB
    have hs : ∃ k, Done (fam H).known (run B (fam H) k) := ⟨_, (hB _ le_rfl) ▸ hdone⟩
    have hfind : Nat.find hs = 2 * M + 2 := by
      refine (Nat.find_eq_iff hs).2 ⟨(hB _ le_rfl) ▸ hdone, fun k hk h => ?_⟩
      rw [hB k (by omega)] at h
      exact hlate k (by omega) h
    refine ⟨hs, ?_⟩
    unfold travelled
    rw [dite_eq_left hs, hfind, hB _ le_rfl]
  exact ⟨(find hrun).1, by rw [(find hrun).2, ← (find hrun').2, h2]⟩

end inst

/-! ## The result -/

/-- **One instance against the whole class.**  For every `θ > 1` and `δ > 0` there is an instance with `ϑ = θ` on which
every rule that keeps or renews its plan explores the graph with ratio at least `min(θ, 2) - δ`. -/
theorem exists_instance {θ δ : ℝ} (hθ : 1 < θ) (hδ : 0 < δ) :
    ∃ I : Instance, I.known.vartheta = θ ∧
      ∀ A, Keeps A → Solves A I ∧ min θ 2 - δ ≤ ratio A I := by
  set q := min θ 2 with hq
  have hq1 : 1 < q := lt_min hθ one_lt_two
  have hq2 : q ≤ 2 := min_le_right _ _
  have hqθ : q ≤ θ := min_le_left _ _
  set κ := 1 / q with hκ
  have hqκ : q * κ = 1 := by rw [hκ]; field_simp
  have hκ1 : κ < 1 := by nlinarith
  have hκ2 : 1 / 2 ≤ κ := by nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (13 / δ)
  set M := m + 1 with hMdef
  have hM : 1 ≤ M := by omega
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMδ : 13 ≤ δ * M := by
    have h1 : 13 / δ ≤ (M : ℝ) := by rw [hMdef]; push_cast; linarith
    rw [div_le_iff₀ hδ] at h1
    linarith
  set ε := min (δ / 8) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hεδ : ε ≤ δ / 8 := min_le_left _ _
  set β := (6 * κ - 2) * M / (1 - κ) with hβ
  have hβκ : β * (1 - κ) = (6 * κ - 2) * M := div_mul_cancel₀ _ (by linarith)
  have hβ0 : 0 ≤ β := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  set b := ⌈β⌉₊ with hb
  have hb1 : β ≤ b := Nat.le_ceil β
  have hb2 : (b : ℝ) ≤ β + 1 := (Nat.ceil_lt_add_one hβ0).le
  have H : Fits M b κ ε θ := ⟨hM, hκ2, hκ1.le, hε0, hθ.le, by nlinarith⟩
  have hgood : κ * (6 * M + b + 4) ≤ 2 * M + b + 4 := by nlinarith
  refine ⟨fam H, fam_vartheta H, fun A hA => ?_⟩
  obtain ⟨h1, h2⟩ := travelled_keeps H hε1 hgood hqκ.le hA
  obtain ⟨h3, h4⟩ := opt_fam H
  refine ⟨h1, ?_⟩
  unfold ratio
  rw [le_div_iff₀ h3, h2]
  rcases le_or_gt (q - δ) 0 with h5 | h5
  · have := mul_nonpos_of_nonpos_of_nonneg h5 h3.le
    linarith [Nat.cast_nonneg (α := ℝ) b]
  refine (mul_le_mul_of_nonneg_left h4 h5.le).trans ?_
  have e1 : q * (2 * M + β) = 6 * M + β := by
    have : κ * (6 * M + β) = 2 * M + β := by linarith
    rw [← this, ← mul_assoc, hqκ, one_mul]
  have e2 : q * (b - β) ≤ (b - β) + 1 := by nlinarith
  have e3 : ε * M ≤ δ / 8 * M := mul_le_mul_of_nonneg_right hεδ (by linarith)
  have e4 : q * (4 * (ε * M) + (1 + ε) + 4) ≤ 2 * (4 * (ε * M) + (1 + ε) + 4) :=
    mul_le_mul_of_nonneg_right hq2 (by positivity)
  have e5 : 0 ≤ δ * (4 * (ε * M) + (1 + ε) + (b + 4)) := by positivity
  nlinarith

/-- **No rule that keeps or renews its plan has a ratio below `min(ϑ, 2)`**, whatever makes it change the plan. -/
theorem keeps_bound {A : Algorithm} (hA : Keeps A) {θ ρ : ℝ} (hθ : 1 < θ)
    (h : ∀ I : Instance, I.known.vartheta = θ → ratio A I ≤ ρ) : min θ 2 ≤ ρ := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨I, h1, h2⟩ := exists_instance hθ hδ
  linarith [(h2 A hA).2, h I h1]

/-! ## Rules with an explicit trigger -/

section rules

open Classical in
/-- What the robot knew after `m` steps, read from its present view. -/
noncomputable def past {K : Known} (V : View K) (m : ℕ) : View K :=
  ⟨V.walk.take (m + 1), fun e => if ∃ x ∈ V.walk.take (m + 1), x ∈ e then V.revealed e else none⟩

/-- The past view is the view after the first `m` steps. -/
theorem past_view (I : Instance) (h : List (Fin I.known.n)) (m : ℕ) :
    past (view I h) m = view I (h.take (m + 1)) := by
  unfold past view
  congr 1
  funext e
  dsimp only
  unfold revealed
  by_cases h1 : ∃ x ∈ h.take (m + 1), x ∈ e
  · obtain ⟨x, hx, hxe⟩ := id h1
    rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left ⟨x, List.mem_of_mem_take hx, hxe⟩]
  · rw [ite_eq_right h1, ite_eq_right h1]

open Classical in
/-- A completion of least value, with the factor `c`. -/
noncomputable def best (K : Known) (V : View K) (c : ℝ) : List (Fin K.n) :=
  if h : ∃ F, IsBest K V c F then h.choose else []

/-- After any walk there is one. -/
theorem best_isBest (I : Instance) {c : ℝ} (hc : 1 ≤ c) {h : List (Fin I.known.n)} (hne : h ≠ []) :
    IsBest I.known (view I h) c (best I.known (view I h) c) := by
  have hex := exists_best I hc h hne
  unfold best
  rw [dite_eq_left hex]
  exact hex.choose_spec

open Classical in
/-- **The plan after `m` steps**, from the robot's node on: the old plan, or a new completion of least value if the
trigger `T` says so.  `T` sees the view (so also the cost already paid) and the rest of the old plan. -/
noncomputable def plan (fc : (K : Known) → View K → ℝ) (T : (K : Known) → View K → List (Fin K.n) → Prop)
    {K : Known} (V : View K) : ℕ → List (Fin K.n)
  | 0 => best K (past V 0) (fc K (past V 0))
  | m + 1 => if T K (past V (m + 1)) (plan fc T V m).tail then best K (past V (m + 1)) (fc K (past V (m + 1)))
      else (plan fc T V m).tail

/-- **The rule with the trigger `T`** and the factor `fc`: follow the plan. -/
noncomputable def keepRule (fc : (K : Known) → View K → ℝ)
    (T : (K : Known) → View K → List (Fin K.n) → Prop) : Algorithm where
  next K V := ((plan fc T V (V.walk.length - 1))[1]?).getD K.s

variable {fc : (K : Known) → View K → ℝ} {T : (K : Known) → View K → List (Fin K.n) → Prop}

/-- A later step does not change the earlier plans. -/
theorem plan_append (I : Instance) (h : List (Fin I.known.n)) (y : Fin I.known.n) :
    ∀ m, m < h.length → plan fc T (view I (h ++ [y])) m = plan fc T (view I h) m
  | 0, hm => by
    simp only [plan, past_view]
    rw [List.take_append_of_le_length (by omega)]
  | m + 1, hm => by
    have ih := plan_append I h y m (by omega)
    have hp : past (view I (h ++ [y])) (m + 1) = past (view I h) (m + 1) := by
      rw [past_view, past_view, List.take_append_of_le_length (by omega)]
    simp only [plan]
    rw [ih, hp]

/-- A completion that has not ended goes on to a neighbour. -/
theorem completes_step {K : Known} {h P : List (Fin K.n)} (hP : Completes K h P) (hnd : ¬ Done K h) :
    ∃ x y l, P = x :: y :: l ∧ h.getLast? = some x ∧ K.G.Adj x y ∧ Completes K (h ++ [y]) (y :: l) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  match P, h1, h2, h3, h4 with
  | [], _, h2, _, _ => simp at h2
  | [x], h1, h2, _, h4 =>
    exfalso
    apply hnd
    have h5 : h.getLast? = some x := h1.symm
    have h6 : x = K.t := by simpa using h2
    refine ⟨by rw [List.getLastD_eq_getLast?, h5, h6]; rfl, fun v => ?_⟩
    rcases h4 v with h | h
    · exact h
    · rw [List.mem_singleton] at h
      rw [h]
      exact List.mem_of_getLast? h5
  | x :: y :: l, h1, h2, h3, h4 =>
    have h5 : h.getLast? = some x := h1.symm
    rw [List.isChain_cons_cons] at h3
    refine ⟨x, y, l, rfl, h5, h3.1, ⟨by simp, by rwa [List.getLast?_cons_cons] at h2, h3.2, fun v => ?_⟩⟩
    rcases h4 v with h | h
    · exact Or.inl (by simp [h])
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl (by simp [List.mem_of_getLast? h5])
      · exact Or.inr h

/-- The plan is always the rest of a completion that had the least value when it was made. -/
theorem plan_spec (hfc : ∀ K V, 1 ≤ fc K V ∧ fc K V ≤ min K.vartheta 2) (I : Instance) :
    ∀ k, (∀ i < k, ¬ Done I.known (run (keepRule fc T) I i)) →
      (run (keepRule fc T) I k).length = k + 1 ∧
      Completes I.known (run (keepRule fc T) I k) (plan fc T (view I (run (keepRule fc T) I k)) k) ∧
      ∃ j ≤ k, ∃ c, 1 ≤ c ∧ c ≤ min I.known.vartheta 2 ∧ ∃ F,
        IsBest I.known (view I (run (keepRule fc T) I j)) c F ∧
          plan fc T (view I (run (keepRule fc T) I k)) k = F.drop (k - j)
  | 0, _ => by
    have h0 : run (keepRule fc T) I 0 = [I.known.s] := rfl
    have hb := best_isBest I (hfc I.known (view I [I.known.s])).1 (h := [I.known.s]) (by simp)
    have hp : plan fc T (view I [I.known.s]) 0 =
        best I.known (view I [I.known.s]) (fc I.known (view I [I.known.s])) := by
      simp only [plan, past_view]; rfl
    rw [h0, hp]
    exact ⟨rfl, hb.1, 0, le_rfl, _, (hfc _ _).1, (hfc _ _).2, _, hb, rfl⟩
  | k + 1, hnd => by
    obtain ⟨h1, h2, j, hj, c, hc1, hc2, F, hF, h3⟩ := plan_spec hfc I k fun i hi => hnd i (by omega)
    obtain ⟨x, y, l, hP, hx, hxy, hC⟩ := completes_step h2 (hnd k (by omega))
    have hnext : (keepRule fc T).next I.known (view I (run (keepRule fc T) I k)) = y := by
      show ((plan fc T (view I (run (keepRule fc T) I k))
        ((run (keepRule fc T) I k).length - 1))[1]?).getD I.known.s = y
      rw [h1, Nat.add_sub_cancel, hP]; rfl
    have hrun : run (keepRule fc T) I (k + 1) = run (keepRule fc T) I k ++ [y] := by
      have hl : (run (keepRule fc T) I k).getLastD I.known.s = x := by
        rw [List.getLastD_eq_getLast?, hx]; rfl
      simp only [run]
      rw [hnext, hl, ite_eq_left hxy]
    have hlen : (run (keepRule fc T) I (k + 1)).length = k + 1 + 1 := by rw [hrun]; simp [h1]
    have hold : plan fc T (view I (run (keepRule fc T) I (k + 1))) k = x :: y :: l := by
      rw [hrun, plan_append I _ y k (by omega), hP]
    have hpast : past (view I (run (keepRule fc T) I (k + 1))) (k + 1) =
        view I (run (keepRule fc T) I (k + 1)) := by
      rw [past_view, List.take_of_length_le (by omega)]
    refine ⟨hlen, ?_⟩
    by_cases hT : T I.known (view I (run (keepRule fc T) I (k + 1))) (y :: l)
    · have hb := best_isBest I (hfc I.known (view I (run (keepRule fc T) I (k + 1)))).1
        (run_ne_nil (keepRule fc T) I (k + 1))
      have hp : plan fc T (view I (run (keepRule fc T) I (k + 1))) (k + 1) =
          best I.known (view I (run (keepRule fc T) I (k + 1)))
            (fc I.known (view I (run (keepRule fc T) I (k + 1)))) := by
        rw [plan, hold, hpast]; exact ite_eq_left hT
      rw [hp]
      exact ⟨hb.1, k + 1, le_rfl, _, (hfc _ _).1, (hfc _ _).2, _, hb, by simp⟩
    · have hp : plan fc T (view I (run (keepRule fc T) I (k + 1))) (k + 1) = y :: l := by
        rw [plan, hold, hpast]; exact ite_eq_right hT
      rw [hp]
      refine ⟨by rw [hrun]; exact hC, j, by omega, c, hc1, hc2, F, hF, ?_⟩
      rw [show k + 1 - j = (k - j) + 1 by omega, ← List.tail_drop, ← h3, hP]
      rfl

/-- **Every trigger gives a rule of the class.** -/
theorem keepRule_keeps (hfc : ∀ K V, 1 ≤ fc K V ∧ fc K V ≤ min K.vartheta 2) : Keeps (keepRule fc T) := by
  intro I k hnd
  obtain ⟨h1, h2, j, hj, c, hc1, hc2, F, hF, h3⟩ :=
    plan_spec (T := T) hfc I k fun i hi => hnd i (by omega)
  obtain ⟨x, y, l, hP, -, -, -⟩ := completes_step h2 (hnd k le_rfl)
  refine ⟨j, hj, c, hc1, hc2, F, hF, ?_⟩
  have hnext : (keepRule fc T).next I.known (view I (run (keepRule fc T) I k)) = y := by
    show ((plan fc T (view I (run (keepRule fc T) I k))
      ((run (keepRule fc T) I k).length - 1))[1]?).getD I.known.s = y
    rw [h1, Nat.add_sub_cancel, hP]; rfl
  rw [hnext, ← List.getElem?_drop, ← h3, hP]
  rfl

/-! ### The budget rule -/

/-- **The robot's lower bound on the optimum**: the least value of a walk from `s` to `t` through all nodes, where every
unrevealed weight counts as its lower end. -/
noncomputable def low (K : Known) (V : View K) : ℝ := sInf (walkWeight (value V 1) '' {P | IsTour K P})

/-- It is a lower bound on the optimum. -/
theorem low_le_opt (I : Instance) (h : List (Fin I.known.n)) : low I.known (view I h) ≤ opt I := by
  have hv : ∀ e ∈ I.known.G.edgeSet, 0 ≤ value (view I h) 1 e ∧ value (view I h) 1 e ≤ I.w e := by
    intro e he
    have h1 := I.known.lo_pos e he
    have h2 := (I.w_mem e he).1
    unfold value view revealed
    dsimp only
    split_ifs
    · exact ⟨h1.le.trans h2, le_rfl⟩
    · simp only [Option.getD_none, one_mul]
      exact ⟨h1.le, h2⟩
  have hne : ∀ P, IsTour I.known P → P ≠ [] := by
    rintro P ⟨h1, -⟩ rfl
    simp at h1
  refine le_csInf ⟨_, I.known.tour, I.known.tour_spec, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  have hlow : low I.known (view I h) ≤ walkWeight (value (view I h) 1) P := by
    refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have := weight_ge_length (δ := 0) (fun x y hxy => (hv s(x, y) hxy).1) Q hQ.2.2.1 (hne Q hQ)
    linarith
  refine hlow.trans ?_
  rw [← stepSum_eq_walkWeight, ← stepSum_eq_walkWeight]
  exact stepSum_le P fun x y hs => (hv s(x, y) (hs.rel hP.2.2.1)).2

/-- **The budget rule**: keep the plan as long as the cost already paid plus the value of the rest of the plan is at most
`β` times the lower bound `low` on the optimum; otherwise take a completion of least value as the new plan. -/
noncomputable def budget (β : ℝ) (c : Known → ℝ) : Algorithm :=
  keepRule (fun K _ => c K) fun K V P =>
    β * low K V < walkWeight (value V 1) V.walk + walkWeight (value V (c K)) P

/-- **No budget rule has a ratio below `min(ϑ, 2)`**, for no threshold `β` and no factor `c ∈ [1, min(ϑ, 2)]`. -/
theorem budget_bound {β : ℝ} {c : Known → ℝ} (hc : ∀ K, 1 ≤ c K ∧ c K ≤ min K.vartheta 2) {θ ρ : ℝ}
    (hθ : 1 < θ) (h : ∀ I : Instance, I.known.vartheta = θ → ratio (budget β c) I ≤ ρ) : min θ 2 ≤ ρ :=
  keeps_bound (keepRule_keeps fun K _ => hc K) hθ h

/-- The budget rule with the lower ends (`c = 1`). -/
theorem budget_lower_bound {β θ ρ : ℝ} (hθ : 1 < θ)
    (h : ∀ I : Instance, I.known.vartheta = θ → ratio (budget β fun _ => 1) I ≤ ρ) : min θ 2 ≤ ρ :=
  budget_bound (fun K => ⟨le_rfl, le_min (one_le_vartheta K) one_le_two⟩) hθ h

/-- The budget rule with the factor `min(ϑ, 2)`. -/
theorem budget_upper_bound {β θ ρ : ℝ} (hθ : 1 < θ)
    (h : ∀ I : Instance, I.known.vartheta = θ → ratio (budget β fun K => min K.vartheta 2) I ≤ ρ) :
    min θ 2 ≤ ρ :=
  budget_bound (fun K => ⟨le_min (one_le_vartheta K) one_le_two, le_rfl⟩) hθ h

end rules

end MobilityMatters.Survey.OnlineExploration.EstimatesPaid
