module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpLook
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs and side links `q ^ min(j, n - j)` for every real `q ≥ 37`, all even `n ≥ 2`, any two nodes, ratio `39/20` for all `ϑ ≤ 15/4`

Hub task #8075 (continues `EstimatesFanAboveHumpEvenBoth`, #8055), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (2) of the task is proved for the interval `q ≥ 37`**: one constant, `39/20`, for all even `n ≥ 2`, all `s ≠ t` and all `1 ≤ ϑ ≤ 15/4`.  Item (1) is a note on the hub (by hand and by computation).  **Item (3)** (shorter side links at `q = 2`) **is not treated.**

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  Upper ends are `ϑ` times the lower ends.

* `fanAboveHumpFactor_all_pairs`: rungs and side links `q ^ min(j, n - j)`, `q ≥ 37`, `1 ≤ ϑ ≤ 15/4`: ratio at most `39/20`.
* `fanAboveHumpFactor_all_pairs_below`: for `2 < ϑ < 941/251` this bound is `min(ϑ, 2) - 1/20`.
* `fanAboveHumpFactor_ratio`: the same ladders for any `q > 1` and any `ϑ ≥ 1`: ratio at most `β` if `9 ϑ ≤ (β - 1) (q - 1)`.  So for each `ϑ` the ratio tends to `1` when `q` grows.
* `fanAboveHumpFactor_shapes`: the same bound if only the sizes that matter are fixed: the side links of the middle gap are at least `q ^ (n / 2)`, those of the other gaps anything in `(0, q ^ min(j, n - j)]`, the rungs of the columns `0` and `n` at most `1`, all other rungs anything.
* `fanAboveHumpFactor_plan`: a walk on any ladder with one heavy gap, not only in the middle.

`EstimatesFanAboveHumpFar` has `q` from `51/50` to `10` for `ϑ` slightly above `2`, with a walk that is fixed before the start.  It notes that no fixed walk works for all large `q`, because it can be made to take the dearer middle link, and that a robot that sees both links first would not have this problem.  This file proves that.

## The rule and the proof

Let `M = n / 2`.  Side links and rung `0` of the columns `0, …, M` form a way round the left part, from one node of column `M` to the other; the same holds on the right with the columns `M + 1, …, n` and rung `n`.
* *The rule*, for `s` in a column `≤ M`: straight on to column `M`; round the left part; now both side links of the middle gap are known; go over the cheaper one (if necessary, first back round the left part); round the right part; then to `t` (over the same link if `t` is on the left).  If `s` is in a column `> M`, the ladder is read from its other end.
* *The price.*  Let `S = 1 + q + … + q ^ (M - 1)`.  If `t` is on the other side of the middle gap, the light links cost at most `9 ϑ S` together; if it is on the same side, at most twice this.
* *The tour* passes the middle gap at least once, and at least twice if `s` and `t` are on the same side of it (`fanAboveHumpFactor_tour`), each time for at least the cheaper link, which is at least `q ^ M ≥ (q - 1) S`.

## By computation (no theorem rests on this)

Local C++ program, about 20 CPU-minutes: small exact games with the weights `1` and `15/4` times the size.  For `n = 2`, all pairs `s ≠ t`, the ratio is at most `1.50` for `q = 1/2, 1, 5/4, 3/2, 2, 3, 5, 10, 20, 37`.  For `n = 4`, only `s` and `t` in opposite corners: at most `1.59` for `q = 1, 3, 5, 10`.  A run over all pairs for `n = 4` was stopped without a result.

## Status

"Ladder" means `RungsLadder` with the columns `0, …, K`; "`≥ 0`" means that all links of the ladder have weights `≥ 0`; "`Ok`" is the property of the admitted weights.

| source | Lean | status |
|---|---|---|
| (none) a walk that changes the part; that leaves it and comes back | `fanAboveHumpFactor_cross`, `fanAboveHumpFactor_once`, `fanAboveHumpFactor_twice` | PROVED (hypotheses: a chain with the given ends, prices `≥ 0`, each step stays in its part or costs at least `D`; ends in different parts for the first two; a node of the other part than both ends for the last) |
| (none) prices of a side, of the two ways round, of the cheaper link | `fanAboveHumpFactorSide`, `fanAboveHumpFactorLeft`, `fanAboveHumpFactorRight`, `fanAboveHumpFactorGap` | DEFINED |
| (none) a part of a side; sides are `≥ 0` | `fanAboveHumpFactor_part`, `fanAboveHumpFactor_nonneg` | PROVED (hypotheses: ladder, `≥ 0`, the columns exist, one stretch inside the other for the first) |
| (none) the ways round, and from there to any node | `fanAboveHumpFactor_round_left`, `fanAboveHumpFactor_round_right`, `fanAboveHumpFactor_to_left`, `fanAboveHumpFactor_to_right` | PROVED (hypotheses: ladder, the columns exist, the node is in the part; the price of the last two for weights `≥ 0`) |
| (none) **the rule is an online plan with this price** | `fanAboveHumpFactor_look` | PROVED (hypotheses: ladder, `M < K`, `x ≤ M`, `y ≤ K`; the price for weights `≥ 0`) |
| (none) **what a tour pays at the heavy gap** | `fanAboveHumpFactor_tour` | PROVED (hypotheses: ladder, `≥ 0`, `M < K`, `x ≤ M`, `y ≤ K`, a tour) |
| (none) **one heavy gap, `s` to the left of it** | `fanAboveHumpFactor_plan` | PROVED (hypotheses: ladder, `M < K`, `x ≤ M`, `y ≤ K`, `1 ≤ β`, admitted weights are `≥ 0`, and for them side + 2 left + 2 right is at most `β - 1` times the cheaper link) |
| (none) sums of sizes | `fanAboveHumpFactor_sum_up`, `fanAboveHumpFactor_sum_down`, `fanAboveHumpFactor_light` | PROVED (hypotheses: a bound for each term for the first two; `q > 1`, `θ ≥ 0`, `9 θ ≤ (β - 1) (q - 1)` for the last) |
| (none) all weights near the sizes, `s` and `t` anywhere | `fanAboveHumpFactor_middle` | PROVED (hypotheses: ladder with `K = 2 m + 2`, `x, y ≤ K`, `q > 1`, `θ ≥ 0`, `9 θ ≤ (β - 1) (q - 1)`; admitted weights are `≥ 0`, at most `θ` on the end rungs, at most `θ q ^ min(j, K - j)` on side links outside the middle gap, at least `q ^ (m + 1)` in it) |
| (none) **any sizes with one heavy middle gap** | `fanAboveHumpFactor_shapes` | PROVED (hypotheses: `2 ≤ n` even, `q > 1`, `θ ≥ 1`, `9 θ ≤ (β - 1) (q - 1)`, lower ends `> 0` with the bounds stated above, `x, y ≤ n`, two different nodes) |
| (none) **sizes `q ^ min(j, n - j)`, any `ϑ`** | `fanAboveHumpFactor_ratio` | PROVED (hypotheses: `2 ≤ n` even, `q > 1`, `θ ≥ 1`, `9 θ ≤ (β - 1) (q - 1)`, `x, y ≤ n`, two different nodes) |
| (none) **item (2) for `q ≥ 37`** | `fanAboveHumpFactor_all_pairs` | PROVED (hypotheses: `2 ≤ n` even, `q ≥ 37`, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, two different nodes) |
| (none) the same as `min θ 2 - 1/20` | `fanAboveHumpFactor_all_pairs_below` | PROVED (hypotheses: `2 ≤ n` even, `q ≥ 37`, `2 < θ < 941/251`, `x, y ≤ n`, two different nodes) |
| (none) item (3), and a family that forces `2` | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Factors `q < 37` at `ϑ = 15/4`**; in general all `q` and `ϑ` with `9 ϑ > 19/20 (q - 1)`, unless another file has them: `q = 2` (`EstimatesFanAboveHumpEvenBoth`, even `n ≥ 4`, `ϑ ≤ 15/4`) and `51/50 ≤ q ≤ 10` for `ϑ` slightly above `2` (`EstimatesFanAboveHumpFar`).  The number `37` is not optimised.
2. **Item (3): side links shorter than their size for `n ≥ 4` at `q = 2`.**  `fanAboveHumpFactor_shapes` allows shorter links outside the middle gap, but only for large `q`.
3. Odd `n`: there the gaps `(n - 1)/2` and `(n + 1)/2` have the same size, so there is no single heavy gap.
4. Middle links shorter than `q ^ (n / 2)`.
5. A lower bound for every rule at some `ϑ < 941/251`, or a family that forces ratios near `2`.
6. The case `s = t`, and the ladder with one column (`n = 0`).
7. Graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpFactor
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesOpposite
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLongRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook

/-! ### Any tour passes the heavy gap -/

section Cross

variable {V : Type} {R : V → V → Prop} {S : V → Prop} {w : Sym2 V → ℝ} {D : ℝ}

/-- A walk that changes the part `S` uses a link of price at least `D`. -/
theorem fanAboveHumpFactor_cross (h0 : ∀ u v, R u v → 0 ≤ w s(u, v)) (h : ∀ u v, R u v → (S u ↔ S v) ∨ D ≤ w s(u, v)) :
    ∀ (l : List V) (p q : V), (p :: l).IsChain R → (p :: l).getLast? = some q → 0 ≤ walkWeight w (p :: l) ∧ (¬ (S p ↔ S q) → D ≤ walkWeight w (p :: l))
  | [], p, q, _, e => by
    obtain rfl : p = q := by simpa using e
    simp [walkWeight]
  | v :: l, p, q, hc, e => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at e
    obtain ⟨i1, i2⟩ := fanAboveHumpFactor_cross h0 h l v q hc.2 e
    have a := h0 p v hc.1
    have hw : walkWeight w (p :: v :: l) = w s(p, v) + walkWeight w (v :: l) := by simp [walkWeight]
    rw [hw]
    refine ⟨by linarith, fun hn => ?_⟩
    rcases h p v hc.1 with k | k
    · have := i2 fun k' => hn (k.trans k')
      linarith
    · linarith

/-- The same for a list with given ends. -/
theorem fanAboveHumpFactor_once (h0 : ∀ u v, R u v → 0 ≤ w s(u, v)) (h : ∀ u v, R u v → (S u ↔ S v) ∨ D ≤ w s(u, v)) {l : List V} {p q : V} (hp : l.head? = some p) (hq : l.getLast? = some q) (hc : l.IsChain R)
    (hn : ¬ (S p ↔ S q)) : D ≤ walkWeight w l := by
  cases l with
  | nil => simp at hp
  | cons a l =>
    obtain rfl : a = p := by simpa using hp
    exact (fanAboveHumpFactor_cross h0 h l a q hc hq).2 hn

/-- A walk that leaves the part and comes back pays twice. -/
theorem fanAboveHumpFactor_twice (h0 : ∀ u v, R u v → 0 ≤ w s(u, v)) (h : ∀ u v, R u v → (S u ↔ S v) ∨ D ≤ w s(u, v)) {l : List V} {p q z : V} (hp : l.head? = some p) (hq : l.getLast? = some q) (hc : l.IsChain R)
    (hz : z ∈ l) (h1 : ¬ (S p ↔ S z)) (h2 : ¬ (S z ↔ S q)) : 2 * D ≤ walkWeight w l := by
  obtain ⟨A, X, rfl⟩ := List.append_of_mem hz
  rw [modes_append_weight]
  rw [modes_chain_mid] at hc
  rw [modes_last_mid] at hq
  rw [modes_head_mid A X [] z] at hp
  have a := fanAboveHumpFactor_once h0 h hp (by simp) hc.1 h1
  have b := fanAboveHumpFactor_once h0 h (p := z) (by simp) hq hc.2 h2
  linarith

end Cross

/-! ### Walks in the two parts -/

section Walks

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K M : ℕ} {c : Bool → ℕ → V} {x y : ℕ} {w : Sym2 V → ℝ}

/-- The price of one side of the left part. -/
noncomputable def fanAboveHumpFactorSide (c : Bool → ℕ → V) (M : ℕ) (a : Bool) (w : Sym2 V → ℝ) : ℝ := ∑ j ∈ Finset.Ico 0 M, rungsSide c w a j
/-- The price of the way round the left part, columns `0, …, M`: all its side links, and rung `0`. -/
noncomputable def fanAboveHumpFactorLeft (c : Bool → ℕ → V) (M : ℕ) (w : Sym2 V → ℝ) : ℝ := ∑ j ∈ Finset.Ico 0 M, rungsSide c w false j + ∑ j ∈ Finset.Ico 0 M, rungsSide c w true j + rungsRung c w 0
/-- The price of the way round the right part, columns `M + 1, …, K`: all its side links, and rung `K`. -/
noncomputable def fanAboveHumpFactorRight (c : Bool → ℕ → V) (K M : ℕ) (w : Sym2 V → ℝ) : ℝ := ∑ j ∈ Finset.Ico (M + 1) K, rungsSide c w false j + ∑ j ∈ Finset.Ico (M + 1) K, rungsSide c w true j + rungsRung c w K
/-- The cheaper side link of the heavy gap. -/
noncomputable def fanAboveHumpFactorGap (c : Bool → ℕ → V) (M : ℕ) (w : Sym2 V → ℝ) : ℝ := min (rungsSide c w false M) (rungsSide c w true M)

/-- A part of a side is not dearer than the side. -/
theorem fanAboveHumpFactor_part (H : RungsLadder G B K c) (h0 : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (a : Bool) {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j ≤ j') (hK : j' ≤ K) :
    ∑ m ∈ Finset.Ico i j, rungsSide c w a m ≤ ∑ m ∈ Finset.Ico i' j', rungsSide c w a m :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hi hj) fun m hm _ => h0 _ _ (H.side a (by have := (Finset.mem_Ico.1 hm).2; omega))

/-- Sides are not negative. -/
theorem fanAboveHumpFactor_nonneg (H : RungsLadder G B K c) (h0 : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (a : Bool) {i j : ℕ} (hK : j ≤ K) : 0 ≤ ∑ m ∈ Finset.Ico i j, rungsSide c w a m :=
  Finset.sum_nonneg fun m hm => h0 _ _ (H.side a (by have := (Finset.mem_Ico.1 hm).2; omega))

/-- Round the left part. -/
theorem fanAboveHumpFactor_round_left (H : RungsLadder G B K c) (a : Bool) (hM : M ≤ K) :
    ∃ l, LooksWay G B (c a M) (c (!a) M) l ∧ (∀ w, walkWeight w l = fanAboveHumpFactorLeft c M w) ∧ ∀ e, ∀ j ≤ M, c e j ∈ l := by
  obtain ⟨l1, a1, a2, a3⟩ := fanAbove_up H a (Nat.zero_le M) hM
  obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H (!a) (Nat.zero_le M) hM
  obtain ⟨l3, d1, d2, d3⟩ := longRungs_glue (ladders_reverse a1) (rungs_pair (H.rung a (Nat.zero_le K)))
  obtain ⟨l4, e1, e2, e3⟩ := longRungs_glue d1 b1
  refine ⟨l4, e1, fun w => ?_, fun e j hj => ?_⟩
  · rw [e2, d2, looks_reverse, a2, b2, rungs_pair_weight, rungs_rung w a 0]
    unfold fanAboveHumpFactorLeft
    cases a <;> simp only [Bool.not_false, Bool.not_true] <;> ring
  · by_cases h : e = a
    · subst h
      exact (e3 _).2 (Or.inl ((d3 _).2 (Or.inl (List.mem_reverse.2 (a3 j (Nat.zero_le _) hj)))))
    · obtain rfl : e = !a := by revert h; cases a <;> cases e <;> simp
      exact (e3 _).2 (Or.inr (b3 j (Nat.zero_le _) hj))

/-- Round the right part. -/
theorem fanAboveHumpFactor_round_right (H : RungsLadder G B K c) (a : Bool) (hM : M < K) :
    ∃ l, LooksWay G B (c a (M + 1)) (c (!a) (M + 1)) l ∧ (∀ w, walkWeight w l = fanAboveHumpFactorRight c K M w) ∧ ∀ e j, M < j → j ≤ K → c e j ∈ l := by
  obtain ⟨l1, a1, a2, a3⟩ := fanAbove_up H a (show M + 1 ≤ K by omega) le_rfl
  obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H (!a) (show M + 1 ≤ K by omega) le_rfl
  obtain ⟨l3, d1, d2, d3⟩ := longRungs_glue a1 (rungs_pair (H.rung a (le_refl K)))
  obtain ⟨l4, e1, e2, e3⟩ := longRungs_glue d1 (ladders_reverse b1)
  refine ⟨l4, e1, fun w => ?_, fun e j hj hj' => ?_⟩
  · rw [e2, d2, looks_reverse, a2, b2, rungs_pair_weight, rungs_rung w a K]
    unfold fanAboveHumpFactorRight
    cases a <;> simp only [Bool.not_false, Bool.not_true] <;> ring
  · by_cases h : e = a
    · subst h
      exact (e3 _).2 (Or.inl ((d3 _).2 (Or.inl (a3 j (by omega) hj'))))
    · obtain rfl : e = !a := by revert h; cases a <;> cases e <;> simp
      exact (e3 _).2 (Or.inr (List.mem_reverse.2 (b3 j (by omega) hj')))

/-- From column `M` to any node of the left part. -/
theorem fanAboveHumpFactor_to_left (H : RungsLadder G B K c) (a e : Bool) (hM : M ≤ K) (hy : y ≤ M) :
    ∃ l, LooksWay G B (c a M) (c e y) l ∧ ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w l ≤ fanAboveHumpFactorLeft c M w := by
  by_cases h : e = a
  · subst h
    obtain ⟨l, a1, a2, -⟩ := fanAbove_up H e hy hM
    refine ⟨l.reverse, ladders_reverse a1, fun w h0 => ?_⟩
    have p := fanAboveHumpFactor_part H h0 e (Nat.zero_le y) (le_refl M) hM
    have n1 := fanAboveHumpFactor_nonneg H h0 (!e) (i := 0) hM
    have n2 : 0 ≤ rungsRung c w 0 := h0 _ _ (H.rung false (Nat.zero_le K))
    rw [looks_reverse, a2]
    unfold fanAboveHumpFactorLeft
    cases e <;> simp only [Bool.not_false, Bool.not_true] at n1 <;> linarith
  · obtain rfl : e = !a := by revert h; cases a <;> cases e <;> simp
    obtain ⟨l1, a1, a2, -⟩ := fanAbove_up H a (Nat.zero_le M) hM
    obtain ⟨l2, b1, b2, -⟩ := fanAbove_up H (!a) (Nat.zero_le y) (hy.trans hM)
    obtain ⟨l3, d1, d2, -⟩ := longRungs_glue (ladders_reverse a1) (rungs_pair (H.rung a (Nat.zero_le K)))
    obtain ⟨l4, e1, e2, -⟩ := longRungs_glue d1 b1
    refine ⟨l4, e1, fun w h0 => ?_⟩
    have p := fanAboveHumpFactor_part H h0 (!a) (le_refl 0) hy hM
    rw [e2, d2, looks_reverse, a2, b2, rungs_pair_weight, rungs_rung w a 0]
    unfold fanAboveHumpFactorLeft
    cases a <;> simp only [Bool.not_false, Bool.not_true] at p ⊢ <;> linarith

/-- From column `M + 1` to any node of the right part. -/
theorem fanAboveHumpFactor_to_right (H : RungsLadder G B K c) (a e : Bool) (hy : M < y) (hK : y ≤ K) :
    ∃ l, LooksWay G B (c a (M + 1)) (c e y) l ∧ ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w l ≤ fanAboveHumpFactorRight c K M w := by
  by_cases h : e = a
  · subst h
    obtain ⟨l, a1, a2, -⟩ := fanAbove_up H e (show M + 1 ≤ y from hy) hK
    refine ⟨l, a1, fun w h0 => ?_⟩
    have p := fanAboveHumpFactor_part H h0 e (le_refl (M + 1)) hK le_rfl
    have n1 := fanAboveHumpFactor_nonneg H h0 (!e) (i := M + 1) (le_refl K)
    have n2 : 0 ≤ rungsRung c w K := h0 _ _ (H.rung false le_rfl)
    rw [a2]
    unfold fanAboveHumpFactorRight
    cases e <;> simp only [Bool.not_false, Bool.not_true] at n1 <;> linarith
  · obtain rfl : e = !a := by revert h; cases a <;> cases e <;> simp
    obtain ⟨l1, a1, a2, -⟩ := fanAbove_up H a (show M + 1 ≤ K by omega) le_rfl
    obtain ⟨l2, b1, b2, -⟩ := fanAbove_up H (!a) hK le_rfl
    obtain ⟨l3, d1, d2, -⟩ := longRungs_glue a1 (rungs_pair (H.rung a (le_refl K)))
    obtain ⟨l4, e1, e2, -⟩ := longRungs_glue d1 (ladders_reverse b1)
    refine ⟨l4, e1, fun w h0 => ?_⟩
    have p := fanAboveHumpFactor_part H h0 (!a) (show M + 1 ≤ y from hy) (le_refl K) le_rfl
    rw [e2, d2, looks_reverse, a2, b2, rungs_pair_weight, rungs_rung w a K]
    unfold fanAboveHumpFactorRight
    cases a <;> simp only [Bool.not_false, Bool.not_true] at p ⊢ <;> linarith

/-! ### The rule -/

/-- **Look at both links of the heavy gap, then take the cheaper one.**  First round the left part (the robot is then at both nodes of column `M`), then over the gap, then round the right part, then to `t`. -/
theorem fanAboveHumpFactor_look (H : RungsLadder G B K c) (hM : M < K) (hx : x ≤ M) (b b' : Bool) (hy : y ≤ K) :
    FanAboveEndPlan G B (fun w => ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (c b x) (c b' y) (fun v => v ∈ B)
      fun w => fanAboveHumpFactorSide c M b w + 2 * fanAboveHumpFactorLeft c M w + fanAboveHumpFactorGap c M w + 2 * fanAboveHumpFactorRight c K M w + if y ≤ M then fanAboveHumpFactorLeft c M w + fanAboveHumpFactorGap c M w else 0 := by
  obtain ⟨l1, a1, a2, -⟩ := fanAbove_up H b hx hM.le
  obtain ⟨l2, b1, b2, b3⟩ := fanAboveHumpFactor_round_left H b hM.le
  obtain ⟨L, L1, L2, L3⟩ := longRungs_glue a1 b1
  refine fanAboveEnd_after (U₁ := fun v => ∃ e j, M < j ∧ j ≤ K ∧ v = c e j) L1 (fun ν => ?_) fun v hv => ?_
  · -- the cheaper link
    obtain ⟨f, hf⟩ : ∃ f, rungsSide c ν f M = fanAboveHumpFactorGap c M ν := by
      unfold fanAboveHumpFactorGap
      rcases le_total (rungsSide c ν false M) (rungsSide c ν true M) with h | h
      · exact ⟨false, (min_eq_left h).symm⟩
      · exact ⟨true, (min_eq_right h).symm⟩
    obtain ⟨l3, d1, d2⟩ := fanAboveHumpFactor_to_left H (!b) f hM.le (le_refl M)
    obtain ⟨l4, e1, e2, e3⟩ := fanAboveHumpFactor_round_right H f hM
    obtain ⟨T1, f1, f2, -⟩ := longRungs_glue d1 (rungs_pair (H.side f hM))
    obtain ⟨T2, g1, g2, g3⟩ := longRungs_glue f1 e1
    have gap : ∀ w : Sym2 V → ℝ, (∀ E, (∃ v ∈ L, v ∈ E) → w E = ν E) → w s(c f M, c f (M + 1)) = fanAboveHumpFactorGap c M w := fun w hw => by
      have k : ∀ e, rungsSide c w e M = rungsSide c ν e M := fun e => fanAboveEnd_seen_low hw ((L3 _).2 (Or.inr (b3 e M le_rfl)))
      change rungsSide c w f M = _
      rw [k, hf]
      unfold fanAboveHumpFactorGap
      rw [k, k]
    have first : ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w L ≤ fanAboveHumpFactorSide c M b w + fanAboveHumpFactorLeft c M w := fun w h0 => by
      rw [L2, a2, b2]
      have := fanAboveHumpFactor_part H h0 b (Nat.zero_le x) (le_refl M) hM.le
      unfold fanAboveHumpFactorSide
      linarith
    by_cases hyM : y ≤ M
    · obtain ⟨l5, i1, i2⟩ := fanAboveHumpFactor_to_right H (!f) f (Nat.lt_succ_self M) (show M + 1 ≤ K by omega)
      obtain ⟨l6, j1, j2⟩ := fanAboveHumpFactor_to_left H f b' hM.le hyM
      obtain ⟨T3, k1, k2, k3⟩ := longRungs_glue g1 i1
      obtain ⟨T4, m1, m2, m3⟩ := longRungs_glue k1 (rungs_pair (looks_symm (H.side f hM)))
      obtain ⟨T5, n1, n2, n3⟩ := longRungs_glue m1 j1
      refine fanAboveEnd_fixed n1 ?_ fun w hw => ?_
      · rintro v ⟨e, j, h1, h2, rfl⟩
        exact (n3 _).2 (Or.inl ((m3 _).2 (Or.inl ((k3 _).2 (Or.inl ((g3 _).2 (Or.inr (e3 e j h1 h2))))))))
      · have a := gap w hw.2
        rw [n2, m2, k2, g2, f2, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := c f (M + 1)), a, e2, ite_eq_left hyM]
        linarith [first w hw.1, d2 w hw.1, i2 w hw.1, j2 w hw.1]
    · obtain ⟨l5, i1, i2⟩ := fanAboveHumpFactor_to_right H (!f) b' (not_le.1 hyM) hy
      obtain ⟨T3, k1, k2, k3⟩ := longRungs_glue g1 i1
      refine fanAboveEnd_fixed k1 ?_ fun w hw => ?_
      · rintro v ⟨e, j, h1, h2, rfl⟩
        exact (k3 _).2 (Or.inl ((g3 _).2 (Or.inr (e3 e j h1 h2))))
      · have a := gap w hw.2
        rw [k2, g2, f2, rungs_pair_weight, a, e2, ite_eq_right hyM]
        linarith [first w hw.1, d2 w hw.1, i2 w hw.1]
  · obtain ⟨e, j, hj, rfl⟩ := (H.mem v).1 hv
    by_cases h : j ≤ M
    · exact Or.inl ((L3 _).2 (Or.inr (b3 e j h)))
    · exact Or.inr ⟨e, j, not_le.1 h, hj, rfl⟩

/-- **What a tour pays at the heavy gap**: at least one passage, and two if `s` and `t` are on the same side of the gap. -/
theorem fanAboveHumpFactor_tour (H : RungsLadder G B K c) (h0 : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (hM : M < K) (hx : x ≤ M) {b b' : Bool} (hy : y ≤ K) {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) :
    (if y ≤ M then 2 else 1) * fanAboveHumpFactorGap c M w ≤ walkWeight w Q := by
  obtain ⟨S, hS⟩ : ∃ S : V → Prop, ∀ v, S v ↔ ∃ a, ∃ j ≤ M, v = c a j := ⟨_, fun _ => Iff.rfl⟩
  have node : ∀ a j, j ≤ K → (S (c a j) ↔ j ≤ M) := fun a j hj => by
    rw [hS]
    refine ⟨fun ⟨a', j', h1, h2⟩ => ?_, fun h => ⟨a, j, h, rfl⟩⟩
    rw [(H.inj _ _ _ _ hj (h1.trans hM.le) h2).2]
    exact h1
  have low : ∀ a, fanAboveHumpFactorGap c M w ≤ rungsSide c w a M := fun a => by
    unfold fanAboveHumpFactorGap
    cases a
    exacts [min_le_left _ _, min_le_right _ _]
  have step : ∀ u v, BranchLink G B u v → (S u ↔ S v) ∨ fanAboveHumpFactorGap c M w ≤ w s(u, v) := fun u v huv => by
    rcases (H.link u v).1 huv with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · left; rw [node _ _ hj, node _ _ hj]
    · by_cases e : j = M
      · subst e; exact Or.inr (low a)
      · left; rw [node _ _ hj.le, node _ _ hj]; omega
    · by_cases e : j = M
      · subst e; right; rw [Sym2.eq_swap]; exact low a
      · left; rw [node _ _ hj.le, node _ _ hj]; omega
  by_cases h : y ≤ M
  · rw [ite_eq_left h]
    refine fanAboveHumpFactor_twice h0 step hQ.head hQ.last hQ.chain ((hQ.mem _).2 (H.node false (show M + 1 ≤ K by omega))) ?_ ?_
    · rw [node _ _ (hx.trans hM.le), node _ _ (by omega)]; omega
    · rw [node _ _ (by omega), node _ _ hy]; omega
  · rw [ite_eq_right h, one_mul]
    refine fanAboveHumpFactor_once h0 step hQ.head hQ.last hQ.chain ?_
    rw [node _ _ (hx.trans hM.le), node _ _ hy]; omega

/-- **One heavy gap, `s` to the left of it**: ratio `β` if the sides and end rungs of both parts together are light against the gap. -/
theorem fanAboveHumpFactor_plan (H : RungsLadder G B K c) (hM : M < K) (hx : x ≤ M) (b b' : Bool) (hy : y ≤ K) {Ok : (Sym2 V → ℝ) → Prop} {β : ℝ} (hβ : 1 ≤ β) (h0 : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v))
    (h : ∀ w, Ok w → fanAboveHumpFactorSide c M b w + 2 * fanAboveHumpFactorLeft c M w + 2 * fanAboveHumpFactorRight c K M w ≤ (β - 1) * fanAboveHumpFactorGap c M w) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) β W := by
  obtain ⟨W, w1, w2⟩ := fanAboveHumpFactor_look H hM hx b b' hy
  refine ⟨W, w1, fun w => (w2 w).1.tour (w2 w).2.1, fun w hw Q hQ => ((w2 w).2.2 (h0 w hw)).trans ?_⟩
  have k := h w hw
  have t := fanAboveHumpFactor_tour H (h0 w hw) hM hx hy hQ
  have r0 := fun a => h0 w hw _ _ (H.side a hM)
  have g0 : 0 ≤ fanAboveHumpFactorGap c M w := le_min (r0 false) (r0 true)
  have s0 : 0 ≤ fanAboveHumpFactorSide c M b w := fanAboveHumpFactor_nonneg H (h0 w hw) b hM.le
  have l0 : 0 ≤ fanAboveHumpFactorLeft c M w := add_nonneg (add_nonneg (fanAboveHumpFactor_nonneg H (h0 w hw) false hM.le) (fanAboveHumpFactor_nonneg H (h0 w hw) true hM.le)) (h0 w hw _ _ (H.rung false (Nat.zero_le K)))
  have q0 : 0 ≤ fanAboveHumpFactorRight c K M w := add_nonneg (add_nonneg (fanAboveHumpFactor_nonneg H (h0 w hw) false le_rfl) (fanAboveHumpFactor_nonneg H (h0 w hw) true le_rfl)) (h0 w hw _ _ (H.rung false le_rfl))
  have t' := mul_le_mul_of_nonneg_left t (show 0 ≤ β by linarith)
  beta_reduce
  by_cases hyM : y ≤ M
  · rw [ite_eq_left hyM] at t' ⊢
    linarith
  · rw [ite_eq_right hyM] at t' ⊢
    linarith

/-! ### Sizes -/

/-- A sum over a stretch of columns against sizes that grow. -/
theorem fanAboveHumpFactor_sum_up {f g : ℕ → ℝ} {θ : ℝ} {s e N : ℕ} (he : e = s + N) (h : ∀ i < N, f (s + i) ≤ θ * g i) : ∑ j ∈ Finset.Ico s e, f j ≤ θ * ∑ i ∈ Finset.range N, g i := by
  subst he
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => h i (Finset.mem_range.1 hi)

/-- The same against sizes that fall. -/
theorem fanAboveHumpFactor_sum_down {f g : ℕ → ℝ} {θ : ℝ} {s e N : ℕ} (he : e = s + N) (h : ∀ i < N, f (s + i) ≤ θ * g (N - 1 - i)) : ∑ j ∈ Finset.Ico s e, f j ≤ θ * ∑ i ∈ Finset.range N, g i := by
  rw [← Finset.sum_range_reflect g N]
  exact fanAboveHumpFactor_sum_up he h

/-- **The light links together**: `9 θ (1 + q + … + q ^ m)` is at most `(β - 1) q ^ (m + 1)`. -/
theorem fanAboveHumpFactor_light {q θ β : ℝ} (hq : 1 < q) (hθ : 0 ≤ θ) (hβ : 9 * θ ≤ (β - 1) * (q - 1)) (m : ℕ) : 1 ≤ β ∧ 9 * (θ * ∑ i ∈ Finset.range (m + 1), q ^ i) ≤ (β - 1) * q ^ (m + 1) := by
  have b0 : 0 ≤ β - 1 := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) (show 0 < q - 1 by linarith)
    linarith
  have g := geom_sum_mul q (m + 1)
  have s0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), q ^ i := Finset.sum_nonneg fun i _ => pow_nonneg (by linarith) i
  have a := mul_le_mul_of_nonneg_right hβ s0
  have e : (β - 1) * (q - 1) * ∑ i ∈ Finset.range (m + 1), q ^ i = (β - 1) * (q ^ (m + 1) - 1) := by rw [← g]; ring
  rw [e] at a
  exact ⟨by linarith, by linarith⟩

/-- **All weights near the sizes, `n = 2 m + 2`**: only the end rungs have to be light; the other rungs are free. -/
theorem fanAboveHumpFactor_middle {m : ℕ} (H : RungsLadder G B (2 * m + 2) c) (b b' : Bool) (hx : x ≤ 2 * m + 2) (hy : y ≤ 2 * m + 2) {Ok : (Sym2 V → ℝ) → Prop} {q θ β : ℝ} (hq : 1 < q) (hθ : 0 ≤ θ) (hβ : 9 * θ ≤ (β - 1) * (q - 1))
    (h0 : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (first : ∀ w, Ok w → rungsRung c w 0 ≤ θ) (last : ∀ w, Ok w → rungsRung c w (2 * m + 2) ≤ θ)
    (light : ∀ w, Ok w → ∀ a j, j < 2 * m + 2 → j ≠ m + 1 → rungsSide c w a j ≤ θ * q ^ min j (2 * m + 2 - j)) (heavy : ∀ w, Ok w → ∀ a, q ^ (m + 1) ≤ rungsSide c w a (m + 1)) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) β W := by
  obtain ⟨b1, L⟩ := fanAboveHumpFactor_light hq hθ hβ m
  have SU : ∑ i ∈ Finset.range (m + 1), q ^ i = ∑ i ∈ Finset.range m, q ^ (i + 1) + 1 := by rw [Finset.sum_range_succ', pow_zero]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range (m + 1), q ^ i := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ i ∈ Finset.range m, q ^ (i + 1) := ⟨_, rfl⟩
  rw [← hS] at L SU
  rw [← hU] at SU
  have e : θ * S = θ * U + θ := by rw [SU]; ring
  by_cases h : x ≤ m + 1
  · refine fanAboveHumpFactor_plan H (M := m + 1) (by omega) h b b' hy b1 h0 fun w hw => ?_
    have l : ∀ a, ∑ j ∈ Finset.Ico 0 (m + 1), rungsSide c w a j ≤ θ * S := fun a => by
      rw [hS]
      refine fanAboveHumpFactor_sum_up (by omega) fun i hi => ?_
      have := light w hw a (0 + i) (by omega) (by omega)
      rwa [show min (0 + i) (2 * m + 2 - (0 + i)) = i by omega] at this
    have r : ∀ a, ∑ j ∈ Finset.Ico (m + 1 + 1) (2 * m + 2), rungsSide c w a j ≤ θ * U := fun a => by
      rw [hU]
      refine fanAboveHumpFactor_sum_down (N := m) (by omega) fun i hi => ?_
      have := light w hw a (m + 1 + 1 + i) (by omega) (by omega)
      rwa [show min (m + 1 + 1 + i) (2 * m + 2 - (m + 1 + 1 + i)) = m - 1 - i + 1 by omega] at this
    have g : q ^ (m + 1) ≤ fanAboveHumpFactorGap c (m + 1) w := le_min (heavy w hw false) (heavy w hw true)
    have g' := mul_le_mul_of_nonneg_left g (show 0 ≤ β - 1 by linarith)
    unfold fanAboveHumpFactorSide fanAboveHumpFactorLeft fanAboveHumpFactorRight
    linarith [l b, l false, l true, r false, r true, first w hw, last w hw]
  · -- read the ladder from its other end
    have ex : c b x = (fun a j => c a (2 * m + 2 - j)) b (2 * m + 2 - x) := by simp only [Nat.sub_sub_self hx]
    have ey : c b' y = (fun a j => c a (2 * m + 2 - j)) b' (2 * m + 2 - y) := by simp only [Nat.sub_sub_self hy]
    rw [ex, ey]
    refine fanAboveHumpFactor_plan H.turn (M := m) (by omega) (by omega) b b' (Nat.sub_le _ _) b1 h0 fun w hw => ?_
    have side : ∀ a j, j < 2 * m + 2 → rungsSide (fun a j => c a (2 * m + 2 - j)) w a j = rungsSide c w a (2 * m + 1 - j) := fun a j hj => by
      unfold rungsSide
      beta_reduce
      rw [Sym2.eq_swap, show 2 * m + 2 - (j + 1) = 2 * m + 1 - j by omega, show 2 * m + 2 - j = 2 * m + 1 - j + 1 by omega]
    have l : ∀ a, ∑ j ∈ Finset.Ico 0 m, rungsSide (fun a j => c a (2 * m + 2 - j)) w a j ≤ θ * U := fun a => by
      rw [hU]
      refine fanAboveHumpFactor_sum_up (by omega) fun i hi => ?_
      rw [side a _ (by omega)]
      have := light w hw a (2 * m + 1 - (0 + i)) (by omega) (by omega)
      rwa [show min (2 * m + 1 - (0 + i)) (2 * m + 2 - (2 * m + 1 - (0 + i))) = i + 1 by omega] at this
    have r : ∀ a, ∑ j ∈ Finset.Ico (m + 1) (2 * m + 2), rungsSide (fun a j => c a (2 * m + 2 - j)) w a j ≤ θ * S := fun a => by
      rw [hS]
      refine fanAboveHumpFactor_sum_down (N := m + 1) (by omega) fun i hi => ?_
      rw [side a _ (by omega)]
      have := light w hw a (2 * m + 1 - (m + 1 + i)) (by omega) (by omega)
      rwa [show min (2 * m + 1 - (m + 1 + i)) (2 * m + 2 - (2 * m + 1 - (m + 1 + i))) = m + 1 - 1 - i by omega] at this
    have mid : ∀ a, q ^ (m + 1) ≤ rungsSide (fun a j => c a (2 * m + 2 - j)) w a m := fun a => by
      rw [side a _ (by omega), show 2 * m + 1 - m = m + 1 by omega]
      exact heavy w hw a
    have g : q ^ (m + 1) ≤ fanAboveHumpFactorGap (fun a j => c a (2 * m + 2 - j)) m w := le_min (mid false) (mid true)
    have g' := mul_le_mul_of_nonneg_left g (show 0 ≤ β - 1 by linarith)
    have f1 : rungsRung (fun a j => c a (2 * m + 2 - j)) w 0 ≤ θ := last w hw
    have f2 : rungsRung (fun a j => c a (2 * m + 2 - j)) w (2 * m + 2) ≤ θ := by
      unfold rungsRung
      beta_reduce
      rw [Nat.sub_self]
      exact first w hw
    unfold fanAboveHumpFactorSide fanAboveHumpFactorLeft fanAboveHumpFactorRight
    linarith [l b, l false, l true, r false, r true]

end Walks

/-! ### Instances -/

/-- **One heavy gap in the middle, `n` even**: the side links outside the middle gap have any lower ends in `(0, q ^ min(j, n - j)]`, those of the middle gap at least `q ^ (n / 2)`, the rungs of the columns `0` and `n` at most `1`, the other rungs any lower ends. -/
theorem fanAboveHumpFactor_shapes {n : ℕ} (hn : 2 ≤ n) (even : n % 2 = 0) {q θ β : ℝ} (hq : 1 < q) (h1 : 1 ≤ θ) (hβ : 9 * θ ≤ (β - 1) * (q - 1)) {r : ℕ → ℝ} {σ : Bool → ℕ → ℝ} (r0 : ∀ i, 0 < r i) (s0 : ∀ a j, 0 < σ a j)
    (first : r 0 ≤ 1) (last : r n ≤ 1) (light : ∀ a j, j < n → 2 * j ≠ n → σ a j ≤ q ^ min j (n - j)) (heavy : ∀ a, q ^ (n / 2) ≤ σ a (n / 2)) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = σ a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I β W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule β) J ∧ ratio (fanAboveLastRule β) J ≤ β := by
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := n) (r := r) (α := σ false) (β := σ true) r0 (s0 false) (s0 true) h1 hx hy hne
  have side : ∀ a, ∀ j < n, rungsSide c I.lo a j = σ a j := fun a j hj => by
    cases a
    exacts [e3 j hj, e2 j hj]
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := ⟨n / 2 - 1, by omega⟩
  have half : (2 * m + 2) / 2 = m + 1 := by omega
  rw [half] at heavy
  have θ0 : 0 ≤ θ := by linarith
  have b1 := (fanAboveHumpFactor_light hq θ0 hβ m).1
  have rung : ∀ w : Sym2 (Fin I.n) → ℝ, (∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) → ∀ i ≤ 2 * m + 2, r i ≤ 1 → rungsRung c w i ≤ θ := fun w hw i hi hr => by
    have a : w s(c false i, c true i) ≤ I.hi s(c false i, c true i) := (hw _ (H.rung false hi).1).2
    have a' : I.lo s(c false i, c true i) = r i := e1 i hi
    rw [hhi, a'] at a
    exact a.trans ((mul_le_mul_of_nonneg_left hr θ0).trans (mul_one θ).le)
  have link : ∀ w : Sym2 (Fin I.n) → ℝ, (∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) → ∀ a j, j < 2 * m + 2 → σ a j ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ θ * σ a j := fun w hw a j hj => by
    have k : I.lo s(c a j, c a (j + 1)) ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ I.hi s(c a j, c a (j + 1)) := hw _ (H.side _ hj).1
    have k' : I.lo s(c a j, c a (j + 1)) = σ a j := side a j hj
    rwa [hhi, k'] at k
  obtain ⟨W, hW⟩ := fanAboveHumpFactor_middle H b b' hx hy (Ok := fun w => ∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) hq θ0 hβ (fun w hw u v huv => (I.lo_pos _ huv.1).le.trans (hw _ huv.1).1)
    (fun w hw => rung w hw 0 (Nat.zero_le _) first) (fun w hw => rung w hw _ le_rfl last)
    (fun w hw a j hj hne => (link w hw a j hj).2.trans (mul_le_mul_of_nonneg_left (light a j hj (by omega)) θ0)) fun w hw a => (heavy a).trans (link w hw a _ (by omega)).1
  rw [← g1, ← g2] at hW
  have gl : ModesGlobal I β W := opposite_global le_rfl hW fun w hw => hw
  refine ⟨I, c, H, hv, hhi, e1, side, g1, g2, ⟨W, gl⟩, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by linarith) ⟨_, gl⟩

/-- **Rungs and side links `q ^ min(j, n - j)`, every even `n ≥ 2`, any two different nodes, any `ϑ ≥ 1`**: ratio at most `β` as soon as `9 ϑ ≤ (β - 1) (q - 1)`. -/
theorem fanAboveHumpFactor_ratio {n : ℕ} (hn : 2 ≤ n) (even : n % 2 = 0) {q θ β : ℝ} (hq : 1 < q) (h1 : 1 ≤ θ) (hβ : 9 * θ ≤ (β - 1) * (q - 1)) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = q ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = q ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I β W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule β) J ∧ ratio (fanAboveLastRule β) J ≤ β :=
  fanAboveHumpFactor_shapes hn even hq h1 hβ (r := fun i => q ^ min i (n - i)) (σ := fun _ j => q ^ min j (n - j)) (fun _ => pow_pos (by linarith) _) (fun _ _ => pow_pos (by linarith) _) (by simp) (by simp) (fun _ _ _ _ => le_rfl)
    (fun _ => le_of_eq (by congr 1; omega)) b b' hx hy hne

/-- **All `q ≥ 37` with one constant**: ratio at most `39/20` for all `1 ≤ ϑ ≤ 15/4`, every even `n ≥ 2`, any two different nodes. -/
theorem fanAboveHumpFactor_all_pairs {n : ℕ} (hn : 2 ≤ n) (even : n % 2 = 0) {q θ : ℝ} (hq : 37 ≤ q) (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = q ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = q ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 :=
  fanAboveHumpFactor_ratio hn even (by linarith) h1 (by linarith) b b' hx hy hne

/-- The same as `min ϑ 2 - 1/20`, for `2 < ϑ < 941/251`, where row E2 is open. -/
theorem fanAboveHumpFactor_all_pairs_below {n : ℕ} (hn : 2 ≤ n) (even : n % 2 = 0) {q θ : ℝ} (hq : 37 ≤ q) (h1 : 2 < θ) (h2 : θ < 941 / 251) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = q ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = q ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ min θ 2 - 1 / 20 := by
  obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, -, k⟩ := fanAboveHumpFactor_all_pairs hn even hq (by linarith) (by linarith) b b' hx hy hne
  refine ⟨I, c, H, hv, h0, e1, e2, g1, g2, fun J hJ => ⟨(k J hJ).1, (k J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]; norm_num

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpFactor
