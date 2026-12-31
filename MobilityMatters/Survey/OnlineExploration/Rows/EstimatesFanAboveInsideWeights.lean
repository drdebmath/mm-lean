module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveInsideLeft
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ i` and side links up to `2 ^ j`, `ϑ ≤ 15/4`: no exception

Hub task #8090 (continues `EstimatesFanAboveInsideLeft`, #8052, and `EstimatesFanAboveInsideRest`, #8071), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is reached in full**: the case `FanAboveInsideLeftRest` is closed for `ϑ ≤ 15/4`, which goes beyond `941/251`, with the constant `1999/1000`.
**So item (2), a family that forces the ratio `2`, is impossible with these ladders for `2 < ϑ ≤ 15/4`; for other graphs, and for item (3), rungs that grow by a factor other than `2`, nothing is proved.**

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  The side link `L a j` of gap `j` on the side `a` is anything in `(0, 2 ^ j]`; rung `i` is `2 ^ i`.  Let `x` be the column of `s` and `y` that of `t`, and `e` the side of `t`.  The rule is always `fanAboveLastRule (1999 / 1000)`.

1. `fanAboveInsideWeights_ratio`: for `1 ≤ ϑ ≤ 15/4`, any two different nodes `s`, `t` and any length, the ratio is at most `1999/1000`, for every completion of the instance, **without exception**.
2. `fanAboveInsideWeights_two_ratio`: for `2 < ϑ ≤ 15/4` this is `min(ϑ, 2) - 1/1000`.

## Proof

Outside `FanAboveInsideLeftRest` this is `fanAboveInsideLeft_ratio`.  In that case let `M` be the first column behind the last heavy gap before column `y`; then `M ≥ x + 4`.  On the side of `t`, the link of gap `M - 1` is above `7/8` of its largest size, and that of gap `M - 2` below half of it; and the link of gap `M - 3` on that side, or the other link of gap `M - 1`, is below a quarter of it.
* `M ≥ x + 5`: the window of the **five** gaps before `M`, with `s` before it or in its first column (`_low_a`, `_low_b`).  The earlier files have four gaps.
* `M = x + 4`: the window of the four gaps before `M`, with `s` in its first column, on the side of `t` or on the other one (`_zero_a`, `_zero_b`, `_one_a`, `_one_b`).

In the window the robot follows a decision tree: which walk comes next depends on the weights seen so far, by comparing a link, or a linear form of the links, with a number.  The reserves `fanAboveBetweenWide` and the rest of the ladder are treated as in the earlier files.  Together there are `531` boxes and `3103` leaves: `343` and `1922` for five gaps, `112` and `655`, and `76` and `526`, for four.
The test for a tree is that of `EstimatesFanAboveInsideHigh`, with two changes, both proved right here: a walk is a number in base `16`, so that the nodes `10` and `11` of five gaps can be used, and a linear form is one number in base `2 ^ 48`, so that the kernel adds and multiplies whole forms at once.

## By computation (no theorem rests on this)

Own search program (C++, the one of #8052 with five gaps), about `1610` CPU-seconds by its own clock.  The trees, their certificates and the boxes were found by it; that they are right is proved in Lean by the kernel, where the search plays no part.
Kernel cost, measured on a scratch copy of this file, the time of the same file without the trees subtracted: about `173` CPU-seconds (peak memory of the whole file about `16` GB), against about `211` given for `EstimatesFanAboveInside` (#8000).

## Status

"Ladder" means `RungsLadder`, "weights" means `FanAboveBetweenWeights` for `fanAboveBetweenWide` (with the columns `M` and `U`), "ends `L`" means `FanAboveInsideCornerEnds`, "goal" means `FanAboveThreeGoal`; "in range" means `M ≤ y ≤ U ≤ K` for the last column `K`; "sizes" means the side links of gap `j` in `(0, 2 ^ j]` and rungs exactly `2 ^ i`.  No source has any of these; they are our own.

| Lean | content | status |
|---|---|---|
| `fanAboveInsideWeightsCheck`, `…Good`, `…Tree`, `…Box`, `FanAboveInsideWeightsDone` | the test with packed forms, the reader of trees, the bounds for five gaps, "a tree passes for all lower ends of a box" | DEFINED |
| `fanAboveInsideWeights_same`, `_leaf`, `_test` | the packed test at a leaf implies the earlier one | PROVED (hypotheses: the packed forms belong to the lists (`_same`); at most five gaps, and not the whole ladder (`_leaf`, `_test`)) |
| `fanAboveInsideWeights_tree`, `_run` | a tree that passes is a plan | PROVED (hypotheses: ladder, weights, reserves in order (`FanAboveBetweenOk`), the links in the bounds, goal, start and end placed in the window, at most five gaps; those of `_tree` are the general form of these) |
| `fanAboveInsideWeights_run_low`, `_run_out` | the same with `s` before the window or in its first column; with `s` in the window | PROVED (hypotheses: ladder, weights, `FanAboveBetweenOk`, in range, at most five gaps, the links in the bounds, the tree passes, goal; `x ≤ h` for the first column `h` of the window, or `s` at the node `v < 2 N` of the window of `N` gaps) |
| `fanAboveInsideWeights_box` | the links lie in the bounds of the box, five gaps | PROVED (hypotheses: ten pairs of bounds, weights, ends `L`, window inside the ladder, the lower ends in the box) |
| `FanAboveInsideWeightsDone.half`, `.plan` | cutting a box; trees for all parts | PROVED (hypotheses: both halves; the test for all parts) |
| `fanAboveInsideWeights_low_a`, `_low_b`, `_zero_a`, `_zero_b`, `_one_a`, `_one_b`, and the numbered parts | **the runs of the test for `15/4`** | PROVED (by the kernel; no hypotheses; for the link of gap `M - 1` on the side of `t` at least `14/16` and that of gap `M - 2` at most `8/16`; `_a`: the other link of gap `M - 1` at most `4/16`; `_b`: that link at least `4/16`, and that of gap `M - 3` on the side of `t` at most `4/16`) |
| `fanAboveInsideWeights_plan` | **`ϑ ≤ 15/4`, `M ≥ x + 4`, the case left out before** | PROVED (hypotheses: ladder, side links in `(0, 2 ^ j]`, weights, ends `L`, in range, goal; on the side of `t` the link of gap `M - 1` at least `7/8` of its largest size and that of gap `M - 2` at most half of it; that of gap `M - 3` on that side, or the other link of gap `M - 1`, at most a quarter of it) |
| `fanAboveInsideWeights_ratio` | **`1 ≤ ϑ ≤ 15/4`, any `s`, `t`, any length: ratio at most `1999/1000`** | PROVED (hypotheses: sizes, `1 ≤ ϑ ≤ 15/4`, two different nodes of the ladder) |
| `fanAboveInsideWeights_two_ratio` | **the same as `min(ϑ, 2) - 1/1000`** | PROVED (hypotheses: the same, with `2 < ϑ ≤ 15/4`) |
| none | a family of instances that forces the ratio `2` for some `ϑ < 941/251` | OPEN (not with these ladders for `2 < ϑ`) |
| none | rungs that grow by a factor `q` other than `2`, among them `1 < q < 49/20` with `2q(q + 1)/(q + 2) ≤ ϑ` | OPEN |
| none | [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | STATED ONLY: open for `5/3 < ϑ < 941/251` |

The other theorems are steps of these proofs, PROVED with the hypotheses in their statements.

## What is not covered

1. Row E2 itself for `5/3 < ϑ < 941/251`: the ladders here are one class of instances, and a bound for them does not refute the row.  (For `ϑ ≥ 941/251` it holds, by other instances: `ratio_ge_upperI`.)
2. Item (2) of the task: no family that forces the ratio `2` is given; it would need other instances.
3. Item (3) of the task: rungs that grow by another factor `q`, among them `1 < q < 49/20` with `2q(q + 1)/(q + 2) ≤ ϑ`; more generally rungs that are not exactly `2 ^ i`, and side links of gap `j` above `2 ^ j`.
4. The bound `ϑ` of row E2 for `ϑ ≤ 1999/1000`: there `1999/1000` is not below `min(ϑ, 2)`, so the ratio proved here says nothing against that bound.  The same holds for `ϑ` between `1999/1000` and `2` as far as `min(ϑ, 2) - 1/1000` is concerned: `_two_ratio` begins above `2`.
5. `ϑ > 15/4` for these ladders.
6. Ladders with rungs `2 ^ min(j, n - j)`; graphs that are not ladders; randomised algorithms; `s = t`.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInsideWeights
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanHubs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanChange
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanWays
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanApart
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanEnds
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMany
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanShared
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLight
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSizes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLong
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMiddle
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanVary
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanBell
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveThree
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveFour
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBoth
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBothFar
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBetween
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInterior
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInside
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInsideHigh
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInsideCorner
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInsideLeft

/-! ## Forms packed into numbers -/

/-- A form packed into two numbers: digit `l` of the first less digit `l` of the second, to the base `2 ^ 48`, is entry `l`. -/
def fanAboveInsideWeightsPos : List ℤ → ℕ
  | [] => 0
  | .ofNat a :: f => Nat.add a (Nat.mul (2 ^ 48) (fanAboveInsideWeightsPos f))
  | .negSucc _ :: f => Nat.mul (2 ^ 48) (fanAboveInsideWeightsPos f)

def fanAboveInsideWeightsNeg : List ℤ → ℕ
  | [] => 0
  | .ofNat _ :: f => Nat.mul (2 ^ 48) (fanAboveInsideWeightsNeg f)
  | .negSucc a :: f => Nat.add (Nat.succ a) (Nat.mul (2 ^ 48) (fanAboveInsideWeightsNeg f))

/-- The passages of a walk, packed. -/
def fanAboveInsideWeightsWay (N : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | u, v :: p => Nat.add (2 ^ (48 * fanAboveFourLink N u v)) (fanAboveInsideWeightsWay N v p)

/-- **`f` is packed into `P` and `Q`**, with digits at most `b`. -/
def FanAboveInsideWeightsPack (n b : ℕ) (f : List ℤ) (P Q : ℕ) : Prop :=
  ∃ a c : ℕ → ℕ, P = ∑ l ∈ Finset.range n, a l * (2 ^ 48) ^ l ∧ Q = ∑ l ∈ Finset.range n, c l * (2 ^ 48) ^ l ∧ (∀ l < n, a l ≤ b ∧ c l ≤ b) ∧ ∀ l, f.getD l 0 = if l < n then (a l : ℤ) - c l else 0

section Pack

variable {n b b' N : ℕ} {f g : List ℤ} {P Q P' Q' : ℕ}

theorem FanAboveInsideWeightsPack.add (h : FanAboveInsideWeightsPack n b f P Q) (h' : FanAboveInsideWeightsPack n b' g P' Q') : FanAboveInsideWeightsPack n (b + b') (fanAboveFourAdd f g) (P + P') (Q + Q') := by
  obtain ⟨a, c, rfl, rfl, h3, h4⟩ := h
  obtain ⟨a', c', rfl, rfl, h3', h4'⟩ := h'
  refine ⟨fun l => a l + a' l, fun l => c l + c' l, ?_, ?_, fun l hl => ⟨Nat.add_le_add (h3 l hl).1 (h3' l hl).1, Nat.add_le_add (h3 l hl).2 (h3' l hl).2⟩, fun l => ?_⟩
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  · rw [fanAboveFour_add, h4, h4']
    split_ifs
    · push_cast; ring
    · rfl

theorem FanAboveInsideWeightsPack.mul (z : ℕ) (h : FanAboveInsideWeightsPack n b f P Q) : FanAboveInsideWeightsPack n (z * b) (fanAboveFourMul z f) (z * P) (z * Q) := by
  obtain ⟨a, c, rfl, rfl, h3, h4⟩ := h
  refine ⟨fun l => z * a l, fun l => z * c l, ?_, ?_, fun l hl => ⟨Nat.mul_le_mul_left _ (h3 l hl).1, Nat.mul_le_mul_left _ (h3 l hl).2⟩, fun l => ?_⟩
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  · rw [fanAboveFour_mul, h4]
    split_ifs
    · push_cast; ring
    · simp

theorem FanAboveInsideWeightsPack.neg (h : FanAboveInsideWeightsPack n b f P Q) : FanAboveInsideWeightsPack n b (fanAboveFourMul (-1) f) Q P := by
  obtain ⟨a, c, h1, h2, h3, h4⟩ := h
  refine ⟨c, a, h2, h1, fun l hl => (h3 l hl).symm, fun l => ?_⟩
  rw [fanAboveFour_mul, h4]
  split_ifs
  · ring
  · simp

theorem FanAboveInsideWeightsPack.mono (h : FanAboveInsideWeightsPack n b f P Q) (hb : b ≤ b') : FanAboveInsideWeightsPack n b' f P Q := by
  obtain ⟨a, c, h1, h2, h3, h4⟩ := h
  exact ⟨a, c, h1, h2, fun l hl => ⟨(h3 l hl).1.trans hb, (h3 l hl).2.trans hb⟩, h4⟩

theorem fanAboveInsideWeights_pack_nil : FanAboveInsideWeightsPack n 0 [] 0 0 :=
  ⟨fun _ => 0, fun _ => 0, by simp, by simp, fun _ _ => ⟨le_rfl, le_rfl⟩, fun l => by simp⟩

theorem fanAboveInsideWeights_pack_one {k z : ℕ} (hk : k < n) : FanAboveInsideWeightsPack n z (List.replicate k 0 ++ [(z : ℤ)]) (z * (2 ^ 48) ^ k) 0 := by
  refine ⟨fun l => if l = k then z else 0, fun _ => 0, ?_, by simp, fun l _ => ⟨by beta_reduce; split_ifs <;> omega, Nat.zero_le _⟩, fun l => ?_⟩
  · rw [Finset.sum_eq_single k (fun l _ h => by beta_reduce; rw [ite_eq_right h, Nat.zero_mul]) fun h => absurd (Finset.mem_range.2 hk) h]
    beta_reduce; rw [ite_eq_left rfl]
  · beta_reduce
    rcases lt_trichotomy l k with h | rfl | h
    · rw [List.getD_append _ _ _ _ (by simpa using h), ite_eq_left (show l < n by omega), ite_eq_right (show ¬ l = k by omega)]
      simp [h]
    · rw [List.getD_append_right _ _ _ _ (by simp), ite_eq_left hk, ite_eq_left (rfl : l = l)]; simp
    · rw [List.getD_eq_default _ _ (by simp; omega), ite_eq_right (show ¬ l = k by omega)]; simp

/-- A walk is packed. -/
theorem fanAboveInsideWeights_pack_way : ∀ (p : List ℕ) (u : ℕ), u < 2 * N + 2 → fanAboveFourWalkOk N u p = true → FanAboveInsideWeightsPack (3 * N + 2) p.length (fanAboveFourWalk N u p) (fanAboveInsideWeightsWay N u p) 0
  | [], _, _, _ => fanAboveInsideWeights_pack_nil
  | v :: p, u, hu, h => by
    rw [fanAboveFourWalkOk, Bool.and_eq_true] at h
    have link : fanAboveFourLink N u v < 3 * N + 2 := by
      have := h.1
      unfold fanAboveFourNext at this
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at this
      unfold fanAboveFourLink
      split_ifs <;> omega
    have hv : v < 2 * N + 2 := by
      have := h.1
      unfold fanAboveFourNext at this
      simp only [Bool.and_eq_true, decide_eq_true_iff] at this
      exact this.1.2
    obtain ⟨a, c, h1, h2, h3, h4⟩ := (fanAboveInsideWeights_pack_one (z := 1) link).add (fanAboveInsideWeights_pack_way p v hv h.2)
    refine ⟨a, c, ?_, by simpa using h2, fun l hl => ⟨(h3 l hl).1.trans (by simp [Nat.add_comm]), (h3 l hl).2.trans (by simp [Nat.add_comm])⟩, fun l => ?_⟩
    · rw [← h1, fanAboveInsideWeightsWay, Nat.add_eq, pow_mul, Nat.one_mul]
    · rw [← h4, fanAboveFourWalk, fanAboveFour_bump, fanAboveFour_add, add_comm]
      congr 1
      rcases lt_trichotomy l (fanAboveFourLink N u v) with h | h | h
      · rw [List.getD_append _ _ _ _ (by simpa using h), ite_eq_right (by omega)]; simp [h]
      · rw [h, List.getD_append_right _ _ _ _ (by simp), ite_eq_left rfl]; simp
      · rw [List.getD_eq_default _ _ (by simp; omega), ite_eq_right (by omega)]

/-- A form with small entries is packed. -/
theorem fanAboveInsideWeights_pack_list : ∀ (n : ℕ) (f : List ℤ), f.length ≤ n → (f.all fun a => Nat.ble a.natAbs b) = true → FanAboveInsideWeightsPack n b f (fanAboveInsideWeightsPos f) (fanAboveInsideWeightsNeg f)
  | n, [], _, _ => fanAboveInsideWeights_pack_nil.mono (Nat.zero_le _)
  | n + 1, z :: f, hl, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨a, c, h1, h2, h3, h4⟩ := fanAboveInsideWeights_pack_list n f (by simpa using hl) h.2
    have zb := Nat.le_of_ble_eq_true h.1
    have shift : ∀ (a : ℕ → ℕ) (t : ℕ), ∑ l ∈ Finset.range (n + 1), (fun l => Nat.casesOn l t a : ℕ → ℕ) l * (2 ^ 48) ^ l = t + 2 ^ 48 * ∑ l ∈ Finset.range n, a l * (2 ^ 48) ^ l := fun a t => by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun l _ => by simp only [pow_succ]; ring
    refine ⟨fun l => Nat.casesOn l z.toNat a, fun l => Nat.casesOn l (-z).toNat c, ?_, ?_, fun l hl => ?_, fun l => ?_⟩
    · rw [shift, ← h1]; cases z <;> simp [fanAboveInsideWeightsPos, Int.toNat]
    · rw [shift, ← h2]
      cases z with
      | ofNat z =>
        have e : (-(Int.ofNat z)).toNat = 0 := by simp
        rw [e]; simp [fanAboveInsideWeightsNeg]
      | negSucc z => simp [fanAboveInsideWeightsNeg, Int.neg_negSucc]
    · cases l with
      | zero => exact ⟨by change z.toNat ≤ b; omega, by change (-z).toNat ≤ b; omega⟩
      | succ l => exact h3 l (by omega)
    · cases l with
      | zero => rw [ite_eq_left (Nat.succ_pos n)]; change z = (z.toNat : ℤ) - ((-z).toNat : ℤ); omega
      | succ l =>
        rw [List.getD_cons_succ, h4]
        by_cases hl : l < n
        · rw [ite_eq_left hl, ite_eq_left (by omega)]
        · rw [ite_eq_right hl, ite_eq_right (by omega)]

/-- The digits can be read off one after the other. -/
theorem fanAboveInsideWeights_digits : ∀ (n : ℕ) (a : ℕ → ℕ), (∀ l < n + 1, a l < 2 ^ 48) → (∑ l ∈ Finset.range (n + 1), a l * (2 ^ 48) ^ l) % 2 ^ 48 = a 0 ∧ (∑ l ∈ Finset.range (n + 1), a l * (2 ^ 48) ^ l) / 2 ^ 48 = ∑ l ∈ Finset.range n, a (l + 1) * (2 ^ 48) ^ l := by
  intro n a h
  have e : ∑ l ∈ Finset.range (n + 1), a l * (2 ^ 48) ^ l = a 0 + 2 ^ 48 * ∑ l ∈ Finset.range n, a (l + 1) * (2 ^ 48) ^ l := by
    rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun l _ => by rw [pow_succ]; ring
  rw [e]
  have := h 0 (Nat.succ_pos n)
  generalize ∑ l ∈ Finset.range n, a (l + 1) * (2 ^ 48) ^ l = X
  constructor <;> omega

theorem fanAboveInsideWeights_digit : ∀ (l n : ℕ) (a : ℕ → ℕ), (∀ l < n, a l < 2 ^ 48) → l < n → (∑ l ∈ Finset.range n, a l * (2 ^ 48) ^ l) / (2 ^ 48) ^ l % 2 ^ 48 = a l
  | 0, n + 1, a, h, _ => by rw [pow_zero, Nat.div_one]; exact (fanAboveInsideWeights_digits n a h).1
  | l + 1, n + 1, a, h, hl => by
    rw [pow_succ' (2 ^ 48) l, ← Nat.div_div_eq_div_mul, (fanAboveInsideWeights_digits n a h).2]
    exact fanAboveInsideWeights_digit l n (fun l => a (l + 1)) (fun k hk => h _ (by omega)) (by omega)

end Pack

/-! ## The entries of a packed form -/

/-- `f n`; the kernel computes `n` before it goes on, since it has to know which case holds. -/
noncomputable def fanAboveInsideWeightsNow {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem fanAboveInsideWeights_now {α : Type} (n : ℕ) (f : ℕ → α) : fanAboveInsideWeightsNow n f = f n := by cases n <;> rfl

/-- `fanAboveInsideHighTop` for the difference of `x` and `y`, which are already multiplied by `1000`; `y` also has the passages of the tour. -/
def fanAboveInsideWeightsTop (b : ℕ × ℕ) (x y : ℕ) : ℕ := bif Nat.ble y x then Nat.add fanAboveFourShift (Nat.mul (Nat.sub x y) b.2) else Nat.sub fanAboveFourShift (Nat.mul (Nat.sub y x) b.1)

/-- `fanAboveInsideHighLinks` for a packed form; `u` and `v` are `1999` and `3998` times the sum of its weights. -/
noncomputable def fanAboveInsideWeightsLinks (u v n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ) (fun _ _ _ r => r) (fun _ ih bx P Q r =>
    fanAboveInsideWeightsNow (Nat.mul 1000 (Nat.mod P (2 ^ 48))) fun x => fanAboveInsideWeightsNow (Nat.mul 1000 (Nat.mod Q (2 ^ 48))) fun y =>
    fanAboveInsideWeightsNow (fanAboveInsideWeightsTop (bx.headD (0, 0)) x y) fun a =>
    fanAboveInsideWeightsNow (fanAboveInsideWeightsTop (bx.headD (0, 0)) x (Nat.add y u)) fun b =>
    fanAboveInsideWeightsNow (fanAboveInsideWeightsTop (bx.headD (0, 0)) x (Nat.add y v)) fun c =>
    fanAboveInsideWeightsNow (Nat.div P (2 ^ 48)) fun P => fanAboveInsideWeightsNow (Nat.div Q (2 ^ 48)) fun Q => a :: b :: c :: ih bx.tail P Q r) n

/-- `x - y + u z + fanAboveFourShift`, at least `0`. -/
def fanAboveInsideWeightsMore (x y u : ℕ) : ℤ → ℕ
  | .ofNat n => Nat.sub (Nat.add (Nat.add fanAboveFourShift x) (Nat.mul u n)) y
  | .negSucc n => Nat.sub (Nat.add fanAboveFourShift x) (Nat.add y (Nat.mul u (Nat.succ n)))

/-- `fanAboveInsideHighCost` for a packed form `f.1`, `f.2.1` with the sum `f.2.2` of its weights. -/
noncomputable def fanAboveInsideWeightsCost (Δ : FanAboveBetweenData) (J : FanAboveBothJob) (r q : ℕ) (bx : List (ℕ × ℕ)) (f : ℕ × ℕ × ℕ) : List ℕ :=
  fanAboveInsideWeightsNow f.1 fun P => fanAboveInsideWeightsNow f.2.1 fun Q => fanAboveInsideWeightsNow f.2.2 fun u => fanAboveInsideWeightsNow (Nat.mul 1999 u) fun v => fanAboveInsideWeightsNow (Nat.mul 3998 u) fun w =>
  fanAboveInsideWeightsNow (Nat.mul 1000 (Nat.mod (Nat.div P ((2 ^ 48) ^ (3 * J.N + 1))) (2 ^ 48))) fun x => fanAboveInsideWeightsNow (Nat.mul 1000 (Nat.mod (Nat.div Q ((2 ^ 48) ^ (3 * J.N + 1))) (2 ^ 48))) fun y =>
  fanAboveInsideWeightsLinks v w (3 * J.N) bx P Q (([(0, false), (0, true), (1, false), (1, true)].map fun i => fanAboveInsideWeightsMore x y (Nat.mul u (2 ^ J.N)) (Δ.tail false i.1 i.2)) ++
    [(0, false), (0, true), (1, false), (1, true)].map fun i => fanAboveInsideWeightsMore 0 0 u (Δ.front (if !J.low && Nat.beq q 1 then 1 else 0) ((i.1 + fanAboveBothKey J r q) % 2) i.2))

/-- `fanAboveInsideHighLeaf` for packed forms. -/
noncomputable def fanAboveInsideWeightsLeaf (Δ : FanAboveBetweenData) (J : FanAboveBothJob) (r q : ℕ) (bx : List (ℕ × ℕ)) (fs : List (ℕ × ℕ × ℕ)) : Bool :=
  fs.all (fun f => Nat.ble 1 f.2.2 && Nat.beq (Nat.mod (Nat.div f.1 ((2 ^ 48) ^ (3 * J.N))) (2 ^ 48)) (Nat.add (Nat.mul q f.2.2) (Nat.mod (Nat.div f.2.1 ((2 ^ 48) ^ (3 * J.N))) (2 ^ 48)))) &&
  ((fs.map (fanAboveInsideWeightsCost Δ J r q bx)).all fanAboveInsideSmall && (fanAboveInsideHighOne J.N J.s J.t).all fun X => fanAboveInsideHighDear ((3 * J.N + 2) * fanAboveFourShift) X (fs.map (fanAboveInsideWeightsCost Δ J r q bx)))

/-- `fanAboveInsideHighTest` for packed forms. -/
noncomputable def fanAboveInsideWeightsTest (Δ : FanAboveBetweenData) (J : FanAboveBothJob) (r : ℕ) (bx : List (ℕ × ℕ)) (fs : List (ℕ × ℕ × ℕ)) : Bool :=
  J.goal r && (fanAboveInsideWeightsLeaf Δ J r 1 bx fs || (!J.low && fanAboveInsideWeightsLeaf Δ J r 2 bx fs))

/-- `f` is the packed form `p`. -/
def FanAboveInsideWeightsForm (N : ℕ) (p : ℕ × ℕ × ℕ) (f : List ℤ × ℕ) : Prop := p.2.2 = f.2 ∧ ∃ b < 2 ^ 48, FanAboveInsideWeightsPack (3 * N + 2) b f.1 p.1 p.2.1

section Entries

variable {Δ : FanAboveBetweenData} {J : FanAboveBothJob} {bx : List (ℕ × ℕ)} {r q : ℕ}

theorem fanAboveInsideWeights_top (b : ℕ × ℕ) (a c m : ℕ) : fanAboveInsideWeightsTop b (Nat.mul 1000 a) (Nat.add (Nat.mul 1000 c) m) = fanAboveInsideHighTop b m ((a : ℤ) - c) := by
  rw [fanAboveInsideHigh_top]
  unfold fanAboveInsideWeightsTop fanAboveFourTop
  generalize fanAboveFourShift = S
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  cases g : Nat.ble (1000 * c + m) (1000 * a)
  · have g : ¬ 1000 * c + m ≤ 1000 * a := fun h => by rw [Nat.ble_eq_true_of_le h] at g; simp at g
    rw [Bool.cond_false, ite_eq_right (by omega), show (1000 * ((a : ℤ) - c) - m) = -((1000 * c + m - 1000 * a : ℕ) : ℤ) by omega, Int.neg_mul, ← Nat.cast_mul]
    omega
  · have g := Nat.le_of_ble_eq_true g
    rw [Bool.cond_true, ite_eq_left (by omega), show (1000 * ((a : ℤ) - c) - m) = ((1000 * a - (1000 * c + m) : ℕ) : ℤ) by omega, ← Nat.cast_mul]
    omega

theorem fanAboveInsideWeights_links {u : ℕ} : ∀ (n k : ℕ) (bx : List (ℕ × ℕ)) (f : List ℤ) (a c : ℕ → ℕ) (r : List ℕ), (∀ l < n + k, a l < 2 ^ 48 ∧ c l < 2 ^ 48) → (∀ l < n, f.getD l 0 = (a l : ℤ) - c l) →
    fanAboveInsideWeightsLinks (Nat.mul 1999 u) (Nat.mul 3998 u) n bx (∑ l ∈ Finset.range (n + k), a l * (2 ^ 48) ^ l) (∑ l ∈ Finset.range (n + k), c l * (2 ^ 48) ^ l) r = fanAboveInsideHighLinks u n bx f r
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, k, bx, f, a, c, r, h, hf => by
    rw [show n + 1 + k = n + k + 1 by omega] at h ⊢
    obtain ⟨a1, a2⟩ := fanAboveInsideWeights_digits (n + k) a fun l hl => (h l hl).1
    obtain ⟨c1, c2⟩ := fanAboveInsideWeights_digits (n + k) c fun l hl => (h l hl).2
    have ih := fanAboveInsideWeights_links (u := u) n k bx.tail f.tail (fun l => a (l + 1)) (fun l => c (l + 1)) r (fun l hl => h _ (by omega)) fun l hl => by
      rw [← hf (l + 1) (by omega)]; cases f <;> simp
    have e : f.headD 0 = (a 0 : ℤ) - c 0 := by rw [← hf 0 (Nat.succ_pos n)]; cases f <;> simp
    have step : ∀ (v w : ℕ) (P Q : ℕ), fanAboveInsideWeightsLinks v w (n + 1) bx P Q r = fanAboveInsideWeightsTop (bx.headD (0, 0)) (Nat.mul 1000 (P % 2 ^ 48)) (Nat.mul 1000 (Q % 2 ^ 48)) :: fanAboveInsideWeightsTop (bx.headD (0, 0)) (Nat.mul 1000 (P % 2 ^ 48)) (Nat.add (Nat.mul 1000 (Q % 2 ^ 48)) v) ::
        fanAboveInsideWeightsTop (bx.headD (0, 0)) (Nat.mul 1000 (P % 2 ^ 48)) (Nat.add (Nat.mul 1000 (Q % 2 ^ 48)) w) :: fanAboveInsideWeightsLinks v w n bx.tail (P / 2 ^ 48) (Q / 2 ^ 48) r := fun v w P Q => by
      unfold fanAboveInsideWeightsLinks
      simp only [fanAboveInsideWeights_now]
      rfl
    have old : fanAboveInsideHighLinks u (n + 1) bx f r = fanAboveInsideHighTop (bx.headD (0, 0)) 0 (f.headD 0) :: fanAboveInsideHighTop (bx.headD (0, 0)) (Nat.mul 1999 u) (f.headD 0) :: fanAboveInsideHighTop (bx.headD (0, 0)) (Nat.mul 3998 u) (f.headD 0) :: fanAboveInsideHighLinks u n bx.tail f.tail r := rfl
    rw [step, old, a1, a2, c1, c2, ih, e, ← fanAboveInsideWeights_top, ← fanAboveInsideWeights_top, ← fanAboveInsideWeights_top]
    rfl

theorem fanAboveInsideWeights_more (x y u : ℕ) (z : ℤ) : fanAboveInsideWeightsMore x y u z = ((x : ℤ) - y + u * z + (fanAboveFourShift : ℤ)).toNat := by
  cases z with
  | ofNat n =>
    simp only [fanAboveInsideWeightsMore, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast]
    rw [← Nat.cast_mul]; omega
  | negSucc n =>
    simp only [fanAboveInsideWeightsMore, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
    rw [Int.negSucc_eq, Int.mul_neg, show ((u : ℤ) * ((n : ℤ) + 1)) = ((u * (n + 1) : ℕ) : ℤ) by push_cast; ring]; omega

/-- **A packed form has the same costs.** -/
theorem fanAboveInsideWeights_cost {p : ℕ × ℕ × ℕ} {f : List ℤ × ℕ} (h : FanAboveInsideWeightsForm J.N p f) : fanAboveInsideWeightsCost Δ J r q bx p = fanAboveInsideHighCost Δ J r q bx f := by
  obtain ⟨h0, b, hb, a, c, h1, h2, h3, h4⟩ := h
  have d1 := fanAboveInsideWeights_digit (3 * J.N + 1) (3 * J.N + 2) a (fun l hl => (h3 l hl).1.trans_lt hb) (by omega)
  have d2 := fanAboveInsideWeights_digit (3 * J.N + 1) (3 * J.N + 2) c (fun l hl => (h3 l hl).2.trans_lt hb) (by omega)
  unfold fanAboveInsideWeightsCost fanAboveInsideHighCost
  simp only [fanAboveInsideWeights_now]
  have md : ∀ a b, Nat.mod a b = a % b := fun _ _ => rfl
  have dv : ∀ a b, Nat.div a b = a / b := fun _ _ => rfl
  simp only [md, dv]
  rw [h0, h1, h2, d1, d2, fanAboveInsideWeights_links (3 * J.N) 2 bx f.1 a c _ (fun l hl => ⟨(h3 l hl).1.trans_lt hb, (h3 l hl).2.trans_lt hb⟩) fun l hl => by rw [h4, ite_eq_left (by omega)]]
  congr 2
  · refine List.map_congr_left fun i _ => ?_
    rw [fanAboveInsideWeights_more, h4, ite_eq_left (by omega)]
    congr 1
    simp only [Nat.mul_eq]; push_cast; ring
  · refine List.map_congr_left fun i _ => ?_
    rw [fanAboveInsideWeights_more]
    congr 1
    push_cast; ring

/-- **The test for packed forms is the one for forms.** -/
theorem fanAboveInsideWeights_same {ps : List (ℕ × ℕ × ℕ)} {fs : List (List ℤ × ℕ)} (h : List.Forall₂ (FanAboveInsideWeightsForm J.N) ps fs) : fanAboveInsideWeightsTest Δ J r bx ps = true → fanAboveInsideHighTest Δ J r bx fs = true := by
  have cost : ∀ q, ps.map (fanAboveInsideWeightsCost Δ J r q bx) = fs.map (fanAboveInsideHighCost Δ J r q bx) := fun q => by
    induction h with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, List.map_cons, ih, fanAboveInsideWeights_cost h]
  have first : ∀ q : ℕ, (ps.all fun f => Nat.ble 1 f.2.2 && Nat.beq (Nat.mod (Nat.div f.1 ((2 ^ 48) ^ (3 * J.N))) (2 ^ 48)) (Nat.add (Nat.mul q f.2.2) (Nat.mod (Nat.div f.2.1 ((2 ^ 48) ^ (3 * J.N))) (2 ^ 48)))) = true → (fs.all fun f => Nat.ble 1 f.2 && decide (f.1.getD (3 * J.N) 0 = q * f.2)) = true := fun q => by
    clear cost
    induction h with
    | nil => exact id
    | cons h _ ih =>
      rw [List.all_cons, List.all_cons, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      rintro ⟨⟨o1, o2⟩, o3⟩
      obtain ⟨h0, b, hb, a, c, h1, h2, h3, h4⟩ := h
      refine ⟨⟨by rw [← h0]; exact o1, decide_eq_true ?_⟩, ih o3⟩
      have o2 := Nat.eq_of_beq_eq_true o2
      have md : ∀ a b, Nat.mod a b = a % b := fun _ _ => rfl
      have dv : ∀ a b, Nat.div a b = a / b := fun _ _ => rfl
      simp only [md, dv, Nat.add_eq, Nat.mul_eq] at o2
      rw [h1, h2, fanAboveInsideWeights_digit (3 * J.N) (3 * J.N + 2) a (fun l hl => (h3 l hl).1.trans_lt hb) (by omega), fanAboveInsideWeights_digit (3 * J.N) (3 * J.N + 2) c (fun l hl => (h3 l hl).2.trans_lt hb) (by omega), h0] at o2
      rw [h4, ite_eq_left (by omega), o2]
      push_cast; ring
  have leaf : ∀ q, fanAboveInsideWeightsLeaf Δ J r q bx ps = true → fanAboveInsideHighLeaf Δ J r q bx fs = true := fun q ok => by
    unfold fanAboveInsideWeightsLeaf at ok
    unfold fanAboveInsideHighLeaf
    rw [Bool.and_eq_true] at ok ⊢
    rw [cost] at ok
    exact ⟨first q ok.1, ok.2⟩
  intro ok
  unfold fanAboveInsideWeightsTest at ok
  unfold fanAboveInsideHighTest
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1, ok.2.imp (leaf 1) (And.imp_right (leaf 2))⟩

end Entries

/-! ## Trees with long walks and packed forms -/

/-- The nodes of a way, written as the hexadecimal digits of a number, the first one last, with a `1` in front. -/
def fanAboveInsideWeightsDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n < 16 then [] else n % 16 :: fanAboveInsideWeightsDigits k (n / 16)

theorem fanAboveInsideWeights_length : ∀ k n, (fanAboveInsideWeightsDigits k n).length ≤ k
  | 0, _ => le_rfl
  | k + 1, n => by
    unfold fanAboveInsideWeightsDigits
    split_ifs
    · simp
    · simpa using fanAboveInsideWeights_length k (n / 16)

/-- The passages for the choice `i`: the last list belongs to the lowest digit of `i`. -/
def fanAboveInsideWeightsPick : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | s :: S, i => Nat.add (s.getD (Nat.mod i s.length) 0) (fanAboveInsideWeightsPick S (Nat.div i s.length))

/-- The weighted sum of walks; `A` is the part without a choice. -/
def fanAboveInsideWeightsWalks (A : ℕ) (S : List (List ℕ)) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | m :: c => Nat.add (Nat.mul m.2 (Nat.add A (fanAboveInsideWeightsPick S m.1))) (fanAboveInsideWeightsWalks A S c)

/-- The weighted sum of the constraints, both parts. -/
def fanAboveInsideWeightsCapsPos : List ℕ → List (ℕ × ℕ) → ℕ
  | z :: c, p :: Cs => Nat.add (Nat.mul z p.1) (fanAboveInsideWeightsCapsPos c Cs)
  | _, _ => 0

def fanAboveInsideWeightsCapsNeg : List ℕ → List (ℕ × ℕ) → ℕ
  | z :: c, p :: Cs => Nat.add (Nat.mul z p.2) (fanAboveInsideWeightsCapsNeg c Cs)
  | _, _ => 0

/-- The packed form of a certificate. -/
def fanAboveInsideWeightsSum (A : ℕ) (S : List (List ℕ)) (Cs : List (ℕ × ℕ)) (c : List (ℕ × ℕ) × List ℕ) : ℕ × ℕ × ℕ :=
  (Nat.add (fanAboveInsideWeightsWalks A S c.1) (fanAboveInsideWeightsCapsPos c.2 Cs), fanAboveInsideWeightsCapsNeg c.2 Cs, (c.1.map fun m => m.2).sum)

/-- `-z` in the last place of a form with `k` other places. -/
def fanAboveInsideWeightsConstPos (k : ℕ) : ℤ → ℕ
  | .ofNat _ => 0
  | .negSucc a => Nat.mul (Nat.succ a) ((2 ^ 48) ^ k)

def fanAboveInsideWeightsConstNeg (k : ℕ) : ℤ → ℕ
  | .ofNat a => Nat.mul a ((2 ^ 48) ^ k)
  | .negSucc _ => 0

/-- **The test for a tree**, as `fanAboveInsideHighCheck`; the walks are read with `fanAboveInsideWeightsDigits`, so that windows of five gaps (nodes `0` to `11`) can be used, and the forms are packed: `A` and `S` are the walks so far, `k` their number, and `Cs` the constraints. -/
noncomputable def fanAboveInsideWeightsCheck (N : ℕ) (F : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Bool) : FanAboveFourTree → ℕ → List ℕ → Bool → List (ℕ × ℕ) → ℕ → ℕ → List (List ℕ) → List (ℕ × ℕ) → Bool
  | .cut l z L R, v, vis, low, bx, k, A, S, Cs => fanAboveFourSeen N false vis l &&
      (fanAboveInsideWeightsCheck N F L v vis low (bx.set l ((bx.getD l (0, 0)).1, z)) k A S Cs && fanAboveInsideWeightsCheck N F R v vis low (bx.set l (z, (bx.getD l (0, 0)).2)) k A S Cs)
  | .split f z L R, v, vis, low, bx, k, A, S, Cs => (fanAboveFourKnown N false vis f [] && (Nat.ble f.length (3 * N + 2) && ((f.all fun a => Nat.ble a.natAbs (2 ^ 20)) && Nat.ble z.natAbs (2 ^ 20)))) &&
      (fanAboveInsideWeightsCheck N F L v vis low bx k A S (Cs ++ [(Nat.add (fanAboveInsideWeightsNeg f) (fanAboveInsideWeightsConstNeg (3 * N + 1) z), Nat.add (fanAboveInsideWeightsPos f) (fanAboveInsideWeightsConstPos (3 * N + 1) z))]) &&
        fanAboveInsideWeightsCheck N F R v vis low bx k A S (Cs ++ [(Nat.add (fanAboveInsideWeightsPos f) (fanAboveInsideWeightsConstPos (3 * N + 1) z), Nat.add (fanAboveInsideWeightsNeg f) (fanAboveInsideWeightsConstNeg (3 * N + 1) z))]))
  | .go ps T, v, vis, low, bx, k, A, S, Cs =>
      let qs := ps.map (fanAboveInsideWeightsDigits 20)
      let q := qs.headD []
      let g := fanAboveFourWalk N v q
      let r := fanAboveFourWalkEnd v q
      !qs.isEmpty && qs.all (fun p => fanAboveFourWalkOk N v p && Nat.beq (fanAboveFourWalkEnd v p) r && (Nat.beq qs.length 1 || fanAboveFourKnown N false vis (fanAboveFourWalk N v p) g)) &&
        fanAboveInsideWeightsCheck N F T r ((if qs.length = 1 then q else [r]) ++ vis) (low || decide (0 < g.getD (3 * N) 0)) bx (k + 1) (if qs.length = 1 then Nat.add (fanAboveInsideWeightsWay N v q) A else A) (if qs.length = 1 then S else (qs.map (fanAboveInsideWeightsWay N v)) :: S) Cs
  | .done ps cs, v, vis, low, bx, k, A, S, Cs =>
      let qs := ps.map (fanAboveInsideWeightsDigits 20)
      let q := qs.headD []
      let g := fanAboveFourWalk N v q
      let r := fanAboveFourWalkEnd v q
      !qs.isEmpty && qs.all (fun p => fanAboveFourWalkOk N v p && Nat.beq (fanAboveFourWalkEnd v p) r && (Nat.beq qs.length 1 || fanAboveFourKnown N false vis (fanAboveFourWalk N v p) g) && (List.range (2 * N + 2)).all fun u => vis.contains u || p.contains u) &&
        (low || decide (0 < g.getD (3 * N) 0)) && (cs.all (fun c => Nat.ble (((c.1.map fun m => m.2).sum * (k + 1) + c.2.sum) * 2 ^ 21 + 1) (2 ^ 48)) &&
        F r bx (cs.map (fanAboveInsideWeightsSum (if qs.length = 1 then Nat.add (fanAboveInsideWeightsWay N v q) A else A) (if qs.length = 1 then S else (qs.map (fanAboveInsideWeightsWay N v)) :: S) Cs)))

/-- A tree passes the test, with the bounds `bx` at the start. -/
noncomputable def fanAboveInsideWeightsGood (Δ : FanAboveBetweenData) (J : FanAboveBothJob) (bx : List (ℕ × ℕ)) (T : FanAboveFourTree) : Bool :=
  fanAboveInsideWeightsCheck J.N (fanAboveInsideWeightsTest Δ J) T J.start [J.start] false bx 0 0 [] []

section Sums

variable {N k A : ℕ} {S : List (List ℕ)} {Cs : List (ℕ × ℕ)} {x : ℕ → ℝ} {C : ℝ}

theorem fanAboveInsideWeights_walks (h : ∀ i, ∃ f, FanAboveInsideWeightsPack (3 * N + 2) (k * 2 ^ 21) f (Nat.add A (fanAboveInsideWeightsPick S i)) 0 ∧ C ≤ fanAboveFourEv N x f) :
    ∀ c : List (ℕ × ℕ), ∃ f, FanAboveInsideWeightsPack (3 * N + 2) ((c.map fun m => m.2).sum * (k * 2 ^ 21)) f (fanAboveInsideWeightsWalks A S c) 0 ∧ ((c.map fun m => m.2).sum : ℕ) * C ≤ fanAboveFourEv N x f
  | [] => ⟨[], fanAboveInsideWeights_pack_nil.mono (Nat.zero_le _), by simp [fanAboveFour_ev_nil]⟩
  | m :: c => by
    obtain ⟨f, h1, h2⟩ := h m.1
    obtain ⟨g, h3, h4⟩ := fanAboveInsideWeights_walks h c
    refine ⟨fanAboveFourAdd (fanAboveFourMul (m.2 : ℕ) f) g, ?_, ?_⟩
    · have := (h1.mul m.2).add h3
      rw [Nat.mul_zero, Nat.zero_add] at this
      exact this.mono (by rw [List.map_cons, List.sum_cons, Nat.add_mul])
    · rw [fanAboveFour_ev_add, fanAboveFour_ev_mul, List.map_cons, List.sum_cons]
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) m.2)
      push_cast; push_cast at h4; linarith

theorem fanAboveInsideWeights_caps : ∀ (c : List ℕ) (Cs : List (ℕ × ℕ)), (∀ p ∈ Cs, ∃ f, FanAboveInsideWeightsPack (3 * N + 2) (2 ^ 21) f p.1 p.2 ∧ 0 ≤ fanAboveFourEv N x f) →
    ∃ f, FanAboveInsideWeightsPack (3 * N + 2) (c.sum * 2 ^ 21) f (fanAboveInsideWeightsCapsPos c Cs) (fanAboveInsideWeightsCapsNeg c Cs) ∧ 0 ≤ fanAboveFourEv N x f
  | [], _, _ => ⟨[], fanAboveInsideWeights_pack_nil.mono (Nat.zero_le _), by rw [fanAboveFour_ev_nil]⟩
  | _ :: _, [], _ => ⟨[], fanAboveInsideWeights_pack_nil.mono (Nat.zero_le _), by rw [fanAboveFour_ev_nil]⟩
  | z :: c, p :: Cs, h => by
    obtain ⟨f, h1, h2⟩ := h p (by simp)
    obtain ⟨g, h3, h4⟩ := fanAboveInsideWeights_caps c Cs fun p hp => h p (by simp [hp])
    refine ⟨fanAboveFourAdd (fanAboveFourMul (z : ℕ) f) g, ((h1.mul z).add h3).mono (by rw [List.sum_cons, Nat.add_mul]), ?_⟩
    rw [fanAboveFour_ev_add, fanAboveFour_ev_mul]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) z) h2
    push_cast; linarith

/-- **The packed form of a certificate** is a form that is at least as many times `C` as the sum of its weights. -/
theorem fanAboveInsideWeights_sum (h : ∀ i, ∃ f, FanAboveInsideWeightsPack (3 * N + 2) (k * 2 ^ 21) f (Nat.add A (fanAboveInsideWeightsPick S i)) 0 ∧ C ≤ fanAboveFourEv N x f) (hc : ∀ p ∈ Cs, ∃ f, FanAboveInsideWeightsPack (3 * N + 2) (2 ^ 21) f p.1 p.2 ∧ 0 ≤ fanAboveFourEv N x f)
    (c : List (ℕ × ℕ) × List ℕ) (small : Nat.ble (((c.1.map fun m => m.2).sum * k + c.2.sum) * 2 ^ 21 + 1) (2 ^ 48) = true) : ∃ f, FanAboveInsideWeightsForm N (fanAboveInsideWeightsSum A S Cs c) f ∧ f.2 * C ≤ fanAboveFourEv N x f.1 := by
  obtain ⟨f, h1, h2⟩ := fanAboveInsideWeights_walks h c.1
  obtain ⟨g, h3, h4⟩ := fanAboveInsideWeights_caps c.2 Cs hc
  have := h1.add h3
  rw [Nat.zero_add] at this
  refine ⟨(fanAboveFourAdd f g, (c.1.map fun m => m.2).sum), ⟨rfl, _, ?_, this⟩, ?_⟩
  · have := Nat.le_of_ble_eq_true small
    rw [Nat.add_mul, Nat.mul_assoc] at this
    omega
  · simp only
    rw [fanAboveFour_ev_add]; linarith

theorem fanAboveInsideWeights_const (k : ℕ) {n : ℕ} (hk : k < n) : ∀ z : ℤ, FanAboveInsideWeightsPack n z.natAbs (List.replicate k 0 ++ [-z]) (fanAboveInsideWeightsConstPos k z) (fanAboveInsideWeightsConstNeg k z)
  | .ofNat a => by
    have := (fanAboveInsideWeights_pack_one (z := a) hk).neg
    simpa [fanAboveFourMul, fanAboveInsideWeightsConstPos, fanAboveInsideWeightsConstNeg] using this
  | .negSucc a => by
    have := fanAboveInsideWeights_pack_one (z := a + 1) hk
    simpa [fanAboveInsideWeightsConstPos, fanAboveInsideWeightsConstNeg, Int.neg_negSucc] using this

/-- A constraint of a split is packed. -/
theorem fanAboveInsideWeights_split {f : List ℤ} {z : ℤ} (h1 : Nat.ble f.length (3 * N + 2) = true) (h2 : (f.all fun a => Nat.ble a.natAbs (2 ^ 20)) = true) (h3 : Nat.ble z.natAbs (2 ^ 20) = true) :
    FanAboveInsideWeightsPack (3 * N + 2) (2 ^ 21) (fanAboveFourAdd f (List.replicate (3 * N + 1) 0 ++ [-z])) (Nat.add (fanAboveInsideWeightsPos f) (fanAboveInsideWeightsConstPos (3 * N + 1) z)) (Nat.add (fanAboveInsideWeightsNeg f) (fanAboveInsideWeightsConstNeg (3 * N + 1) z)) :=
  ((fanAboveInsideWeights_pack_list _ f (Nat.le_of_ble_eq_true h1) h2).add (fanAboveInsideWeights_const (3 * N + 1) (by omega) z)).mono (by have := Nat.le_of_ble_eq_true h3; omega)

/-- One more list of walks. -/
theorem fanAboveInsideWeights_step {qs : List (List ℕ)} {v : ℕ} {D : ℝ} (hv : v < 2 * N + 2) (ne : (!qs.isEmpty) = true) (long : ∀ p ∈ qs, p.length ≤ 20) (ok : ∀ p ∈ qs, fanAboveFourWalkOk N v p = true)
    (h : ∀ i, ∃ f, FanAboveInsideWeightsPack (3 * N + 2) (k * 2 ^ 21) f (Nat.add A (fanAboveInsideWeightsPick S i)) 0 ∧ C ≤ fanAboveFourEv N x f) (le : ∀ p ∈ qs, D ≤ fanAboveFourEv N x (fanAboveFourWalk N v p)) :
    ∀ i, ∃ f, FanAboveInsideWeightsPack (3 * N + 2) ((k + 1) * 2 ^ 21) f (Nat.add (if qs.length = 1 then Nat.add (fanAboveInsideWeightsWay N v (qs.headD [])) A else A) (fanAboveInsideWeightsPick (if qs.length = 1 then S else (qs.map (fanAboveInsideWeightsWay N v)) :: S) i)) 0 ∧ C + D ≤ fanAboveFourEv N x f := fun i => by
  have key : ∀ p ∈ qs, ∀ i, ∃ f, FanAboveInsideWeightsPack (3 * N + 2) ((k + 1) * 2 ^ 21) f (A + fanAboveInsideWeightsPick S i + fanAboveInsideWeightsWay N v p) 0 ∧ C + D ≤ fanAboveFourEv N x f := fun p hp i => by
    obtain ⟨f, h1, h2⟩ := h i
    refine ⟨fanAboveFourAdd f (fanAboveFourWalk N v p), (h1.add (fanAboveInsideWeights_pack_way p v hv (ok p hp))).mono ?_, by rw [fanAboveFour_ev_add]; linarith [le p hp]⟩
    have := long p hp
    omega
  have pos : 0 < qs.length := by cases qs <;> simp at ne ⊢
  split_ifs with one
  · obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 one
    obtain ⟨f, h1, h2⟩ := key q (by simp) i
    refine ⟨f, ?_, h2⟩
    have e : Nat.add (Nat.add (fanAboveInsideWeightsWay N v ([q].headD [])) A) (fanAboveInsideWeightsPick S i) = A + fanAboveInsideWeightsPick S i + fanAboveInsideWeightsWay N v q := by
      simp only [Nat.add_eq, List.headD_cons]; omega
    rw [e]; exact h1
  · have hi : i % qs.length < qs.length := Nat.mod_lt _ pos
    obtain ⟨f, h1, h2⟩ := key (qs[i % qs.length]) (List.getElem_mem hi) (i / qs.length)
    refine ⟨f, ?_, h2⟩
    have e : Nat.add A (fanAboveInsideWeightsPick ((qs.map (fanAboveInsideWeightsWay N v)) :: S) i) = A + fanAboveInsideWeightsPick S (i / qs.length) + fanAboveInsideWeightsWay N v (qs[i % qs.length]) := by
      change A + ((qs.map (fanAboveInsideWeightsWay N v)).getD (i % (qs.map (fanAboveInsideWeightsWay N v)).length) 0 + fanAboveInsideWeightsPick S (i / (qs.map (fanAboveInsideWeightsWay N v)).length)) = _
      rw [List.length_map, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      omega
    rw [e]; exact h1

/-- Choose a form for each packed one. -/
theorem fanAboveInsideWeights_choose {α β : Type} {R : α → β → Prop} {Z : β → Prop} : ∀ ps : List α, (∀ p ∈ ps, ∃ f, R p f ∧ Z f) → ∃ fs, List.Forall₂ R ps fs ∧ ∀ f ∈ fs, Z f
  | [], _ => ⟨[], .nil, by simp⟩
  | p :: ps, h => by
    obtain ⟨f, h1, h2⟩ := h p (by simp)
    obtain ⟨fs, h3, h4⟩ := fanAboveInsideWeights_choose ps fun p hp => h p (by simp [hp])
    exact ⟨f :: fs, .cons h1 h3, by rintro g (_ | ⟨_, hg⟩); exacts [h2, h4 g hg]⟩

end Sums

/-- Read a number below `4336`: one byte, or two if the first is at least `240`. -/
noncomputable def fanAboveInsideWeightsNum (n : ℕ) : ℕ × ℕ :=
  fanAboveInsideWeightsNow (Nat.mod n 256) fun d => fanAboveInsideWeightsNow (Nat.div n 256) fun r =>
    bif Nat.ble d 239 then (d, r) else fanAboveInsideWeightsNow (Nat.add 240 (Nat.add (Nat.mul 256 (Nat.sub d 240)) (Nat.mod r 256))) fun d => fanAboveInsideWeightsNow (Nat.div r 256) fun r => (d, r)

/-- Read a whole number: `0, -1, 1, -2, …` are `0, 1, 2, 3, …`. -/
noncomputable def fanAboveInsideWeightsInt (n : ℕ) : ℤ × ℕ :=
  fanAboveInsideWeightsNow (Nat.div (fanAboveInsideWeightsNum n).1 2) fun d => (bif Nat.beq (Nat.mod (fanAboveInsideWeightsNum n).1 2) 0 then Int.ofNat d else Int.negSucc d, (fanAboveInsideWeightsNum n).2)

/-- Read `k` things. -/
noncomputable def fanAboveInsideWeightsList {α : Type} (g : ℕ → α × ℕ) (k : ℕ) : ℕ → List α × ℕ :=
  Nat.rec (motive := fun _ => ℕ → List α × ℕ) (fun n => ([], n)) (fun _ ih n => fanAboveInsideWeightsNow (g n).2 fun m => ((g n).1 :: (ih m).1, (ih m).2)) k

/-- Read their number, and then them. -/
noncomputable def fanAboveInsideWeightsMany {α : Type} (g : ℕ → α × ℕ) (n : ℕ) : List α × ℕ := fanAboveInsideWeightsList g (fanAboveInsideWeightsNum n).1 (fanAboveInsideWeightsNum n).2

/-- Read a certificate. -/
noncomputable def fanAboveInsideWeightsCert (n : ℕ) : (List (ℕ × ℕ) × List ℕ) × ℕ :=
  let x := fanAboveInsideWeightsMany (fun n => (((fanAboveInsideWeightsNum n).1, (fanAboveInsideWeightsNum (fanAboveInsideWeightsNum n).2).1), (fanAboveInsideWeightsNum (fanAboveInsideWeightsNum n).2).2)) n
  fanAboveInsideWeightsNow x.2 fun m =>
    let y := fanAboveInsideWeightsMany fanAboveInsideWeightsNum m
    ((x.1, y.1), y.2)

/-- Read a packed tree, as `fanAboveInsideCornerTree`, with any table `Ws` of walks. -/
noncomputable def fanAboveInsideWeightsTree (Ws : List (List ℕ)) : ℕ → ℕ → FanAboveFourTree × ℕ
  | 0, n => (.done [] [], n)
  | k + 1, n => match (fanAboveInsideWeightsNum n).1 with
    | 0 =>
      let f := fanAboveInsideWeightsMany fanAboveInsideWeightsInt (fanAboveInsideWeightsNum n).2
      let z := fanAboveInsideWeightsInt f.2
      let A := fanAboveInsideWeightsNow z.2 (fanAboveInsideWeightsTree Ws k)
      let B := fanAboveInsideWeightsNow A.2 (fanAboveInsideWeightsTree Ws k)
      (.split f.1 z.1 A.1 B.1, B.2)
    | 1 =>
      let w := fanAboveInsideWeightsNum (fanAboveInsideWeightsNum n).2
      let c := fanAboveInsideWeightsMany fanAboveInsideWeightsCert w.2
      (.done (Ws.getD w.1 []) c.1, c.2)
    | i + 2 =>
      let A := fanAboveInsideWeightsNow (fanAboveInsideWeightsNum n).2 (fanAboveInsideWeightsTree Ws k)
      (.go (Ws.getD i []) A.1, A.2)

/-! ## The test at a leaf is sound for five gaps -/

section Sound

variable {N s t L m : ℕ} {o : ℕ} {c v w e : List ℕ} {S : List FanAboveInsideBlock} {x r : FanAboveInsideBlock} {fs : List (List ℤ × ℕ)} {C : List ℤ × ℕ → List ℕ} {Δ : FanAboveBetweenData} {bx : List (ℕ × ℕ)} {J : FanAboveBothJob}

/-- **The packed test of a leaf implies the first one, for at most five gaps that are not the first ones** (`fanAboveInsideHigh_leaf` has four). -/
theorem fanAboveInsideWeights_leaf {r q : ℕ} (hw : J.whole = false) (hN : J.N ≤ 5) (ok : fanAboveInsideHighLeaf Δ J r q bx fs = true) : fanAboveBetweenLeaf Δ J r q bx fs = true := by
  unfold fanAboveInsideHighLeaf at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨o1, o2, o4⟩ := ok
  have hC : ∀ f ∈ fs, FanAboveInsideHighCoef Δ J r q bx f (fanAboveInsideHighCost Δ J r q bx f) := fun f _ => fanAboveInsideHigh_coef f
  have small : ∀ f ∈ fs, ∀ k < 9 * J.N + 8, (fanAboveInsideHighCost Δ J r q bx f).getD k 0 ≤ 2 ^ 41 := fun f hf k hk =>
    Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 o2 _ (List.mem_map.2 ⟨f, hf, rfl⟩)) _ (fanAboveInside_get (by rw [(hC f hf).len]; exact hk)))
  have table : ∀ {g : List ℤ × ℕ → ℕ}, (∀ f ∈ fs, g f ≤ 2 ^ 41) → fanAboveInsideSmall (fs.map g) = true := fun h => List.all_eq_true.2 fun a ha => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
    exact Nat.ble_eq_true_of_le (h f hf)
  have t1 : ∀ l < 3 * J.N, ∀ p ∈ [0, 1, 2], fanAboveInsideSmall (fanAboveFourTab bx fs l p) = true := fun l hl p hp => table fun f hf => by
    have p2 : p ≤ 2 := by simp at hp; omega
    rw [← (hC f hf).link l hl p hp]; exact small f hf _ (by omega)
  have t2 : ∀ i ∈ [(0, false), (0, true), (1, false), (1, true)], fanAboveInsideSmall (fs.map fun f => (1000 * f.1.getD (3 * J.N + 1) 0 + f.2 * 2 ^ J.N * Δ.tail false i.1 i.2 + (fanAboveFourShift : ℤ)).toNat) = true := fun i hi => table fun f hf => by
    have i2 : i.1 < 2 := by simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp
    rw [← (hC f hf).tail i.1 i2 i.2]; exact small f hf _ (by cases i.2 <;> simp <;> omega)
  have t3 : ∀ a z, FanAboveInsideTable fs.length (2 ^ 41) (fanAboveInsideEnd Δ J r q fs a z) := fun a z => fanAboveInside_small (table fun f hf => by
    have := (hC f hf).front (a % 2) (by omega) z
    rw [Nat.mod_add_mod] at this
    rw [← this]; exact small f hf _ (by cases z <;> simp <;> omega))
  unfold fanAboveBetweenLeaf
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun f hf => ?_, List.all_eq_true.2 fun y hy => ?_⟩
  · have := List.all_eq_true.1 o1 f hf
    rw [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, by rw [this.2, Bool.or_true]⟩
  · rw [hw, ite_eq_right (by simp)]
    obtain ⟨p1, p2⟩ := fanAboveInside_rows t1 t2 J.N le_rfl
    obtain ⟨X, h1, h2, -, h4, ys, H, h5⟩ := p2 y hy
    obtain ⟨Y, k1, -, -, -, zs, K, k2⟩ := (fanAboveInside_fold (m := fs.length) (M := (3 * J.N + 1) * 2 ^ 41 + 2 ^ 41) (S := (fanAboveInsideRows Δ J.N J.s J.t bx fs J.N).map fun X => (⟨0, 0, false, X.n, X.o, fanAboveInsideShift X.o X.v (fanAboveInsideEnd Δ J r q fs X.a X.z)⟩ : FanAboveInsideBlock)) (fun X hX => by
      obtain ⟨X₁, g1, rfl⟩ := List.mem_map.1 hX
      obtain ⟨ys, g2⟩ := p1 X₁ g1
      exact ⟨_, g2.shift (t3 _ _)⟩)).2 ⟨0, 0, false, fanAboveFourPlus y.v (fanAboveInsideEnd Δ J r q fs X.a X.z)⟩ ⟨_, List.mem_map.2 ⟨X, h1, rfl⟩, rfl, rfl, rfl, _, H.shift (t3 _ _), List.mem_map.2 ⟨_, h5, rfl⟩⟩
    rw [fanAboveInsideHigh_one hC] at k1
    obtain ⟨Z, k3, rfl⟩ := List.mem_map.1 k1
    have key := List.all_eq_true.1 o4 Z k3
    have zero : FanAboveInsideTable fs.length 0 (fs.map fun _ => 0) := ⟨by simp, fun a ha => by simp at ha; omega⟩
    have dear : fanAboveInsideDear ((3 * J.N + 2) * fanAboveFourShift) (fanAboveInsideHighFill (fanAboveInsideHighCost Δ J r q bx) fs Z) (fs.map fun _ => 0) = true := by
      unfold fanAboveInsideHighDear at key
      unfold fanAboveInsideDear fanAboveInsideHighFill
      rw [List.map_map] at key
      rw [List.zipWith_map, List.zipWith_self]
      simp only [Nat.zero_mul, Nat.add_zero]
      exact key
    have fin := fanAboveInside_dear K zero (by unfold fanAboveFourShift; omega) (by omega) dear k2
    obtain ⟨a, b1, b2⟩ := List.any_eq_true.1 fin
    refine List.any_eq_true.2 ⟨a, ?_, b2⟩
    have len : (fanAboveFourPlus y.v (fanAboveInsideEnd Δ J r q fs X.a X.z)).length = fs.length := (K.row _ k2).1
    have plus : fanAboveFourPlus (fanAboveFourPlus y.v (fanAboveInsideEnd Δ J r q fs X.a X.z)) (fs.map fun _ => 0) = fanAboveFourPlus y.v (fanAboveInsideEnd Δ J r q fs X.a X.z) := by
      rw [fanAboveInside_plus _ (fs.map fun _ => 0)]
      refine List.ext_getElem (by simp [len]) fun i h1 h2 => by simp
    rw [plus, h2, h4] at b1
    exact b1

theorem fanAboveInsideWeights_test {r : ℕ} (hw : J.whole = false) (hN : J.N ≤ 5) (ok : fanAboveInsideHighTest Δ J r bx fs = true) : fanAboveBetweenTest Δ J r bx fs = true := by
  unfold fanAboveInsideHighTest at ok
  unfold fanAboveBetweenTest
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at ok
  rw [Bool.and_eq_true, hw, ite_eq_right (by simp), Bool.or_eq_true, Bool.and_eq_true]
  exact ⟨ok.1, ok.2.imp (fanAboveInsideWeights_leaf hw hN) (And.imp_right (fanAboveInsideWeights_leaf hw hN))⟩

end Sound

/-! ## The test for a tree is sound -/

section Tree

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K h N : ℕ} {c : Bool → ℕ → V} {e : Bool} {q : V}

/-- **A tree that passes gives a plan**, as `fanAboveBoth_tree`, for the test with long walks. -/
theorem fanAboveInsideWeights_tree {B' : Finset V} {F : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Bool} {Ok : (Sym2 V → ℝ) → Prop} {T E : (Sym2 V → ℝ) → ℝ} {E' : ℕ → (Sym2 V → ℝ) → ℝ} {D' : ℕ → Bool → ℕ → Prop} (H : RungsLadder G B' (h + N) c) (sub : ∀ v ∈ B', v ∈ B) (last : ∀ r bx fs, F r bx fs = true → FanAboveThreeLeg G B c (fanAboveFourNode c e h r) q (E' r) (D' r))
    (hT : ∀ w, Ok w → ∀ r bx ps, F r bx ps = true → FanAboveFourIn N false bx (fanAboveFourLinks c e h N w) → ∀ C, (∀ p ∈ ps, ∃ f, FanAboveInsideWeightsForm N p f ∧ f.2 * C ≤ fanAboveFourEv N (fanAboveFourLinks c e h N w) f.1) → C + (E w + E' r w) ≤ T w) :
    ∀ (A₀ : FanAboveFourTree) (v : ℕ) (vis : List ℕ) (low : Bool) (bx : List (ℕ × ℕ)) (k A : ℕ) (Z : List (List ℕ)) (Cs : List (ℕ × ℕ)) (Kn : (Sym2 V → ℝ) → Prop) (S : Bool → ℕ → Prop) (C : (Sym2 V → ℝ) → ℝ), fanAboveInsideWeightsCheck N F A₀ v vis low bx k A Z Cs = true → v < 2 * N + 2 → (∀ w, Kn w → Ok w) →
      (∀ r ∈ vis, S (fanAboveFourSide e r) (h + r / 2)) → (low = true → ∀ a i, i ≤ h → S a i) → (∀ w, Kn w → FanAboveFourIn N false bx (fanAboveFourLinks c e h N w)) → (∀ w, Kn w → ∀ i, ∃ f, FanAboveInsideWeightsPack (3 * N + 2) (k * 2 ^ 21) f (Nat.add A (fanAboveInsideWeightsPick Z i)) 0 ∧ C w - E w ≤ fanAboveFourEv N (fanAboveFourLinks c e h N w) f) →
      (∀ w, Kn w → ∀ p ∈ Cs, ∃ f, FanAboveInsideWeightsPack (3 * N + 2) (2 ^ 21) f p.1 p.2 ∧ 0 ≤ fanAboveFourEv N (fanAboveFourLinks c e h N w) f) → FanAboveThreeGo G B (h + N) c T q Kn S C (fanAboveFourNode c e h v) := by
  have h0 : false = true → h = 0 := fun h => by simp at h
  have unit : ∀ w, fanAboveFourLinks c e h N w (3 * N + 1) = 2 ^ h / 4 := fun w => by
    unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  -- the cheapest way
  have pick : ∀ {qs : List (List ℕ)} {v : ℕ} {vis : List ℕ} {Kn : (Sym2 V → ℝ) → Prop} {S : Bool → ℕ → Prop}, FanAboveThreeDet c Kn S → (∀ r ∈ vis, S (fanAboveFourSide e r) (h + r / 2)) → (!qs.isEmpty) = true → (∀ p ∈ qs, (Nat.beq qs.length 1 || fanAboveFourKnown N false vis (fanAboveFourWalk N v p) (fanAboveFourWalk N v (qs.headD []))) = true) →
      ∃ p ∈ qs, ∀ w, Kn w → ∀ p' ∈ qs, fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N v p) ≤ fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N v p') := fun {qs v vis Kn S} d hS hq hk =>
    fanAboveFour_cheapest (g := fun w => fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N v (qs.headD []))) (f := fun p w => fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N v p)) (by rintro rfl; simp at hq) fun p hp => by
      have := hk p hp
      rw [Bool.or_eq_true] at this
      rcases this with one | this
      · obtain ⟨p', rfl⟩ := List.length_eq_one_iff.1 (Nat.eq_of_beq_eq_true one)
        obtain rfl := List.mem_singleton.1 hp
        simp only [List.headD_cons]
        exact fanAboveFour_known h0 d hS (List.all_eq_true.2 fun l _ => by rw [Bool.or_eq_true]; exact Or.inl (decide_eq_true rfl))
      · exact fanAboveFour_known h0 d hS this
  have walk : ∀ (p : List ℕ) (u : ℕ), u < 2 * N + 2 → fanAboveFourWalkOk N u p = true → fanAboveFourWalkEnd u p < 2 * N + 2 ∧ ∃ D, FanAboveThreeLeg G B c (fanAboveFourNode c e h u) (fanAboveFourNode c e h (fanAboveFourWalkEnd u p)) (fun w => fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N u p)) D ∧
      (∀ r, r = u ∨ r ∈ p → D (fanAboveFourSide e r) (h + r / 2)) ∧ (0 < (fanAboveFourWalk N u p).getD (3 * N) 0 → ∀ a i, i ≤ h → D a i) := fun p u hu hp => by
    obtain ⟨l1, D, ⟨L, a1, a2⟩, l3⟩ := fanAboveFour_walk (e := e) H p u hu hp
    exact ⟨l1, D, ⟨L, fanAboveRungs_way sub a1, a2⟩, l3⟩
  intro A
  induction A with
  | cut l z L R ihL ihR =>
    intro v vis low bx k A Z Cs Kn S C ok hv hK hS hlow hb hC hc
    rw [fanAboveInsideWeightsCheck, Bool.and_eq_true, Bool.and_eq_true] at ok
    refine fanAboveThree_know fun d => ?_
    rcases (fanAboveFour_seen h0 d hS ok.1).split (z * (2 ^ h / 4)) with s | s
    · exact ihL v vis low _ k A Z Cs Kn S C ok.2.1 hv hK hS hlow (fun w hw => (hb w hw).set fun hl => ⟨(hb w hw l hl).1, by rw [unit]; exact s w hw⟩) hC hc
    · exact ihR v vis low _ k A Z Cs Kn S C ok.2.2 hv hK hS hlow (fun w hw => (hb w hw).set fun hl => ⟨by rw [unit]; exact s w hw, (hb w hw l hl).2⟩) hC hc
  | split f z L R ihL ihR =>
    intro v vis low bx k A Z Cs Kn S C ok hv hK hS hlow hb hC hc
    rw [fanAboveInsideWeightsCheck, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨⟨o1, o2, o3, o4⟩, o5, o6⟩ := ok
    have pack := fanAboveInsideWeights_split o2 o3 o4
    refine fanAboveThree_know fun d => ?_
    rcases (fanAboveFour_known h0 d hS o1).split (z * (2 ^ h / 4)) with s | s
    · refine ihL v vis low _ k A Z _ Kn S C o5 hv hK hS hlow hb hC fun w hw g hg => ?_
      rcases List.mem_append.1 hg with hg | hg
      · exact hc w hw g hg
      · rw [List.mem_singleton.1 hg]
        refine ⟨_, pack.neg, ?_⟩
        rw [fanAboveFour_ev_mul, fanAboveFour_ev_const, unit]
        have := s w hw
        rw [fanAboveFour_ev_nil] at this
        push_cast; linarith
    · refine ihR v vis low _ k A Z _ Kn S C o6 hv hK hS hlow hb hC fun w hw g hg => ?_
      rcases List.mem_append.1 hg with hg | hg
      · exact hc w hw g hg
      · rw [List.mem_singleton.1 hg]
        refine ⟨_, pack, ?_⟩
        rw [fanAboveFour_ev_const, unit]
        have := s w hw
        rw [fanAboveFour_ev_nil] at this
        linarith
  | go ps A ih =>
    intro v vis low bx k A Z Cs Kn S C ok hv hK hS hlow hb hC hc
    rw [fanAboveInsideWeightsCheck] at ok
    have long : ∀ p ∈ ps.map (fanAboveInsideWeightsDigits 20), p.length ≤ 20 := fun p hp => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hp
      exact fanAboveInsideWeights_length 20 n
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨⟨o1, o2⟩, o3⟩ := ok
    refine fanAboveThree_know fun d => ?_
    obtain ⟨p, hp, le⟩ := pick d hS o1 fun p hp => (o2 p hp).2
    obtain ⟨⟨p1, p2⟩, p3⟩ := o2 p hp
    obtain ⟨l1, D, l2, l3, l4⟩ := walk p v hv p1
    have p2 := Nat.eq_of_beq_eq_true p2
    rw [p2] at l1 l2
    refine fanAboveThree_go l2 fun Kn' s => ih _ _ _ bx _ _ _ Cs Kn' _ _ o3 l1 (fun w hw => hK w (s w hw)) (fun r hr => ?_) (fun hl a i hi => ?_) (fun w hw => hb w (s w hw)) (fun w hw i => ?_) (fun w hw => hc w (s w hw))
    · rcases List.mem_append.1 hr with hr | hr
      · refine Or.inr ?_
        split_ifs at hr with one
        · obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 one
          rw [hq] at hr hp
          obtain rfl := List.mem_singleton.1 hp
          exact l3 r (Or.inr hr)
        · obtain rfl := List.mem_singleton.1 hr
          have mem : ∀ (p : List ℕ) (u : ℕ), fanAboveFourWalkEnd u p = u ∨ fanAboveFourWalkEnd u p ∈ p := fun p => by
            induction p with
            | nil => exact fun u => Or.inl rfl
            | cons a p ih => exact fun u => Or.inr ((ih a).elim (fun e => by rw [fanAboveFourWalkEnd, e]; exact List.mem_cons_self) fun e => List.mem_cons_of_mem _ e)
          rw [← p2]
          exact l3 _ (mem p v)
      · exact Or.inl (hS r hr)
    · rw [Bool.or_eq_true, decide_eq_true_iff] at hl
      rcases hl with hl | hl
      · exact Or.inl (hlow hl a i hi)
      · refine Or.inr (l4 ?_ a i hi)
        rw [Bool.or_eq_true] at p3
        rcases p3 with one | p3
        · obtain ⟨p', hq⟩ := List.length_eq_one_iff.1 (Nat.eq_of_beq_eq_true one)
          rw [hq] at hl hp
          obtain rfl := List.mem_singleton.1 hp
          exact hl
        have := List.all_eq_true.1 p3 (3 * N) (List.mem_range.2 (by omega))
        rw [Bool.or_eq_true, decide_eq_true_iff] at this
        rw [this.resolve_right (fanAboveFour_unseen rfl)]
        exact hl
    · obtain ⟨f, f1, f2⟩ := fanAboveInsideWeights_step (x := fanAboveFourLinks c e h N w) hv o1 long (fun p hp => (o2 p hp).1.1) (hC w (s w hw)) (fun p' hp' => le w (s w hw) p' hp') i
      exact ⟨f, f1, by linarith⟩
  | done ps cs =>
    intro v vis low bx k A Z Cs Kn S C ok hv hK hS hlow hb hC hc
    rw [fanAboveInsideWeightsCheck] at ok
    have long : ∀ p ∈ ps.map (fanAboveInsideWeightsDigits 20), p.length ≤ 20 := fun p hp => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hp
      exact fanAboveInsideWeights_length 20 n
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨⟨⟨o1, o2⟩, o3⟩, o5, o4⟩ := ok
    refine fanAboveThree_know fun d => ?_
    obtain ⟨p, hp, le⟩ := pick d hS o1 fun p hp => (o2 p hp).1.2
    obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := o2 p hp
    obtain ⟨l1, D, l2, l3, l4⟩ := walk p v hv p1
    rw [Nat.eq_of_beq_eq_true p2] at l2
    refine fanAboveThree_done (l2.glue (last _ _ _ o4)) (fun a j hj => ?_) fun w hw => ?_
    · by_cases hj' : h ≤ j
      · have key : ∀ r, r < 2 * N + 2 → S (fanAboveFourSide e r) (h + r / 2) ∨ D (fanAboveFourSide e r) (h + r / 2) := fun r hr => by
          have := p4 r (List.mem_range.2 hr)
          rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at this
          exact this.imp (hS r) fun m => l3 r (Or.inr m)
        rw [← or_assoc]
        left
        rcases Bool.eq_or_eq_not a e with rfl | rfl
        · have := key (2 * (j - h)) (by omega)
          rwa [show fanAboveFourSide a (2 * (j - h)) = a by unfold fanAboveFourSide; rw [ite_eq_left (by omega)], show h + 2 * (j - h) / 2 = j by omega] at this
        · have := key (2 * (j - h) + 1) (by omega)
          rwa [show fanAboveFourSide e (2 * (j - h) + 1) = !e by unfold fanAboveFourSide; rw [ite_eq_right (by omega)], show h + (2 * (j - h) + 1) / 2 = j by omega] at this
      · rw [Bool.or_eq_true, decide_eq_true_iff] at o3
        rcases o3 with o3 | o3
        · exact Or.inl (hlow o3 a j (by omega))
        · refine Or.inr (Or.inl (l4 ?_ a j (by omega)))
          rw [Bool.or_eq_true] at p3
          rcases p3 with one | p3
          · obtain ⟨p', hq⟩ := List.length_eq_one_iff.1 (Nat.eq_of_beq_eq_true one)
            rw [hq] at o3 hp
            obtain rfl := List.mem_singleton.1 hp
            exact o3
          have := List.all_eq_true.1 p3 (3 * N) (List.mem_range.2 (by omega))
          rw [Bool.or_eq_true, decide_eq_true_iff] at this
          rw [this.resolve_right (fanAboveFour_unseen rfl)]
          exact o3
    · have key := hT w (hK w hw) _ bx _ o4 (hb w hw) (C w - E w + fanAboveFourEv N (fanAboveFourLinks c e h N w) (fanAboveFourWalk N v p)) fun f hf => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
        exact fanAboveInsideWeights_sum (fanAboveInsideWeights_step hv o1 long (fun p hp => (o2 p hp).1.1.1) (hC w hw) fun p' hp' => le w hw p' hp') (hc w hw) a (o5 a ha)
      linarith

end Tree

/-! ## From a tree to a plan -/

section Run

variable {Δ : FanAboveBetweenData} {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K U L N h x y v : ℕ} {c : Bool → ℕ → V} {σ e b b' : Bool} {J : FanAboveBothJob} {Ok : (Sym2 V → ℝ) → Prop} {T E₁ : (Sym2 V → ℝ) → ℝ} {E₂ : ℕ → (Sym2 V → ℝ) → ℝ} {D₁ : Bool → ℕ → Prop} {D₂ : ℕ → Bool → ℕ → Prop} {A : FanAboveFourTree} {bx₀ : List (ℕ × ℕ)}

/-- `fanAboveBoth_place` for five gaps. -/
theorem fanAboveInsideWeights_place (hN : 0 < N) (hv : v < 2 * N ∨ v = 99) (hN4 : N ≤ 5) (hx : x < h + N) (hy : h + N ≤ y) (hs : J.N = N) (st : (J.s = v ∧ J.t = 2 * N)) (h0 : J.whole = true → h = 0) (same : ∀ r < 2 * N, J.whole = true ∨ 2 ≤ r → ((fanAboveFourSide e r, h + r / 2) = (b, x) ↔ r = v)) :
    FanAboveBothPlace J h e b x e y := by
  refine ⟨by omega, h0, fun r hr h' => ?_, ?_⟩
  · rw [hs] at hr
    unfold fanAboveRungsEnds fanAboveFourEnds
    rw [st.1, st.2, ite_eq_right (show ¬ (fanAboveFourSide e r, h + r / 2) = (e, y) by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ r = 2 * N by omega)]
    simp only [same r hr h']
  · rw [hs]
    unfold fanAboveRungsEnds fanAboveFourEnds fanAboveLastPass
    rw [st.1, st.2]
    simp only [Prod.mk.injEq, show ¬ h + N = x by omega, show ¬ h + N < x by omega, show ¬ 2 * N = v by omega, show ¬ 2 * N + 1 = v by omega, and_false, ite_false]
    constructor
    · obtain h1 | h1 : h + N = y ∨ h + N < y := by omega
      · simp [h1]
      · simp [h1, show ¬ h + N = y by omega]
    · simp

/-- **From a tree to a plan for the columns of the window**, as `fanAboveInsideWeights_run`. -/
theorem fanAboveInsideWeights_run (DO : FanAboveBetweenOk Δ) (H : RungsLadder G B K c) (hK : h + J.N + L = K) (W : ∀ w, Ok w → FanAboveBetweenWeights Δ c w σ (h + J.N) U K) (hw5 : J.whole = false) (hN : J.N ≤ 5) (hs : J.start < 2 * J.N + 2) (hx : x ≤ K) (hy : y ≤ K) (hUK : U ≤ K) (hx' : x ≤ U) (hy' : y ≤ U) (S : FanAboveBothPlace J h e b x b' y)
    (box : ∀ w, Ok w → FanAboveFourIn J.N J.whole bx₀ (fanAboveFourLinks c e h J.N w)) (ok : fanAboveInsideWeightsGood Δ J bx₀ A = true) {p q : V} (l₁ : FanAboveThreeLeg G B c p (fanAboveFourNode c e h J.start) E₁ D₁) (l₂ : ∀ r, J.goal r = true → FanAboveThreeLeg G B c (fanAboveFourNode c e h r) q (E₂ r) (D₂ r))
    (before : J.whole = false → ∀ r k, J.goal r = true → k = 1 ∨ (k = 2 ∧ J.low = false) → ∃ o α, FanAboveBothBefore J h e b x b' y r k o α ∧ ∀ w, E₁ w + E₂ r w + k * fanAboveThreeAround c w h = fanAboveBothFront c w o α h)
    (zero : J.whole = true → ∀ r, J.goal r = true → ∀ w, E₁ w + E₂ r w = 0) (hT : FanAboveThreeGoal G B Ok (c b x) (c b' y) T) :
    FanAboveEndPlan G B Ok p q (fun v => ∃ a, ∃ j ≤ h + J.N, c a j = v) (fun w => T w - fanAboveBothBeyond c w b x b' y (h + J.N) L) := by
  obtain ⟨B', H', sub⟩ := fanAboveRungs_cut H (show h + J.N ≤ K by omega)
  have l₁ : FanAboveThreeLeg G B c p (fanAboveFourNode c e h J.start) E₁ (fun a j => a = fanAboveFourSide e J.start ∧ j = h + J.start / 2) := by
    obtain ⟨L, a1, a2, -⟩ := l₁
    refine ⟨L, a1, a2, ?_⟩
    rintro a j ⟨rfl, rfl⟩
    exact List.mem_of_getLast? a1.last
  have goal : ∀ {r bx fs}, fanAboveInsideWeightsTest Δ J r bx fs = true → J.goal r = true := fun h => by
    unfold fanAboveInsideWeightsTest at h
    rw [Bool.and_eq_true] at h
    exact h.1
  have go : FanAboveThreeGo G B (h + J.N) c (fun w => T w - fanAboveBothBeyond c w b x b' y (h + J.N) L) q Ok (fun _ _ => False) (fun _ => 0) p := by
    refine fanAboveThree_go l₁ fun Kn s => ?_
    refine fanAboveInsideWeights_tree (E := E₁) (E' := E₂) (D' := D₂) H' sub (fun r bx fs h => l₂ r (goal h)) (fun w hw r bx ps o i C hC => ?_) A J.start [J.start] false _ 0 0 [] [] Kn _ _ ok hs s (fun r hr => ?_) (fun h => by simp at h) (fun w hw => by rw [← hw5]; exact box w (s w hw)) (fun w _ i => ?_) (by simp)
    · suffices h : C + (E₁ w + E₂ r w) + fanAboveBothBeyond c w b x b' y (h + J.N) L ≤ T w by linarith
      refine hT w hw _ fun Q hQ => ?_
      have g := goal o
      rw [← hw5] at i
      obtain ⟨fs, same, hC⟩ := fanAboveInsideWeights_choose ps hC
      have o := fanAboveInsideWeights_test hw5 hN (fanAboveInsideWeights_same same o)
      unfold fanAboveBetweenTest at o
      rw [Bool.and_eq_true] at o
      cases hw' : J.whole
      · have o2 := o.2
        rw [hw', ite_eq_right (by simp), Bool.or_eq_true, Bool.and_eq_true] at o2
        obtain ⟨k, k1, k2⟩ : ∃ k, (k = 1 ∨ (k = 2 ∧ J.low = false)) ∧ fanAboveBetweenLeaf Δ J r k bx fs = true := by
          rcases o2 with o2 | ⟨o2, o3⟩
          · exact ⟨1, Or.inl rfl, o2⟩
          · exact ⟨2, Or.inr ⟨rfl, by simpa using o2⟩, o3⟩
        obtain ⟨o, α, F, f1⟩ := before hw' r k g k1
        have key := fanAboveBetween_price DO H hK (W w hw) hx hy hUK hx' hy' S k2 (fun _ => F) i hC hQ
        rw [hw', ite_eq_right (by simp), ← f1 w] at key
        linarith
      · have o2 := o.2
        rw [hw', ite_eq_left rfl] at o2
        have key := fanAboveBetween_price (o := 0) (α := fun _ _ => 0) DO H hK (W w hw) hx hy hUK hx' hy' S o2 (fun h => by simp [hw'] at h) i hC hQ
        rw [hw', ite_eq_left rfl] at key
        rw [zero hw' r g]
        exact key
    · obtain rfl := List.mem_singleton.1 hr
      exact Or.inr ⟨rfl, rfl⟩
    · exact ⟨[], fanAboveInsideWeights_pack_nil.mono (Nat.zero_le _), by rw [fanAboveFour_ev_nil]; linarith⟩
  exact (go fun _ _ h => h.elim).mono (fun _ => id) (fun v ⟨a, j, hj, e⟩ => ⟨a, j, hj, e, id⟩) fun w _ => by simp

/-- **`s` before a window of at most five gaps.** -/
theorem fanAboveInsideWeights_run_low (DO : FanAboveBetweenOk Δ) (h1 : 0 < N) (hN : N ≤ 5) (H : RungsLadder G B K c) (hK : h + N + L = K) (W : ∀ w, Ok w → FanAboveBetweenWeights Δ c w σ (h + N) U K) (hUK : U ≤ K) (hx : x ≤ h) (hy : h + N ≤ y) (hy' : y ≤ K) (hU : y ≤ U)
    (box : ∀ w, Ok w → FanAboveFourIn N false bx₀ (fanAboveFourLinks c e h N w))
    (ok : fanAboveInsideWeightsGood Δ (fanAboveBothLow N) bx₀ A = true) (hT : FanAboveThreeGoal G B Ok (c b x) (c e y) T) : FanAboveEndPlan G B Ok (c b x) (c e y) (· ∈ B) T := by
  have S : FanAboveBothPlace (fanAboveBothLow N) h e b x e y := fanAboveInsideWeights_place (v := 99) h1 (Or.inr rfl) hN (by omega) hy rfl ⟨rfl, rfl⟩ (fun h => by simp [fanAboveBothLow] at h) fun r hr h' => by
    have : 2 ≤ r := h'.resolve_left (by simp [fanAboveBothLow])
    simp only [Prod.mk.injEq]; omega
  refine fanAboveBoth_wrap_out H hK (by omega) hy hy' (fanAboveInsideWeights_run DO (J := fanAboveBothLow N) (E₂ := fun _ _ => 0) (D₂ := fun _ _ _ => False) H hK W rfl hN (show 1 < 2 * N + 2 by omega) (by omega) hy' hUK (by omega) hU S box ok (fanAboveBoth_climb H h1 (by omega) hx b 1 le_rfl) (fun r hr => ?_) (fun _ r k _ hk => ⟨_, _, fanAboveBoth_before_low (d := !fanAboveFourSide e 1) h1 rfl hx hy ?_, fun w => ?_⟩) (fun h => by simp [fanAboveBothLow] at h) hT)
  · obtain rfl : r = 2 * N := Nat.eq_of_beq_eq_true hr
    rw [fanAboveBoth_node]
    obtain ⟨L, a1, a2, -⟩ := fanAboveThree_here H e (show h + N ≤ K by omega)
    exact ⟨L, a1, a2, fun _ _ h => h.elim⟩
  · simp [fanAboveBothLow, fanAboveLastPass, fanAboveFourSide, show ¬ h < x by omega, show 0 < N by omega]
  · obtain rfl : k = 1 := hk.resolve_right fun h => by simp [fanAboveBothLow] at h
    push_cast; ring

/-- **`s` is node `v` of the window of at most five gaps.** -/
theorem fanAboveInsideWeights_run_out (DO : FanAboveBetweenOk Δ) (hv : v < 2 * N) (hN : N ≤ 5) (H : RungsLadder G B K c) (hK : h + N + L = K) (W : ∀ w, Ok w → FanAboveBetweenWeights Δ c w σ (h + N) U K) (hUK : U ≤ K) (hy : h + N ≤ y) (hy' : y ≤ K) (hU : y ≤ U)
    (box : ∀ w, Ok w → FanAboveFourIn N false bx₀ (fanAboveFourLinks c e h N w))
    (ok : fanAboveInsideWeightsGood Δ (fanAboveBothOut N false v) bx₀ A = true) (hT : FanAboveThreeGoal G B Ok (c (fanAboveFourSide e v) (h + v / 2)) (c e y) T) : FanAboveEndPlan G B Ok (c (fanAboveFourSide e v) (h + v / 2)) (c e y) (· ∈ B) T := by
  have x1 : h + v / 2 < h + N := by omega
  have S : FanAboveBothPlace (fanAboveBothOut N false v) h e (fanAboveFourSide e v) (h + v / 2) e y := fanAboveInsideWeights_place (v := v) (by omega) (Or.inl hv) (by omega) x1 hy rfl ⟨rfl, rfl⟩ (fun h => by simp [fanAboveBothOut] at h) fun r _ _ => fanAboveFour_same e h r v
  refine fanAboveBoth_wrap_out H hK x1 hy hy' (fanAboveInsideWeights_run DO (J := fanAboveBothOut N false v) (E₂ := fun _ _ => 0) (D₂ := fun _ _ _ => False) H hK W rfl hN (show v < 2 * N + 2 by omega) (by omega) hy' hUK (by omega) hU S box ok (fanAboveThree_here H _ (by omega)) (fun r hr => ?_) (fun _ r k _ hk => ⟨k, _, fanAboveBoth_before (hk.imp id And.left) rfl (fun a j hj => ?_) ?_, fun w => ?_⟩) (fun _ _ _ _ => by simp) hT)
  · obtain rfl : r = 2 * N := Nat.eq_of_beq_eq_true hr
    rw [fanAboveBoth_node]
    obtain ⟨L, a1, a2, -⟩ := fanAboveThree_here H e (show h + N ≤ K by omega)
    exact ⟨L, a1, a2, fun _ _ h => h.elim⟩
  · unfold fanAboveRungsEnds
    rw [ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega)]
  · have := fanAboveFour_same e h 0 v
    rw [show fanAboveFourSide e 0 = e from rfl, show h + 0 / 2 = h by omega] at this
    unfold fanAboveRungsEnds fanAboveFourEnds fanAboveBothOut
    simp only [this]
    rw [ite_eq_right (show ¬ (e, h) = (e, y) by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ 0 = 2 * N by omega)]
  · rw [fanAboveBoth_front_const]; ring

end Run

/-! ## Boxes of lower ends -/

/-- The bounds of the links of a window of five gaps, as `fanAboveInsideCornerBox` for four, in units of `2 ^ h / 4`, for `ϑ ≤ 15/4`; the lower ends are given in sixteenths of the largest size. -/
def fanAboveInsideWeightsBox (cl : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range 10).map (fun l => ((cl.getD l (0, 0)).1 * 2 ^ (l / 2) / 4, (15 * (cl.getD l (0, 0)).2 * 2 ^ (l / 2) + 15) / 16)) ++ [(8, 30), (16, 60), (32, 120), (64, 240), (128, 480)]

/-- **For all lower ends in the box there is a tree that passes**, with the bounds `D`. -/
def FanAboveInsideWeightsDone (D : List (ℕ × ℕ) → List (ℕ × ℕ)) (J : FanAboveBothJob) (cl : List (ℕ × ℕ)) : Prop :=
  ∀ a, FanAboveInsideIn cl a → ∃ cl' T, cl'.length = cl.length ∧ FanAboveInsideIn cl' a ∧ fanAboveInsideWeightsGood fanAboveBetweenWide J (D cl') T = true

/-- All trees pass, with the bounds `D`; `Ws` is the table of walks. -/
noncomputable def fanAboveInsideWeightsAll (Ws : List (List ℕ)) (D : List (ℕ × ℕ) → List (ℕ × ℕ)) (J : FanAboveBothJob) : FanAboveInsideHighPlan → List (ℕ × ℕ) → Bool
  | .cut l m A B, cl => fanAboveInsideWeightsAll Ws D J A (cl.set l ((cl.getD l (0, 0)).1, m)) && fanAboveInsideWeightsAll Ws D J B (cl.set l (m, (cl.getD l (0, 0)).2))
  | .tree n, cl => fanAboveInsideWeightsGood fanAboveBetweenWide J (D cl) (fanAboveInsideWeightsTree Ws 60 n).1

section Boxes

variable {D : List (ℕ × ℕ) → List (ℕ × ℕ)} {J : FanAboveBothJob} {cl : List (ℕ × ℕ)}

/-- **Cut the box**: the lower end of link `l` is below or above `m`. -/
theorem FanAboveInsideWeightsDone.half (l m : ℕ) (h₁ : FanAboveInsideWeightsDone D J (cl.set l ((cl.getD l (0, 0)).1, m))) (h₂ : FanAboveInsideWeightsDone D J (cl.set l (m, (cl.getD l (0, 0)).2))) : FanAboveInsideWeightsDone D J cl := by
  intro a ha
  have get : ∀ (p : ℕ × ℕ) k, k < cl.length → (cl.set l p).getD k (0, 0) = if l = k then p else cl.getD k (0, 0) := fun p k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
    split_ifs <;> simp_all
  have go : ∀ p : ℕ × ℕ, FanAboveInsideWeightsDone D J (cl.set l p) → (p.1 : ℝ) ≤ a l ∧ a l ≤ p.2 ∨ ¬ l < cl.length → ∃ cl' T, cl'.length = cl.length ∧ FanAboveInsideIn cl' a ∧ fanAboveInsideWeightsGood fanAboveBetweenWide J (D cl') T = true := fun p h g => by
    obtain ⟨cl', T, e, h⟩ := h a fun k hk => by
      rw [List.length_set] at hk
      rw [get _ k hk]
      split_ifs with i
      · subst i; exact g.resolve_right (not_not.2 hk)
      · exact ha k hk
    exact ⟨cl', T, by rw [e, List.length_set], h⟩
  by_cases hl : l < cl.length
  · rcases le_total (a l) m with g | g
    exacts [go _ h₁ (Or.inl ⟨(ha l hl).1, g⟩), go _ h₂ (Or.inl ⟨g, (ha l hl).2⟩)]
  · exact go _ h₁ (Or.inr hl)

/-- **Trees for all parts of a box.** -/
theorem FanAboveInsideWeightsDone.plan (Ws : List (List ℕ)) : ∀ (P : FanAboveInsideHighPlan) {cl : List (ℕ × ℕ)}, fanAboveInsideWeightsAll Ws D J P cl = true → FanAboveInsideWeightsDone D J cl
  | .tree _, cl, h => fun _ ha => ⟨cl, _, rfl, ha, h⟩
  | .cut l m A B, cl, h => by
    simp only [fanAboveInsideWeightsAll, Bool.and_eq_true] at h
    exact .half l m (FanAboveInsideWeightsDone.plan Ws A h.1) (FanAboveInsideWeightsDone.plan Ws B h.2)

end Boxes

/-! ## The trees -/

/-- The lists of walks that occur in the trees, for windows of five gaps. -/
def fanAboveInsideWeightsLong : List (List ℕ) := [[0x1], [0x1b], [0x12], [0x14, 0x1453], [0x16, 0x167532, 0x1675], [0x1a, 0x1ab9753246, 0x1ab97546, 0x1ab976, 0x1ab9], [0x1a86423579, 0x1a864579, 0x1a8679, 0x1a89, 0x1a], [0x18, 0x18975324, 0x189754, 0x1897], [0x19], [0x18], [0x1013579], [0x19, 0x19864235, 0x198645, 0x1986], [0x13], [0x17], [0x186423579, 0x1864579, 0x18679, 0x189], [0x17, 0x176423, 0x1764], [0x19753246, 0x197546, 0x1976, 0x19], [0x10135], [0x15], [0x1753246, 0x17546, 0x176], [0x1b9753246, 0x1b97546, 0x1b976, 0x1b9], [0x101357], [0x16], [0x15324, 0x154], [0x1013], [0x153246, 0x1546], [0x175324, 0x1754, 0x17], [0x14], [0x101], [0x10], [0x17531, 0x1764531, 0x1764231, 0x1754231], [0x17, 0x17532468, 0x175468, 0x1768], [0x1b9, 0x1b9864235, 0x1b98645, 0x1b986], [0x17532, 0x175], [0x16423579, 0x164579, 0x1679], [0x124, 0x12354], [0x18642357, 0x186457, 0x1867, 0x18], [0x1246, 0x123546], [0x179, 0x175324689, 0x1754689, 0x17689], [0x1ab9, 0x1a89, 0x1a864235, 0x1ab9864235, 0x1a8645, 0x1ab98645, 0x1a86, 0x1ab986], [0x1975324, 0x19754, 0x197], [0x1864235, 0x18645, 0x186], [0x14579], [0x16, 0x1675], [0x18, 0x189754, 0x1897], [0x1246, 0x123546, 0x123576, 0x124576, 0x123579, 0x124579, 0x124679, 0x12354679], [0x1ab97531, 0x1a897531, 0x1a867531, 0x1ab9867531, 0x1a864531, 0x1ab9864531, 0x1ab9764531, 0x1a89764531, 0x1a864231, 0x1ab9864231, 0x1ab9764231, 0x1a89764231, 0x1ab9754231, 0x1a89754231, 0x1a86754231, 0x1ab986754231], [0x16, 0x1679], [0x145798, 0x14, 0x1457], [0x12357986, 0x123576, 0x12, 0x1235], [0x1b97531, 0x1b9867531, 0x1b9864531, 0x1b9764531, 0x1b9864231, 0x1b9764231, 0x1b9754231, 0x1b986754231], [0x186423, 0x1864], [0x1024, 0x102354, 0x102357, 0x102457], [0x197531, 0x19764531, 0x19764231, 0x19754231], [0x1235], [0x10246, 0x1023546, 0x1023576, 0x1024576], [0x197531, 0x19867531, 0x19864531, 0x19764531, 0x19864231, 0x19764231, 0x19754231, 0x1986754231], [0x12, 0x1235], [0x167531, 0x164531, 0x164231, 0x16754231]]

/-- The lists of walks that occur in the trees, for windows of four gaps. -/
def fanAboveInsideWeightsShort : List (List ℕ) := [[0x1], [0x19], [0x18, 0x18975324, 0x189754, 0x1897], [0x16, 0x167532, 0x1675], [0x14, 0x1453], [0x18642357, 0x186457, 0x1867, 0x18], [0x12], [0x17], [0x16], [0x13], [0x17, 0x176423, 0x1764], [0x15, 0x1542], [0x15], [0x101357], [0x1201357], [0x1642357, 0x16457, 0x167], [0x1975324, 0x19754, 0x197], [0x14], [0x142357, 0x1457], [0x175324, 0x1754, 0x17], [0x12, 0x1235], [0x1457], [0x164, 0x16754, 0x16753, 0x16453], [0x10135], [0x11], [0x12357], [0x11024], [0x15324, 0x154], [0x167], [0x13102], [0x131024], [0x14201357], [0x1013], [0x1531024], [0x14, 0x142357, 0x1457], [0x1864201357], [0x186, 0x18976, 0x1897532, 0x1867532, 0x18975, 0x18675], [0x101], [0x10], [0x14, 0x1457], [0x123576, 0x12, 0x1235], [0x1102], [0x17531024], [0x1532, 0x15], [0x110], [0x120135], [0x1864, 0x189764, 0x189754, 0x186754, 0x189753, 0x186753, 0x186453, 0x18976453], [0x12013], [0x164235, 0x1645, 0x16], [0x17532, 0x175], [0x14235, 0x145], [0x1764, 0x1754, 0x1753, 0x176453], [0x164201357], [0x124, 0x12354], [0x153102], [0x132], [0x175310, 0x17645310], [0x197531024], [0x17531, 0x1754231], [0x19764, 0x19754, 0x19753, 0x1976453], [0x1235], [0x1976, 0x197532, 0x1975], [0x17531, 0x1764531, 0x1764231, 0x1754231], [0x123], [0x1975310, 0x197645310], [0x16, 0x1675], [0x124, 0x12354, 0x12357, 0x12457], [0x142013], [0x1423, 0x14], [0x1753102], [0x153], [0x1324], [0x167531, 0x164531, 0x164231, 0x16754231], [0x197532, 0x1975], [0x1897531, 0x1867531, 0x1864531, 0x189764531, 0x1864231, 0x189764231, 0x189754231, 0x186754231], [0x145], [0x15, 0x153246, 0x1546], [0x197, 0x1976423, 0x19764]]

section Trees

-- one theorem after the other, so that their runs do not need memory at the same time
set_option Elab.async false

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideWeights_low_a_1 : FanAboveInsideWeightsDone fanAboveInsideWeightsBox (fanAboveBothLow 5) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 8), (0, 8), (0, 8), (14, 16), (0, 4)] := .plan fanAboveInsideWeightsLong (.cut 4 8
  (.cut 5 4
   (.cut 3 8
    (.cut 6 4
     (.cut 7 4
      (.tree 0x2020203010001020002010001010002010401020002010601020002010c0102000201120106000108160906050417020000030100010001000102000107090605040c030c020002000100020101010001000102000107090605040c0346020000000000000000000a000a020002010001020002010601020002010c01010002010e010400010816090605041702000003010001010001030104010200000301060102000003010c01040001081609060504170100010301010100020001000102000107090605040c033201020000000000000000000b006e020000000000000000000a000a0b01000000000200000000000b000f140e)
      (.cut 4 4
       (.cut 2 8
        (.tree 0x1000102000201000102000107090605040c030a02020201000102010100010201010c0102010106010101010901000112010600010803120b060504131602000000000000000000000b00020000000401000102000000040112010200000004010c0102000002040106010100000304010901050001081609060504170100000104010101020101000102000107090605040c0352020000000000000000000a00000100010200000301000102000107090605040c031002000200010102010101020101000102000107090605040c0332020000000000000000000a000a22020000000000000008000f140e)
        (.tree 0x1000101000107090605040c030a0f140e))
       (.tree 0x1000101000107090605040c030a0f140e)))
     (.tree 0x1000101000107090605040c030a0f140e))
    (.cut 6 4
     (.cut 7 4
      (.cut 4 4
       (.tree 0x20202010001020002010601020002010c0102000201120101000201090105000108160906050417020000030100010200000301060102000003010c0102000003011201010000030109010500010816090605041702020000040106010202000004010c010102000004010901010000000401120104000108160906050417010000000402020101000003010101010000030102010001000104000107090605040c035c0100040000000000000000000c002201020000000000000000000b0046020000000000000000000a000a020002010001020002010c01020002011201020202010601010102010901050001081609060504170200000301000102000003010c0102000003011201020002030106010100010301090105000108160906050417020000000005010601010100000005010501020000000005010c01020000000005011201010000000105010901050001081609060504170100000000050102010201000001050102010001000103000107090605040c033a020000000000000000000a0001000103010101000201000001040102010001000103000107090605040c03110100020000000000000000000c003201020000000000000000000b006e020000000000000000000a000a0b01000000000200000000000b000f140e)
       (.tree 0x1020103010501020002010001020002010601020002010c0102000201120101000201090106000108160906050417000100010200000301000102000107090605040c032a0200000004000100020102010001000102000107090605040c0346020000000000000000000a000a020002010001020002010601020002010c01020002011201010002010e0105000108160906050417020000030100010200000301060102000003010c0102000003011201010001030109010500010816090605041702000200000006010601020000000005010601020000000005010c0102000000000501120101000000010501090105000108160906050417000100010200000000000601000102000107090605040c03220200000004000100000001050102010001000102000107090605040c033a020000000000000000000a0001000001040102010001000102000107090605040c03110100020000000000000000000c003201020000000000000000000b006e020000000000000000000a000a0b01000000000200000000000b000f140e))
      (.cut 4 4
       (.cut 2 8
        (.tree 0x2000003010001000100010200020100010202000301000104000107090605040c030a0202000204010601020101060102010112010201010c010201020109010500010803120b0605041302000000040100010200020100010001000103000107090605040c030a12020000000400340200000000000000000000000c00020202010001020101000102010106010201010c010101010901000112010600010803120b060504131602000000000000000000000b00010002020005010501020002010001020002011201020002010c010202020106010103020109010201010b010700010816090605041702000000020006010001020002010c0102000201060102000200040112010103020109010201010b0106000108160906050417000100010200000000000601000102000000010501020103000107090605040c03180200020026020000000400020000020005010001020002011201020002010c010200020106010103020109010201010b010600010816090605041700010001020000000005010001020000010401020103000107090605040c0318020002001a020000000400020000000000060100010200000000000601120102000000000006010c0102000000000206010601010000020003060109010500010816090605041700010001010000020001060101010100000000010601020103000107090605040c0346020000000000000000000a00000100010200000301000102000000010501020103000107090605040c0322020000000400000100010102000104010101010000010401020103000107090605040c033c020000000000000000000a001002000200010102010101010102010201020101000103000107090605040c0332020000000000000000000a000a22020000000000000008000f140e)
        (.tree 0x100010200000301000102000107090605040c030a0200020301060102010106010101020301050102010112010201010c010202020106010201020109010700010803120b06050413340200000000000000000000000c0000010001020000000401000102000107090605040c030a0301020000000601190103010000000006011901020000000000060123010300010710032a010002020002060106010100000000020601060101000000000206010c01010000000105010e01000112010500010803120b3402000000000000070006010202000205010601010000000205010601010000000205010c0101010109010100000000050112010500010803120b0610020000000005000504133a0200000000000000000000000c00000100010200000301000102000107090605040c030a2a0200000004001602000000000000000000000b00010002020005010501020002010001020002010601020002011201020002010c01020202010601010302010901070001081609060504170001000102000000010501020102000107090605040c032602000000040000010001020000010401020102000107090605040c031a0200000004000201000000000601050102000002000006010c01020000000000060112010200000000020601060101000002000306010901050001081609060504170100000200010601010101000000000106010201020101000103000107090605040c0346020000000000000000000a000001000102000000010501020102000107090605040c032202000000040001020001040101010100000104010201020101000103000107090605040c033c020000000000000000000a001002000200010102010201020101000102000107090605040c0332020000000000000000000a000a22020000000000000008000f140e))
       (.cut 2 8
        (.cut 3 12
         (.tree 0x1000101000107090605040c030a0f140e)
         (.cut 2 4
          (.cut 9 2
           (.tree 0x2010100010201010c010101010e01000112010400010803120b06050413020002010601020002010c01010002010e01000112010400010803120b060504130001000101000201020102000107090605040c030a2a0100000002000000000000000c006201000002000000000000000b000f140e)
           (.tree 0x2010106010201010c010101010e01000112010400010803120b06050413020002010601020002010c01010002010e01000112010400010803120b0605041300010001020000000401000102000107090605040c030a02020000040106010200000301060102000003010c0101000003010e01000112010500010803120b060504133a0200000000000000000000000c00020000000401000102000000040106010200000004010c0102000000040112010101000004010901020000030106010600010816090605041700010001010100000401020102000107090605040c031c01020000000000000000000b000a64020000000200000008002a0100000002000000000000000c006201000002000000000000000b000f140e))
          (.tree 0x2010100010201010c010101010e01000112010400010803120b06050413020002010601020002010c01010002010e01000112010400010803120b0605041300010001020000000401000102000107090605040c030a02020000040106010200000301060102000003010c0101000003010e01000112010500010803120b060504133a0200000000000000000000000c00020000000401000102000000040106010200000004010c0101010000040109010200000004011201020000030106010600010816090605041700010001010100000401020102000107090605040c031c01020000000000000000000b000a64020000000200000008002a0100000002000000000000000c006201000002000000000000000b000f140e)))
        (.cut 3 12
         (.tree 0x1000101000107090605040c030a0f140e)
         (.cut 2 12
          (.cut 9 2
           (.tree 0x20101000102010106010201010c010101010e01000112010500010803120b06050413020002010601020002010c01010002010e01000112010400010803120b060504130001000101000201020102000107090605040c030a2a0100000002000000000000000c006201000002000000000000000b000f140e)
           (.cut 6 2
            (.tree 0x200020100010001000102000107090605040c030a0200020106010101020105010001090100010c01000106010500010803120b06050413340200000000000000000000000c00000100010200000301000102000107090605040c030a020200030106010001060100010e0100010c01000112010500010803120b060504133a0200000000000000000000000c000001000102000201000102000107090605040c030a2a0200000004001602000000000000000000000b000f140e)
            (.tree 0x1000101000107090605040c030a0f140e)))
          (.cut 9 2
           (.tree 0x20101000102010106010201010c010101010e01000112010500010803120b06050413020002010601020002010c01010002010e01000112010400010803120b060504130001000101000201020102000107090605040c030a2a0100000002000000000000000c006201000002000000000000000b000f140e)
           (.cut 6 2
            (.tree 0x1000102000201000102000107090605040c030a02020201000102010106010101010e0100010c01000112010500010803120b060504131602000000000000000000000b00010002020005010501020002010001020002010601020002010c010200020112010201010601010302010901070001081609060504170001000102000000020501000102000107090605040c032602000000040000010001020000020401000102000107090605040c031a020000000400020100000000060105010200000200000601060102000000000006010c01020000000000060112010201010601010000020003060109010600010816090605041701000000000106010201020101000102000107090605040c0346020000000000000000000a000200000301000102000000020501000102000107090605040c03220200000004000100000104010201020101000102000107090605040c033c020000000000000000000a001002000200010102010201020101000102000107090605040c0332020000000000000000000a000a22020000000000000008000f140e)
            (.tree 0x1000101000107090605040c030a0f140e))))))))
     (.tree 0x1000101000107090605040c030a0f140e)))
   (.cut 3 8
    (.cut 6 4
     (.cut 7 4
      (.cut 4 4
       (.tree 0x1000102000201000102000107090605040c030a01000000040101010001000102000107090605040c0301000102000502050100010401010000000005010c0101000000000501060101000000000501120100010901060001081609060504170100000000050201010001000102000107090605040c039c040002000000000000000a000e010002000000000000000a000100010004010a01020000000005010c0102000000000501060102000000000501120101000000000501040105000108160906050417030100000005010301010000020401000102000107090605040c032c020000000000000000000a00020000020005010001010000000005010401020000000005011201020000000005010c01020000000005010601050001081609060504170100000000050101010001000102000107090605040c0334020000000000000000000a0013010000040000000000000000000d00350300020000000000000000000c000a1602000000000000000000000b000202000004010001020000000401000102000000040106010200000004010c01020000000401120101000003040109010600010816090605041701020000020006010501020002010001010102010401020002010601020002010c01020002011201020101060107000108160906050417000100010100010000010601010102000107090605040c03120200000004000001000102010000010501010102000107090605040c031a0200020052020000000000000000000a00020000030100010001000102000107090605040c031002000200010102010101010102010201020101000103000107090605040c0332020000000000000000000a000a22020000000000000008000f140e)
       (.tree 0x1000101000107090605040c030a0f140e))
      (.cut 4 4
       (.cut 2 8
        (.tree 0x1000102000201000102000107090605040c030a020202010001020101000102010106010101010e0100010c01000112010600010803120b060504131602000000000000000000000b00020000000401000102000000040106010200000004010c0102000000040112010201010601010000030401090106000108160906050417020000020005010001020002010601020002010c010200020112010201010601010302010901060001081609060504170001000102010000010501010102000107090605040c031a0200020052020000000000000000000a00020000030100010001000102000107090605040c031002000200010102010101020101000102000107090605040c0332020000000000000000000a000a22020000000000000008000f140e)
        (.tree 0x1000101000107090605040c030a0f140e))
       (.tree 0x1000101000107090605040c030a0f140e)))
     (.tree 0x1000101000107090605040c030a0f140e))
    (.cut 6 4
     (.cut 7 4
      (.cut 4 4
       (.cut 2 8
        (.tree 0x2000003010001000100010200020100010202000301000104000107090605040c030a0202000004010601020000000401060102010100040105010101000004010901020000030106010200000004010c0102000000040112010700010816090605041701010000040102010100000004010201010002000401020102000201000104000107090605040c0326020000000000000000000a000a340200000000000000000000000c00020202010001020101000102010106010201010c010201011201000109010600010803120b060504131602000000000000000000000b000102020004010501020002010001010102010401020002010601020002010c0102000201120102010106010700010816090605041702000002000501000101000101040104010200020106010200020004010c0102000201120102000002040106010600010816090605041700010001020000000005010001020000000401000103000107090605040c0318020002002602000000040002000000000006010001010000000001060104010200000200000601060102000000000006010c0102000000000006011201020101060106000108160906050417010000000000020000000a010501010000010401040102020000040106010200000004010c0102000000040112010201010601060001081609060504170001000102000003010001020000000100000000010a01020103000107090605040c033002000000040000010001020000030100010200000100000000010901020103000107090605040c032e0200000004000001000101000100000200010801010102000100000000010801020103000107090605040c032c020000000400000100010101000002000107010101020100000000010701020103000107090605040c032a02000000040046020000000000000000000a00000100010200000301000102000000000501000103000107090605040c0322020000000400000100010200000301000101010000010501020103000107090605040c01000002000501080101000001040100010101000001050100010100000104010c01040001301f2f2e2d2c400200000000000000000000000c00033c020000000000000000000a001002000200020001000005010501010000030100010100000301060101000003010c010101010901010000030112010201010601070001081609060504170001000102000001010501010101010201020103000107090605040c030e0200020000010001020001010401010101010201020103000107090605040c03060200020000010001010002030201010100020302020103000107090605040c038e040000000000020000000a0032020000000000000000000a000a22020000000000000008000f140e)
        (.tree 0x20102010501020002010601020002010c010100020109010200020112010001060106000108160906050417020002030106010200000301060102000003010c0101000003010901020000030112010001060106000108160906050417010000030102010001000102000107090605040c0326020000000000000000000a0036020000000000000000000a0000010001020101000102000107090605040c032b0100000000000000020000000c000a0f140e))
       (.cut 2 8
        (.tree 0x20002010001020002010601020002010c01020002011201010002010901000106010600010816090605041700010001020000000401000102000107090605040c0302020000040106010200000301060102000003010c01020000030112010100000301090105000108160906050417360200000000000000000000000c00010000030102010001000102000107090605040c0366020000000000020000000a002201020000000000000000000b000a020002010601020002011201020002010c01010202010901040001081609060504170101020102010001000102000107090605040c030a0100020000000000000000000c000a0b01000000000200000000000b000f140e)
        (.tree 0x20202010601020002010601020002010c0101000201090102000201120100010601060001081609060504170100020102010001000102000107090605040c0336020000000000000000000a0000010001020101000102000107090605040c032b0100000000000000020000000c000a0f140e)))
      (.cut 4 4
       (.cut 2 8
        (.tree 0x2000003010001000100010200020100010202000301000104000107090605040c030a0201010601020200020401060102010112010201010c010201020109010500010803120b0605041302000000040100010200020100010001000103000107090605040c030a12020000000400340200000000000000000000000c00020202010001020101000102010106010201010c010101010901000112010600010803120b060504131602000000000000000000000b000102020004010501020002010001020002010601020002010c010200020112010201010601010302010901070001081609060504170200000200050100010200020106010200020004010c0102000201120102000002040106010103020109010600010816090605041700010001020000000005010001020000000401000103000107090605040c03180200020026020000000400020000000000060100010200000200000601060102000000000006010c010200000000000601120102010106010100000200030601090106000108160906050417010000000000020000000a01050102020000040106010200000004010c01020000000401120102010106010102000304010901060001081609060504170001000102000003010001020000000100000000010a01020103000107090605040c033002000000040000010001020000030100010200000100000000010901020103000107090605040c032e0200000004000001000101000100000200010801010102000100000000010801020103000107090605040c032c020000000400000100010101000002000107010101020100000000010701020103000107090605040c032a02000000040046020000000000000000000a00000100010200000301000102000000000501000103000107090605040c0322020000000400000100010200000301000101010000010501020103000107090605040c01000001040100010100020200050108010101000001050100010100000104010c01040001301f2f2e2d2c400200000000000000000000000c00033c020000000000000000000a001002000200020000030100010200000301060102000003010c010200000301120102010106010100030301090106000108160906050417000100010100010301010101010201020103000107090605040c034a020000000000000002000a0032020000000000000000000a000a22020000000000000008000f140e)
        (.tree 0x100010200000301000102000107090605040c030a01020003010501020002010601020002010c01010002010e01000112010500010803120b06050413320200000000000000000000000c00000100010200000301000102000107090605040c030a020002030106010100020301050102010106010201010c0102010112010100020109010600010803120b060504133e0200000000000000000000000c003802000000000000000800000100010200000301000102000107090605040c0301010003010501010002010601010002010c010101010901010002011201020101060106000108160906050417400200000000000000000000000c000001000101020202020102000107090605040c0394040000000000020000000a000a2c020000000000000008000f140e))
       (.cut 2 8
        (.cut 3 12
         (.tree 0x1000101000107090605040c030a0f140e)
         (.cut 2 4
          (.cut 9 2
           (.cut 6 2
            (.tree 0x2010106010201010c010101010e01000112010400010803120b06050413020002010601020002010c01010002010e01000112010400010803120b0605041300010001020000000401000102000107090605040c030a02020000040106010200000301060102000003010c0101000003010e01000112010500010803120b060504133a0200000000000000000000000c00000100010100000301020102000107090605040c030a64020000000200000008002a0100000002000000000000000c006201000002000000000000000b000f140e)
            (.tree 0x1000101000107090605040c030a0f140e))
           (.cut 6 2
            (.tree 0x20000030100010001000102000107090605040c030a02000203010601010101090102010112010201010c010400010803120b06050413340200000000000000000000000c0002020201000102010106010101010e0100010c01000112010500010803120b060504131602000000000000000000000b0002020003010001020002010601020002010c01020002011201010102010901020101060106000108160906050417020000000000060100010200000200000601060102000000000006010c010200000000000601120101000000000106010901020101060106000108160906050417000100010100000000010601020102000107090605040c0346020000000000000000000a000001000102000000000501000102000107090605040c032202000000040000010001010000010401020102000107090605040c033c020000000000000000000a0010020002000001000101010201020102000107090605040c0332020000000000000000000a000a22020000000000000008000f140e)
            (.tree 0x1000101000107090605040c030a0f140e)))
          (.cut 9 2
           (.tree 0x2010100010201010c010101010e01000112010400010803120b06050413020002010601020002010c01010002010e01000112010400010803120b0605041300010001020000000401000102000107090605040c030a02020000040106010200000301060102000003010c0101000003010e01000112010500010803120b060504133a0200000000000000000000000c00000100010100000301020102000107090605040c030a64020000000200000008002a0100000002000000000000000c006201000002000000000000000b000f140e)
           (.cut 6 2
            (.tree 0x200020100010001000102000107090605040c030a020002010601010102010501000109010001120100010c01000106010600010803120b06050413340200000000000000000000000c000201010001000100010001060100010e0100010c01000112010600010803120b060504131602000000000000000000000b000f140e)
            (.tree 0x1000101000107090605040c030a0f140e)))))
        (.cut 3 12
         (.tree 0x1000101000107090605040c030a0f140e)
         (.cut 2 12
          (.cut 9 2
           (.cut 6 2
            (.tree 0x2010106010201010c010101010e01000112010400010803120b06050413020002010601020002010c01010002010e01000112010400010803120b0605041300010001020000000401000102000107090605040c030a02020000040106010200000301060102000003010c0101000003010e01000112010500010803120b060504133a0200000000000000000000000c00000100010100000301020102000107090605040c030a64020000000200000008002a0100000002000000000000000c006201000002000000000000000b000f140e)
            (.tree 0x1000101000107090605040c030a0f140e))
           (.tree 0x10001020101000102000107090605040c030a0f030202010501030102010a01030002010501030002010a01020102010f010500010710030a201f250100010301000101030002040105010100000301050103000103010a01010300000401050102000103010f0102000003010f010700010710030a201f25010001010401000102000101040102010100010004010101020000000401040104000108030d201f270b1e0200000000050001000203010101010001030100010100010301020101000003010201010000030101010001400106000108030d201f270b1e02000000000000070026020000000000000700181d3e0200000000000000000000000c00140e))
          (.cut 9 2
           (.tree 0x100010200000301000102000107090605040c030a02020003010601020002010601020002010c01010002010e01000112010500010803120b06050413320200000000000000000000000c000001000101000201020102000107090605040c030a380200000000000000080000010001010101020102000107090605040c030a2c020000000000000008000f140e)
           (.tree 0x10001020101000102000107090605040c030a0f030202010501030102010a01030002010501030002010a01020002010f010500010710030a201f25010001030100010300020301050103000103010a010300000301050102000103010f0103000003010a0102000003010f010700010710030a201f2501000203010101010001030100010100010301020101000003010101010000030102010001040106000108030d201f270b1e02000000000000070026020000000000000700181d3e0200000000000000000000000c00140e)))))))
     (.tree 0x1000101000107090605040c030a0f140e))))
  (.tree 0x102000301100101020003011101010100030113010200020112010200000301120105000108160906050417000100010200000301000102000107090605040c034501000000000002000000000000000e000100020104010001000102000107090605040c0336020000000000000000000a0000010001020101000102000107090605040c032b0100000000000000020000000c000a0f140e)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideWeights_low_a_2 : FanAboveInsideWeightsDone fanAboveInsideWeightsBox (fanAboveBothLow 5) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 8), (0, 8), (8, 16), (14, 16), (0, 4)] := .plan fanAboveInsideWeightsLong (.cut 4 8
  (.cut 5 4
   (.cut 3 8
    (.cut 6 4
     (.cut 7 12
      (.cut 4 4
       (.cut 2 8
        (.cut 5 2
         (.cut 8 15
          (.tree 0x20101000102010106010101010901000112010400010803120b0605041300010001020101000102000107090605040c030a58020000000000000008000f140e)
          (.tree 0x200000301000102020003010601010000030109010200020112010400010803120b06050413020002010001000100010202000301000103000107090605040c030a4402000000000000000800020202010001020101000102010106010101010901000112010500010803120b060504131602000000000000000000000b000101010101020101000102000107090605040c030a22020000000000000008000f140e))
         (.cut 8 15
          (.tree 0x20101000102010106010101010901000112010400010803120b0605041300010001020101000102000107090605040c030a58020000000000000008000f140e)
          (.tree 0x200000301000102020003010c0102020003010601010200030109010200020112010500010803120b06050413020002010001000100010202000301000103000107090605040c030a44020000000000000008000202020100010201010c0102010106010101010901000112010500010803120b060504131602000000000000000000000b00020002010001020002011201020002010c0102020201060101030201090105000108160906050417010102010101020101000102000107090605040c0348020000000000000000000a000a22020000000000000008000f140e)))
        (.tree 0x2010100010201010c0102010106010101010901000112010500010803120b0605041300010001020101000102000107090605040c030a58020000000000000008000f140e))
       (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e))
      (.cut 4 4
       (.tree 0x20000030100010100010301040102000203010c01020002030106010200000301120102010113010600010803120b060504130001000102000003010001020101000103000107090605040c030a66020000000000000008000200020106010001060101010201050100010c01020101090102010112010600010803120b06050413340200000000000000000000000c0002010100010001000100010c010001060100010901000112010600010803120b060504131602000000000000000000000b000f140e)
       (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e)))
     (.tree 0x30002010001020102030105010100020004010f0103000107100302020003014e010302020304014e010102000104014e010201040104014f0101020003014f010100020004014e01060001081626de02000000000000000000000000000e00020002014e01020002014f010300040004014e010100020004014e010400010816260300020100010101010f010102020105010100020004010f010400010710033201000000000002000000000000000e006c020000000000000000000a0037360300030301000101000303010501030003030105010101010f0102000103010f01050001071003373601000103010101010001030102010101000301030100010201000104010001030106000108033a390b2b010200000000000008007002000000000000070006053800010001020101000102000107090605040c030a80020000000000000008000f140e))
    (.cut 6 4
     (.cut 7 12
      (.cut 4 4
       (.cut 2 8
        (.cut 5 2
         (.cut 8 15
          (.cut 3 12
           (.tree 0x20101000102010106010101010901000112010400010803120b0605041300010001020101000102000107090605040c030a58020000000000000008000f140e)
           (.tree 0x2000000040100010202000004010c0102000200040112010001060101010200040109010500010803120b060504130001000102000000040100010200000301000103000107090605040c030a66020000000000000008000200020301060102010106010101020301050102010112010201010c0101010109010600010803120b06050413340200000000000000000000000c00020202010001020101000102010106010201010c010101010901000112010600010803120b060504131602000000000000000000000b00010002020005010501020002010001020002010601020002010c010200020112010201010601010302010901070001081609060504170001000102000000020501000102000107090605040c032602000000040000010001020000020401000102000107090605040c031a020000000400020000000000060100010200000200000601060102000000000006010c01020000000000060112010201010601010000020003060109010600010816090605041701000000000106010201020101000102000107090605040c0346020000000000000000000a000200000301000102000000020501000102000107090605040c03220200000004000100000104010201020101000102000107090605040c033c020000000000000000000a001002000200010102010201020101000102000107090605040c0332020000000000000000000a000a22020000000000000008000f140e))
          (.tree 0x20000030100010200000301120102000003010c0102020003010601010000030109010500010803120b06050413020000000401000102000200040106010200020004010c010200000301060102000200040112010101020004010901010202000401130107000108160906050417020000000005010001020000020005010601020000020005010c010200000301060102000002000501120101000102000501090101000202000501130107000108160906050417000100010200020100010100010200050102010100010000050102010202000301000105000107090605040c0348020000000000000000000a0054020000000000000000000a000a44020000000000000008000202020100010201010c0102010106010101010901000112010500010803120b060504131602000000000000000000000b00020002010001020002010601020002010c01020002011201020101060101030201090106000108160906050417010102010101010102010201020101000103000107090605040c0348020000000000000000000a000a22020000000000000008000f140e))
         (.cut 8 15
          (.cut 3 12
           (.tree 0x200000104010f0101000000040113010200000004011201020202000401120104000108160906050417000100010100000004010401010002000401040103000107090605040c036101000000020000000000000000000e00020001000105011001020000000005011201010000000005011301030001081609060504170001000101000000000501040102000107090605040c036701000000020000000000000000000e000202000000050106010200000000050106010201000100050105010101000000050109010200000000050112010100000000050113010200020004010601070001081609060504170001000101000000000501040102000107090605040c031c020000000000000000000a002c0200000000000200000000000c00300200000000000000000000000c000a02020201000102010100010201010c0102010106010101010901000112010600010803120b060504131602000000000000000000000b00020101000101000107090605040c030a22020000000000000008000f140e)
           (.tree 0x3010100010201014b010200010710030a1119010002010001010002014101010002014b010300010710030a111901000003010001010300000401000102000003010f0101030000040141010400010710030a11190100030000050100010100000301000101000300000501410102000003010f0101030000040146010500010710030a1119010100000105010001030000000105013d01010000000401400103000108030d111b0b06020000000005000a020000030001000000040100010103000000050100010200000004010f010103000000050141010400010710030a1119010001000005010001010001000005013d0102000000000501040103000108030d111b0b12020000030000010001030000000005020001010000000005010f01010000000005014101010000000005014601010000000005014b010600010710030a1119010000000005020001010000000005013d010001040103000108030d111b0b3e04000000020000070016020000000000000700180200000000000007007c04000000020000070036020000000000000700181d041e0e))
          (.tree 0x20000000401000101000100040104010202000004010c010200020004011201000106010500010803120b06050413000100010200000004010001020002010001020200030100010200000301000105000107090605040c030a66020000000000000008000200020301060102010106010101020301050102010112010201010c010201020109010600010803120b06050413340200000000000000000000000c00020202010001020101000102010106010201010c010101010901000112010600010803120b060504131602000000000000000000000b0002020003010001020002010601020002010c01020002011201020101060101030201090106000108160906050417020000000000060100010200000200000601060102000000000006010c0102000000000006011201020101060101000002000306010901060001081609060504170100000000010601010101000000000106010201020101000103000107090605040c0346020000000000000000000a00000100010200000301000102000000020501000103000107090605040c032202000000040001000001040101010100000104010201020101000103000107090605040c033c020000000000000000000a001002000200010102010101010102010201020101000103000107090605040c0332020000000000000000000a000a22020000000000000008000f140e)))
        (.tree 0x20000000401050101000100040104010200020004010c01020002000401060102000200040112010500010803120b0605041302000003010001000100010200020004010001020202000401000104000107090605040c030a66020000000000000008000200020301060102010106010101020301050102010112010201010c010202020106010201020109010700010803120b06050413340200000000000000000000000c00020001010005010101010000000005010401020000000005010c010200000000050106010200000000050112010500010803120b0605041300010001020000000401000102020000000501000103000107090605040c030a3e0200000000000000080003010200000006011901020001020000060123010301000000000601190102000000000006012301020000000000060137010500010710032a0100020200020601060101000000000206010601010000000105010e01010000000005011301010000000005010c01000112010600010803120b3402000000000000070006010202000205010601010000000205010601010000000205010c0101010109010100000000050112010500010803120b0610020000000005000504133a0200000000000000000000000c00020002000401000102000000040106010202000004010c010100000004010901020000030112010500010803120b060504130200000301000100010001020200000401000103000107090605040c030a44020000000000000008002a0200000004001602000000000000000000000b00010002020005010501020002010001020002011201020002010c01020202010601010302010901060001081609060504170001000102000000020501000102000107090605040c032602000000040000010001020000020401000102000107090605040c031a020000000400020100000000060105010200000200000601120102000002000006010c0102000000000206010601010000020003060109010500010816090605041701000000000106010201020101000102000107090605040c0346020000000000000000000a000001000102000000020501000102000107090605040c03220200000004000100000104010201020101000102000107090605040c033c020000000000000000000a001002000200010102010201020101000102000107090605040c0332020000000000000000000a000a22020000000000000008000f140e))
       (.cut 2 8
        (.cut 3 12
         (.tree 0x2010106010101010e0100010c01000112010400010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e)
         (.cut 2 4
          (.cut 9 2
           (.tree 0x2010100010201010c010101010e01000112010400010803120b06050413020002010601020002010c01010002010e01000112010400010803120b0605041300010001010002010201020101040103000107090605040c030a2a0100000002000000000000000c006201000002000000000000000b000f140e)
           (.tree 0x30101000103010141010201010f010300010710030a11190201000000050100010100010004010001010001000401410101000200000006010f01030000000401460105000107100301010400000006014e010200000004014e0103030200000006014e0103030200000006014ef00101010000000006014e0101010400000006014ef00102010400000006014ff0010200000004014ff001080001081626b202000000000000000000000000000e000a010000000401000101000100040100010100010004014101010200000005010f0103000000040146010500010710030a82020000000000000008001119010000000401000101000000040102010100000004013d010001400104000108030d111b0b24020000000200000700010000000005010001010000010005010001020000000005010f01050002000005010001010000010005014101040002000005014b010600010710030a11190100000000000007020001010000020000060100010100000000000007013d010001400104000108030d111b0b0001000101000000000200070200010100000000000007010f01020000000200000701000101000100000100070141010100000000000007014b010200000002000007014b010700010710030a11193503000000000002070001000000000006010001010200000401000101000000000006013d010001400104000108030d111b0b1a020000000000000700220200000000000007000100000004010001020000030100010100000004013d010001400104000108030d111b0b18020000000000000700a7010000000000020000000000000d00010002010001010002013d01010002013e010001400104000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
          (.cut 9 2
           (.tree 0x2010100010201010c010101010e01000112010400010803120b06050413020002010601020002010c01010002010e01000112010400010803120b0605041302010104010001000101000201020103000107090605040c030a2a0100000002000000000000000c006201000002000000000000000b000f140e)
           (.tree 0x20000030100010100010301040102020003010c0102000003011201000106010500010803120b06050413000100010200000301000102000201000103000107090605040c030a66020000000000000008000200020106010101020105010001090100010c01000106010500010803120b06050413340200000000000000000000000c000201010001000100010001060100010e0100010c01000112010600010803120b060504131602000000000000000000000b000f140e))))
        (.cut 3 12
         (.tree 0x2010106010101010e0100010c01000112010400010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e)
         (.cut 2 12
          (.cut 9 2
           (.tree 0x20101000102010106010201010c010101010e01000112010500010803120b06050413020002010601020002010c01010002010e01000112010400010803120b0605041302010104010001000101000201020103000107090605040c030a2a0100000002000000000000000c006201000002000000000000000b000f140e)
           (.tree 0x200000301000102020003010c01020000030112010001060101020003010e0102010113010600010803120b06050413000100010200000301000102000201000103000107090605040c030a66020000000000000008000200020106010101020105010001090100010c01000106010500010803120b06050413340200000000000000000000000c0002000002040100010200000004010c0102000000040106010101000004010901020000030112010500010803120b060504130001000102000003010001020200000401000103000107090605040c030a3e02000000000000000800020200030106010001060100010e0100010c01000112010500010803120b060504133a0200000000000000000000000c00020002030100010200000301060101000003010e010001130100010c010200020112010600010803120b06050413020002010001000100010202000301000103000107090605040c030a44020000000000000008002a0200000004001602000000000000000000000b000f140e))
          (.cut 9 2
           (.tree 0x20101000102010106010201010c010101010e01000112010500010803120b06050413020002010601020002010c01010002010e01000112010400010803120b0605041302010104010001000101000201020103000107090605040c030a2a0100000002000000000000000c006201000002000000000000000b000f140e)
           (.cut 6 2
            (.tree 0x2000003011201020000030100010100000301090102000203010c01000106010500010803120b060504130001000102000003010001020101000103000107090605040c030a66020000000000000008000200020106010001090100010c01000106010400010803120b06050413340200000000000000000000000c000201010001000100010001060100010e0100010c01000112010600010803120b060504131602000000000000000000000b000f140e)
            (.tree 0x2010106010101010e0100010c01000112010400010803120b06050413020002010601010002010e0100010c01000112010400010803120b0605041302010100010001000102000201000103000107090605040c030a2a0100000002000000000000000c006201000002000000000000000b000f140e)))))))
      (.cut 4 4
       (.tree 0x20000030100010100010301040102000203010c01020000030112010001060102010113010600010803120b06050413000100010201010001020202010001020002010001020002030100010202020301000106000107090605040c030a66020000000000000008000200020106010001060100010c01020101090102010112010500010803120b06050413340200000000000000000000000c0002010100010001000100010c010001060100010901000112010600010803120b060504131602000000000000000000000b000f140e)
       (.cut 2 8
        (.cut 3 12
         (.tree 0x2010106010101010e0100010c01000112010400010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e)
         (.cut 2 4
          (.cut 9 2
           (.tree 0x2010100010101010e0100010c01000112010400010803120b06050413020002010601010002010e0100010c01000112010400010803120b0605041300010001010002010201020101040103000107090605040c030a2a0100000002000000000000000c006201000002000000000000000b000f140e)
           (.tree 0x200000301000102000203010c01020002030106010200000301120100010001010102030109010200020113010700010803120b06050413000100010200020100010200020301000103000107090605040c030a660200000000000000080002000201060100010c0100010e0102010112010400010803120b06050413340200000000000000000000000c0002010100010001060100010e0100010c01000112010500010803120b060504131602000000000000000000000b000f140e))
          (.tree 0x20000030100010100010301040102020003010c01020000030112010001060102010113010600010803120b06050413000100010200000301000102000201000103000107090605040c030a66020000000000000008000200020106010101020105010001090100010c010001060102010112010600010803120b06050413340200000000000000000000000c000201010001000100010001060100010e0100010c01000112010600010803120b060504131602000000000000000000000b000f140e)))
        (.cut 3 12
         (.tree 0x2010106010101010e0100010c01000112010400010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e)
         (.cut 2 12
          (.tree 0x20000030100010100010301040102020003010c01020000030112010001060102010113010600010803120b06050413020002010001000100010200000301000103000107090605040c030a66020000000000000008000200020106010101020105010001090100010c010001060102010112010600010803120b06050413340200000000000000000000000c0002000002040100010200000004010c01020000000401060100010001010100000401090100011301020000030112010700010803120b0605041300010001020200000401000102000107090605040c030a3e02000000000000000800020200030106010001060100010e0100010c01000112010500010803120b060504133a0200000000000000000000000c00020002030100010200000301060101000003010e010001130100010c010200020112010600010803120b06050413020002010001000100010202000301000103000107090605040c030a44020000000000000008002a0200000004001602000000000000000000000b000f140e)
          (.cut 9 2
           (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b06050413020002010601010002010e0100010c01000112010400010803120b0605041302010104010001000101000201020103000107090605040c030a2a0100000002000000000000000c006201000002000000000000000b000f140e)
           (.tree 0x20000030100010100000301090102000203010c0102000003011201000106010500010803120b060504130001000102000003010001020101000103000107090605040c030a66020000000000000008000200020106010001090100010c010001060102010112010500010803120b06050413340200000000000000000000000c000201010001000100010001060100010e0100010c01000112010600010803120b060504131602000000000000000000000b000f140e)))))))
     (.tree 0x20101050102010106010201010c0102010112010101010901000112010600010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e)))
   (.cut 3 8
    (.cut 6 4
     (.cut 7 12
      (.cut 4 4
       (.cut 2 8
        (.tree 0x200000104010f0102010001040110010200000104011101010000000401130100011201020002000401120106000108160906050417000100010100000004010401020002010001010002000401040104000107090605040c036101000000020000000000000000000e00020001000105011001020000000005011201010000000005011301020002011201040001081609060504170100000200050104010001000101000000000501040102000201000104000107090605040c036701000000020000000000000000000e0002000201000102000000040100010200000002000601000103000107090605040c03010102010000000701100101010000000006011301010000000005011301020200000005011201020002000200060112010200020112010600010816090605041702000201000100010001020000000000000701000103000107090605040c038202000000000000000800ca02000000000000000000000000000e00010000020005010401020000000401000101000000000501040102000201000104000107090605040c031c020000000000000000000a002c0200000000000200000000000c00300200000000000000000000000c000a020202010001020101000102010106010101010e0100010c01000112010600010803120b060504131602000000000000000000000b000200020004010001020002010c01020002010601020002011201020101060101030201090106000108160906050417020000030100010200000004010001020101000103000107090605040c0318020002000001000102000003010001020101000103000107090605040c031002000200010102010101020101000102000107090605040c0332020000000000000000000a000a22020000000000000008000f140e)
        (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b0605041300010001020101000102000107090605040c030a58020000000000000008000f140e))
       (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e))
      (.cut 4 4
       (.tree 0x2000003010001010001030104010200000301120102000203010c01020002030106010001000102010113010700010803120b060504130001000102010100010200020301000103000107090605040c030a660200000000000000080002000201060101010201050100010c01000109010001060102010112010600010803120b06050413340200000000000000000000000c000201010001000100010001060100010e0100010c01000112010600010803120b060504131602000000000000000000000b000f140e)
       (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e)))
     (.tree 0x20101000102010106010201010c010101010e01000112010500010803120b06050413010002010a01010002010b01010002010c0100010e01000112010500010803120b06050413000100010201000301000102000107090605040c0302010000040100f00102010000040101f00102010000040102f00102000000040103f00101010000040104f00101000100040104f001020000030103f0010100020103f00108000108341f3332310b00010001010000020401040102000107090605040c0330020000000000000000000a00a802000000000000000000000000000e000a76010000000004000000000000000d009a020000000000000008000f140e))
    (.cut 6 4
     (.cut 7 12
      (.cut 4 4
       (.cut 2 8
        (.cut 5 6
         (.cut 8 15
          (.tree 0x3010100010201014b010200010710030a1119010002010001010002014101010002014b010300010710030a11190100000301000101030000040100010201000004010a0102000003010f0101030000040141010500010710030a11190100030000050100010100000301000101000300000501410102000003010f0101030000040146010500010710030a1119010100000105010001030000000105013d01020000000401040103000108030d111b0b06020000000005000a02000003000100000004010001010300000005010001020100000005010a010200000004010f010103000000050141010500010710030a1119010001000005010001010001000005013d0102000000000501040103000108030d111b0b12020000030000010001030000000005020001010000000005010f01010000000005014101010000000005014601010000000005014b010600010710030a1119010000000005020001010000000005013d010001040103000108030d111b0b3e04000000020000070016020000000000000700180200000000000007007c04000000020000070036020000000000000700181d041e0e)
          (.tree 0x30101000103010141010201014b010300010710030a1119030002020001010002010001010002010a01010002014101010002010f01010002014b010600010710030a1119010002020001010002013d010001400103000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
         (.tree 0x30101000103010141010201014b010300010710030a1119030002020001010002010001010002010a01010002014101010002010f010500010710030a1119010002020001010002013d010001400103000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
        (.tree 0x20000000401050101000100040104010202000004010c01020002000401060102000000040112010500010803120b060504130001000102000003010001020002000401000103000107090605040c030a6602000000000000000800020002030106010101020301050102010112010201010c0102020201060100010601020102010901020102010e010800010803120b06050413340200000000000000000000000c00020001010005010101010000000005010401020000000005011201020000000005010c01020000000005010601000100010600010803120b0605041300010001020000000401000102020000000501000103000107090605040c030a3e0200000000000000080003010200000006011901030200000000060219010101000000000601320101000000000006012301010000000000060137010500010710032a020200020401060101000000000406020601010000000105010e01010000000005010c01000112010500010803120ba60400000002000007000601020200020501060101000000020501060101010109010001060100010c010100000000050112010600010803120b0610020000000005000504133a0200000000000000000000000c00020002000401000102000000040106010100000004010e010001130100010c01020000030112010600010803120b060504130200000301000100010001020200000401000103000107090605040c030a44020000000000000008002a0200000004001602000000000000000000000b00010002020005010501020002010001020002010601020002010c010200020112010201010601010302010901070001081609060504170001000102000000020501000102000107090605040c032602000000040000010001020000020401000102000107090605040c031a020000000400020100000000060105010200000200000601060102000000000006010c010200000200000601120102010106010100000200030601090106000108160906050417010200000200000008010501020000000401000102020000040106010200000004010c01020200000401120102010106010102000304010901070001081609060504170200000000000007010001020000030100010200010000000001080102010100000200010601030102000000000000020801000105000107090605040c032c02000000040001000000020000000801050102000002000000070106010200000004010c0102000000040112010201010601020000010000030701090106000108160906050417020000000000000701000102000100000000010801020102000000000000020801000103000107090605040c0334020000000400020200020046020000000000000000000a000001000102000000020501000102000107090605040c03220200000004000100000104010201020101000102000107090605040c033c020000000000000000000a001002000200010102010201020101000102000107090605040c0332020000000000000000000a000a22020000000000000008000f140e))
       (.cut 2 8
        (.cut 3 12
         (.tree 0x2010106010101010e0100010c01000112010400010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e)
         (.cut 2 4
          (.cut 9 2
           (.cut 6 2
            (.tree 0x2010106010101010e0100010c01000112010400010803120b06050413020002010601010002010e0100010c01000112010400010803120b06050413000100010200000004010001020101040103000107090605040c030a02020000040106010200000301060101000003010e0100010c01000112010500010803120b060504133a0200000000000000000000000c0000010001010000030102010200000301000103000107090605040c030a64020000000200000008002a0100000002000000000000000c006201000002000000000000000b000f140e)
            (.tree 0x2010100010201010c010101010e01000112010400010803120b0605041300010001020101040102000107090605040c030a6201000002000000000000000b000f140e))
           (.tree 0x30101000103010141010201010f010300010710030a11190100000004010001010001000401000101000100040141010200000004010f0103000000040146010200000004014b010600010710030a1119010000000401000101000000040102010100000004013d01040002000401040104000108030d111b0b24020000000200000700010000000401000101000100040100010200000004010f0105020000040141010402000004014b010500010710030a11190100000004010001020000030100010100000004013d010001400104000108030d111b0b18020000000000000700a7010000000000020000000000000d00010002010001010002013e010001040103000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
          (.tree 0x2010100010201010c010101010e01000112010400010803120b06050413020002010601020002010c01010002010e01000112010400010803120b06050413020101000100010001020000000401000102000201000104000107090605040c030a02020000040106010200000301060102000003010c0101000003010e01000112010500010803120b060504133a0200000000000000000000000c00020000000401000102000000040106010200000004010c0102000003010001010100000401090102000000040112010100010004010e01070001081609060504170102000000000601050102000003010001040200000005010601040200000005010c0103020100000501090102000000000501120101010003000006010e0107000108160906050417020000000000060100010001000102020200000501000103000107090605040c032e0200000004000100010000050102010001000101010000040102010200000301000104000107090605040c034e020000000000000000000a001c01020000000000000000000b000a64020000000200000008002a0100000002000000000000000c006201000002000000000000000b000f140e)))
        (.cut 5 6
         (.cut 8 15
          (.tree 0x100010200000301000102000107090605040c0302020200000501120102000000000501120101000100000501130101000000000501130102000003011201050001081609060504170100000000050104010001000102000107090605040c030c020000000000000000000a0000010001020000000401000102000107090605040c039002000000000000000800ba02000000000000000000000000000e000001000102000201000102000107090605040c0378020000000000000008000a00010001020101000102000107090605040c030a58020000000000000008000f140e)
          (.cut 3 12
           (.tree 0x2010106010101010e0100010c01000112010400010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e)
           (.cut 9 2
            (.tree 0x10001000104010201010401020101000104000107090605040c030a0f030202010501030102010a010300020105010201020113010200020113010500010710030a201f250102020101010101020100010101020102010100020102010100020101010001400106000108030d201f270b26020000000000000700181d3e0200000000000000000000000c00140e)
            (.tree 0x101010001030101410103010146010201010f010201014b010500010710030a111900013c01010002013c01020002024b010f02020002034b01020002030f010100020141010100020146010700010710030a1119010002023c0100020001020100013d010001400104000108030d111b0be202000000060002020200000b005a020000000200000700181d041e0e))))
         (.cut 3 12
          (.tree 0x2010106010101010e0100010c01000112010400010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e)
          (.cut 2 12
           (.cut 9 2
            (.tree 0x10001000104010201010401020101000104000107090605040c030a0f030202010501030102010a01030002010501020102011301030002010a010200020113010600010710030a201f25010202010101010102010001010102010201010002010201010002010101010002013e010001400107000108030d201f270b26020000000000000700181d3e0200000000000000000000000c00140e)
            (.tree 0x3010200010101010001010101410101010146010101010f010101014b010600010710030a1119010102000101010102010101013d010001400104000108030d111b0b56040000000200000700181d041e0e))
           (.cut 9 2
            (.tree 0x10001000104010201010401020101000104000107090605040c030a0f030202010501030002010501020102011301030002010a010200020113010500010710030a201f250102020101010101020100010101020102010100020101010100020102010001040106000108030d201f270b26020000000000000700181d3e0200000000000000000000000c00140e)
            (.tree 0x101010001030101410103010146010201014b010400010710030a111900013c01010002013c01020002030f01010002014101010002014601010002024b010600010710030a1119010002023c01000200013d0100013e010001400104000108030d111b0be202000000060002020200000b005a020000000200000700181d041e0e)))))))
      (.cut 4 4
       (.tree 0x20000030100010100010301040102000203010c01020000030112010001060102010113010600010803120b060504130001000102000201000102010100010202020100010200020301000105000107090605040c030a66020000000000000008000200020106010001090100010c010001060102010112010500010803120b06050413340200000000000000000000000c00020101000100010001000109010001060100010c01000112010600010803120b060504131602000000000000000000000b000f140e)
       (.cut 2 8
        (.tree 0x2010100010101010e0100010c01000112010400010803120b06050413020002010601010002010e0100010c01000112010400010803120b06050413000100010201010001020000000401000102000201000104000107090605040c030a02020000040106010001060100010e0100010c01000112010500010803120b060504133a0200000000000000000000000c00020000000401000101010000040104010200000004010c010200000004010601020000030100010200000004011201010200000401130102000003011201080001081609060504170001000101020000040102010200000301000103000107090605040c031c01020000000000000000000b000a64020000000200000008002a0100000002000000000000000c006201000002000000000000000b000f140e)
        (.cut 3 12
         (.tree 0x2010106010101010e0100010c01000112010400010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e)
         (.cut 2 12
          (.tree 0x20000030100010100000301090102020003010c01020000030112010001060102010113010600010803120b06050413020002010001000100010200000301000103000107090605040c030a66020000000000000008000200020106010101020105010001090100010c010001060102010112010600010803120b06050413340200000000000000000000000c00020000020401000101000000040104010200000004010c0102000000040106010001000100011301020000030112010700010803120b0605041300010001020200000401000102000107090605040c030a3e02000000000000000800020200030106010001060100010e0100010c01000112010500010803120b060504133a0200000000000000000000000c00020002030100010200000301060101000003010e010001130100010c010200020112010600010803120b06050413020002010001000100010202000301000103000107090605040c030a44020000000000000008002a0200000004001602000000000000000000000b000f140e)
          (.cut 9 2
           (.cut 6 2
            (.tree 0x2000003010001020000030112010100000301090102000203010c010001060102010113010600010803120b06050413000100010200020100010200000301040103000107090605040c030a66020000000000000008000200020106010001090100010c010001060102010112010500010803120b06050413340200000000000000000000000c000201010001000100010001060100010e0100010c01000112010600010803120b060504131602000000000000000000000b000f140e)
            (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b0605041300010001020101040102000107090605040c030a6201000002000000000000000b000f140e))
           (.tree 0x2000003010001020000030112010100000301090102000203010c010001060102010113010600010803120b06050413000100010200020100010200000301000103000107090605040c030a66020000000000000008000200020106010001090100010c010001060102010112010500010803120b06050413340200000000000000000000000c000201010001000100010001060100010e0100010c01000112010600010803120b060504131602000000000000000000000b000f140e)))))))
     (.tree 0x20101050102010106010201010c0102010112010101010e0100010c01000112010700010803120b0605041300010001020101000102000107090605040c030a80020000000000000008000f140e))))
  (.cut 3 8
   (.cut 2 8
    (.tree 0x1000403020001020101120101000203010c010100040302060101010109010200020112010600010803120b02010100010203000004020001020101320101000003010f01010100000401190101020003011901010200030123010700010710032a010000020401000102010112010300020204010001010000020401060101000103010901000113010600010803120b3202000000000500a303000000000200070001030000040100010100020301190102000003010f010103000004011901010300000401320102000003012301020000030137010700010710032a010000020401000101000002040106010100000204010c010200010301090101010000040112010500010803120b1e02000000000500010002030100010100020301060101000203010c010101010e0100010c01000112010600010803120b6c020000000200000700de020000000000000000000000000d000605041300010001020101000102000107090605040c030a80020000000000000008000f140e)
    (.tree 0x301010f0102010106010201010c010101010e01000112010500010803120b06050413010002010a01010002010b01010002010c0100010e01000112010500010803120b06050413020002030100010001000102000107090605040c0302010000040100f00102010000040101f00102000002040103f00102010000040102f00102000000040103f00101010000040104f001020000030103f00101000100040104f00108000108341f3332310b00010001010000020401040102000107090605040c0330020000000000000000000a00a802000000000000000000000000000e000a76010000000004000000000000000d009a020000000000000008000f140e))
   (.cut 2 8
    (.cut 6 4
     (.tree 0x20101000102010106010201010c0102010112010101010e010001130100010c010700010803120b06050413020002010001020002010601020002010c01020002011201010002010e010001130100010c010700010803120b060504130200000301060102000003010c010200000301120101000003010e010001130100010c01000112010700010803120b060504130201010001000100010200000301000103000107090605040c030a2a0100000002000000000000000c006201000002000000000000000b0080020000000000000008000f140e)
     (.tree 0x20101000102010106010201010c010101010e01000112010500010803120b06050413020002010001020002010601020002010c01010002010e01000112010500010803120b0605041302000003010c0101000003010e01000112010300010803120b060504130201010001000100010200000301000103000107090605040c030a32010000000002000000000000000d006e01000002000000000000000b009a020000000000000008000f140e))
    (.tree 0x301010f0102010106010201010c0102010112010101010e01000113010600010803120b06050413020002010001020002010601020002010c01020002011201010002010e01000113010600010803120b0605041302000003010c010200000301120101000003010e010300010803120b060504130303030000000007013201010301000000000701000101000400020006011901010100040002000701320101040003000200070123010103010200020007011901030102000200060132010200010002000601230101020002010200070137010900010710032a010000020000000701000101000004000200070106010400020004010c01030004000200060112010202030002000601090101010102000200070113010600010803120b0e0200000300010002000000060105010201000000050109010100040002000601060101000400020006010c01040002000401120102020000040113010600010803120b52020000000000000700060102000000050100010100000004010901010400020005010601010400020005010c010104000200050112010401020004010e010600010803120b0640020000000005000504130200000004010001000100010200020100010200000301000104000107090605040c030a880200000000000000080032010000000002000000000000000d006e01000002000000000000000b009a020000000000000008000f140e)))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideWeights_low_a_3 : FanAboveInsideWeightsDone fanAboveInsideWeightsBox (fanAboveBothLow 5) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 8), (8, 12), (0, 8), (0, 8), (14, 16), (0, 4)] := .plan fanAboveInsideWeightsLong (.cut 3 8
  (.cut 6 4
   (.cut 7 4
    (.cut 4 4
     (.cut 2 8
      (.tree 0x201010c0102000003010c01020101120102020003010e010400010803120b06050413000100010200000301000102000201000103000107090605040c030a00010000000000000200000000000d0002020201000102010100010201010c01020101060102010112010101010e010600010803120b060504131602000000000000000000000b00020001030103010200000004010001000100010101010301020000010401030105000107090605040c030202020004010001020002010001010102010401020002010601020002010c010200020112010201010601070001081609060504172002000000000000000000000b00020000000401000102020000040106010200000004010c010100000104010e0102020000040112010201010601060001081609060504170200000301000101000001040103010001000103000107090605040c034a020000000000000000000a0010020002000200000301060102000003010c0101000103010e0102000003011201020101060101000303010901060001081609060504170201000000050105010100000004010501010101040101000000040106010100000004010c0101000000040112010101010e010201010601080001081609060504170001000102000001010501010101010201030103000107090605040c031002000200020000000005010001020000000005010c010200000000050106010200000000050112010100000000050104010201010601060001081609060504170001000101000000010501010101000000010501030103000107090605040c031201020000000000000000000b001c0100040000000000000000000c00010100020000000000000000000c0032020000000000000000000a000a22020000000000000008000f140e)
      (.tree 0x20101000101010104010201010c0102010106010001000102010112010101010e0107000108160906050417020002010c01020002010b01020002011201010002010e01040001081609060504170100020103010001000102000107090605040c031f010000020000000000000000000d0056020000000000000002000a000a0f140e))
     (.tree 0x20202010601020102010501010002010401020002010601020002010c0100010001020002011201010002010e01080001081609060504170100020103010001000102000107090605040c0336020000000000000000000a0000010001020000000401000102000107090605040c03020100010005010a01020000000005011201020000020005010c01020101020005010b01010100020005010e01050001081609060504170001000101000000000501030101000200000501030103000107090605040c0344020000000000000000000a005a020000000000000000000000000d000202000004010601020000000401060101010000040109010200020004010c01020002000401120105000108160906050417000100010100000004010301010002000401030103000107090605040c0346020000000000000000000a00360200000000000000000000000c0002000203010c0102000003010a0102000003010c010200000301120101000003010e01050001081609060504170100000301030100020001000101000203013f013c0203000107090605040c0367030000020000000000000000000d001802000000000000000000000b002b0100000000000000020000000c000a0f140e))
    (.cut 4 4
     (.cut 2 8
      (.tree 0x1000103010e010201010c0102000003010c0102010112010400010803120b06050413000100010200000301000102000201000103000107090605040c030a00010000000000000200000000000d00020202010001020101000102010106010101010e0100010c01000112010600010803120b060504131602000000000000000000000b00020001030103010200000004010001000100010101010301020000010401030105000107090605040c030202020004010001020002010001010102010401020002010601020002010c0102000201120102010106010201010c01080001081609060504172002000000000000000000000b00020000000401000102020000040106010200000004010c010100000104010e0102020000040112010201010601060001081609060504170200000301000101000001040103010001000103000107090605040c034a020000000000000000000a0010020002000200000301060102000003010c01020000030112010201010601010003030109010201010c01060001081609060504170201000000050105010100000004010501010101040101000000040106010100000004010c010101010e01010000000401120102010106010201010c01090001081609060504170001000102000001010501010101010201030103000107090605040c031002000200020000000005010001010000000105010401020000000005010c010200000000050106010200000000050112010201010601040200000205010c01070001081609060504170001000101000000010501010101000000010501030103000107090605040c031201020000000000000000000b001c0100040000000000000000000c00010100020000000000000000000c0032020000000000000000000a000a22020000000000000008000f140e)
      (.tree 0x10101000101010115010101012a0101010118010101012b0105000108030d150b1805041a0001000102000201000102000107090605040c030a02020003010c0104000203010c0100010c0106020203010c0104010203010e010101011201040002030112010700010803120b060504130200000301000101010100010001000103000107090605040c030a42020000000000060060020000000000000000000000000d000f6a01000000000400000000000b00140e))
     (.tree 0x10101000101010115010101012a0101010118010101012b0105000108030d150b1805041a0001000102000200020501000102000107090605040c03010006010205010c01010002010c01010000000005010e0104010203011201020000000005010c0104010203010c01010206010205010c010201020301120102000203010e010900010816090605041764020000000000000000000000000d000001000102000400020501000102000107090605040c03010100030102010101000301070101000201120105010303010e010402020000000005010c01010002010c0104010203010c01010000000105010201000202000203010e0102000203010c010a00010816090605041798020000000000000000000000000d00480200000000000000000000000c000200000301000101010100010001000103000107090605040c034602000000000006000102020203010001000102000107090605040c0323010000040000000000000000000d000a0f6a01000000000400000000000b00140e)))
   (.tree 0x101020100010102000301000101010201190101000103013201020002010f01010200030119010300020132010700010710030a1c01000103010001040001030203010100010301150101000103012a010100020100010101010301180106000108030d150b5002000000020000070001000103012801010000030115010200000301170103000003012a01010101180105000108030d150b010001030100010300060003050114010002020000000005010f010200060003050200010100010301190102000003010f0101000300010501190101000201320102000003012301020002030123010a00010710030a1c010001000105010001030000060003060114010002020000060003060200010300000100010601320101000100010501190101000000000006012301010000030001060119010100000100050132010100020002050123010900010710030a1c0101000000020307012801000201000000010106010001010000000101060115010100010104012a010100020004011701010000000001060118010100000104012b0107000108030d150b0100000100010601000104000002060003070200010103000104011901030100010401320101000001000106011901020000010000000701230102000003010f0101000000010006013201010000020002060123010900010710030a1c1002000000040024020000030026020000030001000101040100010200020103010100010104011501010102012a0101000001040118010101012b0106000108030d150b1e020000030028010200000000000700360200000000000007001805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e))
  (.cut 6 4
   (.cut 7 4
    (.cut 4 4
     (.cut 2 8
      (.cut 5 10
       (.cut 8 15
        (.tree 0x101010001010101030101010115010101012a010001180105000108030d150b1805041a0001000102000201000102000107090605040c030a0f0101000100050114010300000200050119010300000000050132010300000000050119010400010710030a1c010200020005011501010100010005011401010000000005011501010000000005012a010001180105000108030d150b240200000000000007001805041a00010001020000000401000102000107090605040c030a0f200200000004000200000301000101000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)
        (.cut 3 12
         (.tree 0x100010200020100010200000301000103000107090605040c030a020002030106010201010601010102030105010101010e010201010c0102010112010600010803120b06050413340200000000000000000000000c0002020201000102010106010201010c010201011201000109010500010803120b060504131602000000000000000000000b0002020003010001010102010401020002010601020002010c0102000201120102010106010600010816090605041701000000000106010401020000000000060100010200000200000601060102000000000006010c0102000000000006011201020101060106000108160906050417010000020000000701050102020000040106010200000004010c010200000100000107010e01020000000401120102010106010102000304010901070001081609060504170001000102000003010001020100000000010701020103000107090605040c032a02000000040046020000000000000000000a00000100010200000301000102000000000501000103000107090605040c03220200000004000001000102000003010001010000010401020103000107090605040c033c020000000000000000000a00100200020002000003010001010001030104010200000301060102000003010c0102000003011201020101060106000108160906050417000100010100010301010101010201020103000107090605040c0348020000000000000002000a0032020000000000000000000a000a22020000000000000008000f140e)
         (.cut 2 4
          (.cut 9 2
           (.cut 9 1
            (.tree 0x100010100000301020102000201000103000107090605040c030a020002030106010201010601010001030109010201010c0102010112010500010803120b06050413340200000000000000000000000c0002020201000102010106010201010c010201011201000109010500010803120b060504131602000000000000000000000b00000100010101010101010101020103000107090605040c030a22020000000000000008000f140e)
            (.cut 6 2
             (.tree 0x10001020000030100010200020100010202000301000104000107090605040c030a020002030106010201010c010202020112010201020109010400010803120b06050413340200000000000000000000000c000202020100010201011201000106010001090100010c010500010803120b060504131602000000000000000000000b0001020000040105010100010301040102010100010202000301060102020003010c010202000301120106000108160906050417000100010200000104010201020002010001020002010401020104000107090605040c0334020000000400000100010100010301020102000201000103000107090605040c0328020000000000000000000a000200020100010001000101010104010001060100010c01000112010101010901070001081609060504171802000000000000000000000b000a22020000000000000008000f140e)
             (.tree 0x101010001000103010101012a01000118010001150105000108030d150b1805041a0001000102000201000102000107090605040c030a0f02000200040115010001000100012a01000115010001180105000108030d150b1805041a00010001020000000401000102000107090605040c030a0f200200000004000200000301000101000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)))
           (.tree 0x10002010001030002010001010002010a010300020141010400010710030a111903000003010001030000030141010300000301460103010003014b010400010710030a11190101000302000101010003013d010001400103000108030d111b0b2402000000000000070056020004000000000700020101000101010141010200010710030a11196d030000000002000700181d041e0e))
          (.tree 0x1010100010001030101010115010101012a010001180105000108030d150b1805041a0001000102000201000102000107090605040c030a0f0300000200050105010300000000050105010200010710030a201f250300000002000601050103000000010006010a010300000000000601050102000000010006010f010400010710030a201f25010002000200060101010100010001000601000101000000010006010201010000000000060102010100000000000601010101000000000006013e01010101040107000108030d201f270b2c02000000000000070032020000000000000700181d00010001020000000401000102000107090605040c030a0f20020000000400000100010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e))))
       (.cut 8 15
        (.tree 0x1010100010001030101010115010101012a01000118010001150106000108030d150b1805041a0001000102000201000102000107090605040c030a0f0101000100050114010300000200050119010300000000050132010300000000050119010400010710030a1c010200020005011501010100010005011401010000000005011501010000000005012a010001180105000108030d150b240200000000000007001805041a00010001020000000401000102000107090605040c030a0f2002000000040001010100010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)
        (.cut 3 12
         (.tree 0x20000000401000101000100040104010202000004010c0102000200040106010001000102020000040112010200020106010102000004010e010800010816090605041700010001020000030100010100000004010301020002010001010002000401030105000107090605040c0350020000000000000000000a000a020002030106010201010601010102030105010101010e010201010c0102010112010600010803120b06050413340200000000000000000000000c0002020201000102010106010201010c0102010112010101010e010500010803120b060504131602000000000000000000000b00020000030100010100010301040102010100010202000301060102020003010c0102020003011201060001081609060504170102000000050105010100000104010401020101000102000200040106010200020004010c01020002000401120106000108160906050417020000000005010001020002010001000100010100010301030104000107090605040c032a020000000400000100010200020100010100000104010201010000010401030104000107090605040c033c020000000000000000000a0048020000000000000000000a000202000301000102000003010001010001030104010200000301060102000003010c0101000103010e01020000030112010201010601080001081609060504170001000101000103010101010001030102010100010301030104000107090605040c0320020000000000000000000a001802000000000000000000000b000a22020000000000000008000f140e)
         (.cut 2 4
          (.cut 9 2
           (.cut 9 1
            (.cut 6 2
             (.tree 0x1010100010101012a01000118010001150104000108030d150b1805041a020002010001020002011201020002010601020002010c01000109010500010803120b060504130001000102010202010102010202020101010201030104000107090605040c030a2c020000000000000008000f6a01000000000400000000000b00140e)
             (.tree 0x100010200000301000102000107090605040c030a02000203010601020101060101010109010201010c0102010112010500010803120b06050413340200000000000000000000000c0002020201000102010106010201010c01020101120101010109010500010803120b060504131602000000000000000000000b0000010001010101020102000107090605040c030a22020000000000000008000f140e))
            (.tree 0x10002010001030002010001030002014101020002014901020002014b010500010710030a111903000003010001030000030141010200000301490103010003014b010400010710030a1119010001000401000105000100040300010100010004010d01010001000401130102000000040141010500010710030a1119060000010001000703000101010100060000070102010102010401000007013d01010002013e010102010300000007014001010002013f0106000108030d111b0b000100010101000000000007010001010000000000060113010202000101000007014101020002000000060149010500010710030a11190e0200000004000100000000000603000100013d0101000000000501400103000108030d111b0bbc02000000060002020200000b00010000000005020001010000000005013d01010002013e010001400104000108030d111b0b3e0400020102010207005a04000200000000070024020000000000000700560200040000000007000201010001010101410102010146010101014b010400010710030a11196d030000000002000700181d041e0e))
           (.tree 0x10002010001030002010001030002010a01030002014101020002014b010500010710030a1119020102040001010002013d010001400103000108030d111b0b560200040000000007000201010001010101410102010146010101014b010400010710030a11196d030000000002000700181d041e0e))
          (.tree 0x101010001000103010101012a01000118010001150105000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f030000020005010501020000010005010f01030000010005010a010300000000050105010400010710030a201f25010200020005010101010100010005010001010000010005010201010000000005010201010000000005010101010000000005013e0101000201040107000108030d201f270b32020000000000000700181d000100010101010001020000000401000103000107090605040c030a0f200200000004000001000101010100010200000301000103000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)))))
      (.tree 0x10101140101010100010001030101010115010101012a0100011501010101180107000108030d150b1805041a010101000100010001020000000401000103000107090605040c030a01020000040105010200000301060102000003010c0102000003011201000109010500010803120b06050413320200000000000000000000000c00010101000100010001020000000401000103000107090605040c030a020002000401060101000200040105010100010104010901020002010601020002010c010200020112010600010803120b060504133e0200000000000000000000000c003802000000000000000800010101000100010001020000000401000103000107090605040c030101000004010501010201030209010100000301060101000003010c010100000301120102010201060106000108160906050417400200000000000000000000000c000100000004010501010002010402090101000000040106010100000004010c010100000004011201020102010601060001081609060504170102020302030100010001010002010402020103000107090605040c03300100040000000000000000000c0094040000000000020000000a000a2c020000000000000008000f6a01000000000400000000000b00140e))
     (.cut 2 8
      (.cut 3 12
       (.tree 0x20202010601020102010501020002010601020002010c0100010001010002010901020002011201010002010e01080001081609060504170100020103010001000102000107090605040c0336020000000000000000000a0000010001020000000401000102000107090605040c03020100010005010a01010100020005010e01020000020005010c01020101020005010b010200020000050112010200020204010c01060001081609060504170001000101000000000501030102000107090605040c0344020000000000000000000a005a020000000000000000000000000d00020200000401060101010101040104010200020004010c01020002000401060102000002040112010500010816090605041700010001010000000401030102000107090605040c0346020000000000000000000a00360200000000000000000000000c0002000003010c0102000203010c010200000301120101000003010e01040001081609060504170100000301030100020001000102000107090605040c0367030000020000000000000000000d001802000000000000000000000b002b0100000000000000020000000c000a0f140e)
       (.cut 2 4
        (.cut 9 2
         (.cut 6 2
          (.tree 0x10101000101010115010101012a0100011801000115010101012b0106000108030d150b1805041a000100010001030102000201000103000107090605040c030a0f020002000200060106010200000000000601000102000000000106020901010000000101060109010200000000000601060102000000000006010c010200000000000601120101010106010800010816090605041702000000000106020201010000000001060103010001000103000107090605040c031e020000000000000000000a000200000001050202010100000001050103010001000103000107090605040c030c020000000000000000000a000a0f000100010101010301020000000401000103000107090605040c030a0f2002000000040001010103010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)
          (.tree 0x1000101000107090605040c030a0f140e))
         (.cut 6 2
          (.tree 0x1010100010101012a0100012c01000115010101012b0105000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f02000200040115010001000100012a01000115010001180105000108030d150b1805041a000100010101010001020000000401000103000107090605040c030a0f2002000000040001010100010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)
          (.tree 0x1000101000107090605040c030a0f140e)))
        (.cut 9 2
         (.cut 6 2
          (.tree 0x10101000101010115010101012a0100012c01000115010101012b0106000108030d150b1805041a000100010001030102000201000103000107090605040c030a0f0200020002000601060102000000000106020901010000000101060109010200000000000601060102000000000006010c010200000000000601120101010106010700010816090605041702000000000106020201010000000001060103010001000103000107090605040c031e020000000000000000000a000200000001050202010100000001050103010001000103000107090605040c030c020000000000000000000a000a0f000100010101010301020000000401000103000107090605040c030a0f2002000000040001010103010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)
          (.tree 0x1000101000107090605040c030a0f140e))
         (.tree 0x10101000101010115010101012a0100012c010101012b0105000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f030000020005015001010000020005015001020000010005016401030000000005015001040001070924030a23010200020005011501010100010005011401010002011701010000000005011501010000000005012a010001180106000108030d150b182a0200000000050005041a000100010101010001020000000401000103000107090605040c030a0f2002000000040001010100010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e))))
      (.cut 3 12
       (.tree 0x20202010601020002010601020002010c0100010001010002010901020002011201010002010e01070001081609060504170100020103010001000102000107090605040c0336020000000000000000000a0000010001020002010001020101000102020201000104000107090605040c0302000003010a0102000203010c0101000003010c010200000301120101000003010e01050001081609060504170100000301030100020001000101000403010301000203000107090605040c0367030000020000000000000000000d001802000000000000000000000b002b0100000000000000020000000c000a0f140e)
       (.cut 2 12
        (.cut 9 2
         (.cut 6 2
          (.tree 0x10101000101010115010101012a0100012c010101012b0105000108030d150b1805041a0001000102000201000102000107090605040c030a0f020000020002000701060102000000000000070106010200000000000007010c01020000000000000701120101000000000001070109010100000000000007010e0106000108160906050417020000000000010702020101000000000001070103010001000103000107090605040c0328020000000000000000000a0002000000000106020201010000000001060103010001000103000107090605040c031e020000000000000000000a000200000001050202010001000102000107090605040c030c020000000000000000000a000a0f0101010301020000000401000102000107090605040c030a0f2002000000040001010103010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)
          (.tree 0x103010001000102000107090605040c030a0f140e))
         (.tree 0x10101000101010115010101012a0100012c010101012b0105000108030d150b1805041a0001000102000201000102000107090605040c030a0f0302000301500101020003015001020100030164010300000301500102000103016401050001070924030a23010101000401140103000200040119010300000004011901030000000401320102000000040123010500010710030a1c0101020004011501010101000401140101010000040115010101000004012a010001180105000108030d150b2202000000000000070018240200000000050005041a3e0200000000000000000000000c006a01000000000400000000000b00140e))
        (.cut 9 2
         (.tree 0x60004030228010002010101000101010115010101012a0100011701010101180106000108030d150b010102010001030003000401190101020300040100010201010301190102020003012701020300030132010600010710030a1c01000004040228010002010000010401000101020001040115010101012a0101000201150101020001040118010101012b0107000108030d150b1e020000030008020002000304020228010002010102011501010102012a0101010118010101012b0105000108030d150b2c0200000000000007001805041a000100010200000104010301020000000401000103000107090605040c030a02020000040106010200000301060102000003010c0102000003011201000109010500010803120b06050413320200000000000000000000000c0000010001020001030202010100010301030103000107090605040c030a38020000000000000008000001000102010202020101010201030103000107090605040c030a2c020000000000000008000f6a01000000000400000000000b00140e)
         (.tree 0x10101000101010115010101012a0100011701010101180105000108030d150b1805041a0001000102000201000102000107090605040c030a0f030200030150010102000301500102010003016401030000030150010400010302640101000003015001060001070924030a23010101000401140103000200040119010300000004011901030000000401320102000000040123010500010710030a1c010102000401150101010000040115010101000004012a010001180104000108030d150b2202000000000000070018240200000000050005041a3e0200000000000000000000000c006a01000000000400000000000b00140e))))))
    (.cut 4 4
     (.cut 2 8
      (.cut 5 10
       (.cut 8 15
        (.tree 0x2010100010001030101010115010101012a01010101180105000108030d150b1805041a0001000102000201000102000107090605040c030a0f020002000401150101000201170100012a01000115010001180105000108030d150b1805041a00010001020000000401000102000107090605040c030a0f200200000004000200000301000101000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)
        (.cut 3 12
         (.tree 0x100010200000301000102000201000103000107090605040c030a0200020301060101010203010501010101090102010112010201010c010202020106010600010803120b06050413340200000000000000000000000c0002020201000102010106010101010e0100010c01000112010500010803120b060504131602000000000000000000000b0002020003010001020002010601020002010c0102000201120102010106010103020109010600010816090605041701000000000106010401020000000000060100010200000200000601060102000000000006010c0102000000000006011201020101060106000108160906050417010000020000000701050102020000040106010200000004010c010200000100000107010e01020000000401120102010106010102000304010901070001081609060504170001000102000003010001020100000000010701020103000107090605040c032a02000000040046020000000000000000000a00000100010200000301000102000000000501000103000107090605040c03220200000004000001000102000003010001010000010401020103000107090605040c033c020000000000000000000a00100200020002000003010001010001030104010200000301060102000003010c0102000003011201020101060106000108160906050417000100010100010301010101010201020103000107090605040c0348020000000000000002000a0032020000000000000000000a000a22020000000000000008000f140e)
         (.tree 0x10002010001030002010001010002010a01030002014101020002014b010500010710030a111903000003010001030000030141010300000301460103010003014b010400010710030a111901000100040100010500010004030001020000000401410102000100040146010200020004014b010500010710030a1119060000000100010008030001010001000200000008013d01010002013e0101000001000100000801000102000000000000000801400105000108030d111b0b0200000000000007010001010001000000000008010001020001000000000008010a0101000000000006010f010100010000000000080141010500010710030a11191202000000040000010001010100000000000701000101000000000006010a0101000000000006010f0102020001010000070141010500010710030a11190e0200000004000100000000000603000100013d0101000000000501400103000108030d111b0bbc02000000060002020200000b00010000000005010001010000000005013d01010002013e01000100010001400105000108030d111b0b3e0400020102010207005a0400020000000007002402000000000000070056020004000000000700020101000101010141010101014b010300010710030a11196d030000000002000700181d041e0e)))
       (.cut 8 15
        (.tree 0x10002010001030002010001010002010a01030002014101020002014b010500010710030a11190301000302000103000003010001030000030141010300000301460103010003014b010500010710030a111901000100040100010200000004010001020000000401410102000100040146010200020004014b010500010710030a111900010001030000000005020001010000000005010a01010000000005014101010000000005014b010500010710030a111900010001020300000000000702000101000000000006010a0101010000000000070141010100000000000601460101000000000006014b010600010710030a111902000100000000070200010100010000000007013d010100000000000601400103000108030d111b0b10020000000005000100000000000602000101000000000006013d010001400103000108030d111b0b34040000000200000700400400000002000007005a0400020000000007002402000000000000070056020004000000000700020101000102010146010101014b010300010710030a11196d030000000002000700181d041e0e)
        (.tree 0x10002010001030002010001030002010a01030002014101020002014b010500010710030a111903000003010001030000030141010300000301460103010003014b010400010710030a1119010001000401000105000100040300010200010004010a0102000000040141010200020004014b010500010710030a1119010000000000060100010101000000000601000103000000000006010a010101000000000601410103000000000006014601010000000005014b010600010710030a11190100000000000601000101000000000006013d010001040103000108030d111b0b3002000200000000070001000000000502000100013d010001400103000108030d111b0b400400000002000007005a04000200000000070024020000000000000700560200040000000007000201010001010101410102010146010101014b010400010710030a11196d030000000002000700181d041e0e)))
      (.tree 0x10101000101010115010101012a0100011701010101180105000108030d150b1805041a010101000100010001020000000401000103000107090605040c030a01020000040105010200000301060102000003010c01010001030109010101010c01000112010600010803120b06050413320200000000000000000000000c00010101000100010001020000000401000103000107090605040c030a02000200040106010100020004010501020002010601020002010c01020002011201010102010e01010000030109010700010803120b060504133e0200000000000000000000000c003802000000000000000800010101000100010001020000000401000103000107090605040c030101000004010501010201030209010100000301060101000003010c010100000301120102010201060106000108160906050417400200000000000000000000000c000100000004010501010002010402090101000000040106010100000004010c010100000004011201020102010601020102010c01070001081609060504170102020302030100010001010002010402020103000107090605040c03300100040000000000000000000c0094040000000000020000000a000a2c020000000000000008000f6a01000000000400000000000b00140e))
     (.cut 2 8
      (.cut 5 10
       (.cut 8 15
        (.tree 0x1000101000107090605040c030a0f140e)
        (.cut 3 12
         (.tree 0x1000101000107090605040c030a0f140e)
         (.cut 2 4
          (.cut 9 2
           (.cut 9 1
            (.tree 0x10101000101010115010101012a0100011701010101180105000108030d150b1805041a00010001020000000401000102000107090605040c030a020200000401060102000003010c0101000103010901000112010400010803120b06050413320200000000000000000000000c00000100010200010302020102000107090605040c030a38020000000000000008000001000102010202020102000107090605040c030a2c020000000000000008000f6a01000000000400000000000b00140e)
            (.tree 0x30101000103010146010201014b010300010710030a1119010000000401000101000100040100010100000004010a0101000100040141010200000004014b010500010710030a111900010001010000010005010001010002010a010100000100050141010200000000050113010500010710030a1119010000000005010001010000000005010201010000000005013d0101000001000501400104000108030d111b0b1a0200000002000007002402000000020000070001000000040100010100010004010001020000000401130105020000040141010400010710030a1119020001000000060100010100000004010001010002000005013d010001400104000108030d111b0b01000000000501000101000100000100070100010200000000050113010100010000010007014101020500020000060141010500010710030a11190100000100000007010001010002000005013d01010200000000000701400103000108030d111b0b0602000003000802000200000100010200000003000602000101020003010a0101000000010006014101010002014f0101000002020006014b010600010710030a111901000000000006010001020000000003000702000101000002020006010001010000000001000701410101000000010006014f010500010710030a111901000100000000070100010100010000000007013d0102000003013d01010000000000000701400104000108030d111b0b0c02000003000e02000003001602000000000000070018020000000000000700a7010000000000020000000000000d00010002020001010002013d010100020102010001400104000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
           (.tree 0x30101000103010146010201014b010300010710030a1119010000000401000101000100040100010100000004010a0101000100040141010200000004014b010500010710030a1119010000000401000101000000040102010100000004013d0101000201400104000108030d111b0b24020000000200000700010000000401000101000100040100010200000004010f0105020000040141010400010710030a1119010000000401000102000003013d010001400103000108030d111b0b18020000000000000700a7010000000000020000000000000d00010002010001010002013e010001400103000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
          (.tree 0x10101000101010115010101012a0100011701010101180105000108030d150b1805041a0001000102000201000102000107090605040c030a0f030000020005015001010100010005013c0102000001000501640103000000000501500100016401050001070924030a23010200020005011501010000000005011501010000000005012a01000117010001180105000108030d150b182a0200000000050005041a00010001020000000401000102000107090605040c030a0f2002000000040001010100010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e))))
       (.cut 8 15
        (.tree 0x1000101000107090605040c030a0f140e)
        (.cut 3 12
         (.tree 0x10101000101010115010101012a0101010118010101012b0105000108030d150b1805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e)
         (.cut 2 4
          (.cut 9 2
           (.cut 9 1
            (.tree 0x10101000101010115010101012a0100011701010101180105000108030d150b1805041a0001000100010301020000000401000103000107090605040c030a020200000401060102000003010c0101000103010901000112010400010803120b06050413320200000000000000000000000c0000010001020001030202010100010301030103000107090605040c030a38020000000000000008000001000102010202010102010202020103000107090605040c030a2c020000000000000008000f6a01000000000400000000000b00140e)
            (.tree 0x30101000103010146010201014b010300010710030a1119010000000401000101000100040100010300000004010a0101000100040141010200000004014b010500010710030a1119010000000401000101000000040102010100000004013d0101000201400104000108030d111b0b2402000000020000070001000000040100010100010004010001020000000401130105020000040141010400010710030a1119010000000401000102000003013d010001400103000108030d111b0b18020000000000000700a7010000000000020000000000000d00010002010001010002013d010100020102010001400104000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
           (.tree 0x30101000103010146010201014b010300010710030a1119010000000401000101000100040100010300000004010a0101000100040141010200000004014b010500010710030a11190100000004010001010000000401020101000201400103000108030d111b0b24020000000200000700010000000401000101000100040100010200000004010f0105020000040141010400010710030a1119010000000401000102000003013d010001400103000108030d111b0b18020000000000000700a7010000000000020000000000000d00010002010001010002013e010001400103000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
          (.tree 0x10101000101010115010101012a0100011701010101180105000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f030000020005015001010100010005013c01010100010105013c0103000000000501500101000201640102000000010501640104000001000501640100016401080001070924030a23010200020005011501010000000005011501010000000005012a01000117010001180105000108030d150b182a0200000000050005041a000100010101010001020000000401000103000107090605040c030a0f2002000000040001010100010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)))))
      (.tree 0x10101000101010115010101012a0100011701010101180105000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f030200030150010102000301500101010003013c0102010003016401030000030150010100020164010400010302640101000003015001080001070924030a2302020003011901020100030114010301040004021901020000030119010301000004021901010100000401320101010000040123010700010710030a1c0101040004021501010102000402140101010000040215010101000004022a010001180105000108030d150b5e04000200000000070018240200000000050005041a3e0200000000000000000000000c006a01000000000400000000000b00140e))))
   (.tree 0x1010201000103000300040119010200000004010f01010003000401000101010201190101000101040132010300020132010201020123010800010710030a1c010001000001060100010300000000000601190103000100000006013201020000000001060137010400010710030a1ca500a458f000a1f10659f028a400020100010000010601000101000000000106011501040000000001060203010100010000010601150101000000000106012a010400000000010602170101000001040118010101012b0109000108030d150b580200000000000007000101020004050228010002010100000105010001040000000105020301010100000105011501010000000105012a0102000000000501170101000001040118010101012b0108000108030d150b480200000000000007001602000003000101020100010201000301000100010f01010102011901010001030132010300000301140101010003015f010700010710030a1c2901000002000000070001000103012801010000030115010200000301170103000003012a01010101180105000108030d150b0400000000020307012801000201010201000101010201150101000000010106012a0101000000020006011701010101180101000000000106012b0107000108030d150b020000000000030408022801000201010201150101000000010106012a0101000000020006011701020000000000010701180101000000000106012b0106000108030d150b030001030119010100010301000103000300000600030801140100020300010301320102000000010001070119010200010000000000080123010200000301230102000100000300030801320102000003010f0102000100000300010801190102000000000100070132010200010000020002080137010c00010710030a1c1c02000000040010020002000101000000020307012801000201000000010106010001010000010105011501010000010105012a0101000002000501170101000000000106011801010000000105012b0107000108030d150b010000010001060100010400020006000307020001010003000105011901010000010001060119010200010001000107013201020001000000000701230102000003010f0102000100030001070119010100000200000601230101000003000106013201010000020002060123010b00010710030a1c1c02000000040032020000030001000003040502280100020100000101050100010100000101050115010100010104012a0101000200040117010100000001050118010100000104012b0107000108030d150b26020000030001000101040100010200020103010100010104011501010102012a0102000201170101000001040118010101012b0107000108030d150b1e020000030028010200000000000700360200000000000007001805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideWeights_low_a_4 : FanAboveInsideWeightsDone fanAboveInsideWeightsBox (fanAboveBothLow 5) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 8), (12, 16), (0, 8), (0, 8), (14, 16), (0, 4)] := .plan fanAboveInsideWeightsLong (.cut 3 8
  (.cut 6 4
   (.cut 7 4
    (.cut 4 4
     (.cut 2 8
      (.tree 0x1010100010001030100012a0100012c010001150105000108030d150b1805041a0200000200000000080100010200000000000001080204010100000000000001080104010101010001020000000000000008010601020000000000000008010c01010000000000000108010901020000000000000108011201080001081609060504170200000000000001080201010100000000000001080103010001000103000107090605040c032e020000000000000000000a00020000000000010702010101000000000001070103010001000103000107090605040c0328020000000000000000000a0002000000000106020101010000000001060103010001000103000107090605040c0320020000000000000000000a000200000301000102000103010001040000000000020701000103000107090605040c030200000000020000080100010101000000000000080104010200000000000007010001020000000002000008011201020000020000000008010601020000000000000008010c01010000000000000108010901070001081609060504170102000000020000080103010200000400000001080201010001000103000107090605040c0332020000000000000000000a0040020000000000060001000002000106010301020400000001060201010001000103000107090605040c032a020000000000000000000a001c02000200020000010402010101000001040103010001000103000107090605040c0312020000000000000000000a000201020100010200000301000101010100010001000104000107090605040c031a020002000200000000050100010100000001050104010101010001020000020005010601020000000005010c0102000002010501120106000108160906050417020000000000060100010100000000010601040101010100010200000002000601060102000000000006010c010200000002010601120106000108160906050417020002010001010000000001060103010001000103000107090605040c034e020000000000000000000a005c020000000000000000000a0001000001040103010200020100010001000103000107090605040c033c020000000000000000000a0002040103020101010201030103010001000103000107090605040c0330020000000000000000000a0012020002000a0f6a01000000000400000000000b00140e)
      (.tree 0x101020100010303000301190101030003010001010102011901020002010f010200020123010300020132010700010710030a1c010001030100010101012a0101000103011501000117010100010301180101010003012a0106000108030d150b2c0200000300010102010001010102011501030002011501010101180100012a010101012b0106000108030d150b200200000000000007001805041a020002010001020002010601020002010c01010102010901020102011201010101060106000108160906050417020000030100010200000301060102000003010c010100010301090102000103011201010101060106000108160906050417020000000005010c01020200000005010c01010100000105010e01020000000105011201040001081609060504170100000001050103010001000102000107090605040c0334020000000000000000000a0002020001040203010001000102000107090605040c0303010000000000000200000000000d005a020000000000000000000a0064020000000000000000000a000a0f6a01000000000400000000000b00140e))
     (.tree 0x20100030402280101020001040128010300010301150103000103012a0102020003012c0103000103012b0106000108030d150b0101010301190102010103012801020002010f0101020003000501000101020203000501190102020003012301020300030132010700010710030a1c0100010001050100010100030001050115010203000104012a010100020000050118010203000104012b0105000108030d150b0c0200000300100200000004000101020100010100030004010001010102011901020002010f01010003000401190102000201230101000300040132010700010710030a1c02010000040502280100020100000104010001000103010101012a0101000001040115010001180106000108030d150b01000101040100010200020300050100010200000300050100010100010104011901020002010f010200000300050119010200020123010300020132010800010710030a1c1202000000040064020002000005003602000000000000000000000b0003040202280100020101020100010200020103010101020115010001180100012a010101012b0107000108030d150b2a0200000000000007001805041a020002010601020002010c01020102011201010002010e0104000108160906050417010002000005010a0102000003010c010100010001050104010400020002050112010101010001040002000205010601020001000205010e010700010816090605041700010001020000000005010001020000010005010301020000020401000104000107090605040c034e0200000000000600020000000401000100010001010101000103000107090605040c03460200000000000600010001030103010101020103010001000103000107090605040c035a020000000000000000000a00100300020000000000000000000c000a0f6a01000000000400000000000b00140e))
    (.cut 4 4
     (.cut 2 8
      (.cut 5 14
       (.cut 8 15
        (.tree 0x1010100010001030101010115010101012a01010101180105000108030d150b1805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e)
        (.cut 3 4
         (.cut 2 4
          (.cut 9 2
           (.cut 9 1
            (.tree 0x1000103010e010201010c0102000003010c0102010112010400010803120b06050413000100010200000301000102000201000103000107090605040c030a00010000000000000200000000000d000202020100010201010c0102010112010101010e010400010803120b060504131602000000000000000000000b00000100010101010101010101030103000107090605040c030a22020000000000000008000f140e)
            (.tree 0x1000201000103000201000101030003010a010300020141010200020113010500010710030a110201000004012b010200000004012a010402000004012a010401000004012c01010002012a0105000108030d153501010003010a01030002010001010300030146010100030004010a01020002014b010500010710030a114a020000000000060052020000000000000000000000000d0019020102040001010002013e010001040103000108030d111b0b5602000400000000070002010100010201010a010101014b010300010710030a11196d030000000002000700181d041e0e))
           (.tree 0x10102000100013e010001040103000108030d111b0b02010100010201010a010101014b010300010710030a11196d030000000002000700181d041e0e))
          (.tree 0x10101000100012a0100010001010101180104000108030d150b1805041a0201020100010001000102000107090605040c030a02020003010c01010101120100010c0104000203010c0104010203010e01040002030112010600010803120b06050413020000030100010001000102000107090605040c030a42020000000000060060020000000000000000000000000d000f6a01000000000400000000000b00140e))
         (.tree 0x10002010001030002010001030002010a01030002014101030002014601020002014b010600010710030a11190300000301000103000003010a010300000301410103010003014b010400010710030a1119010001000401000105000100040300010200010004010a010100010004010f0102000000040141010500010710030a1119010000000000000701000101010000000006010001010300000000000008010a01010100000000060141010200000000000007014b010500010710030a11190100000000010000080102010001400102000108030d111b0b6a020000000000000000000000000d000100000000000601000101010000000006010001010003000000000008010a010101000000000601410102000000000006014b010500010710030a11190101000000000000080102010200000000000601400102000108030d111b0b6c020000000000000000000000000d0014020000000000000700010000000000060100010100000301020101000000000006013d010001040104000108030d111b0b30020002000000000700010000000005020001010000000005013d01000102010001400104000108030d111b0b400400000002000007005a0400020000000007002402000000000000070056020004000000000700020101000102010146010101014b010300010710030a11196d030000000002000700181d041e0e)))
       (.cut 8 15
        (.tree 0x101010001000103010101012a0100012c010001150105000108030d150b1805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e)
        (.cut 3 4
         (.cut 2 4
          (.tree 0x1000201000103000201000103000201410101030003010a01020002010f010500010710030a110201000004012b010101012b010200000004012a010402000004012a0102000201e0010401000004012c01010002012a0107000108030d153501010003010a01030002010001010300030146010100030004010a010400010710030a114a020000000000060052020000000000000000000000000d00190300000301000102000003010f010300000301410103000003010a010400010710030a111901010003020001010000030102010001040103000108030d111b0b240200000000000007005602000400000000070002010100010201010a010101014b010300010710030a11196d030000000002000700181d041e0e)
          (.tree 0x1010100010101012a0100010001010101180104000108030d150b1805041a0201020100010001000102000107090605040c030a02020003010c01010101120100010c0104010203010e0102000203010e0102000203010c01040002030112010700010803120b06050413020000030100010001000102000107090605040c030a42020000000000060060020000000000000000000000000d000f6a01000000000400000000000b00140e))
         (.tree 0x1000201000103000201000101030003010a01030002014101020002014b010500010710030a110101022a010402000004012a010200000004012a01020000000401de010202010004012a01020002012c0106000108030d153501010003010a010300020100010100030004010a010300010710030a114a020000000000060052020000000000000000000000000d00190300000301000103000003010a0102000003010f01030000030141010400010710030a1119010002000404000101010003013d01000102010001400104000108030d111b0b01000100040100010203000000050200010300000004020a010100000004010f0101010000000501410102010000040146010600010710030a111902000101000502000101010003013d0102000100000501020102020400000501040104000108030d111b0b1a0200000300370300000000020007002402000000000000070056020004000000000700020101000102010146010101014b010300010710030a11196d030000000002000700181d041e0e))))
      (.tree 0x1010100010101011501010101180100012a010101012b0105000108030d150b1805041a0201020100010001000102000107090605040c030a0101010c0102020003010c0104000203010c0100010c0106020203010c0104010203010e0102000203010e0104020203010c01040002030112010900010803120b060504130200000301000101010100010001000103000107090605040c030a42020000000000060060020000000000000000000000000d000f6a01000000000400000000000b00140e))
     (.tree 0x1010100010101011501010101180100012a010101012b0105000108030d150b1805041a0001000102000000010501000102000107090605040c03010006010205010c0102010203010c01010002010c01010000000005010e0104010203011201020000000005010c0104010203010c01010206010205010c010201020301120102000203010e010202000204010c010b00010816090605041764020000000000000000000000000d000001000102000400020501000102000107090605040c030101000301020101010003010701010102010c0101000201120105010303010e010402020000000005010c01010002010c0104010203010c0101000000010501020100020201020301120102000203010e0102000203010c010c00010816090605041798020000000000000000000000000d00480200000000000000000000000c000200000301000101010100010001000103000107090605040c034602000000000006000102020203010001000102000107090605040c0323010000040000000000000000000d000a0f6a01000000000400000000000b00140e)))
   (.tree 0x101020100010206010302000100010f010101020132010101020119010300020119010200020123010300020132010800010710030a1c03000000040100010102000004011901020000000401230103000000040132010400010710030a1c020200010402000101020000040115010102000004012a0102010000040117010200000004012b010300000301180106000108030d150b4c0200000000000007004b0102000000000600010001030128010100000301150101000003012a0101010003011701010101180105000108030d150b010001030100010200060003050200010100010301190101000100010501320101000000000501230102000003010f0101000300010501190102000003012301030001030132010900010710030a1c01000100010501000103000006000306011401000202000006000306020001010001000105011901010000010001060132010100000000000601230102000003010f01010000030001060119010100020000050123010100030001050132010a00010710030a1c0201000000030407022801000201000000010106010001010000000101060115010100010104012a010100020004011701010000000001060118010100000104012b0107000108030d150b0100000100010601000104000002060003070200010103000104011901010000010001060119010200000101000107013201020000010000000701230102000003010f0101000002000006012301010000030001060132010900010710030a1c0c02000000040024020000030028020000030001000101040100010200020103010100010104011501010102012a0102000201170101000001040118010101012b0107000108030d150b1e020000030028010200000000000700360200000000000007001805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e))
  (.cut 6 4
   (.cut 7 4
    (.cut 4 4
     (.cut 2 8
      (.cut 5 14
       (.cut 8 15
        (.tree 0x1010100010101011501000103010101012a01000118010001150106000108030d150b1805041a00010001010101000102000201000103000107090605040c030a0f0101000100050114010300000200050119010200000100050123010300000000050132010300000000050119010500010710030a1c010200020005011501010100010005011401010000000005011501010000000005012a010001180105000108030d150b240200000000000007001805041a000100010101010001020000000401000103000107090605040c030a0f2002000000040001010100010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)
        (.cut 3 12
         (.cut 2 4
          (.cut 9 2
           (.cut 9 1
            (.tree 0x101010001000103010101012a0100012c010001150105000108030d150b1805041a0101020101010102020101010103010001000104000107090605040c030a0f6a01000000000400000000000b00140e)
            (.tree 0x10002010001030002010001020002010d01030002014101020002014b010500010710030a11190001000101010000040100010100000004010d0101010000040141010100000004014b010500010710030a111901000000040200010100020102010200000301400103000108030d111b0b3e0400000002000007000100000301000101000003013d010001400103000108030d111b0b2e02000200000000070056020004000000000700020101000102010146010101014b010300010710030a11196d030000000002000700181d041e0e))
           (.tree 0x10002010001030002010001030002010a01030002014101020002014b010500010710030a1119020102040001010002013d01000102010001400104000108030d111b0b56020004000000000700020101000102010146010101014b010300010710030a11196d030000000002000700181d041e0e))
          (.tree 0x101010001000103010101012a0100012c010001150105000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f0200020004011501010001000401140100012a01000115010001180105000108030d150b1805041a000100010101010001020000000401000103000107090605040c030a0f200200000004000001000101010100010200000301000103000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e))
         (.cut 2 4
          (.cut 9 2
           (.cut 9 1
            (.cut 6 2
             (.tree 0x1010100010101012a01000118010001150104000108030d150b1805041a020002010001010102010401020002011201020002010601020002010c01000109010600010803120b060504130001000102010202010102010202020101010201030104000107090605040c030a2c020000000000000008000f6a01000000000400000000000b00140e)
             (.tree 0x101010001000103010101012a0100012c010001150105000108030d150b1805041a010102020101010103010001000103000107090605040c030a0f6a01000000000400000000000b00140e))
            (.tree 0x10002010001030002010001020002010d01030002014101020002014b010500010710030a1119030000030100010200000301130103000003014101020000030149010400010710030a11190101000302000101010003013d01010002013e010001400104000108030d111b0b24020000000000000700560200040000000007000201010001010101410102010146010101014b010400010710030a11196d030000000002000700181d041e0e))
           (.tree 0x30002010001030002010a01030002014101020002014b010400010710030a1119020102040001010002013d010001400103000108030d111b0b560200040000000007000201010001010101410102010146010101014b010400010710030a11196d030000000002000700181d041e0e))
          (.tree 0x101010001000103010101012a01000118010001150105000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f0200020004011501010001000401140101000201170100012a01000115010001180106000108030d150b1805041a000100010101010001020000000401000103000107090605040c030a0f200200000004000001000101010100010200000301000103000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e))))
       (.cut 8 15
        (.tree 0x101010001000103010101012a01000118010001150105000108030d150b1805041a00010001010101000102000201000103000107090605040c030a0f0200020004011501010001000401140101000201170100012a01000115010001180106000108030d150b1805041a000100010101010001020000000401000103000107090605040c030a0f2002000000040001010100010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)
        (.cut 3 12
         (.cut 2 4
          (.cut 9 2
           (.cut 9 1
            (.tree 0x101010001000103010101012a0100012c010001150105000108030d150b1805041a0101020101010102020101010103010001000104000107090605040c030a0f6a01000000000400000000000b00140e)
            (.tree 0x10002010001030002010001020002010d010200020113010300020141010500010710030a11190001000101010000040100010100010004010a010100000004010d01010000000401130101010000040141010600010710030a1119010000000402000101020000040102010200000301400103000108030d111b0b3e04000000020000070001000003010001000102010001400103000108030d111b0b2e02000200000000070056020004000000000700020101000102010146010101014b010300010710030a11196d030000000002000700181d041e0e))
           (.tree 0x30002010001030002010a01020002010f010300020141010400010710030a1119020102040001000102010001400103000108030d111b0b56020004000000000700020101000102010146010101014b010300010710030a11196d030000000002000700181d041e0e))
          (.tree 0x101010001000103010101012a0100012c010001150105000108030d150b1805041a00010001010101000102000201000103000107090605040c030a0f020002000401150100012a01000115010001180104000108030d150b1805041a000100010101010001020000000401000103000107090605040c030a0f200200000004000001000101010100010200000301000103000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e))
         (.cut 2 4
          (.tree 0x10002010001030002010001030002010a01030002014101020002014b010500010710030a1119000100010300000004020a01010100000401000101010000040141010100000004014b010500010710030a111901000000040200010100020102010100000004013d010200000301400104000108030d111b0b3e0400000002000007000100000301000101000003013d01000102010001400104000108030d111b0b2e02000200000000070056020004000000000700020101000102010146010101014b010300010710030a11196d030000000002000700181d041e0e)
          (.tree 0x101010001000103010101012a0100012c010001150105000108030d150b1805041a01010100010001000102010201000102000201000104000107090605040c030a0f020002000401150101000201170100012a01000115010001180105000108030d150b1805041a0200000104010001000100010101010001020000000401000104000107090605040c030a0f200200000004000001000101010100010200000301000103000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)))))
      (.tree 0x1010114010101010001010101150100011701010101180100012a0106000108030d150b1805041a0101010001000100010200000104010001020000000401000104000107090605040c030a01020000040105010200000301060102000003010c010200000301120101000103010e01000109010600010803120b06050413320200000000000000000000000c000101010001000100010200000004010001020000010401000104000107090605040c030a02000200040106010100020004010501020002010601020002010c010200020112010101020109010101010c010700010803120b060504133e0200000000000000000000000c0038020000000000000008000101010001000100010200000004010001020000010401000104000107090605040c0301010000040105010102010302090101000101040109010100000301120101000103010c010100000301060101000003010c0102010201060108000108160906050417400200000000000000000000000c00010000000401050101000201040209010100000104010c0101000000040106010100000004010c0101000000040112010100000104011201010102010e01020102010601090001081609060504170102020302030100010001010002010402020103000107090605040c03300100040000000000000000000c0094040000000000020000000a000a2c020000000000000008000f6a01000000000400000000000b00140e))
     (.cut 2 8
      (.cut 3 12
       (.tree 0x401022801000201010100010001030101010115010101012a0100012c0106000108030d150b1805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e)
       (.cut 2 4
        (.cut 9 2
         (.cut 6 2
          (.tree 0x10101000101010115010101012a0100012c01000115010101012b0106000108030d150b1805041a01010103010001000102000201000103000107090605040c030a0f0200020002000601060102000000000006010001010000000101060109010200000000000601060102000000000006010c01020000000000060112010100000000010601090101010106010800010816090605041702000000000106020201010000000001060103010001000103000107090605040c031e020000000000000000000a000200000001050202010100000001050103010001000103000107090605040c030c020000000000000000000a000a0f000100010101010301020000000401000103000107090605040c030a0f2002000000040001010103010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)
          (.tree 0x1010100010001030101010115010101012a0100012c010001150106000108030d150b1805041a01010103010001000102000107090605040c030a0f6a01000000000400000000000b00140e))
         (.tree 0x10101000101010115010101012a0100012c01000115010101012b0106000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f010000000000000701000103000100000200070119010200000000010007012301030001000000000701320103000100000000070119010500010710030a1c01000002000200070115010200000001000601170101000000000000070115010100000000000007012a010001180105000108030d150b2402000000000000070001000200020006011501010000000000060100010100000000000601150101000000000006012a010001180105000108030d150b08020000000000000700010200020005011501010000000005010001010000000005011501020000010005011701010000000005012a010001180106000108030d150b32020000000005001805041a000100010101010001020000000401000103000107090605040c030a0f2002000000040001010100010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e))
        (.cut 9 2
         (.cut 6 2
          (.tree 0x1010100010101012a0100012c01000115010101012b0105000108030d150b1805041a00010001010101030102000201000103000107090605040c030a0f02000200020006010601010000000101060109010200000000000601060102000000000006010c01020000000000060112010100000000010601090101010106010700010816090605041702000000000106020201010000000001060103010001000103000107090605040c031e020000000000000000000a000200000001050202010100000001050103010001000103000107090605040c030c020000000000000000000a000a0f000100010101010301020000000401000103000107090605040c030a0f2002000000040001010103010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e)
          (.tree 0x4010228010002010101000101010115010101012a0100012c01000115010101012b0107000108030d150b1805041a01010103010001000102000107090605040c030a0f6a01000000000400000000000b00140e))
         (.tree 0x1010100010101012a0100012c01000115010101012b0105000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f030002000401500102000100040164010101010104013c0103000000040150010200000104016401050001070924030a230300000200050119010200000100050123010300000000050132010300000000050119010400010710030a1c010102020005011501010101010005011401010100000005011501010100000005012a01030000000005011501000118010100000004012b0107000108030d150b2e020000000000000700182e0200000000050005041a01010100010200000301000102000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e))))
      (.cut 3 12
       (.tree 0x20100030402280101020001040128010300010301150103000103012a0102020003012c0103000103012b0106000108030d150b010101030119010200030004010001020203000401190102020003012301020300030132010500010710030a1c100200000004000101020100010100030004010001010102011901010003000401190102000201230101000300040132010600010710030a1c0201000004050228010002010000010401000101000001040115010101012a01000117010001180106000108030d150b010001010401000102000203000501000102000003000501000101000101040119010200000300050119010200020123010300020132010700010710030a1c1202000000040064020002000005003602000000000000000000000b0003040202280100020101020115010200020117010001180100012a010101012b0106000108030d150b2a0200000000000007001805041a020002010601020002010c01020102011201010002010e010400010816090605041701010100010101020103010001000103000107090605040c03100300020000000000000000000c000a0f6a01000000000400000000000b00140e)
       (.cut 2 12
        (.cut 9 2
         (.cut 6 2
          (.tree 0x1010100010101011501000117010001180100012a0105000108030d150b1805041a01010103010001000102000201000103000107090605040c030a0f02020003010601020100030105010200000301060102000003010c01020000030112010100010301090101000003010e010700010816090605041702000103020201010001030103010001000103000107090605040c0328020000000000000000000a000a0f3e0200000000000000000000000c006a01000000000400000000000b00140e)
          (.tree 0x60004030228010002010101000101010115010101012a01020002012c010100020115010101012b0107000108030d150b01010201000103000300040119010102030004010001010003000401190102020003012701020300030132010600010710030a1c01000004040228010002010000010401000101020001040115010101012a010102020004012c010100020115010101012b0107000108030d150b1e020000030008020002000304020228010002010102011501010102012a0100012c01000115010101012b0106000108030d150b2c0200000000000007001805041a01010103010001000102000107090605040c030a0f6a01000000000400000000000b00140e))
         (.tree 0x1010100010101011501000117010001180100012a0105000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f0100010004011401030102000401190101000000040119010200010004012301030100000401320103010000040119010600010710030a1c0100020004011501010001000401140101000000040115010100000004012a010001180105000108030d150b1c02000000000000070003000200040119010300000004011901030000000401320102000000040123010400010710030a1c0101020004011501010101000401140101010000040115010101000004012a010001180105000108030d150b2c0200000000000007002c020000000005001805041a3e0200000000000000000000000c006a01000000000400000000000b00140e))
        (.cut 9 2
         (.tree 0x60004030228010002010101000101010115010101012a01000117010001180106000108030d150b010102010001030003000401190101020300040100010201010301190102020003012701020300030132010600010710030a1c01000004040228010002010000010401000101020001040115010101012a0100011701010200000401180106000108030d150b1e020000030008020002000304020228010002010102011501010102012a01020002011701000118010101012b0106000108030d150b2c0200000000000007001805041a000100010101010301020000000401000103000107090605040c030a02020000040106010200000301060102000003010c010200000301120101000103010e01000109010600010803120b06050413320200000000000000000000000c0000010001020001030202010100010301030103000107090605040c030a38020000000000000008000001000102010202020101010201030103000107090605040c030a2c020000000000000008000f6a01000000000400000000000b00140e)
         (.tree 0x1010100010101011501000117010001180100012a0105000108030d150b1805041a01010100010001000102010201000102000201000104000107090605040c030a0f03020003015001040001030264010201000301640101010103013c010300000301500101000103015001060001070924030a2303000200040119010300000004011901030000000401320102000000040123010400010710030a1c010101000401140101010000040115010101000004012a010001180104000108030d150b2202000000000000070018240200000000050005041a3e0200000000000000000000000c006a01000000000400000000000b00140e))))))
    (.cut 4 4
     (.cut 2 8
      (.tree 0x10002010001030002010001030002010a01030002014101030002014601020002014b010600010710030a11190300000301000103000003010a010300000301410103010003014b010400010710030a1119010001000401000105000100040300010200010004010a010100010004010f0102000000040141010500010710030a1119010000000000000701000101010000000006010001010300000000000008010a01010100000000060141010200000000000007014b010500010710030a11190100000000010000080102010001400102000108030d111b0b6a020000000000000000000000000d000100000000000601000101010000000006010001010003000000000008010a010101000000000601410102000000000006014b010500010710030a11190101000000000000080102010200000000000601400102000108030d111b0b6c020000000000000000000000000d0014020000000000000700010000000000060100010100000301020101000000000006013d010001040104000108030d111b0b30020002000000000700010000000005020001010000000005013d01000102010001400104000108030d111b0b400400000002000007005a04000200000000070024020000000000000700560200040000000007000201010001010101410102010146010101014b010400010710030a11196d030000000002000700181d041e0e)
      (.tree 0x101010001010101150100011701010101180100012a0105000108030d150b1805041a0101010001020000010401000100010001020000000401000104000107090605040c030a01020000040105010200000301060102000003010c01010001030109010101010c01000112010600010803120b06050413320200000000000000000000000c000101010001000100010200000004010001020000010401000104000107090605040c030a020002000401060101000200040105010100010104010901020002010601020002010c010200020112010101010c010700010803120b060504133e0200000000000000000000000c0038020000000000000008000101010001000100010200000004010001020000010401000104000107090605040c0301010000040105010102010302090101000101040109010100000301120101000103010c010100000301060101000003010c010100010301120102010201060109000108160906050417400200000000000000000000000c00010000000401050101000201040209010100000104010c0101000000040106010100000004010c0101000000040112010100000104011201010102010e01020102010601020102010c010a0001081609060504170102020302030100010001010002010402020103000107090605040c03300100040000000000000000000c0094040000000000020000000a000a2c020000000000000008000f6a01000000000400000000000b00140e))
     (.cut 2 8
      (.cut 5 14
       (.cut 8 15
        (.tree 0x10101000101010115010101012a0100012c01000115010101012b0106000108030d150b1805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e)
        (.tree 0x301012801000201010115010101012a0100011701010101180105000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f020002000401150101000100040114010001150100012a010200020115010001180106000108030d150b1805041a000100010101010001020000000401000103000107090605040c030a0f200200000004000001000101010100010200000301000103000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e))
       (.tree 0x1010100010101012a010001150101010118010101012b0105000108030d150b1805041a01010100010001000102000201000103000107090605040c030a0f020002000401150101000100040114010001150100012a010200020115010001180106000108030d150b1805041a000100010101010001020000000401000103000107090605040c030a0f200200000004000001000101010100010200000301000103000107090605040c030a0f14020000000400420200000000000000000000000c006a01000000000400000000000b00140e))
      (.tree 0x101010001010101150100011701010101180100012a0105000108030d150b1805041a01010100010201020100010001000102000201000104000107090605040c030a0f040201030264010302000301500101010003013c0103000003015001040100030164010100000301500100016401070001070924030a23010101000401140103000200040119010300000004011901030000000401320102000000040123010500010710030a1c010102000401150101010000040115010101000004012a010001180104000108030d150b2202000000000000070018240200000000050005041a3e0200000000000000000000000c006a01000000000400000000000b00140e))))
   (.tree 0x1010201000103000300040119010200000004010f01010003000401000101010201190101000101040132010200020123010300020132010800010710030a1c01010000010501000100010f010300000000050100010101000001050119010100000001050132010300000000050119010201000000050123010301000000050132010800010710030a1c0101020004050228010002010100000105010001040000000105020301010100000105011501010000000105012a01020000000005011701020100000005012b0101000001040118010101012b0109000108030d150b4c0200000000000007001602000003000101020100010201000301000100010f01010102011901010001030132010300000301140101010003015f0101020003016e010800010710030a1c29010000020000000700010001030128010100000301150101000003012a0101010003011701010101180105000108030d150b0400000000020307012801000201010201000101010201150101000000010106012a0101000000020006011701010101180101000000000106012b0107000108030d150b020000000000030408022801000201010201150101000000010106012a0101000000020006011701020000000000010701180101000000000106012b0106000108030d150b01000103010001030001030119010300030000060003080114010002020000000100010701190102000100000000000801230102000003010f0102000100000300010801190101000201320102000000020000070123010200010000020002080137010a00010710030a1c1c020000000400100200020002010000000304070228010002010000010105011501010000010105012a0101000002000501170101000000000106011801010000000105012b0106000108030d150b010000010001060100010400020006000307020001010000010001060119010200010001000107013201020001000000000701230102000003010f0102000100030001070119010100000200000601230101000002000206012301010000030001060132010a00010710030a1c1c02000000040032020000030001000003040502280100020100000101050100010100000101050115010100010104012a0101000200040117010100000001050118010100000104012b0107000108030d150b26020000030001000101040100010200020103010100010104011501010102012a0102000201170101000001040118010101012b0107000108030d150b1e020000030028010200000000000700360200000000000007001805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideWeights_low_a_5 : FanAboveInsideWeightsDone fanAboveInsideWeightsBox (fanAboveBothLow 5) [(0, 16), (0, 16), (0, 16), (0, 16), (8, 16), (8, 16), (0, 8), (0, 8), (14, 16), (0, 4)] := .plan fanAboveInsideWeightsLong (.cut 5 12
  (.cut 3 8
   (.cut 6 4
    (.cut 7 4
     (.tree 0x20100030402280101020001040128010300010301150103000103012a0102020003012c0103000103012b0106000108030d150b0101010301280101010103013201020003000401000103010103011901020203000401190102000201230102030201040137010700010710030a1c100200000004000101020128010100030004010001010102011901010102013201010003000401190102000201230101000300040132010201020137010800010710030a1c02010000040502280100020100000104010001020002000401030101000001040115010100000104012a0100011701010101180107000108030d150b0100010104010001020002030005010001020000030005010001010001010401320101000101040119010200000300050119010200020123010300020132010201000201050137010900010710030a1c1202000000040064020002000005003602000000000000000000000b000200000304022801070207000205013202280201020100000501000101000001040119010101000001050132010200000004010f01010201000005011901020000000401230102010000040132010102000001050137010a00010710030a1c01000003040502280100020100000101050100010400000104020301010000010105011501010102012a0101000000010501180106000108030d150b060200000300020000030402280101000000000501030101000001040115010100000104012a0102000003011801020100000105012a0106000108030d150100000001050100010200000003050201010101000000010601020101010103010100030001050104010500010822210a02000201000206012a010100000104012a0101000000000106012b0101000101000206012c0104000108030d158c020000000000000000000000000d00d002000000000000000000000000000e000b1002000000000000070001020403022801000201000103010001000103010400010302030101000103011501010101180101000103012a0107000108030d150b640200020000000007002a0200000000000007001805041a0200020106010200020112010402020301060104020203010c0104010203010e01050001081609060504170200000301000101010100010001000103000107090605040c0348020000000000060001010100010101020103010001000103000107090605040c03100300020000000000000000000c000a0f6a01000000000400000000000b00140e)
     (.cut 4 12
      (.tree 0x4010228010002010101000101010115010101012a0101010118010101012b0106000108030d150b1805041a010101000104000203010001020400020401000103000107090605040c0301010100010001000101000000030501030103000107090605040c0302000b030005010c0307020101000301070101010003010e01090202000000000006011201020004000005020701060202000000000006010c0102000004000206010c0101000002000206010e010100000400020601130102000203010c010a00010816090605041703010000000006020301010000020002060103010400020301000103000107090605040c031e020000000000000000000a0044f0020400010001000800000000000d00480200000000000000000000000c00020000030100010001000102000107090605040c034602000000000006000101020103010001000102000107090605040c0323010000040000000000000000000d000a0f6a01000000000400000000000b00140e)
      (.tree 0x3000201000101010201000100012801020002016401010102015001050001070924030a230103020128010002010102010001010102011501010102012a010101011801010102012b0106000108030d150b18400200000000050005041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e)))
    (.tree 0x1000101000107090605040c030a0f140e))
   (.cut 2 8
    (.tree 0x10102010001010100030128010101020119010101020132010300020119010200020123010201020137010700010710030a1c01000303012801000201010103012a0101040103012b010202030302150101000103010301060a030302150101000103011701010101180108000108030d150b33010001000000040202010200000d0002000000030502000102000000030502010101010103010200000001050104010200000001050103010500010822210a010001030128010200010302150102000103022a01010302000005012b01010000000105012b010100000004012c0106000108030d150601020000000000000000000000000e000b0201000002050103010101020000010601020101000001040103010100000002050104010400010822210a01010000000206012b010202000104022a0101030002000006012b0102000100000106012a0101010000000206012c0105000108030d157a020000000000000000000000000d000100010301280102020001040215010202000104022a01020000030117010202000001050217010101011801010000000105012b0107000108030d152f01000000000000000002000000000e000b70020000000005000100010002050128010200000200000007010f0102000002060003070200010100010301190101010001040132010104000204012301010002000005010f0101000001030001070119010200020301230101020002040137010a00010710030a1c01000200000304070228010002010000000001010701000101000000000101070115010100000100010107012a0102000100020006011701020000010200010701170101000000030006012a0101010118010100000100000107012b0109000108030d150b5602000000000500010000000101060100010100000001010601150101000100010106012a010100020004011701010101180101000100000106012b0106000108030d150b2e0200000000050001000203010001010200000005010f010402060003050200010100010301190102010100010501320102000003010f01020103000105011901020002030123010201020002050137010900010710030a1c100200000004000101000204010001040000090005060128020002a6f00000d4f30072f106a7f000010101000104011901010001030132010200000000000601230102000203010f0108000503022301010200000401230101000003000106011901020002030137010b00010710030a1c01020100030406022801000201000100010106010001010000000101060115010400000400030602030101000000010106012a01020002011701010000010401180107000108030d150b5e020000000005000101000204010001040006000305020001010004000205010f010101000104011901020001000105013201030000000005010f01030003000105011401030002000005010f0101020002040123010200020002050137010a00010710030a1c100200000004000e020000030028010200000000000700360200000000000007001805041a02020003011201020002011201010002011301030001081609060504170001000101010100010200000301000103000107090605040c03480200000000000000080001010100010100020104010001000103000107090605040c035301000000020000000000000000000e000a0f6a01000000000400000000000b00140e)
    (.cut 6 4
     (.cut 3 12
      (.cut 4 12
       (.tree 0x20100030402280101020001040128010300010301150103000103012a0102020003012c0103000103012b0106000108030d150b0101010301190102010103012801020003000401000102000201230102020300040119010203000301320102030201040137010700010710030a1c1002000000040001010201000101000300040100010101020119010100030004011901020002012301010003000401320101000201040137010700010710030a1c0201000004050228010002010000010401000101000001040115010101012a0102000201170101010118010101012b0107000108030d150b010001010401000102000003000501000101000101040119010200000300050119010200020123010300020132010200000201050137010700010710030a1c1202000000040064020002000005003602000000000000000000000b00010000010401000102010200010501280101020100000501000101000001040119010101000001050132010200000004010f010102010000050119010200000004012301020100000401320102000001040123010a00010710030a1c0100000203050128010002010000010105010001010000010105011501010102012a0102000000040117010100000001050118010101012b0107000108030d150b1602000003000200000304012801000201000001040115010100000104012a010200000301170101010118010101012b0106000108030d150b10020000000000000700010103030128010002010001030100010100010301150101000103012a010001170101010118010101012b0107000108030d150b640200020000000007002a0200000000000007001805041a020002010601020002010c01010102010601010102010901020102011201010102010e010600010816090605041702000001040100010001000102000107090605040c030001000102000000000501000102000107090605040c03010001000005010a01010000000005010e0102000103021201010001000005010b0102000103020c0102000001040106010101010e010101010c010800010816090605041788020000000000000000000000000d00300200000000000000000000000c00020003030403010001000102000107090605040c0398040000000200000000000a00100300020000000000000000000c000a0f6a01000000000400000000000b00140e)
       (.tree 0x20100030402280101020001040128010200020117010300010301150103000103012a0102020003012c0103000103012b0107000108030d150b010101030128010200030004010001020101010401320103010103011901020002012301020203000401190102030201040137010700010710030a1c10020000000400010102012801010003000401000101010201190101010201320101000300040119010200020123010201020137010700010710030a1c0201000004050228010002010000010401000101000001040115010100000104012a01000117010200020004011701010101180107000108030d150b01000101040100010200000300050100010100010104011901020100010105013201020002010f010200000300050119010300020132010201020123010800010710030a1c1202000000040064020002000005003602000000000000000000000b00010000000105012801020100020001060128010102000100000601000101000000010501190101010000000106013201020000000005010f0101020001000006011901020000000005012301020001000005013201010200000001060137010a00010710030a1c01000000030406022801000201000000010106010001020000000105012b0101000000010106011501010102012a010400000001050217010100000000010601180107000108030d150b1602000003000200000003050228010200000104012b01010000000105011501010000000105012a01040000010402170101010118010101012b0107000108030d150b10020000000000000700020001000105010301010101030101000300000501040101000203010401020200010000060103010500010822210a02000201000206012a010100000104012a0101000000000106012b0101000101000206012c0104000108030d158a020000000000000000000000000d000200000304022801020000000305022b0101000001040115010100000104012a010100000001050117010200000301180106000108030d155701000000000000000200000000000e000b06020000000000000700010103030128010002010001030100010100010301150101000103012a0104000103021701010101180101000103012b0107000108030d150b640200020000000007002a0200000000000007001805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e))
      (.cut 4 12
       (.cut 7 4
        (.tree 0x1000303022801020001030128010300010301150103000103012a0102020003012c0103000103012b0106000108030d150b0101020100010100030004010001010102011901010001010401320101000300040119010200020123010600010710030a1c0201000004050228010002010000010401000101000001040115010101012a0102000201170101010118010101012b0107000108030d150b010001010401000102000003000501000101000101040119010200000101050132010200000300050119010200020123010300020132010700010710030a1c1202000000040064020002000005003602000000000000000000000b00010000010401000103000300010501320101000001040119010101000001050132010200000004010f010102010000050119010200000004012301020100000401320102000001040123010900010710030a1c0100000203050128010002010000010105010001010000010105011501010102012a0102000000040117010100000001050118010101012b0107000108030d150b1602000003000200000304012801000201000001040115010100000104012a0104000103021701010101180105000108030d150b10020000000000000700010103030128010002010001030100010100010301150101000103012a01010102170101010118010101012b0107000108030d150b640200020000000007002a0200000000000007001805041a020002011201020002010601020002010c01010002010e01040001081609060504170101020103010001000102000107090605040c03100300020000000000000000000c000a0f6a01000000000400000000000b00140e)
        (.tree 0x3010128010002010101000101010115010101012a010101021701010101180106000108030d150b1805041a0001000102000201000102000107090605040c030a0f030200030150010102000301500102010003016401030000030150010100020164010400010302640101000003015001070001070924030a2301010100040114010300020004011901010100000401190103000000040119010300000004013201020000000401230102010000040137010700010710030a1c0101020004011501010101000401140101010000040115010101000004012a01030000030115010001180106000108030d150b2202000000000000070018240200000000050005041a3e0200000000000000000000000c006a01000000000400000000000b00140e))
       (.tree 0x1000303022801020001030128010200020117010300010301150103000103012a0102020003012c0103000103012b0107000108030d150b010102012801010003000401000101010201190101010201320101000300040119010200020123010201020137010700010710030a1c0201000004050228010002010000010401000101000001040115010100000104012a01000117010200020004011701010101180107000108030d150b010001010401000102000003000501000101000101040119010201000101050132010200000300050119010200020123010300020132010201000201050137010800010710030a1c1202000000040064020002000005003602000000000000000000000b00010000010401280103000300010501320101000001040119010101000001050132010208000001050223010200000004010f010102010000050119010200000004012301020100000401320102000001040123010a00010710030a1c0101000001050100010300010200010601280101000201000006010001010101000001060119010100000104013201080000010402230103000001040132010200000004010f010201000004011901020000000401230102000001040137010b00010710030a1c0100000304050228010002010100000101060100010100000001010601150104000001040217010200000104012b01010102012a010100000101050115010200040000010602170101000000010501180109000108030d150b14020100160200000300020000030402020101000000000106012b0101000001040115010100000104012a01020000000001060217010200000301180106000108030d150200000100020601030101010000000106010201010101030101000003000106010401010002030104010500010822210ab602000000000000000000000000000e000b02000100020501320101000000010501370101010132010200030001050132010100010000050137010100000301320101010137010700010710030a1cb8020000000000000000000000020d0010020000000000000700010103030128010002010001030100010100010301150101000103012a0104000103021701010101180101000103012b0107000108030d150b640200020000000007002a0200000000000007001805041a02010003010a0102010003010b0102000003010c010200000301120101010003010e01020002010c01060001081609060504170101010001010000030104010001000103000107090605040c0344020000000000000000000a000001000102000201000102000107090605040c034b010000000000000000000002000d000a0f6a01000000000400000000000b00140e)))
     (.tree 0x1000101000107090605040c030a0f140e))))
  (.cut 3 8
   (.cut 6 4
    (.cut 7 4
     (.tree 0x20100030402280101020001040128010300010301150103000103012a0102020003012c0103000103012b0106000108030d150b01010103012801020002010f010200030004010001030101030119010202030004011901020200030123010203000301320102030201040137010800010710030a1c100200000004000101020128010100030004010001010102013201010102011901020002010f01010003000401190102000201230101000300040132010201020137010900010710030a1c02010000040502280100020100000104010001020002000401030101000001040115010100000104012a01000117010101011801010002012a0108000108030d150b01000101040100010200020300050100010200000300050100010100010104011901020002010f010200000300050119010200020123010300020132010201000201050137010900010710030a1c1202000000040064020002000005003602000000000000000000000b000100000104012801070207000205013202280201020100000501000101000001040119010101000001050132010200000004010f01010201000005011901020000000401230102010000040132010102000001050137010a00010710030a1c01000003040502280100020100000101050100010400000104020301010000010105011501010102012a0101000000000501180106000108030d150b060200000300020000030402280101000000000501030101000001040115010100000104012a0102000003011801020100000105012a0106000108030d150100000001050100010100030001050104010200000003050201010101000000010601020101010103010500010822210a02000201000206012a010100000104012a0101000000000106012b0101000101000006012c0104000108030d158c020000000000000000000000000d00d002000000000000000000000000000e000b1002000000000000070001020403022801000201000103010001000103010400010302030101000103011501010101180101000103012a0107000108030d150b640200020000000007002a0200000000000007001805041a0200020106010200020112010402020301060104020203010c0104010203010e01050001081609060504170200000301000101010100010001000103000107090605040c0348020000000000060001010100010101020103010001000103000107090605040c03100300020000000000000000000c000a0f6a01000000000400000000000b00140e)
     (.cut 4 12
      (.tree 0x4010228010002010101000101010115010101012a0101010118010101012b0106000108030d150b1805041a020001030100010001000102000107090605040c030101020004010a010101020004010b01020002010c0101010003010e01020102011201010102010e0102000003010c010101010c010001120109000108160906050417020000000401000101000107090605040c0322020000000000060064020000000000000000000000000d00020000000005011201020000000005010c0104020002000206010c0104020000000206010c0103010001000206010e010202000000020601120102010000000206010e0102000002000206010c0102000000000206010c0109000108160906050417020000000000060100010001000102000107090605040c034202000000000006000200000000000601120102000002000006010c0102000000000006010c0101000001000106010e0101000000000106010e0101010002000106010c0101010000000106010c0107000108160906050417010000000001060103010100000001050103010001000103000107090605040c035c02020000000000000000000b0024020000000000000000000a0001000001040103010001000102000107090605040c031c020000000000000000000a00020000030100010001000102000107090605040c030b010000000000000200000000000d002e020000000000000000000a000a0f6a01000000000400000000000b00140e)
      (.tree 0x3000201000101010201000102000201280103000201500100012801020002016401010102015001070001070924030a230104020228010002010102011501010102012a010101011801010102012b0105000108030d150b18400200000000050005041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e)))
    (.tree 0x101020128010300020100010101020119010101020132010300020119010200020123010300020132010700010710030a1c01010128010200000104012801010000000401000101010119010100000004013701010000000401320101010137010700010710030a1c0100010301280102020001040215010101000004012a0101010003011701030002012a0101010118010100000104012b0107000108030d150b7002000000000500010002030128010200000004010f01020600030402000101000103011901010100010401320102000003010f0101030001040119010200000301230103000103013201020002030123010a00010710030a1c0101000204010001010100010401000102020000000006010f0102020006000306020001010100010401190101000100010501320102000003010f01010100030001060119010102000004012301010001030001060132010100020002050137010b00010710030a1c010001000101060100010100010001010601150101010000010106012a010100000200050117010100030004012a01010000010401180101010000000106012b0107000108030d150b220200000000050001000100020501000101000000030002070100010200000000000007010f010100010001050119010100010301320101000002000006010f010100000003000107011901010002000005012301020002030137010900010710030a1c01020100000304070228010002010001000001010701000101000100000101070115010100000000010107012a01020002011701010000030005012a010100000001050118010100000000000107012b0108000108030d150b5e0200000000050001000100020501000101000000000006010f0104000006000306020001030001030114010100010001050119010200000100010601320102000003010f0103000003000106011401010002000005012301010003000105013201020000020002060137010b00010710030a1c100200000004000e02000003001e020000030028010200000000000700360200000000000007001805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e))
   (.cut 6 4
    (.cut 7 4
     (.tree 0x20100030402280101020001040128010200020117010300010301150103000103012a0102020003012c0103000103012b0107000108030d150b0101010301190102010103012801020002010f01020003000401000102010101040132010202030004011901020200030123010203000301320102030201040137010900010710030a1c100200000004000101020128010200030104012801010102011901010102013201010003000401190102000201230101000300040132010201020137010800010710030a1c02010000040502280100020100000104010001020002000401030101000001040115010100000104012a010001170102000200040117010101011801010002012a0109000108030d150b010001010401000102000203000501000102000003000501000101000101040119010201000101050132010200000300050119010200020123010300020132010201000201050137010900010710030a1c1202000000040064020002000005003602000000000000000000000b000100000001050128010300000300010601320101000000010501190101010000000106013201010400000000060123010101000100000601370101020001000006011901020000000005012301020001000005013201010200000001060137010a00010710030a1c01010000000106010001020300030000000108012801010100030000000008010001010004000000010701370101010100000001070119010100000001050132010800000001050223010101010200000000080137010101010300000000080132010100000300000000080119010200000001050137010b00010710030a1c0102010000000203080128010002010001000000010108010001010000000000010108011501020100020000000008010301010000000000010108012a010204000301170102000002000000000801170101010000000001070118010101000001000007012a01010000000000000108012b010a000108030d150b5e02000000000500010000000105012801010101000000010701000103000003000000010801320104000000010501370101010000000106011901010001000000010701320102000800000001070223010101000300000000080119010100010200000000080137010900010710030a1c0100000000000101080115010100010000000304080228010002010101000000010108010001040000040000000108021701010000020000000108012b01010000000000010108012a0101000100000001010801150101000000020400070117010100000000010601180101000001000006012a010a000108030d150b6e0200000000050018020100160200000300020000000305022801010000000105011501010000000105012a0101000400000106012b0117020001180105000108030d1501010001000306020001030101000000020701000101010003000106010401030000010401030101000100000000020802020101010100010002070100010202000001000001080103010700010822210a020000020001000208012a01010000050003000108012b01010000000200000108012b010200010000000107012a01010200010003000108012c0105000108030d1598020000000000000000000000000d000101010001000307020001020200000000050704020101010001000306020101040003000105010301030000010401030101010003000106010401020000010002060103010700010822210a620200000000000000000000000c002ef004010100000000000202000400000e000b10020000000000000700020001000105010301020200000001060202010101010301020100010000060104010400010822210a02000201000206012a010100000104012a0101000000000106012b0101000101000006012c0104000108030d158a020000000000000000000000000d00020000030402280101000001040115010100000104012a01020000000000060115010200000301180102000100000106012a0106000108030d15010000000001060100010200000000030602010101010000000001070102010101010301010000030001060104010500010822210a0200000201000207012a010100000104012a010200020000000307022b010100000103000107012c0104000108030d15b8020000000000000000000000000d00da02000000000000000000000000000e005701000000000000000200000000000e000b06020000000000000700010000010401000101000001040101010101010001050102010100010301030101000001040104010202000000050103010600010822210a01000001010501280101000103011501010001000105012b01010101180101000103012a0105000108030d15a0020000000000000000000000000d000102040302280100020204000104021701010000000401170102040001040203010100010301150101000103012a010001180107000108030d159301000000000000000000000000040e000b640200020000000007002a0200000000000007001805041a020002010601010102010901020002011201010102010601020002010c010402020301060106000108160906050417020000030100010001000102000107090605040c0344020000000000060001010100010101020103010001000103000107090605040c03100300020000000000000000000c000a0f6a01000000000400000000000b00140e)
     (.cut 4 12
      (.tree 0x401022801000201010115010101012a01010102170101010118010101012b0106000108030d150b1805041a010002010701010002010c01010002011201000109010101010e010500010803120b060504130200000004010c0102010100040111010200010104010e010902020000010401120101010201070105000108160906050417020001030402030100020001000102000107090605040c0303010000020000000000000000000d00020001000005010f01010001000005011301020001000005011001020000000005010c0102000000000501120102000003011201060001081609060504170001000102000001020502030102000107090605040c033c020000000000000000000a0000010001020001020402030102000107090605040c0330020000000000000000000a00a802000000000000000000000000000e000a76010000000004000000000000000d000f6a01000000000400000000000b00140e)
      (.tree 0x101022801030002015001020002016401010102015001040001070924030a230104020228010002010102011501010102012a01000117010200020117010101011801010102012b0107000108030d150b18520200000000050005041a0101010001000100010200000301000103000107090605040c030102000301050101010103010901020002011201020002010601020002010c0102000103010601010102010e01010101060108000108160906050417380200000000000000000000000c0001000101000006011001010001010000060111010200000004011201010001030113010202000301120101000000040113010600010816090605041700010001010000000101060103010200000000000601000103000107090605040c0342020000000000000008000001000101000001010501030102000000000501000103000107090605040c032402000000000000000800010101000101000000040104010001000103000107090605040c0346020000000000000000000a000101010001010000030104010001000103000107090605040c036301000000020000000000000000000e005e020000000000000000000a000a0f6a01000000000400000000000b00140e)))
    (.tree 0x10102012801010100030128010101020119010101020132010300020119010200020123010300020132010700010710030a1c01000303012801000201010103012a0101040103012b010202030302150101000103010301060a030302150101000103011701010101180108000108030d150b33010001000000040202010200000d0001010128010300000104013201010101190101010223010100000004011901010000000401370101010137010700010710030a1c0100010301280102020001040215010202000104022a01010100030117010400000104021701030002012a0101010118010100000104012b0108000108030d150b700200000000050001000203012801020406020001060219010100010301190101010001040132010200010000000601230102000003010f0102000206000306021901020000030123010100000300010601320101020002040137010a00010710030a1c010000000304060228010002010000000101060100010100000001010601150101000100010106012a010100020004011701030002012a01010101180101000100000106012b0108000108030d150b2a02000000000500020200000003060228010202000000050103010302000204012b01010300000105012a010200000003050229010101010401020102000205012b0107000108030d150b0100020301280103000306000306011401000201000200000006010f01040002060003060200010301000104013201010002000205012d010202010300020601320102000003010f01030100040002060114010100030001050123010a00010710030a1c22020000000400470100000000020000000000000c0001000001000206012801010001000105011901020000020006000308020001010100010401190101000100010501320102000001000000000801230101000002000006010f0101000001000300010801190101020000040123010100000001030001080132010100020002050137010b00010710030a1c0100020001000304080228010002010000000100010108010001010000010000010108011501010000000100010108011501010000010000010108012a0102000100000200070117010100000100030007012a010100000100000007012c01010000010000000108012b0109000108030d150b5602000000000500010000010001010701000101000001000101070115010100010000010107012a010100000200050117010100030004012a0101000001040118010100010000000107012b0107000108030d150b2e02000000000500010100020401000101010001040100010201000100010601190101020000000006010f010402000600030602000101010001040119010201000100010601320102000003010f010201000300010601190101020000040123010103000104013201020100020002060137010c00010710030a1c1002000000040001000100020501000104000000090005070128020002cff00000004ff400aff107d0f0000101000100010501190101000103013201020000000000000701230101000002000006010f010100000003000107011901010002000005012301020002030137010a00010710030a1c010201000003040702280100020100010000010107010001010000000001010701150101000100000101070115010100000000010107012a010200020117010200000002000107011701010000030005012a010100000001050118010100000000000107012b010a000108030d150b5e02000000000500010001000205010001040000060003060200010100010001050119010200000100010601320103000000000006010f0102000003010f0103000003000106011401010002000005012301010003000105013201020000020002060137010a00010710030a1c100200000004000e02000003001e020000030028010200000000000700360200000000000007001805041a0200010301000100010001020000000401000103000107090605040c0201020128010100010004012801010002012801010001030128010001280105000107093c1f3b2c320200000000000000000000000c0002000201000101010100010200000301000103000107090605040c3602000000040000010001010101000102000201000103000107090605040c1e01000000000000020000000b00030a0f6a01000000000400000000000b00140e)))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem fanAboveInsideWeights_low_a_6 : FanAboveInsideWeightsDone fanAboveInsideWeightsBox (fanAboveBothLow 5) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (8, 16), (0, 8), (8, 16), (14, 16), (0, 4)] := .plan fanAboveInsideWeightsLong (.cut 4 8
  (.cut 5 12
   (.cut 3 8
    (.cut 6 4
     (.cut 7 12
      (.cut 4 4
       (.cut 2 8
        (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b06050413020002010c0100010e0100010c01000112010400010803120b0605041302000201000102000003010001000100010200020301000104000107090605040c030a0200000301000100010001000106010001090100010c01000112010600010803120b060504131602000000000000000000000b0013010000000000000200000000000d0058020000000000000008000f140e)
        (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b06050413020002010c0100010e0100010c01000112010400010803120b0605041300010001020002010001020101000103000107090605040c030a13010000000000000200000000000d0058020000000000000008000f140e))
       (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b0605041300010001020000030100010101020301000103000107090605040c030a01010003010c0100010e0100010c01000112010400010803120b0605041358020000000000000000000000000d0000010001010002010001020101000103000107090605040c030a10010000000000000400000000000d0080020000000000000008000f140e))
      (.cut 4 4
       (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b06050413020002010c0100010e0100010c01000112010400010803120b0605041300010001020002010001020000030100010200020301000104000107090605040c030a0200000301000100010001000106010001090100010c01000112010600010803120b060504131602000000000000000000000b0013010000000000000200000000000d0058020000000000000008000f140e)
       (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b060504130100010004010a010100010004010b0100010e0100010c01000112010500010803120b06050413000100010200000004010001020101000103000107090605040c030a2a02000000000006000001000102000003010001020101000103000107090605040c030a22020000000000060000010001020002010001020101000103000107090605040c030a57010000000000000000000002000d0080020000000000000008000f140e)))
     (.tree 0x300020100010101020119010300020119010300020132010201020123010201020137010600010710030a1c010102010001010102011501010102012a0102000201170101010118010101012b0106000108030d150b3a0200000000000007001805041a020002010001020002010601020002010c01020102011201010102010e01000112010600010803120b06050413020000030100010200000301060102000003010c010200010301120101000103010e01000112010600010803120b060504130200020100010001000101010100010200000301000104000107090605040c030a6e01000002000000000000000b009a020000000000000008000f6a01000000000400000000000b00140e))
    (.cut 6 4
     (.cut 7 12
      (.cut 4 4
       (.tree 0x30002010001030002014101030002014601020002014b010400010710030a111901000003010001010300000401000102000003010f0103000003010a0101030000040141010300000301460102000003014b010700010710030a111901000100040100010100010004013d01010002013e01010000000401400104000108030d111b0b14020000030004010000000006023c01010000000005010001010000000005010201020102000005013d013c0201010100000501400105000108030d111b0b00014101000100010500000300000007033c02000201000000040146010a020100000004014b020f02010100000005024b010600010710030a111904000501000000070300010200010000000007013c01010001000005013c01010103000005020201020201010100000701400105000108030d111b0b1e0200000300080200020004030300000006070001030000000005020a010101000000050141013c02010000000005010f010200000004054b01010000010005013c010101000004010a010700010710030a1119020000010100060200010200000001000601020103000101030006013c010300010103000601040104000108030d111b0b0a02000003001d03000002000000070002000100000006023c01000201000201020100013d0101000103000501400104000108030d111b0b000100010300000000050346010a0201010000000006010001010000000005014101010000000005014b010f0202010000000006014b01030100000000060146010700010710030a11191e020000020000000700010000000005033c01000201000201020100013d010001400104000108030d111b0b70f00202000000080004020200000c0022f104020000000a0006020200000c00540200040000000007002c0200000000000007000201010001010101410102010146010101014b010400010710030a11196d030000000002000700181d041e0e)
       (.cut 2 8
        (.cut 5 10
         (.cut 8 15
          (.tree 0x30101000103010146010201014b010300010710030a1119000100010100010004010001010002010a0101000100040141010200000004010f010100010004014b010600010710030a11190100010004010001010002010001010002010f01010000010005010a01010002014101020000010005014b010600010710030a11190101000000050102010100000004010201040002000401040103000108030d111b0b6a020000000000000000000000000d00240200000002000007000001000101000201000100014101010002010f010202000301410102020003014b010600010710030a1119a7010000000000020000000000000d00010000000005010001060101000005020001010001000005010a01010000000005014101030000000005010a01020001000005010f01030000000005014601020000000005014b010800010710030a1119010000000005010001010001000005010201010000000005013d01020000000401040104000108030d111b0b02020000000000000700010100000005010001030001000005010001010100000005014101020000000005010f01030000000005010a01020301000005010f010600010710030a1119010100000005010001010100000005013d01010200000005013e010001400104000108030d111b0b0802000000000000070030020000000005000101000302000101000201020101010003013d010001040104000108030d111b0b68020004000005005404000200000000070036020000000000000700181d041e0e)
          (.tree 0x3010100010201010f0103010146010300010710030a111900010001030002020a010100010004010001010002010f01010002010a0101000100040141010200000004010f01010002014601010002014b010900010710030a1119010000000401000101000000040102010100000004013d010001400104000108030d111b0b24020000000200000700010000000401000101000100040100010200000004010f0105020000040141010402000004014b010500010710030a111900010001020000030005020001010002010f0101020003010a01010000010005014101010002014b01010002020005014b010700010710030a111901010000000501000102000003010001010100000005013d0101000000000501400104000108030d111b0b0e020000030018020000000000000700a7010000000000020000000000000d00010002020001010002013d010100020102010001400104000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
         (.tree 0x3010100010201010f0103010146010300010710030a1119010000000401000101000100040100010300000004010a0101000100040141010200000004010f0103000000040146010200000004014b010700010710030a111902000100000006010001010000000401000101000000040102010100000004013d01020001000401040105000108030d111b0b00010001020000050005040001010002010f010100000000010007010a010100020141010202010000010007010f01010200000001000701460102000000010006014b010800010710030a11190100000100000007010201020001000000060102010200020001000601040103000108030d111b0b62020000000000000000000000000d000402000200010000000005010001010000000005010201010000000005013c0101000000000501040104000108030d111b0b280200000004000007002e020000000200000700010000000401000101000100040100010200000004010f0105020000040141010402000004014b010500010710030a111900010001020000030005020001010002010f0101000001000501410101020003014601010002014b01010002020005014b010700010710030a111901010000000501000102000003010001010100000005013d0101000000000501400104000108030d111b0b0e020000030018020000000000000700a7010000000000020000000000000d00010002020001010002010201010002013d010001040104000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
        (.cut 3 12
         (.tree 0x2010106010101010e0100010c01000112010400010803120b0605041300010001020000030100010101020301000103000107090605040c030a01010003010c0100010e0100010c01000112010400010803120b0605041358020000000000000000000000000d0000010001010002010001020101000103000107090605040c030a10010000000000000400000000000d0080020000000000000008000f140e)
         (.cut 2 12
          (.cut 9 2
           (.tree 0x10001000104010201010401020101000104000107090605040c030a0f030202010501010102010a01030002010501020102011301030002010a010200020113010600010710030a201f250102020101010101020102010100020102010100020101010001400105000108030d201f270b26020000000000000700181d3e0200000000000000000000000c00140e)
           (.tree 0x30102000101010141010101010f0101010146010101014b010500010710030a1119010102000101010102010101013d010001040104000108030d111b0b56040000000200000700181d041e0e))
          (.cut 9 2
           (.tree 0x10001000104010201010401020101000104000107090605040c030a0f030202010501030002010501020102011301030002010a010200020113010500010710030a201f250102020101010101020102010100020101010100020102010001040105000108030d201f270b26020000000000000700181d3e0200000000000000000000000c00140e)
           (.tree 0x30101410103010146010201014b010300010710030a111900013c01010002013c01010002024b01010002020f010100020141010100020146010600010710030a1119010002013c01000200013d0100013e010001400104000108030d111b0be202000000060002020200000b005a020000000200000700181d041e0e))))))
      (.cut 4 4
       (.tree 0x30101410101000203010f01030101460101000203014b0104000107100301010403014e010201014ef00103030203014ef00101010003014ef00102010403014ff0010201014ff00101000203014ef001070001081626c002000000000000000000000000000e000a03010141010301014601010202014b010300010710030a9c02000000000000000800111901010100010101013d010001400100013f0104000108030d111b0b5a020000000200000700181d041e0e)
       (.cut 2 8
        (.tree 0x300020100010300020141010301020146010100020004014b010400010710030303020004014e010101000004014e010201040004014f010101040004014e01020002014ef0010301040004014ef001020002014ff001020202014ff0010100020204014ef00109000108162618f002000000000000000000000000000e000a03000201000101020003010f0103000201410103010201460101020003014b0101020203014b010600010710030adc02000000000000000800111901000201000100010301010002013d01010202013d010001400105000108030d111b0b2402000000000000070001000103010a010101010301000102000003010f0102000003014b0101010003014601010002014b010600010710030a11190100010301020102010103013d0103010003013e01010102013f010101010301400105000108030d111b0b2c0200000000000007000100020102010002000100010001020100013d010001400100013f0106000108030d111b0be0f0020006000000040002050203040d009c020000000000000000000000000d00181d041e0e)
        (.tree 0x201020100010301014101030101460101000203014b0104000107100301010403014e010201014ef00103030203014ef00101010003014ef00102010403014ff0010201014ff001060001081626d002000000000000000000000000000e000a0101000204010a0103000000040146010200010004010f010100010104014b010400010710030a01000200020501360102030100020501340102010300000501e801010300020401340102000100030501ee010100010301ef01010101ee010700010803122b01000103010a0103010141010301014601010000000205014b010400010710030a7e020000000000000008002a020000000000000700010101000103010141010100030301460102010203010f01010202014b010500010710030a39010000000000000200000000000d00cc02000000000000000800111900013c01010002013c0102010003024b0102010003020f01010002014101010002014601060001071003010002024ef0010909020004034e01010002024e010303040004014ef0024e020606010004024ef0010101010004014e010101010004014ef0010101000004014ef001010002014f010102010004014ff001010002014ff0010103010004014ef0010c000108162602030003014b010f0201010003010f010200010004024b010100020141010100010004010f010100020146010600010710039c02000000000000000800c802000000000000000000000000000e000a1119010002023c010002000103010001020100013d010001400105000108030d111b0be202000000060002020200000b005a020000000200000700181d041e0e))))
     (.tree 0x3030003011901010102011901030002013201020102012301010201030137010500010710030a1c01000103010001010000000005010301010001030115010101012a0101000000000501170102000201180106000108030d1502020001010206010301010101030101000003010501040101010203010401020001010401040105000108222101000000010501020101000100010501040101010000010501060101010101010100000301050100010200000101020601000106000129280388020000000000000008000ae402000000000000000000000000000e000201000204012a010101012a01010100000105012b010100020104012c0104000108030d150101010100020601020101010000000106010201010101030101000103000501040101010201040102000103000501030106000108222101010100020501060101000000010501060101010101010100010300050100010200000101020601000105000129280342020000000000000008000ad402000000000000000000000000000e0052020000000000000000000000000d000b1a0200000300010102010001010102011501010102012a010200020117010101012c010101012b0106000108030d150b3a0200000000000007001805041a020002010001020002010601020002010c01020102011201010102010e010101010601000112010700010803120b0605041302000003010001010001030109010200000301060102000003010c01020001030112010101010601000112010700010803120b060504130001000101010100010200000301000103000107090605040c030a8a020000000000000008009a020000000000000008000f6a01000000000400000000000b00140e)))
   (.cut 3 8
    (.cut 6 4
     (.cut 7 12
      (.cut 4 4
       (.cut 2 8
        (.tree 0x501000302000103000003010a0102000003010f010300010710030a11190100000301000101000003013d0101000003013e010101000301040104000108030d111b0b220200000000000007000300000301000103000003010a010300000301410102000003010f010400010710030a1119010100030200010100000301020101010003013d010001040104000108030d111b0b240200000000000007005602000400000000070002010100010101010a010101014b010300010710030a11196d030000000002000700181d041e0e)
        (.tree 0x10101000101010115010101012a0101010118010101012b0105000108030d150b1805041a0200000301000102000003010c0102000003010601010101060102000003011201010001030109010600010803120b06050413000100010201020100010200000301000103000107090605040c030a6a0200000000000000080002020003010c0100010c0104010203010e01010101120102000203010e0104020203010c0102000203010c010700010803120b060504130200010004010a010200000004010c010200000004010601010000010401090101010106010101010c01000112010700010803120b0605041302000003010001000100010101010001020000000401000104000107090605040c030a360200000000000000080042020000000000060060020000000000000000000000000d000f6a01000000000400000000000b00140e))
       (.tree 0x10101000101010115010101012a0101010118010101012b0105000108030d150b1805041a020000030100010200000301060102000003010c01020000030112010100010301090101010103010e0101010106010700010803120b06050413000100010201020100010200000301000103000107090605040c030a6a0200000000000000080002020003010c0100010c01020002010c0104010203010e01010101120102000203010c010600010803120b060504130200010004010a010100010004010e010200010004010b010200000004010c010101010c01000112010600010803120b060504130200000301000100010001020000000401000103000107090605040c030a360200000000000000080042020000000000060060020000000000000000000000000d000f6a01000000000400000000000b00140e))
      (.cut 4 4
       (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b06050413020002010c0100010e0100010c01000112010400010803120b0605041300010001020002010001020000030100010200020301000104000107090605040c030a02000003010001000100010001060100010901010002010e0100010c01000112010700010803120b060504131602000000000000000000000b0013010000000000000200000000000d0058020000000000000008000f140e)
       (.tree 0x10101280101010115010101012a0100012c010101012b0105000108030d150b1805041a0200000301000102000003010c010200000301060102000003011201010001030109010101010601000113010700010803120b06050413000100010201020100010200000301000103000107090605040c030a6a02000000000000000800010002010a01010002010e0100010c01010002010b01000112010500010803120b0605041360020000000000000000000000000d000f6a01000000000400000000000b00140e)))
     (.tree 0x103000301000101010201190101030003011901030002013201020102012301010201030137010600010710030a1c010001030100010101020301010001030115010101012a0101000003012b0101000003012c0106000108030d150b1a0200000300010102010001010102011501010102012a0102000201170100012c010101012b0106000108030d150b360200000000000007001805041a020002010001020002010601020002010c01020102011201010102010e010101010601000112010700010803120b0605041300010001010101000102010201000102000201000104000107090605040c030a9a020000000000000008000f6a01000000000400000000000b00140e))
    (.cut 6 4
     (.cut 7 12
      (.cut 4 4
       (.tree 0x10002013c01030002010001030002010a01030002014101020002010f01030002014601020002014b010700010710030a11190300000301000103000003010a01030000030141010300000301460102000003010f0103010003014b010600010710030a11190100010004013c0105000100040300010200010004010a01020000000401410102000100040146010202000004010f010200020004014b010700010710030a11190100010004033c0100010001010000030102010001040104000108030d111b0b5a04000200000000070024020000000000000700560200040000000007000201010001010101410102010146010101014b010400010710030a11196d030000000002000700181d041e0e)
       (.cut 2 8
        (.tree 0x3010100010201010f0103010146010300010710030a11190100000001050134010202020000000007013a010101000100010007013601020101000000000701340102010100000006013401010000000105013a010100030000000601ed010100010000000601ef010800010803122b01000100040100010200000200000007010f010300010300000007010a010101010200010007014601020200000005010f0104000103000000070146010600010710030a1602000003000100000004010001010003000100060146010a02010001000401000101000100040141010103000000050146010200000004014b0101000100000006014b010700010710030a6e030200000002010202000000000d00010101340102010000010000000109013a010201000001000000010901340103000003000000010801e8010101000001000000010901e8010101013a010101000002000001000901ea01010101ee010800010803122b0101013401010000020001000000010a013a01010000020001000000010a013401030100000003000000010a01e801010000010001000000010a01e8010101013a01010000010002000001000a01ea010100000000000000010901ee010800010803122b010300000000030000000a010a01010100010000010008014601010400000000030000000a01460101010000000200000009014b010400010710030a6e02000000000006001a0200000300010000000300000008010a01010101000001000701460101000000030000000801460101000200000006014b010400010710030a620200000000000600010101340102010000010000000109013a010201000001000000010901340103010003000000010801e8010101000001000000010901e8010101013a010101000002000001000901ea01010000000000010701ee010800010803122b03000000000300000009010a010100000101000100080146010400000000030000000901460101010000000200000009014b010400010710030a160200000300010300000300000008010a01010101000100060146010104000003000000080146010101000200000007014b010400010710030a6c0200000000000600180200000300010100000005010a01010001000401000101000300000006010a0101000100040141010200000004010f01010003000000060146010200000004014b010700010710030a60020000000000060050020000000000000000000000000d001119010000000401000101000000040102010100000004013d01020001000401040104000108030d111b0b2e020000000200000700010000000401000101000100040100010200000004010f01010001000401410104010000040146010402000004014b010600010710030a111900010001020000030005020001010002010f0101000001000501410101020003014601010002020005014b010600010710030a111901010000000501000102000003010001010100000005013d0101000000000501400104000108030d111b0b12020000030018020000000000000700a7010000000000020000000000000d00010002020001010002010201010002013d010001040104000108030d111b0b5404000200000000070036020000000000000700181d041e0e)
        (.cut 5 14
         (.cut 8 15
          (.tree 0x10101000101010115010101012a0100011701010101180105000108030d150b1805041a020002010601020002010c01010102010e01000112010400010803120b0605041300010001010101000102000201000103000107090605040c030a9a020000000000000008000f6a01000000000400000000000b00140e)
          (.cut 3 12
           (.tree 0x10101280101010115010101012a0101010118010101012b0105000108030d150b1805041a020000030100010200000301060102000003010c01020000030112010100010301090101010106010600010803120b06050413000100010201020100010200000301000103000107090605040c030a6a0200000000000000080002020003010c0100010c0104010203010e0101010112010400010803120b060504130200010004010a010200010004010b010200000004010c010100010004010e01000112010500010803120b060504130200000301000100010001020000000401000103000107090605040c030a360200000000000000080042020000000000060060020000000000000000000000000d000f6a01000000000400000000000b00140e)
           (.tree 0x101010001030101410103010146010201014b010400010710030a111900013c01010002013c01010002020f01010002014101010002014601010002014b010600010710030a1119010002023c0100020001020100013d010001040104000108030d111b0be202000000060002020200000b005a020000000200000700181d041e0e)))
         (.cut 3 12
          (.tree 0x10101280101010115010101012a0101010118010101012b0105000108030d150b1805041a020000030100010200000301060102000003010c01020000030112010100010301090101010106010600010803120b06050413000100010201020100010200000301000103000107090605040c030a6a0200000000000000080002020003010c0100010c0104010203010e01010101120104020203010c0102000203010c010600010803120b060504130200010004010a010200010004010b010200000004010c010100010004010e010101010c01000112010600010803120b060504130200000301000100010001020000000401000103000107090605040c030a360200000000000000080042020000000000060060020000000000000000000000000d000f6a01000000000400000000000b00140e)
          (.tree 0x30101000103010146010201014b010300010710030a111901000201000100014101030002024601010002014b010400010710030a11190100000004013e010002000100010001020100013d010101000301040105000108030d111b0b0100000000000007023c010300010100000007013e010001400103000108030d111b0b00014101000100010302000000000007020a010100010000000007010001030200000000000702460102010000000006010f010100000000000007014b010700010710030a11190f0300000200000007000100000000010601020101000000010006013e010001400103000108030d111b0b5a020000000000000000000000000d00010000000005010001010000000005013d010101013e010101000000050140010201000301040105000108030d111b0b9e02000000020002020200000b0095010104000000070001080004040d0001000003010001010101020101000003013d010001040104000108030d111b0b9a02000000020002020200000b007c04000000020000070036020000000000000700181d041e0e)))))
      (.tree 0x30002010001020002010f01030002014101030102014601020002014b01020202014b010600010710030a1119020000010005013c01010202010001010002013d010100000004010001000140010201013f0106000108030d111b0b0100000004013c01010003000000060100010200000004014b010200000004010f010100030000000601410102030000010501460101000200000206014b010700010710030a11190100000001000601000102020000000501030102000001020501000101020000010006013d01010200000000060140010201013f0106000108030d111b0b1a020000030008020002000100000004013c01010000020401000101000003010001000140010201013f0105000108030d111b0b1e02000000000000070001000003013c010100020301000100010001000140010201013f0105000108030d111b0b1a0200000000000007002402000000000000070001010102010001020100013d010001400100013f0105000108030d111b0b9c020000000000000000000000000d00181d041e0e))
     (.tree 0x3030003011901010102011901030002013201020102012301010201030137010500010710030a1c01000103010001010000000005010301010001030115010101012a0101000000000501170102000201180106000108030d15020200010102060103010202020001010601030101010103010100000301050104010201000004010301010201030005010401010102030104010200010104010401080001082221010000000105010201010001000105010401010100000105010601010101010101000003010501000102010000040101010200000101020601000107000129280388020000000000000008000ae402000000000000000000000000000e000201000204012a010101012a01010100000105012b010100020104012c0104000108030d1501010101000206010201010100000001060102010101010301010000030103010100010300050104010101020104010200010300050103010700010822210101010002050106010100000001050106010101010101010000030101010100010300050100010200000101020601000106000129280342020000000000000008000ad402000000000000000000000000000e0052020000000000000000000000000d000b1a0200000300010102010001010102011501010102012a010200020117010101012c010101012b0106000108030d150b3a0200000000000007001805041a020002010001020002010601020002010c01020102011201010102010e010101010601000112010700010803120b06050413020000030100010200000301060102000003010c010200010301120101000103010e010101010601000112010700010803120b060504130001000101010100010200000301000103000107090605040c030a8a020000000000000008009a020000000000000008000f6a01000000000400000000000b00140e))))
  (.cut 5 12
   (.cut 3 8
    (.cut 2 8
     (.tree 0x101020100010300020100010101020132010201020123010201020137010500010710030a1c0101020100010101020301010102011501010102012a010101012c0105000108030d150b3a0200000000000007001805041a020002010001020002010601020002010c01010102010e01000112010500010803120b06050413020000030100010200000301060102000003010c0101000103010e01000112010500010803120b060504130200000004010c010100000104010e01000112010300010803120b06050413020002010001000100010101010001020000000401000104000107090605040c030a32010000000002000000000000000d006e01000002000000000000000b009a020000000000000008000f6a01000000000400000000000b00140e)
     (.cut 6 4
      (.tree 0x30102280101010115010101012a010101012c010101012b0105000108030d150b1805041a020002010001020002010601020002010c01010102010e01000112010500010803120b060504130001090101000003010b0101000003010c010101010601000112010500010803120b06050413020001000005010e01020000000005010c01030001000005010c01020000000105011201010001000105010e010100010301070101000100000501120107000108160906050417020001000305020301000200010001020100000401000103000107090605040c0303010000020000000000000000000d000201000000050100f0010201000000050101f0010201000000050102f0010200000000050103f0010101000001050104f00102000000040103f0010100010000050104f001010000030103f00108000108341f3332310b0001000102000100020502030101000002000501040103000107090605040c0330020000000000000000000a00a802000000000000000000000000000e000a76010000000004000000000000000d009a020000000000000008000f6a01000000000400000000000b00140e)
      (.tree 0x101020128010300020100010101020119010300020132010201020123010201020137010600010710030a1c020302022801010102011501010102012a010200020117010101012c010101012b0106000108030d150b3a0200000000000007001805041a030002010f01020002010601020002010c010101010601020102011201010102010e01000112010700010803120b06050413020000030100010200000301060102000003010c010200010301120101000103010e01000112010600010803120b06050413000100010200020100010200000301000103000107090605040c030a6e01000002000000000000000b009a020000000000000008000f6a01000000000400000000000b00140e)))
    (.cut 2 8
     (.cut 6 4
      (.tree 0x101010001010102012b0101010115010101012a010101012c0105000108030d150101020102010101010101010101030106010300012928030a02000203012a010101012a01010102012b0103000108030d156c020000000000000000000000000d006cf002000000000200000000000000000e000b1805041a020002010001020002010601020002010c01020002011201010102010e010101010601000113010700010803120b0605041301000003010b0101000003010c0101000003011201000109010101010e0101010106010600010803120b060504130001000101010100010200020100010100000301000104000107090605040c030a76010000000004000000000000000d009a020000000000000008000f6a01000000000400000000000b00140e)
      (.tree 0x20101000102010106010201010c010101010e01000112010500010803120b06050413020002010001020002010601020002010c01010002010e0100010c01000112010600010803120b0605041302000003010c0101000003010e01000112010300010803120b06050413000100010200020100010200000301000103000107090605040c030a32010000000002000000000000000d006e01000002000000000000000b009a020000000000000008000f140e))
     (.cut 6 4
      (.cut 3 12
       (.tree 0x30102280101010115010101012a0101010217010101012c010101012b0106000108030d150b1805041a020002010601020002010c01010102010e010101010601000112010500010803120b0605041301000003010b0101000003010c01000109010101010601000112010500010803120b06050413020001000005010e01020000000005010c01030001000005010c01020101000005011101020000000105011201010001000105010e01010201000005010e010100010301070108000108160906050417020001000305020301000200010001020100000401000103000107090605040c0303010000020000000000000000000d0002000100000006010f010200010000000601100102000000000006010c01020000000000060112010100010000000601130102000000040112010100000100000601130101000003011201080001081609060504170001000102000001000206020301010000000200060104010100000301000104000107090605040c033c020000000000000000000a00000100010200010002050203010100000200050104010100000301000104000107090605040c0330020000000000000000000a00a802000000000000000000000000000e000a76010000000004000000000000000d009a020000000000000008000f6a01000000000400000000000b00140e)
       (.cut 4 12
        (.tree 0x10101000101010115010101012a01000117010101012c010101012b0106000108030d150b1805041a020002010601020002010c01010102010e010101010601000112010500010803120b0605041301000003010b0101000003010c01000109010101010601000112010500010803120b06050413020001000005010e01020000000005010c01030001000005010c01020101000005011101020000000105011201010001000105010e01010201000005010e010100010301070108000108160906050417020001000305020301000200010001020100000401000103000107090605040c0303010000020000000000000000000d000200010000000601100102000000000006010c01020000000000060112010100010000000601130102000000040112010100000100000601130101000003011201070001081609060504170001000102000001000206020301010000000200060104010100000301000104000107090605040c033c020000000000000000000a000001000102000100020502030101000002000501040103000107090605040c0330020000000000000000000a00a802000000000000000000000000000e000a76010000000004000000000000000d009a020000000000000008000f6a01000000000400000000000b00140e)
        (.tree 0x30102280101010115010101012a010100020117010101012c0105000108030d150101010101010102010401010101030106010300012928030a02000203012a010101012a01010102012b0103000108030d156c020000000000000000000000000d006cf002000000000200000000000000000e000b1805041a020002010601020002010c01020002011201010102010e010101010601000113010600010803120b060504130100000301070101000003010c0101000003011201000109010101010e010500010803120b060504130001000101010100010200020100010100000301000104000107090605040c030a76010000000004000000000000000d009a020000000000000008000f6a01000000000400000000000b00140e)))
      (.tree 0x301010f0102010106010201010c0102010112010101010e01000113010600010803120b06050413020002010001020002010601020002010c01020002011201010002010e01000113010600010803120b0605041302000003010c010200000301120101000003010e010300010803120b060504130201010001000100010200000301000103000107090605040c030a32010000000002000000000000000d006e01000002000000000000000b009a020000000000000008000f140e))))
   (.cut 3 8
    (.cut 6 4
     (.tree 0x301022801010102030101010115010101012a010101012c0105000108030d150b1805041a020002010001020002010601020002010c010101010601010102010e010101010c01000112010700010803120b06050413000109010100000301070101000003010c0101010106010101010e010101010c01000112010700010803120b06050413020101000005011101020001000105010e010402030001000005010c01020000000005010c01020000000105011201010001000105010e01010201000005010e010100010301070108000108160906050417020001000305020301000200010001020100000401000103000107090605040c0303010000020000000000000000000d000202020000000601120104020000000206011201020000000005010c0104020000000206010c01040101000002060113010202000000020601120102010001000206010e010400020000020601120104010001000206011301040000010002060112010a000108160906050417020000000000060100010001000101010100010200020100010100000301000105000107090605040c03480200000000000600000100010200010002050203010100000200050104010100000301000104000107090605040c0330020000000000000000000a00a802000000000000000000000000000e000a76010000000004000000000000000d009a020000000000000008000f6a01000000000400000000000b00140e)
     (.tree 0x101020128010300020100010300020119010300020132010201020123010201020137010600010710030a1c020302022801010102011501010102012a010200020117010101012c010101012b0106000108030d150b3a0200000000000007001805041a030002010f010101010001020002010601020002010c01020102011201010102010e01000112010700010803120b0605041302000003010001030301030100010200000301060102000003010c010200010301120101000103010e01000112010700010803120b060504130200000004010c0102000001040112010100000104010e01000112010400010803120b0605041300010001010101000102000003010001020000000401000104000107090605040c030a32010000000002000000000000000d006e01000002000000000000000b009a020000000000000008000f6a01000000000400000000000b00140e))
    (.cut 6 4
     (.cut 2 8
      (.tree 0x10101000102000103012b0101010115010101012a01020000030117010101011801010102012b0107000108030d15010001030100010100010301150101000103012a01000118010100010104012b0105000108030d15010000010401000101000001040101010200020104010301010101030101000001040104010201020104010600010822210ada02000000000000000000000000000e001c0200000000000007000101020128010101020129010101012a0101010103012b010101012c0105000108030d1501000103010401010100010401060101010101010300012928030a010102012b010101012a01010001030117010100010104012b010101000104012b0105000108030d1518020100ae02000101000200000000010200000e00ca020000000000000000000000000d000b1805041a020002010001020002010601020002010c01020002011201010102010e010101010601000113010700010803120b060504130100000301070101000003010c0101000003011201000109010101010e0101010106010600010803120b060504130001000101010100010200020100010100000301000104000107090605040c030a76010000000004000000000000000d009a020000000000000008000f6a01000000000400000000000b00140e)
      (.cut 3 12
       (.tree 0x30102280101010115010101012a0101010217010101012c010101012b0106000108030d150b1805041a020002010601020002010c01010102010e0101010106010101010c01000112010600010803120b060504130100000301070101000003010c01000109010101010e0101010106010101010c01000112010700010803120b06050413020101000005011101020001000005010e01020000000005010c01030001000005010c01020000000105011201010001000105010e01010201000005010e010100010301070108000108160906050417020001000305020301000200010001020100000401000103000107090605040c0303010000020000000000000000000d00020000000000060112010200010000000601100102000000000006010c010100010000000601130102000000040112010100000100000601130101000003011201070001081609060504170001000102000001000206020301010000000200060104010100000301000104000107090605040c033c020000000000000000000a00000100010200010002050203010100000200050104010100000301000104000107090605040c0330020000000000000000000a00a802000000000000000000000000000e000a76010000000004000000000000000d009a020000000000000008000f6a01000000000400000000000b00140e)
       (.cut 4 12
        (.tree 0x10101000101010115010101012a01000117010101012c010101012b0106000108030d150b1805041a020002010601020002010c01010102010e0101010106010101010c01000112010600010803120b060504130100000301070101000003010c01000109010101010e0101010106010101010c01000112010700010803120b06050413020101000005011101020000000005010c01030001000005010c01020001000105010e010902020000000105011201010201000005010e010100010301070107000108160906050417020001000305020301000200010001020100000401000103000107090605040c0303010000020000000000000000000d00020000000000060112010200010000000601100102000000000006010c010100010000000601130102000000040112010100000100000601130101000003011201070001081609060504170001000102000001000206020301010000000200060104010100000301000104000107090605040c033c020000000000000000000a000001000102000100020502030101000002000501040103000107090605040c0330020000000000000000000a00a802000000000000000000000000000e000a76010000000004000000000000000d009a020000000000000008000f6a01000000000400000000000b00140e)
        (.tree 0x10101280101010115010101012a010100020117010101012c0105000108030d150101010101010102010401010101030106010300012928030a02000203012a010101012a0101000103012b01010102012b0104000108030d156c020000000000000000000000000d006cf002000000000200000000000000000e000b1805041a020002010601020002010c01020002011201010102010e010101010601000113010600010803120b060504130100000301070101000003010c0101000003011201000109010101010e0101010106010600010803120b060504130001000101010100010200020100010100000301000104000107090605040c030a76010000000004000000000000000d009a020000000000000008000f6a01000000000400000000000b00140e))))
     (.tree 0x101020128010103000301000101010201190101010201320101030003011901010300030132010201020123010201020137010800010710030a1c0300030004011901010003000401000101010103011901010101010401320103000201320102010201230101010201040137010700010710030a1c010100010401000101010203010100000004012a01010100010401150101000103012a0101010217010100000004012b0101000103012c0108000108030d150b1202000003004202000000000500020302022801020002010301010102011501010102012a010101021701020002012b010101012c010101012b0108000108030d150b3a0200000000000007001805041a030002010f01020002010601020002010c01020102011201010102010e010101010601000113010700010803120b0605041301000003010b010200000004010c0102000001040112010100000104010e01010101060100011301000112010700010803120b06050413000100010101010001020000000401000103000107090605040c030a6c020000000000000008000001000101010100010200020100010100000301000104000107090605040c030a76010000000004000000000000000d009a020000000000000008000f6a01000000000400000000000b00140e))))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- `ϑ ≤ 15/4`: `s` in column `M - 5` or before it; the other link of gap `M - 1` at most `4/16`; 302 boxes, 1742 leaves. -/
theorem fanAboveInsideWeights_low_a : FanAboveInsideWeightsDone fanAboveInsideWeightsBox (fanAboveBothLow 5) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 16), (0, 8), (0, 16), (14, 16), (0, 4)] := .half 5 8 (.half 7 8 fanAboveInsideWeights_low_a_1 fanAboveInsideWeights_low_a_2) (.half 7 8 (.half 4 8 (.half 5 12 fanAboveInsideWeights_low_a_3 fanAboveInsideWeights_low_a_4) fanAboveInsideWeights_low_a_5) fanAboveInsideWeights_low_a_6)

set_option maxHeartbeats 4000000 in
/-- `ϑ ≤ 15/4`: `s` in column `M - 5` or before it; that link at least `4/16`, and the one of gap `M - 3` on the side of `t` at most `4/16`; 41 boxes, 180 leaves. -/
theorem fanAboveInsideWeights_low_b : FanAboveInsideWeightsDone fanAboveInsideWeightsBox (fanAboveBothLow 5) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 4), (0, 16), (0, 8), (0, 16), (14, 16), (4, 16)] := .plan fanAboveInsideWeightsLong (.cut 5 8
  (.cut 7 8
   (.cut 9 8
    (.cut 5 4
     (.cut 3 8
      (.cut 6 4
       (.tree 0x1000102000201000102000107090605040c030a0202020100010201010c0102010106010101010901000112010500010803120b060504131602000000000000000000000b00020200000401000102000000040112010200000004010c01020000020401060101000003040109010201010b01060001081609060504170100000104010101020101000102000107090605040c0352020000000000000000000a00000100010200000301000102000107090605040c031002000200010102010101020101000102000107090605040c0332020000000000000000000a000a22020000000000000008000f140e)
       (.tree 0x1000101000107090605040c030a0f140e))
      (.cut 6 4
       (.tree 0x10001020000030100010200020100010202000301000104000107090605040c030a0201010601010102030105010201011201020202010c010201020109010500010803120b06050413340200000000000000000000000c0002020201000102010106010201010c010101010901000112010500010803120b060504131602000000000000000000000b00010002020005010501020002010001020002011201020002010601020002010c010103020109010201010b010700010816090605041702000100020006010501020002010001020002010c010200020112010200020106010103020109010201010b0107000108160906050417000100010200000000050100010200000000000601000103000107090605040c03160200020026020000000400020000000000060100010200000000000601120102000000000006010c0102000200000206010601010000000003060109010201010b010600010816090605041700010001010001000001060101010100020000010601020103000107090605040c0362020000000000000000000a000202000204010001020000000000060100010202000000000601120102020000000006010c0102000200000206010601010200000003060109010600010816090605041700010001010201000001060101010100020000010601020103000107090605040c0362020000000000000000000a001c020002001a02000000040002010000000006010501020000020000060112010200000200000601060102000000000006010c010100000200030601090102000203010b010600010816090605041700010001010000020001060101010100000000010601020103000107090605040c0346020000000000000000000a00000100010200000000050100010200000301000103000107090605040c0322020000000400000100010100000104010201010200010401020103000107090605040c033c020000000000000000000a001002000200010102010101010102010201020101000103000107090605040c0332020000000000000000000a000a22020000000000000008000f140e)
       (.tree 0x1000101000107090605040c030a0f140e)))
     (.cut 3 8
      (.cut 6 4
       (.tree 0x1000102000201000102000107090605040c030a02020201000102010106010101010e0100010c01000112010500010803120b060504131602000000000000000000000b0002020000040100010200000004010c0102000000040106010200000004011201020101060101000003040109010600010816090605041701020000020006010501020002010001010102010401020002010c01020002010601020002011201020101060107000108160906050417000100010100010000010601010102000107090605040c03140200000004000001000102010000010501010102000107090605040c031a0200020052020000000000000000000a00000100010200000301000102000107090605040c031002000200010102010101010102010201020101000103000107090605040c0332020000000000000000000a000a22020000000000000008000f140e)
       (.tree 0x1000101000107090605040c030a0f140e))
      (.cut 6 4
       (.cut 7 4
        (.cut 2 8
         (.cut 5 6
          (.tree 0x200020100010200020112010100020109010001060100010c01050001081609060504170200000301000102000003011201010000030109010001060100010c010500010816090605041702020000040106010100000004010c0102020000040112010102000004010901010200000401060105000108160906050417010200020000000108010101020000000005010001010000000005010401020000000005011201020000000005010c0100010601060001081609060504170001000101000000000100000801010102000200000000000801000103000107090605040c03280200000004000001000102000000000000070100010200000000000601000103000107090605040c031a0200020002020000000006010601010200000000060105010200000000050112010100000000050109010001060100010c0106000108160906050417360200000000000000000000000c00010200020000000001090105010200000000000601000102000000000006011201010000000000060109010001060100010c010600010816090605041700010001010000000100000000090101010200000001000000000901020103000107090605040c032e0200000004000200000100000000080101010100000000050102010001000103000107090605040c031c0200020002000100000000070101010100000000050102010001000103000107090605040c03120200020001000000000006010101010000000000060102010001000103000107090605040c0324020000000000000000000a0028020000000000000000000a005c0100040000000000000000000c002201020000000000000000000b0046020000000000000000000a000a020002010601010002010901020002010c01020202011201020101060105000108160906050417020002030106010200020301000102000203010c010200040301120101000303010901020101060106000108160906050417020200000005010601000106010001120100010c0102010109010500010816090605041702000000000501000101000100010501010100020001000103000107090605040c032202000000040001000000040102010100010301010100020001000103000107090605040c03110100020000000000000000000c003201020000000000000000000b006e020000000000000000000a000a0b01000000000200000000000b000f140e)
          (.cut 8 15
           (.tree 0x200020100010200020112010100020109010001060100010c01050001081609060504170200000301000102000003011201010000030109010001060100010c010500010816090605041702020000040106010100000004010c0102020000040112010102000004010901010200000401060105000108160906050417000100010200000000000601000102000107090605040c0302020000000006010601010200000000060105010200000000050112010100000000050109010001060100010c0106000108160906050417360200000000000000000000000c0000010001020000000000000701000102000107090605040c030202000000000007010601010200000000000701050102000000000006011201010000000000060109010001060100010c0106000108160906050417300200000000000000000000000c0000010001020000000000000701000102000107090605040c010000000000000701080101010000000000070100010100000000000601000100010801040001301f2f2e2d2c3c0200000000000000000000000c000322020000000000000000000a0028020000000000000000000a005c0100040000000000000000000c002201020000000000000000000b0046020000000000000000000a000a020002010601010102010901020002010c01020202011201020101060105000108160906050417020002030106010200020301000102000203010c010200040301120101000303010901020101060106000108160906050417010100000005010501020000000005010601020000000005010c0102000000020501120101000000020501090102010106010600010816090605041702000200000006010601000106010001120100010c01020101090105000108160906050417020000000000060100010001000102000107090605040c03220200000004003a020000000000000000000a0000010001010000010401020102000107090605040c03110100020000000000000000000c003201020000000000000000000b006e020000000000000000000a000a0b01000000000200000000000b000f140e)
           (.tree 0x3010200010101010001010101410101010146010101014b010500010710030a111901010200010101013d010001400103000108030d111b0b56040000000200000700181d041e0e)))
         (.tree 0x201020105010200020106010200020112010100020109010001060100010c0106000108160906050417020002030106010200000301060102000003011201010000030109010001060100010c0106000108160906050417010000030102010001000102000107090605040c0326020000000000000000000a0036020000000000000000000a0000010001020101000102000107090605040c032b0100000000000000020000000c000a0f140e))
        (.tree 0x301010001030101410103010146010201014b010400010710030a1119030002020001010002010001010002010a01010002014101010002014601010002014b010600010710030a1119010002023c010100020102010001040103000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
       (.tree 0x1000101000107090605040c030a0f140e))))
    (.cut 5 4
     (.cut 3 8
      (.cut 6 4
       (.tree 0x20101060100010c01000109010001060100011201050001081609060504170001000102000201000102000107090605040c03020002010001000106010001040100010c0100011201050001081609060504171802000000000000000000000b002b0100000000000000020000000c000a0f140e)
       (.tree 0x1000101000107090605040c030a0f140e))
      (.cut 6 4
       (.tree 0x20101060100010c0100010001000109010001060100011201060001081609060504170001000102000201000102020201000103000107090605040c03000106010001040102000201000100010c010201010e010201011201060001081609060504171802000000000000000000000b002b0100000000000000020000000c000a0f140e)
       (.tree 0x1000101000107090605040c030a0f140e)))
     (.cut 3 8
      (.cut 6 4
       (.tree 0x10401020101060100010001000109010001060100010c0100011201070001081609060504170001000102000201000102000107090605040c0300010601000104010001120102000201000100010e0100010c01060001081609060504171802000000000000000000000b002b0100000000000000020000000c000a0f140e)
       (.tree 0x1000101000107090605040c030a0f140e))
      (.tree 0x101023c0101010200010101023e010101013d010001040105000108030d111b0b0101023c010101010001010101410101010146010101014b010500010710030a11196d030000000002000700181d041e0e))))
   (.cut 9 8
    (.cut 5 4
     (.cut 3 8
      (.cut 6 4
       (.tree 0x200000301000102000003010c01000113010202000301060101020003010901020002010b010200020112010700010803120b06050413020002010001000100010202000301000103000107090605040c030a44020000000000000008000202020100010201010c010201010601010101090100010b01000112010600010803120b060504131602000000000000000000000b00020002010001020002011201020002010c010202020106010103020109010201010b0106000108160906050417010102010101020101000102000107090605040c035a020000000000000000000a000a22020000000000000008000f140e)
       (.tree 0x2010100010201010c0102010106010101010901000112010500010803120b0605041300010001020101000102000107090605040c030a58020000000000000008000f140e))
      (.tree 0x301010001020102010001030101410101000203010f0101000203014b010500010710030201014e0101010403014e0103030203014ef00101010003014ef00102010403014ff0010201014ff00103010403014ef00101000203014ef001080001081626ba02000000000000000000000000000e000a03010100010101010001010202010f010301014101010202014b010500010710030a9c0200000000000000080011190101013c01010101000100014001010101490104000108030d111b0b28020000000000000700181d041e0e))
     (.cut 3 8
      (.cut 6 4
       (.tree 0x200020100010001130100010601010202010e010201010c0102010112010600010803120b0605041300010001020101000102020201000103000107090605040c030a44020000000000000008000201010001000100010001060100010e0100010c010500010803120b060504131602000000000000000000000b000f140e)
       (.tree 0x20101000102010106010101010e0100010c01000112010500010803120b0605041300010001020101000102000107090605040c030a58020000000000000008000f140e))
      (.tree 0x101023c010101023e0101010103010101013d010001400105000108030d111b0b01010100010101014101010101460101000103014b0104000107100303030103014e0101010003014e0103030103014ef00102010203014ff0010101014ff00103010203014ef00101000103014ef001070001081626bc02000000000000000000000000000e000a010101000101010141010101014601010102014b010400010710030a6e0200000000000000080011196d030000000002000700181d041e0e)))
    (.tree 0x1010200010101013d010001400100013f0104000108030d111b0b010101000102000201000101000103010f010101014101010101460101000103014b0106000107100303030103014e0103030103014ef00101010003014ef00102010203014ff0010101014ff00103010203014ef00101000103014ef001070001081626bc02000000000000000000000000000e000a0101020001010101000101010141010101014601010102014b010500010710030a6e0200000000000000080011196d030000000002000700181d041e0e)))
  (.cut 7 8
   (.cut 9 8
    (.cut 5 12
     (.cut 3 8
      (.cut 6 4
       (.cut 7 4
        (.cut 2 8
         (.tree 0x202020106010001000102000201120101000201090100010601010002010e0100010c010700010816090605041702000203010601000104010001000100011201000109010001060100010c0107000108160906050417020000030100010100020103010001000103000107090605040c03080200020036020000000000000000000a0002000000040106010100010004010401000100010200020004010c010202000004011201050001081609060504170001000102000000000501000102000201000103000107090605040c0302010001000006010b0102010000010006010a0101000000000006010e0101010002000006010e01020000000005010c0102000000020006011201060001081609060504170001000101010000000006010301010000000000060103010100000002000601030104000107090605040c0344020000000000000000000a005a020000000000000000000000000d00a8020000000000000000000a00020101000401050101010000040109010200020004010c010200020004010601020002030100010200020004011201020202010c0107000108160906050417000100010100000004010301020002010001010002000401030104000107090605040c0346020000000000000000000a00360200000000000000000000000c00020200030100010100000301040102000003010c01000100010101020105010200000301120106000108160906050417020002000401000101000000040104010200000004010c010001000101010201050102000000040112010100000004010e01070001081609060504170200000200050100010001040100010c01000100010101020105010001120100010e010700010816090605041700010001020000000005010001010000000401030103000107090605040c030c020002002a020000000000000000000a0042020000000000000000000a001802000000000000000000000b002b0100000000000000020000000c000a0f140e)
         (.tree 0x10101000101010115010101012a01010101180104000108030d150b1805041a020002010001020002010601020002010c0101010201090102010201120101010106010101010c0107000108160906050417020000030100010200000301060102000003010c01010001030109010200010301120101010106010101010c010700010816090605041700010c01000112010200000004010c010100000104010e010400010816090605041702020001040203010001000102000107090605040c0303010000000000000200000000000d005a020000000000000000000a0064020000000000000000000a000a0f6a01000000000400000000000b00140e))
        (.tree 0x30002010001030002014101030002014601020002014b010400010710030a111900010001000141010300000304000103000003040a0101020003014b010500010710030a111901000003013c030002010002013d01010002013e010001040104000108030d111b0b90f00202000000080004020200000c002c020000000000000700020101000102010146010101014b010300010710030a11196d030000000002000700181d041e0e))
       (.tree 0x101010001010102030101010115010101012a0100011701010101180106000108030d150b1805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e))
      (.cut 6 4
       (.cut 7 4
        (.cut 2 8
         (.tree 0x30102000101010100010101010a01010101410101010146010101014b010600010710030a111901010200010101013d010001400103000108030d111b0b56040000000200000700181d041e0e)
         (.tree 0x1010114010101012a0100010001010101180104000108030d150b1805041a00010001010101000102000201000103000107090605040c030a0f000115010200020115010001180103000108030d150b1805041a3e0200000000000000000000000c006a01000000000400000000000b00140e))
        (.tree 0x301010001030101410103010146010201014b010400010710030a1119030002020001010002010001010002010a01010002014101010002014601010002014b010600010710030a1119010002023c01010002013e010001040103000108030d111b0b5404000200000000070036020000000000000700181d041e0e))
       (.tree 0x101010001010102030101010115010101012a010101021701010101180106000108030d150b1805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e)))
     (.cut 3 8
      (.cut 6 4
       (.cut 7 4
        (.cut 2 8
         (.tree 0x501000302000103000003010a0102000003010f010300010710030a11190100000301000101000003013d0101000003013e0102000201400104000108030d111b0b220200000000000007000300000301000103000003010a0102000003010f01030000030141010400010710030a11190101000302000101010003013d01000102010001400104000108030d111b0b240200000000000007005602000400000000070002010100010101010a010101014b010300010710030a11196d030000000002000700181d041e0e)
         (.tree 0x1010100010101011501010101180100012a010101012b0105000108030d150b1805041a020002010001020002010c0102000201060101010201090102010201120101010106010101010c01070001081609060504170200000301000102000003010c0102000003010601010001030109010200010301120101010106010101010c01070001081609060504170200000004010c0100010c010100000104010e0101010112010200000104010c010101010c010600010816090605041702020001040203010001000102000107090605040c0303010000000000000200000000000d005a020000000000000000000a0064020000000000000000000a000a0f6a01000000000400000000000b00140e))
        (.tree 0x501000302000103000003010a01020000030141010300000301460102000003014b010500010710030a11190100000301000101000003013d0101000003013e010101000301040104000108030d111b0b220200000000000007000300000301000103000003010a01030000030141010300000301460102000003010f010500010710030a1119010100030200010100000301020101010003013d010001040104000108030d111b0b240200000000000007005602000400000000070002010100010101010a0102010146010101014b010400010710030a11196d030000000002000700181d041e0e))
       (.tree 0x10101000101010203010001030101010115010101012a0100011701010101180107000108030d150b1805041a01010100010001000102000107090605040c030a0f6a01000000000400000000000b00140e))
      (.tree 0x30002010001010002010a01010002014101030002010a01020002010f01030002014601020002014b010700010710030a111901010003013c010300000301000101000003010a0103000003010a0102000003010f01030000030141010300000301460103010003014b010800010710030a111905000100040300010203000004010a0101000100040141010200010004010a0102000000040141010300010004024b0102000100040146010202000004010f010800010710030a11190100010004033c0101000003010201030000030102010001040104000108030d111b0b5a040002000000000700240200000000000007005602000400000000070001010100010101010a01010101410101010146010101014b010500010710030a11196d030000000002000700181d041e0e)))
    (.tree 0x100020100010101013d0100010201010101400100013f0105000108030d111b0b030002010001010002014101010002010001030002010a01020002010f010300020146010600010710030a11192f010000000002000700010102000101010100010101010a01010101410101010146010101014b010600010710030a11196d030000000002000700181d041e0e))
   (.tree 0x4000000010502000102010003000501120102000000000501190102000200000501d40102010003000501130101000002000501ea0102000200010501ee010201000301db010201000301d4010201000301ee010a00010803122b0100030004010001020002010f01010002010001010200020005010f0101030003010a01010000020005010f010102030004014101030002014601010002020005014b010900010710030acc0200000000000000080011190200000104020001010102020101010103010102000104013d010200000301400105000108030d111b0b080200000000050004000103020001020001030202010101013d0101010103010001400105000108030d111b0b2a02000000000000000000000b00010002010001010002013d01020002013f0100013e0102000201400105000108030d111b0b2c02000000000000070001010100010101010f0101000103010a010101014101010001030146010101014b0102000103014b0107000107100301010100010100000104010f010101010a01010101410101010146010500010710030300030104014ef0010200010204014f010100010004014ef0010101014ff0010300010204014ef0010100000104014ef001060001081626ba02000000000000000000000000000e005a020000000000000000000000000d000a01010100010101010a010101010f0101010141010101014601010102014b010600010710030aa40200000000000000080011196d030000000002000700181d041e0e))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- `ϑ ≤ 15/4`: `s` in column `M - 4`, on the side of `t`; the other link of gap `M - 1` at most `4/16`; 100 boxes, 617 leaves. -/
theorem fanAboveInsideWeights_zero_a : FanAboveInsideWeightsDone fanAboveInsideCornerBox (fanAboveBothOut 4 false 0) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 8), (0, 16), (14, 16), (0, 4)] := .plan fanAboveInsideWeightsShort (.cut 3 8
  (.cut 5 8
   (.cut 2 8
    (.cut 3 4
     (.cut 1 8
      (.cut 4 4
       (.cut 5 4
        (.tree 0x20000030100010101010001000100010200020100010400010405210201000004010c0101000003010c0101020003010c01030001040514010000000401000101010100010100020004010001030001040521120201002c020000000000020000000a00020001000401000101000201000101000003010001030001040514010000000401000101010100010102000004010001030001040521120201000100000301000102000303020001000100010300010405142402000000000000000009002a020000000000000000090003090e0b2e0103020100010301010001010101000103000125030c0d0b1c01000201000100010301020101000103000107030c0d0b1c3d02000100010006000009000a130e040002030008)
        (.cut 2 4
         (.cut 0 8
          (.tree 0x1010100010001030102000107030c0d00010001020102010001020002010001030001250100020100010001030102000107160200000000000000000900030c0d600200000000000007000b1c0a1308)
          (.tree 0x1000102000201000102000104050610010002010001000100010200010405061b1e020000000000000000090000010001020002010001020001040506100100020100010100010405061b180200000000000000000900200200000000000000080003090e0b1a))
         (.tree 0x1000102010100010200010405061001010100010100010405061b14020000000000000000090003090e0b1a)))
       (.tree 0x100010100010405061003090e0b1a))
      (.cut 4 4
       (.cut 5 4
        (.tree 0x200030302000101000201000100010c010300000301000104000104051400010001020000000401000101000003010c0103000104051401000000040100010100020004010001010101000101020000040100010400010405211602010018020002000200030302000100010c01000100010300010405140100020100010200010004010001010000030100010300010405140100000004010001010200000401000101010100010102020004010001040001040521100201001d01000000000000020009002a020000000000000000090003090e0b2e0103020100010301010001010101000103000125030c0d0b1c01000201000100010301020101000103000107030c0d0b1c3d02000100010006000009000a130e040002030008)
        (.cut 2 4
         (.cut 0 8
          (.tree 0x200030302000100010c010300000301000101010003010001040001040514010101000102000003010001000100010200020100010400010405211802000200020003030200010100000301000100010c010001000104000104051401010100010202000301000100010001020000030100010400010405211d01000000000000020009002a020000000000000000090003090e0b2e010101000102030201000102000125030c0d0b1c010002010001020101030102000107030c0d0b1c3d02000100010006000009000a130e040002030008)
          (.tree 0x101010001000100010200010405061b0001000102010100010200010405061013010000000000000200090003090e0b1a))
         (.tree 0x101010001000100010200010405061b0001000102010100010200010405061013010000000000000200090003090e0b1a)))
       (.tree 0x100010100010405061003090e0b1a)))
     (.cut 1 8
      (.cut 4 4
       (.cut 5 4
        (.cut 2 4
         (.tree 0x100000004010001030001030200010001000101010201040100010401050001041102000201000103000001040200010100010302000101010200040100010001000105000104361b01000000000400000009000300010004010401010000010401040101000201040103000104110200020100010300010302000101010200010200000004010001000100010202000004010001060001043615010000000000020000000a0013010000000000000002090003090d000100010104020302060101000103020601010002010401040001041103090200020004010501020001000401210103010201110102000100040111010100020104011301050001071232010100030104010100010301000101010100010100000101050104010001080101000001040106010001040107000104110101020001010100000005010201010000000005010001050100020205010201030000030205010001050001043606020100033802000000020000000800090303020000000006000d2c020000000002000000000a000b2b01000103010001000103010200010701000101040100010101020001010100030101010300010701000001040200010500000104020001010100010401000103000125100201004e02000000000000070001000103010001000103010200010701000001040200010101020001010000030101010300010703000100040100010100010004010001030100000401000103000125120201004c0200000000000007000602000000000500030c0d0b1c0a5002000000040004000209001308)
         (.tree 0x1000102010100010200010405061001010100010100010405061b14020000000000000000090003090e0b1a))
        (.cut 2 4
         (.cut 0 8
          (.tree 0x1010100010001030102000107030c0d00010001020102010001020002010001030001250100020100010001030102000107160200000000000000000900030c0d600200000000000007000b1c0a1308)
          (.tree 0x2000201000100010001020001040506100101020100010101010001000100010300010405061b06020002000001000102010100010200010405061017010000000000000400090003090e0b1a))
         (.tree 0x1000102010100010200010405061001010100010100010405061b14020000000000000000090003090e0b1a)))
       (.tree 0x100010100010405061003090e0b1a))
      (.cut 4 4
       (.cut 5 4
        (.cut 2 4
         (.cut 0 8
          (.tree 0x10101000100010001020002010001030001040521020003030200010001000100010c01030001040514010101000100010001020000030100010300010405211d01000000000000020009002a020000000000000000090003090e0b2e010101000102030201000102000125030c0d0b1c010002010001020101030102000107030c0d0b1c3d02000100010006000009000a130e040002030008)
          (.tree 0x101010001000100010200010405061b0001000102010100010200010405061013010000000000000200090003090e0b1a))
         (.tree 0x101010001000100010200010405061b0001000102010100010200010405061013010000000000000200090003090e0b1a))
        (.cut 2 4
         (.tree 0x3000201000100010801020001041103090d0b2b0101010004010001020000030103010200010701000201000101020100040100010200012558020000000000000700010100030100010100020100010001030103000107340200000000000000000900030c0d0b1c0a120200000000050013010302010001010101000102000125030c0d0b1c010002010001020101030102000107030c0d0b1c3d02000100010006000009000a130e040002030008)
         (.tree 0x101010001000100010200010405061b0001000102010100010200010405061013010000000000000200090003090e0b1a)))
       (.tree 0x100010100010405061003090e0b1a))))
    (.tree 0x101010001000100010200010405061b0001000102010100010200010405061013010000000000000200090003090e0b1a))
   (.cut 2 8
    (.cut 3 4
     (.cut 1 8
      (.cut 4 4
       (.cut 5 12
        (.cut 2 4
         (.cut 0 8
          (.tree 0x1010100010001030102000107030c0d01010100010001000102000125030c0d600200000000000007000b1c0a1308)
          (.tree 0x201010001020101010100010301010101020104000107032c0a0641000100010201010001020002010001030001040506100100020100010102020100010200010405061b16020000000000000000090003093a02000000000006000e0b1a))
         (.tree 0x101010001000107010101010a010300010703150a06310100020100010001070100010501010002010a010400010703150a06310200000301080101000003010b0102000003010a01030001071205062f0001000101010003010301020000000401000103000104050610010000000401000102010100040103010200010405061b160200000000000000000900032501000002000000000000000b00096401000004000000000009007601000004000000000009000e0b1a))
        (.cut 2 4
         (.tree 0x101010001000100010001030100010201040001070100020100010001000101010101010101010201040001070001000102010201000102000201000103000125110100000200000000000900080300020000000000000900030c0d0b1c0a1308)
         (.tree 0x101010001000107010101010a010300010703150a06310100020100010001070100010501010002010a010400010703150a063102010003010a0101000003010b0102000003010a0101010003010b01040001071205062f0001000101010003010301020000000401000103000104050610010000000401000102010100040103010200010405061b160200000000000000000900032501000002000000000000000b00096401000004000000000009007601000004000000000009000e0b1a)))
       (.tree 0x200000004010001020000000401050101010000040103010200000004010a010400010703150a010003030200010300000302000101010000040108010101010801040001041103335a020000000000060001000002040100010300010004010c0103000003040100010600010004011402080201000003040110010501000504010c010201000304010801070001041103330300010004010402000200010a010100000104010501010101030101000203010a010500010703150a1901020000000006006a04000000020500063100010001020202000402030100020400010004020001030001040506100100000104010801010100030109020802020001302a291e4e02000000000000000000000b000302000203010a010400010004020a010200000004010a0102000003010b0102000003010a01010002010a0101010103010b01070001071205062f030200010401090102000101040209010402000104010801030001302a291e0310020000000000000008000502000101000000000002020b000954010100000600030001060a000201010001000100010200010405061003094202000000000006000e0b1a))
      (.cut 4 4
       (.cut 5 12
        (.cut 2 4
         (.tree 0x1010100010001000100010301030001070100020100010001000101010101010101010201040001070201020100010001000102000201000103000125110100000200000000000900080300020000000000000900030c0d0b1c0a1308)
         (.cut 0 8
          (.tree 0x1010100010001000100010301030001070100020100010001000101010101010101010201040001070001000102010201000102000201000103000125110100000200000000000900080300020000000000000900030c0d0b1c0a1308)
          (.tree 0x1000201080100010801020001302a291e0101010001010102010001000100010300010405061b4801000000000400000000000b0000010001020000030100010201010001030001040506100101000301080100010801020001302a291e6c02000000000000000000000b0001000003010801010002010801020001302a291e00010001020000030100010201010001030001040506101301000000000200000000000b004e020000000000060013010000000000000200090003090e0b1a)))
        (.tree 0x101010001000100010001030100010201040001070100020100010001000101010101010101010201040001070001000102010201000102000201000103000125110100000200000000000900080300020000000000000900030c0d0b1c0a1308))
       (.tree 0x1010100010101010501000103010101010a010400010703150a063101000201000101000201050100010301010002010a010400010703150a063101000003010b0102000003010a010101000301080101010003010b0100010a01050001071205062f000100010101000301030102000104050610032501000002000000000000000b00096401000004000000000009007601000004000000000009000e0b1a)))
     (.tree 0x101010001030101000101010104010102020108010400010411030903010100010201020104010100020301080103010104010400010411030101040301220102010122010303020301220102010403012301010002030122010201012301010100030122010700010712326c02000000000000000000000b00095701000000020006000d0b2b0101010301000101000003010201020002010301030001070200020104010101010002000401030101000202040102010300010701010100010201020100010102000301000102010201040100010203020100010500012544020000000000060068020000000000000700030c0d0b1c0a0101020100010101010001000103010001020104000107030c0d0b1c0a44020000000000020000090010020000000005001308))
    (.tree 0x401020801000201010100010101010501000107010101010a010500010703150a0631000100010200000104010001020001040506100302020200000006010a0102000000000006010a0101040100000206010b0102000002020006010a0101000000000106010b01040200000205010a01020000000205010a01070001071205062f0101000000050108010200000000010602090102000004030006020901050102000005010801040001302a291e031e0200000000000000080002000200010006010a0102040000010006010a0102020000010006010a0101000100000006010b0101040000010006010b010200000004010a01060001071205063e00010001010200000000060103010100000201000601030103000104050610031e020000000000000008004a02000000000006005e02000000000000000000000b00090100000301040101000201050100010701010002010a010400010703150a06311d020200000300020000000a000200000301090102000003010a010201000004010b01020002000005010a01010001010005010b01010002010a010600010742020302000005011801020102010005011a01010102000005011901010101000005011b0102000003011901010002000005011a0101010003011b01070001073d26020000000000000000090002010003010a0102000003010901020200000401090101010003010b0102000003010a0101000003010b01060001074218020002002a290a020200010005010a01020000010005010a01040200010005020901010100010005010b01020000000005010a0102020000000006010a010200020004010a0101010000010006010b01080001074202020000010006011a0102020200010006011a0102010100010006011b0101020000000006011a0102010000010006011b0103000200020006011a01060001073d1c02000000000000000009002a290a02040000000006010001010103000001000701030102000104050610030102020100000007010a0101000000000006010a010102030000000007010b010202040000000007010a0101010000010006010b01010002010a01060001071205062f4e02000000000000000000000b00000100010100000002000602030102000104050610035e02040000000000000009001402000000000000000800000100010201000004010301000202000104050610032401000000000400000000000b002501000002000000000000000b00096401000004000000000009007601000004000000000009000e0b1a)))
  (.cut 5 8
   (.cut 2 8
    (.cut 3 12
     (.cut 1 8
      (.cut 4 4
       (.cut 5 4
        (.cut 2 4
         (.cut 0 8
          (.tree 0x1010100010001030102000107030c0d00010001020102010001020002010001030001250100020100010001030102000107160200000000000000000900030c0d600200000000000007000b1c0a1308)
          (.tree 0x1000102000201000102000003010001020200030100010400010405061001000003010001010200030100010200010405061b1602000000000000000009000100010004010001010100030100010001000103000104181617020200000401000100010001020000000401000103000104050610120200000004000200000004010001020200000401000100010001030001040506100100000004010001020000030100010200010405061b1602000000000000000009002a02000000000200000009002e020000000000000000000a00030400020100010201020102010200010405061b0001000101000103010201010101020101010201020104000104050610000100010200000004010001040200000401000103000104050610010000000401000100010001010001030102010300010405061b1c02000000000000000009000d010400000000000000000a0018020100031802000000000000000800090e0b1a))
         (.cut 0 8
          (.tree 0x1010100010001000100010c01030001040514000100010200000301000102010100010200020301000104000104052101010201000101020003010c0100010c0103000104051432020000000000000000000a0001000003020c0100010c0102000104051402010100010100020100010101000301000103000104052141030000000000020000000a000602010011010000000000000002090003090e0b2e08)
          (.tree 0x1000102000201000102000104050610010100030100010100020100010001000103000104181617010000030100010100010405061b2a02000000000200000009002e020000000000000000000a000300010001010101020102000104050610031802000000000000000800090e0b1a)))
        (.cut 2 4
         (.tree 0x1010100010301010001030101040100010801040001041103090d0b2b0100010301000102000201030102000107010102010001010200030100010200012568020000000000000700030c0d0b1c0a010102010001010101000100010301030101010104000107030c0d0b1c0a44020000000000020000090010020000000005001308)
         (.tree 0x10100030100010100020100010200010418161702000201000100010001010000030100010300010405061016010000000000040000000a000300010001020000000401000102000003010001020200000401000104000104050610010000000005010001010000030100010200010418161702010000000501000101000000040100010200010405061b07010000000000020002020a00140200000000000000000900010000010000060100010100000004010001020001041816170200020000000601000100010001020000000005010001030001040506101e02000000040001000001010006010001010000000401000102000104181617020102000000060100010100000000050100010200010405061b1c020000000400180200000000000000000900010100000005010001000100010200010418161702000000000006010001020000000005010001000100010300010405061001020000000006010001010000000000060100010200010405061b1802000000000000000009001202000000040028020000000000000000000a002c020000000000000000000a0003040200020000010001020002010001020000030100010300010405061001000003010001010200030100010200010405061b160200000000000000000900010000000005010001010000000401000102000104181617020000000000060100010001000102000000000501000103000104050610010000000000060100010200000000050100010200010405061b18020000000000000000090015010000000000020002020a0001000100000006010001000100010200010418161700010001020200000000060100010200000000000601000103000104050610180200000004000100010000050100010200000000050100010200010405061b2a020000000002000000090028020000000000000000000a000001000102000003010001020002000005010001030001040506100100000000050100010100020000050100010200010405061b1a0200000000000000000900000100010200000000050100010102000104010201030001040506100100000000050100010101020001050102010200010405061b18020000000000000000090022020000000000000008001002000000040030020000000000000000000a00032a0200000000020600090e0b1a)))
       (.tree 0x1000102000201000102000104050610010302010001000100010200010418161730020000000000000000000a0003000100010201010001020001040506100326020000000400090e0b1a))
      (.cut 4 4
       (.cut 5 4
        (.cut 2 4
         (.cut 0 8
          (.tree 0x1010100010001030102000107030c0d00010001020102010001020002010001030001250100020100010001030102000107160200000000000000000900030c0d600200000000000007000b1c0a1308)
          (.tree 0x3000201000100010001020001041816170101010001020102010001000100010300010405061b02010000000000020000000a0001000201000100010001020001041816170001000102000201000102010100010300010405061011010000000000020000000a0013010000000000000200090003090e0b1a))
         (.tree 0x3000201000100010001020001041816170101010001020102010001000100010300010405061b02010000000000020000000a0000010001010002010001020001041816170001000102000201000102010100010300010405061011010000000000020000000a0013010000000000000200090003090e0b1a))
        (.cut 2 4
         (.tree 0x301010001030101040100010801030001041103090d0b2b01010100010001030102000107030c0d0b1c0a10020000000005001308)
         (.tree 0x3000201000100010001020001041816170201020100010101010001000100010300010405061b02010000000000020000000a0000010001010002010001020001041816170201010001020002010001000100010300010405061011010000000000020000000a0013010000000000000200090003090e0b1a)))
       (.tree 0x30002010001010001041816170201020100010101010001000100010300010405061b02010000000000020000000a000001000102010100010200010405061013010000000000000200090003090e0b1a)))
     (.cut 1 8
      (.cut 4 4
       (.cut 5 4
        (.cut 2 4
         (.cut 0 8
          (.tree 0x10101000100010301010101010103000107030c0d010002010001000103010001010103000107030c00010001010101000102000201000103000125030c0701000000000200000009000d600200000000000007000b1c0a1308)
          (.cut 3 14
           (.tree 0x100000301000101010100010200010418161700010001020000030100010200020100010300010405061013010000000000020000000a0001000003010001010101000102000104181617010002010001020100030100010200010405061b0d010000000000020000000a001602000000000000000009000001000104000001040100010102010204010201040104030102010400010405061b02000003010001030102030102010001000102050102040102010400010405061012020100010000030100010102020102010200010405061b18020000000000000000090001000201010200020100000302000100010001030001041816170001000102000203010001020000000401000103000104050610010000000401000100010001020002030100010300010405061b1a020000000000000000090045030000000000020000000a00830100060501000200030002020c0030020000000000000000000a0003090e0b1a)
           (.tree 0x101010001030101000102010108010301010401040001041103090d0b2b010001030100010200020103010200010702000101040100010200020103010203020101010300010702000001040100010101020100010201020004010001030001252402000000040068020000000000000700030c0d0b1c0a01010003010001030000030100010200000301080103000003010401040001041103090d0b2b0101000301000101000003010001010000030101010001030104000107030c0d0b1c0a0e0200000000050044020000000000020000090010020000000005001308)))
         (.tree 0x20001030105010100010301070102000003010501010101050102000003010a0101000003010701060001071205062f010001030102010201020100010100000301020103000104181617031a02000000000000000800010101000101010201020101000201020103000104181617030a0200000000000000080009000100010101010001020000030100010300010405061001000003010001010001030100010200010405061b14020000000000000000090003000100010200000301000101010100010300010405061001000003010001010001030100010200010405061b1602000000000000000009000326020000000000000008000949030000000000020000000a000e0b1a))
        (.tree 0x1010100010301010001030101040100010801040001041103090d0b2b0100010301000102000201030101020303010101030001070100000104010101020001010401000102000201030103000107020000010401000101010100010201000004010001020102010001010201030100010200020304010001060001252402000000040068020000000000000700030c0d0b1c0a010102010001010101000100010301030101010104000107030c0d0b1c0a44020000000000020000090010020000000005001308))
       (.tree 0x1010200010001000102000104181617030900010001010101000102000104050610030951030000000000020000000a000e0b1a))
      (.cut 4 4
       (.cut 5 4
        (.cut 2 4
         (.cut 0 8
          (.tree 0x1010100010001030102000107030c0d020000030100010100000301010101000003010301030001070200020100010001000102020103010001030001251a020000000400010002010001000100010001030103000107160200000000000000000900030c0d600200000000000007000b1c0a1308)
          (.tree 0x1000201000100010001020001041816170101010001020102010001000100010300010405061b02010000000000020000000a0001000201000100010001020001041816170001000102000201000102010100010300010405061011010000000000020000000a0013010000000000000200090003090e0b1a))
         (.tree 0x2020201050101020201010101010201070102000201050102010105010201010a010101010701070001071205062f0001000101000201000102000003010001030001040506100001000101010003010001010000030100010300010405061b1e0200000000000000000900031c010000000000040000000a00000100010200000004010001020000030100010300010405061001000000040100010102000004010001000100010300010405061b1e02000000000000000009000101000301000101010102010201010004010001030001041816170101000000050100010001000101010102010301000001050102010400010405061b010100030100010100010100050100010101010201030001041816170e020002001602000000000000000009004a020000000000000000000a000200000301000102010201020100010001020201030102010400010405061001000003010001010201030102010200010405061b18020000000000000000090030020000000400031802000000000000000800090e0b1a))
        (.tree 0x301010001030101040100010801030001041103090d0b2b010101000100010301030101010103000107030c0d0b1c0a10020000000005001308))
       (.tree 0x1010200010001000102000104181617030900010001010101000102000104050610030951030000000000020000000a000e0b1a))))
    (.cut 3 12
     (.cut 1 8
      (.cut 4 4
       (.tree 0x101010401020000030105010100000301070102000003010a010400010703150a063102000103010001010101000104000103010001000100010400010418161703092402000000000006000201020100010101010001040102010001000100010400010418161703091e0200000000000600000100010200020100010200010405061001000100040100010100000004010001020000010401000100010001040001041816170001000103000001040202010100010301000102000000040100010400010405061024020000000400000100010101010c010200000301000103000104050610140200000004002c020000000000000000000a0003093c010000000400020002020a000e0b1a)
       (.tree 0x100010100010405061003090e0b1a))
      (.tree 0x1000201000102000001040100010200010405061b0101000004010801010300000401080101000202080101000003010801040001302a291e2c020000000000000000000a0001010100010200000104010001000100010300010405061b020001000402000101000202000104010003020001030001041816172e020000000000000000000a000801020000000200000000000b00020001030100010101010001000100010300010405061b02000001040100010101010001010000030100010300010405061b01000201000101010201000100010001020000000401000101010003010001050001040506100e020002001a020202003e01000000000400000009000100020004010801010002020401080101000003020801030001302a291e0100020100010403000004020001020001041816176001040000000200020002020b000100000301000100010001020101000101000203010001040001040506105a0400020004000100020100010001000102010100010102020100010400010405061030010000000000040000000a0013010000000000000200090003090e0b1a))
     (.cut 1 8
      (.cut 4 4
       (.cut 5 4
        (.tree 0x20200000005010501020000000005010501010000000005010701020000000005010a01020002000005010501050001071205062f0201010001010000000401000101000000000501020103000104181617031e020000000000000008000001000102020000000501000102000104050610020101000101000001000501000103000001000501000101000000040200010001000105000104181617340200000004000334010000000000040000000a000202010004010101020100000401050101010000040107010201000004010a0103000003010001050001071205063e010000030100010200010000050100010200010405061b01000001000502000102010100010100000004010201030001041816173c020000000000000000000a00031c020000000000000008001402000000000000000009000001000101000201000102000104050610031c010000000000040000000a000001000102000003010001020001040506100101000301000101000201000101000103010301010102010201040001041816174a020000000000000000000a00000100010201020102010200010405061030020000000400031802000000000000000800090e0b1a)
        (.cut 2 12
         (.cut 0 8
          (.tree 0x10101000100010c01020001040514000100010200000000050100010200000004010001030001040521010000020005010c0101000003010c01010000000005010c01010200000005010c0104000104051442020000000000000000000a00010002000401000101000003010c01010000000401000101010100010400010405142e020000000000000000090000010c0101000003010c0102000104051432020000000000000000000a0001000003010c0100010c01020001040514010002010001010000030100010101020301000103000104052141030000000000020000000a000602010011010000000000000002090003090e0b2e08)
          (.cut 3 14
           (.tree 0x10001020000030100010200010405061001010003010001010002010001000100010300010418161746020000000000000000000a0000010001020002010001020001040506101e0200000004000300010001010101000102000104050610038b030002000000000000000a00090e0b1a)
           (.cut 6 15
            (.tree 0x10001020000030100010200010405061001010003010001000100010200010418161746020000000000000000000a0000010001020002010001020001040506101e0200000004000300010001010101000102000104050610038b030002000000000000000a00090e0b1a)
            (.cut 1 4
             (.cut 0 12
              (.tree 0x101010c01010002010c010200010405140303030003012901000129010101000301290101020003012b0101010003012e0100012b0100012e01070001071205340101010c0101000003010c01020001040514032802000000040030020000000000000000000a0009000100010200020100010201010001030001040521010002010001000100010201010001030001040514200200000000000000000900030917010000000000020000000a000e0b2e08)
              (.tree 0x2000201070101010000040105010101000004010a010300020105010001070105000107121816010100030102010101000301050101000000040107010300020107010100000301090102000300040105010101000004010601070001073d4443300200000004004d010000030202010002010002010001020001041816170302010004000000000000000a000102000301000102000000040100010300000301000102000200040100010400010405061001020200040100010001000101040000040100010200020100010400010405061b18020000000000000000090003020002010001000100010102000301000103000104050610030e0201000a010000000000020000000a0000010001010101000102000104050610038b030002000000000000000a00090e0b1a))
             (.tree 0x10001020000030100010200010405061001010003010001010002010001000100010300010418161746020000000000000000000a0000010001020002010001020001040506101e0200000004000300010001010101000102000104050610038b030002000000000000000a00090e0b1a)))))
         (.tree 0x1000201290102000003012b010300000301290100012b0103020003012e0101000003012901010002012e01070001071205340101010c0101000003010c010200010405140305010000000000020000000a000203030004012901020000000401290102010100040129010101020004012b010201010004012e01010300030129010200000004012e010100000004012b0101000201290109000107120534020003030005012901020000000005012901020001010005012901010001020005012b01020001010005012e0101030003012901020000000005012e01010000000005012b010100020129010900010712053403040000010006010c01010000020005010e010100020000000007050e01030001040514030304000003000601290104030000000000070929010100000001000601290101010000020006012b0101000000010006012e01010200000300060129013326000000000007732e0100012b010800010712053441020500090006010404090003010003010c01010001020005010e0101000000000006020e0103000104051403420400000002000000080004020000000000000008000c020000000000000008000101010c0101000003010c01020001040514032802000000040030020000000000000000000a0009000100010200020100010201010001020202010001040001040521010002010001000100010101010c01030001040514200200000000000000000900030917010000000000020000000a000e0b2e08)))
       (.tree 0x100020100010100000302000100010001030001041816170100020100010100000302000102010000000502000103000104181617010001040005010a0108020100060e0005020801010001000005010a010802010000000402080101010003010801050001302a291ed604000002000000000000000b0002000001000501000101000000040100010200010418161701000000040100010001000101010000000501000103000104050610080201002a0100040000000600380100040000000600030001000102000201000102000104050610030a010000000000020000000a0000010001010101000102000104050610038b030002000000000000000a00090e0b1a))
      (.cut 4 4
       (.cut 5 4
        (.tree 0x200020004010501020000000401050101000000040107010200000004010a01020002010501050001071205062f0201010001010002010001010000000401020103000104181617032c020000000000000008000202010004010101020100000401050101010000040107010201000004010a0103000003010001050001071205063e0100020100010201010001010000000401020103000104181617031e020000000000000008001402000000000000000009000001000101000201000102000104050610031c010000000000040000000a0000010001020000030100010200010405061001010003010001010002010001010102010201030001041816174a020000000000000000000a00000100010201020102010200010405061030020000000400031802000000000000000800090e0b1a)
        (.cut 2 12
         (.cut 0 8
          (.tree 0x10101000100010c010200010405140100020100010200000000050100010200000004010001030001040521010000020005010c01010200000005010c010201000004010c0103000104051442020000000000000000000a00010002000401000101000003010c01010000000401000101010100010400010405142e020000000000000000090000010c0101000003010c0102000104051432020000000000000000000a0001000003010c0100010c01020001040514010002010001010202010001010000030100010101020301000104000104052141030000000000020000000a000602010011010000000000000002090003090e0b2e08)
          (.tree 0x10001020000030100010200010405061001010003010001010002010001000100010300010418161746020000000000000000000a0000010001020002010001020001040506101e0200000004000300010001010101000102000104050610038b030002000000000000000a00090e0b1a))
         (.tree 0x101010c01010002010c0102000104051403020303000401290102000000040129010101020004012b0102010100040129010201010004012e01010300030129010200000004012e010100000004012b0101000201290109000107120534020003030005012901020000000005012901010001020005012b01020001010005012901020001010005012e0101030003012901020000000005012e01010000000005012b010100020129010900010712053403010003010c01010000020005010e01010000000005010e010300010405140304020000000000000008000c020000000000000008000101010c0101000003010c01020001040514032802000000040030020000000000000000000a0009000100010200000301000102010100010200020301000104000104052101000003010001000100010101010c0103000104051420020000000000000000090002000003010001000100010101010c01030001040514010000030100010300000301000101030103010201030002030100010400010405210a0201000e0200000000000600030917010000000000020000000a000e0b2e08)))
       (.tree 0x1010100010200000104010001000100010300010405061b01030000040108010101000004010801010002010c020802030001302a291e2c020000000000000000000a00010101000102000001040100010200010405061b010000000401000101000202000104010003020001030001041816172e020000000000000000000a000801020000000200000000000b000102020100010101010001000100010300010405061b3e010000000004000000090001000201000101000003010001010002030100010300010418161702000003010001000100010201010001020002030100010400010405061036020000000400010002010001000100010102020100010300010405061030010000000000040000000a0013010000000000000200090003090e0b1a)))))
   (.cut 2 8
    (.tree 0x30101000102010201040103010104010100020301080104000104110302010122010303020301220102010403012301030104030122010201012301010100030122010600010712325002000000000000000000000b00090101010001030101000101010104010301010401010202010801050001041103093c02000000000006000d0b2b0100010301000101000003010201020002010301030001070200020104010101010002000401030101000202040102010300010701010100010100000301000103010100010201020100010102000301000102010201040100010203020100010700012544020000000000060068020000000000000700030c0d0b1c0a01010201000101010100010001030100010201030101010105000107030c0d0b1c0a44020000000000020000090010020000000005001308)
    (.cut 3 12
     (.cut 1 8
      (.cut 0 8
       (.tree 0x10001020000000000060100010200000000000007010001020200000001060100010400010405210100000000000007010c010100020000000107010c0102000104051430020000000000000000000a000100000000000601000102000000010501000100010c010300010405142602000000000000000009000301010200010100000000000601000102000126241e0100010000000007010001020100000000000701000102000126241e0200000100010000080200010100000000000601000102000000000001000801000103000126241e010000000000000008010c01020000000000060100010200010405142e020000000000000000000a005402000000000006001d01000000000200000000000b00038402000000000000000000000b000201000104010f010c02000100010200010000010601030101000100000106010f010200000004010c0105000104051402020201040400010100000001000601000101010000010501010103000126241e1e020000000400020202000105020001010000010401010106020200010502000103000126241e0e02000000040003060200000000000000080001000000000501000102000100040100010101020001010002040005020401000204000126241e0102000100050100010001000102000000000501000100010c010400010405140201000200000200020200000b00040000010402000101020000000501000102000126241e010000000401000102010100040102010002020003000001060100010601010004010201000201010000040103010500010405210101000000000007010001020001000005010103000202000126241e010000000401000102010100040102010002020000030000000701000101000003010301060101000401020100020500010405213c02000000000006005a02000000000000000000000b005a01020000000200000000000b0004020100030601030002000400040000000b0002000000000501000102000201000101000003010c01030001040514010000000401000102010000000006010001010002000005010001020300000200060100010400010405210100020000000601000100010001020000020005010001020001000005010c010400010405142602000000000000000009000c02010001000000040100010102000004010001030002000401000103020000040100010400010405210a02010001000003010c01020002010c0102000104051430020000000000000000000a00033b01000000000200000000000b00090301020801010101050100010701000105010101010a010500010703150a45af03000000020006000e0b2e08)
       (.cut 4 4
        (.tree 0x10a0101010104010200020105010100020107010001050100010b010600010703150a0631040102010001000100010200010418161703091e020000000000060000010001020002010001020101030100010300010405061001010000040108010801000404010c0107010002040108010101020801040001302a291e020002010001020000000401000100010001010102010001040001040506103e02000000000006006a02000000000000000000000b000101000301000104020103010001020001030100010001000104000104181617000100010101020100010200000301000103000104050610140200000004002c020000000000000000000a0003093c010000000400020002020a000e0b1a)
        (.tree 0x401020801000201010100010101010501000107010101010a010500010703150a06310001000102000000010501000102000104050610030400000104021201020200010005011a01010100000005011b0102000000040116010200000004011a0102000001040213010101000000050117010200000000050116010101011a01090001073d2a290a6802000000000000000000000b0000010001010000010401030102000104050610031202000000000000000800000100010100010301030102000104050610030c020000000000000008000902010003010a010200000301090102000003010a0101000003010b0101010003010b01050001071205062f000100010101000301030102000104050610032501000002000000000000000b00096401000004000000000009007601000004000000000009000e0b1a)))
      (.cut 0 8
       (.tree 0x10001000105020c010001000102000000010501000100010c010400010405140301010000000006010001010102000102000126241e0301010000010000070109010501000001000007020a01020202010000000000070102010102010001000007020b01090001000005020202010203000100010000070209010200000000050100010100010000000007010b0101010000000006010901010100000000000701030100010a010b0001073f240a0202000001000007010f010c0200010001040306000001000008020f0102010200000000000801030100010c01010102000000000008010f010600010405140100010001000007020001040100010001000008020001010100000000000701010103000126241e10020000000400030e020000000000000008005602000000000006008402000000000000000000000b000201000104010f010c0200010001040301000305020f01020100000105010301010100000105010f010200000004010c010600010405140202020104040001010000010401010106020200010502000103000126241e0e020000000400030602000000000000000800020001000401000101000000000501000100010001010002040005020401000204000126241e0102000100050100010001000102000000000501000100010c010400010405140401000200000200020200000b00040000010402000101020000000501000102000126241e010000000000060100010c060001000006010f030c02020204010000060103010002010001000005010f010c0201000200000006010c0105000104051402000100000006010001020201000005010301000202060100000501030100020300000004010001060101000401020100020200010100000601030106000104052116020002005a01020000000200000000000b0004020100030601030002000400040000000b00020000000401000102000201000101000003010c01030001040514010000000005010001020002010001010201000005010c01030001040514000100010201000000050100010102000004010001030002000401000103020000040100010500010405211a020002000a02010001000003010c01020002010c0102000104051430020000000000000000000a00033b01000000000200000000000b0009030102080100010301010101050100010701000105010101010a010600010703150a45af03000000020006000e0b2e08)
       (.tree 0x30101080100020101010001010101050100010701000105010101010a010600010703150a0631010100030100010300030000050110010100030000050100010400000301140104000103020801010100030110010201000301080104000103021401010000000005011401090001041103330100000400050208010002010000010005010001010001000005010a0101000001000501050101020000040107010100010004010a010600010703150a2a02000003000100010004010001010001000401050102000003010701010000030105010101000004010b01010002010a010600010703150a1a02000003000101000301000100010a0101010003010501000107010001050101010003010a010600010703150a2602000000000500063101000200000501090102010003010a01030001000005010b0102000003010a01030002000005010a0101010003010b01060001071205063e0202000004010901020002010005010a0102000200000501090102000003010a0101000003010b01020001010005010b01060001071205062f0e020002000202010004010a01020200000401090102000003010a0101000003010b010201010004010b01050001071205062f08020002000001000102010100040103010200000000000601000102000001010006010301040001040506100201010000000602080102010100040109010802010001000005010801030001302a291e38020000000000000000000a0003000100010201010004010301020000000000060100010a0202000200060203010002040001040506100100010000000601000102050002000502030100020001000101010100040103010400010418161730020000000000000000000a00036003040202000200020000000b000001000102000000040100010200000000050100010101000301030104000104050610010100000000060100010301020000000601000100010001010200010100060103010400010405061b02000000000006010001010001010005010301020000000401000103000104050610060200020016020000000000000000090003300200000204002501000002000000000000000b00096401000004000000000009007601000004000000000009000e0b1a)))
     (.cut 1 8
      (.cut 4 4
       (.cut 5 12
        (.cut 2 12
         (.cut 0 8
          (.tree 0x1010100010200010301000100010c01030001040514010002020001030100030200010100000301000103000126241e260200000004000101010001010002010c0100010c010300010405142a03020000000400020202020b00010002010001020000000401000102000000000501000102000200000006010001040001040521010100000002000701000101010002000000070100010200000004010001010102020000000701000104000126241e010002010001020000000005010001020000000000000701000102000000040100010400010405211c02000000000006006202000000000000000000000b00010000020005010c01010000000401000101000003010c0102010000000006010c01040001040514010000010000020008010c01010000010200000008010c0101000003010c01030200010000000008010c010400010405140100020100010200000004010001020000000000000701000102000000020100070100010200000002020000080100010500010405211402000000040001000000000200070100010100000200000007010001010000000200000701000103000126241e5202000000000000000000000b00a002000000000000000000000b0042020000000000000000000a00010002000401000101010201000101000003010c010201000000050100010400010405140101000002000601000101010000020206010001010100020000060100010001000104000126241e0100020004010001010000000401000101000003010c010101010001020001000000060100010500010405143002000000000006006802000000000000000000000b002e02000000000000000009000101020004010001010000000401000102000201000103000126241e01020003010c0101010201000100010c010201000004030c010400010405146b05020000000200000000000b0032020000000000000000000a0001000003010c010201000004010c0100010c0103000104051401000003010c010100000004010c01020001000005010c010300010405140101000000050100010001000102000126241e6602000000000000000000000b0039010002000000060000010001020101000101010003010001020001000401000104000104052101000100000006010001010001010000060100010001000103000126241e0001000102010100010101000301000102000000010006010001040001040521380200000000000600010100030100010200000100050100010102020100010300010405211602000000000006007002000000000000000000000b0041030000000000020000000a000602010011010000000000000002090003090e0b2e08)
          (.tree 0x10101000102000001040202010001010101020003010301020002010101020002000401030106000107033a0200000304010a01060201010001040106010101010201010000010401030101000003010701010000030106010103010004010a010700010703356002000000000000000000000b0004000303010501010101050101010108010101010201030002030107010001070100010601010002010901080001070335220200000000000600020102010801000109010101010501010101020100010b0100010601060001070335220200000000000000000900370a13020000030100010101010001000100010100010301000104000104050610030202000301050101020003010401020201030107010302020002010501020002010a010200010301040101000103010501010102010701080001071205062f34020000000000000000000a000001000101000201030101010201020103000104050610031a02000000000000000800093c010000000400020002020a000e0b1a))
         (.cut 0 8
          (.tree 0x10001010101000102000126241e010002010c010201010c0100010c010300010405140001000102020201000104020201000102000201000104000104052127010000000000020000000a003201020000000200000000000b0003090e0b2e08)
          (.tree 0x10002010501010202020501020002010501010002010a01000107010500010703150a06410001010101000001040101010100000301010103000001000106020201000103010100000302020102000000000000070101010200000000000107010201040000000001000702020109000107033a030000030402050101000000020000070109010103000000000107010a010101010501030000000001060107010100000301070101000003010601010001000005010901010200000001060106010900010703351e0200000000000000000900030200020000060101010100000200000601010101000103020201050000020000060101010100000100000601030102000000010501020101000001000006010201010102010101010200000000060101010200000100050103010a000107033a08020100030000030402050101000200000501090100010501010000000105010a0101010107010101010a0101000003010901010102010501000106010900010703351a020000000000000000090001010101010100000301010102000001010501010101000001040103010100000104010201020000000401030102000000040102010200000000050101010001010109000107033a010100000401050102010105010100020000050109010101010901010100000105010a0101000000000501090101010107010100000301090101000000040106010900010703352002000000000000000009002e020000000400370a1303000103010501020001000105010501020000000005010501020000000005010a01010003000005010701050001071205062f01000100000501020101000103020001010004000105010201030001041816170326020000000000000008000300000104010501020100010001060105010200000000000601050102000001000006010a0101000300000006010701050001071205062f010002000001060102010100000000050100010101030000000601020103000104181617031e020000000000000008000101000000050102010100000104020001030000010401020107000001040112010202040001041816170338020000000400120200000000000600092202000000000406004002000000000406000001000101000001040100010200000000050100010201010001050100010400010405061b010100000005010801000108010101010801030001302a291e6202000000000000000000000b000001000102000003010001020000020005010001010102010001020100000105010001050001040506100100000100050108010101010801020001302a291e5002000000000000000000000b005802000000000006000200000100000601000101000000000501000105000001000106010001010100000101060100010400010405061b020001010401000101000000040100010102000000000601000103000104050610160201000102000000050100010001000101050000010501000101000101040100010400010405061b16020000000000000000090000010001020000000000060100010100000001050100010300010405061b0101000000000601080100010801020000000105010801030001302a291e6c02000000000000000000000b000001000102000001020006010001010102010001020000000101060100010400010405061b010000000100060108010100020108010101010801030001302a291e6002000000000000000000000b005802000000000006000c0201001a02000000000000000009000101020001010000030100010500020301000103000203010001040001041816170200020100010001000101010201000102000003010001040001040506100d010000000000020000000a004e020000000000060003090d030000000200020002020a000e0b1a)))
        (.tree 0x10a0102000201050101010104010100020107010001050100010b010600010703150a06310200020004010a010200020104010401060202010501020000000401050101000100040107010200020105010100020004010b01070001071205062f02010201000101000401040103010100010004010201030001041816170320020000000000000008000201020100010104010301030101010003010201030001041816170310020000000000000008000922020000000000060000010001020000010401000104000203010001030001040506100103000104010801010102080105000203010801030001302a291e6c02000000000000000000000b000200000301000100010001010102010001030001040506104e02000000000006000100010004010001040002010401000102000001040100010101010001040001041816170001000103010103010001010000010401000103000104050610220200000004000001000101010201000101000103010001030001040506101e02000000040040020000000000000000000a0003093c010000000400020002020a000e0b1a))
       (.cut 0 8
        (.tree 0x10001010101000102000126241e000100010201010c0100010c010300010405143201020000000200000000000b0003090e0b2e08)
        (.cut 1 4
         (.cut 2 12
          (.cut 5 12
           (.tree 0x100000004010801010002010801020001302a291e0302000003010a0102020003010a010202000004010a010201010004010b010200020004010a0101000003010b010200000004010a01070001071205062f2002000000040001000201080101000003010901020001302a291e030c0200000000000000080000010001020002010001020000030100010300010405061b01000003010001020002010001000100010300010418161742020000000000000000000a00031d01000000000200000000000b000901010100010001000101000103010001030001040506100302000103010001010000030100010101010001030001041816170334020000000000000000000a000001000101000201030101010201020103000104050610031a02000000000000000800093c010000000400020002020a000e0b1a)
           (.tree 0x10101040101010100010102020108010301010401040001041103010104030122010201012201030302030122010102040301230101030403012201020101230101010003012201070001071232010202010801030101040101000203010801000108010400010411034a02000000000006006202000000000000000000000b00090d0b2b0101010001010101010100010301020101020104000107030c0d0b1c0a10020000000005001308))
          (.tree 0x20002010c0102010100010001000100010c0104000104051403090401020108010200020105010100020107010001050100010b01020002010a010600010703150a455301000000020006000201000301020102000003010a010102000301030101000201020103000201020101000003010301060001073f240a0100020100010100000301010102000126241e0318020000000000000008000001000102000201000100010c01020002010c01040001040514030b01000000000200000000000b00092b01000200000006000e0b2e08))
         (.tree 0x3030200000006011001010300000000060100010200000000050108010300000000050110010102000000000601140105000104110333010000010401050102000203030501020000000001060104010100000200000601050101020001000006010701010000000005010b0101000002000006010a010700010703150a0c02010001000100020006010c01030000000000060100010200000000000601080103000000000006011001020000000000060114010500010411033301010000010501050103000200020503050100010a0101000100020006010401010000030107010001050101000002000006010a010700010703150a4a0200000002050036020000000005000631000100010200000000050100010200000004010001020200000005010001040001040506100302020001000106010a0102000000000006010a010201000000000601080101010000000006010b0102020002000006010a0101000000000006010b01020000000005010a0101000200000006010b010200000004010a01090001071205062f0200010001050208010001080101010100000501080101000200000006010901040001302a291e0322020000000000000008006c02000000000000000000000b00092f010000000000020000000a00020000000401050101000000040107010200000004010a010300010703150a0631020000020001060300010300000100000601000102000301000006020001000100010400010418161700010001020101000005010001020000000401000102000000000006010001040001040506102e0200000004000001000101010000040100010200000004010001020000000005010001040001040506102a02000000040003090e010000000200000000000a0090020000000200000000000a000201020100010200020100010001000103000104181617030926020000000000060001010100010001000102010100010300010405061003093c010000000400020002020a000e0b1a))))
      (.cut 4 4
       (.cut 0 8
        (.cut 1 12
         (.tree 0x10101040100010a010200020105010100020107010001050100010b010600010703150a063102000201040101010200020004010a0106020201050102000000040105010200000004010a0101000100040107010200020105010100020004010b01080001071205062f0201020100010202010301000101000401040103010100010004010201040001041816170320020000000000000008000200020110010201020100010104010301030101010003010201040001041816170310020000000000000008000922020000000000060001010100010001000101010201000103000104050610010000030100010101000301000104020103010001020001030100010101010001050001041816170001000101010201000102000003010001030001040506101e02000000040040020000000000000000000a0003093c010000000400020002020a000e0b1a)
         (.cut 2 12
          (.tree 0x3010100010301010401010202010801030001041103020101220101010403012201030302030122010102040301230102010123010102020122010101000301220107000107123203010100010301010401010002030108010300010411034a02000000000006006202000000000000000000000b00090d0b2b01010100010001020101010101010001030104000107030c0d0b1c0a10020000000005001308)
          (.tree 0x10001010101000102000126241e010002010c010201010c0100010c0103000104051402000003010001020202010001030202010c01020002010001040001040514010000030100010302020301000101040203010001030200030100010400010405210402010027010000000000020000000a003201020000000200000000000b0003090e0b2e08)))
        (.cut 1 12
         (.tree 0x200010001050108010100040200050109010300010301020103000003010b0102010001040102010200000301090101000400000501020101020001000501060108000107033504010001040202010101010001010100000105010001010005000105020201010002000005010201050401000105020201030000030101010100000301030102020102000501010102000100040102010a000107033a060200020002010001040108010202000301090101000103010201020000030108010001020102000003010b01060001070335160200000000000000000900370a1301010101010200010301040100010a01020002010501010100030107010100000301050100010b0101020003010a010800010703150a063118020100020102010001040102010001000100010300010418161703091e02000000000006000200020100010101010001000100010101020100010400010405061002010201000101000201000101010100010300010418161732020000000000000000000a0003093c010000000400020002020a000e0b1a)
         (.cut 2 12
          (.tree 0x301010001030101040101020201080103000104110302010122010101040301220103030203012201010204030123010103040301220102010123010102020122010101000301220108000107123203010100010301010401010002030108010300010411034a02000000000006006202000000000000000000000b00090d0b2b01010100010001020101010101010001030104000107030c0d0b1c0a10020000000005001308)
          (.tree 0x20102011001010002010f01010102011101000113010001050101010116010600010703150a4600010001020000030100010200020100010202000301000104000104051403000102010303000004010201010200000401030101010000040102010303020004010201000103010102020004010301020002010601080001073f240a0200010302000101000000040100010102000301000103000126241e036602000000000006008202000000000000000000000b000933010000000000020000000a0000010001020000010401000101000003010c0103000104051401000100040100010101020001010201000401000103000126241e6802000000000000000000000b000309020200030105010200000104010201010102000401040101010003010601020101000401060101000201060102000003010501020002000401050102000001040103010200010004010701020000010401070102000100040106010c000107032c0201020004010c0100010a0101020003010c0101020003011101010002011301010000030111010200020116010700010703152002000000000000000009000a464c020000000000000000000a0002020000040105010001110101000003010701010100000401110101010000040116010200000004010b01000116010700010703150a4600010001020002010001020002010c010100000004010c010400010405140309180200000004000200020100010001000101010003010c010100000004010c010400010405140309020300000005012901020100000005010401010201000005012701020100000005012e0104020000040128010202000004010a01010102000005012f010700010712053400010001010202000005010301010001000005010e010c02030001040514032e020000000000000008000934020000000000000000000a0013010000000200000000000a003e0200000000000600c402000004000000000009000e0b2e08))))
       (.tree 0x100010200000301000100010c0102000003010c0104000104051403020201030106010101000301070102020103010a0102000201060102000003010601020002010a0101010003010b010100000301020102000003010a010100020103010a0001073f240a7a02000000000000000000000b00000100010200000301000102000003010c0100010c010400010405140001000102000000000501000100010c01020000000005010c0104000104051401010000000501000101000201010102000126241e7602000000000000000000000b00000100010200010004010f0102020001000501030100010c0104000104051402000103020001020002000105020001010001000401010103000126241e240200000004005c02000000000006007c02000000000000000000000b0003220200000000000000080009000100010200010301000100010c010300010405140101000004010001010102000102000126241e0001000102000000040100010200000004010c0100010c010400010405144202000000000006005c02000000000000000000000b00030902000201000100010001020002010c0100010c0104000104051403093e0200000000000600c402000004000000000009000e0b2e08))))))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- `ϑ ≤ 15/4`: `s` in column `M - 4`, on the side of `t`; that link at least `4/16`, and the one of gap `M - 3` on the side of `t` at most `4/16`; 12 boxes, 38 leaves. -/
theorem fanAboveInsideWeights_zero_b : FanAboveInsideWeightsDone fanAboveInsideCornerBox (fanAboveBothOut 4 false 0) [(0, 16), (0, 16), (0, 4), (0, 16), (0, 8), (0, 16), (14, 16), (4, 16)] := .plan fanAboveInsideWeightsShort (.cut 3 8
  (.cut 5 8
   (.cut 7 8
    (.cut 3 4
     (.cut 1 8
      (.cut 4 4
       (.cut 5 4
        (.tree 0x200000301000101010100010200020100010300010405210201000004010c0101000003010c0101020003010c01030001040514010000000401000101010100010100020004010001030001040521120201002c020000000000020000000a00020001000401000101000201000101000003010001030001040514010101000101020000040100010100000004010001030001040521120201000200030302000100010c01000100010300010405142402000000000000000009002a020000000000000000090003090e0b2e0103020100010001000102000125030c0d0b1c0100020100010001030102000107030c0d0b1c3d02000100010006000009000a130e040002030008)
        (.tree 0x30002010001020002010801020001041103090d0b2b0100020100010001030102000107030c0d0b1c0a1202000000000500130101020001020101030102000107030c0d0b1c0a130e040002030008))
       (.tree 0x100010100010405061003090e0b1a))
      (.tree 0x10002010001030002010001020002010801030001041103090d0b2b0100020100010001030102000107030c0d0b1c0a1202000000000500130101020100010300020100010201010801030001041103090d0b2b010102010001010101030102000107030c0d0b1c0a1002000000000500130e040002030008))
     (.tree 0x1000201000101000201040103000201000100010801040001041103090d0b2b0100020100010001030102000107030c0d0b1c0a1202000000000500130102020100010300020100010302020104010201010801040001041103090d0b2b010102010001010101030102000107030c0d0b1c0a1002000000000500130e040002030008))
    (.tree 0x30002010001010002010001010002010401020002010801040001041103090d0b2b0100020100010001030102000107030c0d0b1c0a120200000000050013030002010001010202010001020002010801030202010401040001041103090d0b2b010202010001010101030102000107030c0d0b1c0a1002000000000500130e040002030008))
   (.cut 7 8
    (.cut 3 4
     (.cut 1 8
      (.cut 4 4
       (.tree 0x10001000103010001020103000107030c0d0b1c0a1308)
       (.tree 0x20101000100010301010101020103000107032c0a06410201010001000100010200010405061003094202000000000006000e0b1a))
      (.tree 0x1010100010001030102000107010002020001000100010001030100010201040001070100000301000101010003010301010100030102010300010700010001020000030100010202010301000101000201000104000125120200020053030000020000000000090090020002000000000700030c0d0b1c0a1308))
     (.tree 0x10101000103010104010201010801030001041103090d0b2b010101000101010101010001030103000107030c0d0b1c0a22020000000005001308))
    (.tree 0x10001000103010001020103000107030c0d0b1c0a1308)))
  (.tree 0x301010001020102010401010002030108010301010401040001041103020101220103030203012201020104030123010201012301010100030122010500010712326002000000000000000000000b00090301010001010101000102010108010102020108010301010401050001041103095802000000000006000d0b2b0101010001000102010001030103000107030c0d0b1c0a10020000000005001308)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- `ϑ ≤ 15/4`: `s` in column `M - 4`, on the other side; the other link of gap `M - 1` at most `4/16`; 65 boxes, 473 leaves. -/
theorem fanAboveInsideWeights_one_a : FanAboveInsideWeightsDone fanAboveInsideCornerBox (fanAboveBothOut 4 false 1) [(0, 16), (0, 16), (0, 16), (0, 16), (0, 8), (0, 16), (14, 16), (0, 4)] := .plan fanAboveInsideWeightsShort (.cut 3 8
  (.cut 5 8
   (.cut 2 8
    (.cut 3 4
     (.cut 1 8
      (.tree 0x10001010001040506080f03090e0b)
      (.cut 4 4
       (.tree 0x10202030100010100020301050101010103010201010a0104000107031501020201000101020002040100010200020301010101010102010200000204010101020000000401030106000107032c020002020401000101000203010001020102010701020101050101000203010a01050001070315280200000000000000000900020201000a06082202000003010001020100030100010201000301010101000201000102030003010101020300030102010201000301020101030003010301080001073b050608190200000004010001020000000401050102020000040100010200000004010a010100000004010301050001071205060819010002000401010100010001020001040506080f030201020000000000000009002a0200000000000000080009180200020002000003010001010001030103010200000301050102000003010a0102010100010500010712050608190100010301010100010001020001040506080f03040102000000000000000900020200030105010201000301040102020201050102000003010a01010001030103010500010712050608190200010004010401020200020401000102000000040105010200000004010a010100000104010301050001071205060819000100010100000104010101020001040506080f0306010200000000000000090020020000000000000008002e020000000000000000000a00092602000000000006000e0b)
       (.tree 0x10001010001040506080f03090e0b)))
     (.cut 1 8
      (.tree 0x10001010001040506080f03090e0b)
      (.cut 4 4
       (.cut 5 4
        (.tree 0x20202010001020002010001010002010301020002010501020002010a010001000106000107120506081900010001010002010101020001040506080f031202000000000000000800010101000100010001020001040506080f03100100000000000004000900090e0b)
        (.cut 2 4
         (.cut 0 8
          (.tree 0x201020100010102000301000102000201010101000201020102020003010101020000030103010201000301020107000107032c02020203010001020002010001020002010501010002010701020002010a010500010703152202000000000000000009000a06082200010001020000000005010001020001040506080f0302020200000501000102000003010001010100030103010200000301050102000003010a010200020100010600010712050608191c020000000000000000090000010001020000000005010001020001040506080f030200020002050100010200000301000101000101000501030102000002000501000102020000040105010202000004010a010600010712050608191c0200000000000000000900180200020000010001020000000005010001020001040506080f030202000002050100010200000004010001010001000401030102000000040105010200020100010200000004010a01060001071205060819260200000000000000000900020000000005010001010000010005010301020000000005010501020002010001020000000005010a0105000107120506081900010001010000010005010101020001040506080f030301020000000000000009001a020000000000000008001c0200000000000000080009200200000000000600020101000100010001020001040506080f030916020002000e0b)
          (.cut 3 6
           (.tree 0x202020100010101010701000105010201010a010400010703150a06082202000201000100010001020001040506080f0309180200020002000003010001010001030103010200000301050102000003010a0102010100010500010712050608190100010301010100010001020001040506080f030401020000000000000009000202000301050101000103010301020101000100010a0104000107120506081902000000040100010100000104010301020000000401050102010100010200000004010a01050001071205060819000100010100000104010101020001040506080f0306010200000000000000090020020000000000000008002e020000000000000000000a00092602000000000006000e0b)
           (.cut 6 15
            (.tree 0x10001010001040506080f03090e0b)
            (.cut 1 12
             (.tree 0x10001010001040506080f03090e0b)
             (.tree 0x1010100010301010001030101040100010801040001041103090d1f02010201000103000201000103000201040100010801040001041103090d1f03000003020001010000030100010100000301040101000003010801040001041103090d1f010000030200010001030103000201010103000107030c0d200a260400020000050010020000000005001c02000200000500130828)))))
         (.tree 0x10202030100010100020301050101010107010201010a01040001070315010202010001010200020401000102000203010101010101020102000002040101010200000004010301020200010401020107000107032c02000202040100010100020301000102010105010100010301070101000203010a01050001070315280200000000000000000900020201000a06082202000201000100010001020001040506080f0309180200020002000003010001010001030103010200000301050102000003010a0102010100010500010712050608190100010301010100010001020001040506080f03040102000000000000000900020200030105010101010301070102000003010a010202020105010400010712050608190200010004010401010001010401070102000000040105010202020105010200000004010a01050001071205060819000100010100010104010201020001040506080f0306010200000000000000090020020000000000000008002e020000000000000000000a00092602000000000006000e0b)))
       (.tree 0x10001010001040506080f03090e0b))))
    (.tree 0x1010108010101010b0101010109010201010a01040001071205060819000100010101020301020001040506080f031001000004000000000000000b00090e0b))
   (.cut 2 8
    (.cut 3 4
     (.cut 1 8
      (.tree 0x3000201000103000201040102000201080103000104110347010202010001000102010102020101010001030102010201020105000107032c0a3002000000000500060822020101000100010001020001040506080f03093802000000000006000e0b)
      (.cut 4 4
       (.tree 0x20002010001020002010501010002010301020002010a010400010703150a0608220001000102000201000102000003010001030001040506080f0309020002030100010201010501010101030100010b010201010a010500010703150a060822180200000000000000000900460200000000000600020000030100010200000301050102000003010a01010003030103010201010001030101080106000107120506081900010001010001030101010201010001030001040506080f03040102000000000000000900020200030105010201000301040102020201050102000003010a010100010301030101000203010b01060001071205060819020001000401040102020201050102000000040105010200000004010a0101000001040103010100000204010b010201010a010700010712050608190001000101000001040101010100000204010301030001040506080f03340200000000000200080020020000000000000008002e020000000000000000000a00092602000000000006000e0b)
       (.tree 0x102020100010300020100010200020108010200020114010400010411033302000102040100010102020105010001040101000003010b01010202010a01050001070102020100010302000004010001030001020401010103000201040102010100000004010101030200000401020103000000040102010100020104010201080001251602000200010003030103010102020105010100010301030100010b01010202010a0105000107d80200000000000000000000000c0003150a3002000000000500060822020101000100010001020001040506080f03093802000000000006000e0b)))
     (.cut 1 8
      (.tree 0x3000201000102000100040100010300020104010200000004010401040001043601020203040108010100040104010801020200030108010200020114010400010411a402000000000000000000000b00033301020201000103030003010001010300030104010302000301080104000104110347060200020001020201000101020201010100010101000103010001020102010201020106000107032c0a3002000000000500060822020101000100010001020001040506080f03093802000000000006000e0b)
      (.cut 4 4
       (.cut 5 12
        (.cut 2 4
         (.tree 0x100020100010103000301000102000201080102000300040104010200000004010801050001041103090d1f020000010402000101010200010001030103000107030c0d200a2602000000000000000009000101000004010001050000010401000102000000040108010300000004010401040001041103090d1f0100000100000601000106010000000006020001030000000000060104010200000000000601080102010002000006010801050001041103090d1f0100000100000601000101010101010200000301030103000107030c0d200a0e020000000005000102000000050200010200000301030102000107030c0d200a58020000000000040202090010020000000005000e02000003000100020100010001030102000107030c0d200a0c02000000000500030002010001020002010801030002010401030001041103090d1f05000303020001020001030100010100010301080101000103010401040001041103090d1f010100030100010200000301030102000107030c0d200a08020000030012020000000005001703000200000500130828)
         (.tree 0x20002010001020002010501010002010701020002010a010400010703150a0608220001000102000201000102000003010001030001040506080f030902000203010001020101050101010107010201010a010400010703150a06082218020000000000000000090046020000000000060002000003010001010001030103010200000301050102000003010a0102010100010101010301070106000107120506081900010001010001030101010201010001030001040506080f03040102000000000000000900020200030105010101010301070102000003010a010202020105010400010712050608190200010004010401010001010401070102000000040105010202020105010200000004010a010500010712050608190100010104010201010000020401030102000003010001030001040506080f03340200000000000200080020020000000000000008002e020000000000000000000a00092602000000000006000e0b))
        (.tree 0x1000202220101010003012201020100030123010301000301220101000201230105000107123200010001010002010001010002010401010100030108010400010411030301000000000200000000000b00090d1f010002020001000103010001020103000107030c0d200a700200000006000200000900010102010001010202020801020402010401030001041103090d1f010002020001010101000102010103010001020104000107030c0d200a5402000000000004000009001f03000200000500130828))
       (.tree 0x201010001020101050101010107010001050100010b010201010a010600010703150a060822020002010001040202010501010002010701020202010b01020002010a010500010703150a06082202000201000100010001020001040506080f03094a02000000000006005602000000020006000e0b))))
    (.tree 0x100020301040100010a010201010501020101000100010001020102010701020202010a010700010703150a060100000204010c0103020000040100010200000004010801030200000401100102020000040114010500010411033301000002040101010101010002050101010101000204010001010001030102010001030102000200000501030102000100000501020107000107032c00010a01010101000205010401020001030107010102000204010501020000030105010102000204010a010600010703153c020000000000000000000a000a3402000000000500062b01000000000200000009000202020100010201010501010101070100010b010201010a010500010703150a0614020000000000000000090008220100030004010801020002010001010004020401050101010003010701020002010a010500010703010201000103000201020103010201010102010201020102010103010001020303030101010503020101010403020102010202030301020102030201020102000201040102010b0001251a020100010300030103010105020301070101010003010701020202010b01020002010a0105000107ca0200000000000000000000000c0003150a0608220200000204010001020101000100010001030001040506080f0302000203010a01020200000401090101000003010b0102000003010a0101000203010b010500010712050608190e020002000001000101000203010301020001040506080f032901000002000000000000000b00094a02000000000006005602000000020006000e0b)))
  (.cut 5 8
   (.cut 2 8
    (.cut 3 12
     (.cut 1 8
      (.cut 4 4
       (.tree 0x1000102000003010001020001040506080f03020002030105010100010301070102010105010201010a0102000003010501010101070106000107120506081934020000000000000000000a000001000102000003010001020001040506080f0302000203010501010001030107010201010501020000030105010201010a0101010107010600010712050608192e020000000000000000000a00a602020000000000000000000b00010101020100010001020001040506080f036202000000040000000800090e0b)
       (.tree 0x10001010001040506080f03090e0b))
      (.cut 4 4
       (.cut 5 4
        (.cut 2 4
         (.cut 0 8
          (.cut 3 10
           (.tree 0x201010001010101030102010105010201010a0100010001050001071205060819000100010101010101020001040506080f03010102000000000000000900090e0b)
           (.cut 6 15
            (.tree 0x10001010001040506080f03090e0b)
            (.tree 0x102020100010100020100010100020102010001030100010d0105000107030c1d0a0100000004010001020100010401000102010000040100010300000004010401020002010001050001043603092d01000000040100010100000204010001020000030103010100000004010d0104000107030c1d0a16020000000005000100020301000101010102010001000101000201030100010d0105000107030c1d0a2202000200000500030102000000050013082702000201000102000201010101000201030102000201020100010001020202010101020202010201070001073b05060819020101000101000201020100010001030001040506080f032802000000000000000800090e1301000000000000020009000b)))
          (.tree 0x2000003010001020100030100010200000301010101000003010301020000030102010202000301010102020003010201070001073b050608190001000102000201000101000003010201030001040506080f032e020000000000000008000201020100010101010001000103010101010501000100010101010a0100010701070001071205060819200200000000000000000900030201030100010100020100010001030101000201050100010001010002010a010001070107000107120506081900010001030001030201010101020201030001040506080f031202000200000100010100020201010101020201030001040506080f030601040000000000000009003804000000000002000800090e0b))
         (.tree 0x201000304010c01020101000103000203010e010102000301000102000201030105000107030c1d030101010101000002040100010300020004010001010002000401030104000107030c230a020002000201010001020002030100010101010201010101030102000201000105000107030c231a020100020402010d0102010100010201010d0101010102010001030105000107030c1d60020000000000000000000a000a130827020002010001020101000100010001030001040506080f03090e02020003010001010001030103010200000301050102000003010a01020101000105000107120506081902020000020006010001020000000005010001010000000105010301020000000005010501020000000005010a010201010001010000000005010701070001071205060819000100010200000000000601000101000203010201030001040506080f0312020002000100000101050101010100000001050101010200000004010001010000000005010201040001040506080f0312020000000000000008000100000104010101000100010100000204010201030001040506080f0308020000000000000008001a02000000000000000800090e140200000000000000000900280200000004000b))
        (.cut 2 4
         (.cut 0 8
          (.cut 3 10
           (.tree 0x2010201000102000201010101020003010001020002000401010101010201020102020003010101020000030103010201000301020108000107032c01000202040100010200020105010100020103010001000102020003010a0105000107031508020000030002020203010001020002010001020002010501010002010701020002010a010500010703152202000000000000000009000a06082200010001020000000005010001020001040506080f0302020200000501000102000003010001010100030103010200000301050102000003010a010200020100010600010712050608191c020000000000000000090000010001020000000005010001020001040506080f030200020002050100010200000301000101000101000501030102000002000501000102020000040105010202000004010a010600010712050608191c0200000000000000000900180200020000010001020000000005010001020001040506080f030202000002050100010200000004010001010001000401030102000000040105010200020100010200000004010a01060001071205060819260200000000000000000900020000000005010001010000010005010301020000000005010501020002010001020000000005010a0102000201050106000107120506081900010001010000010005010101020001040506080f030301020000000000000009001a020000000000000008001c0200000000000000080009200200000000000600020101000100010001020001040506080f030916020002000e0b)
           (.cut 6 15
            (.tree 0x10001010001040506080f03090e0b)
            (.tree 0x301010001030101040100010801030001041103090d1f020102010001010002010001010002010401010002010801040001041103090d1f03000003020001010000030100010100000301040101000003010801040001041103090d1f010000030200010001030102000107030c0d200a280400020000050026040000000205001202000000000500130828)))
          (.cut 3 10
           (.cut 1 12
            (.tree 0x10001010001040506080f03090e0b)
            (.tree 0x1010100010301010001030101040100010801040001041103090d1f02010201000103000201000103000201040100010801040001041103090d1f03000003020001010000030100010100000301040101000003010801040001041103090d1f010000030200010001030103000201010103000107030c0d200a260400020000050010020000000005001c02000200000500130828))
           (.tree 0x1010100010301010001030101040100010801040001041103090d1f02000103010001030000030100010300000301040100010801040001041103090d1f00010001010000000401000103040101040104010202000204010801040001041103090d1f0100000004030001000103010300000301010103000107030c0d200a6602000000060002000009000e02000000000500000100010300000004020001010000000401040101000000040108010100010004010401050001041103090d1f010000000402000103050000040101010101000301030103000107030c0d200a2204000200000500010000030100010100000301010101000201030103000107030c0d200a18020002000005005d020500000001000302020a001c02000200000500130828)))
         (.tree 0x20302010c01020101000101010102010201010d0100010f0105000107030c1d01020201000103010201010103010201030103000107030c230a020002000a130827020101000100010001020002010001030001040506080f03090e030000030100010102000301000104010003010c0100010c0102000103010c010500010405140309480102000301000101000003010d0100010f0103000107030c1d0a131202000003000827140200000000000000000900280200000004000b)))
       (.tree 0x10001010001040506080f03090e0b)))
     (.cut 1 8
      (.cut 4 4
       (.cut 5 4
        (.cut 2 4
         (.tree 0x20101000101010101010101010201000103010001010105000107030c230a1308270102000004010001010100000401040103000000040100010200000104010801030000010401040105000104110309380100010200000601000101020000040100010100000104010101010100000401010102010000040102010100000301030106000107030c230a0100020000050100010101000100000601040101030000000006010001010200000001060108010103000000010601040105000104110309380802000200010000020000060100010100020000050100010100000001050101010100010000050101010200010000050102010100000301030106000107030c230a010000020000060100010100000100000601040103000000000006010001020000000001060108010300000000010601040105000104110309381101000002000500160200000000050018020000000005001308270001000102000003010001020001040506080f03090e1e02000000040000010001020002010001020001040506080f03090e1a0200000004002e0200000004000b)
         (.tree 0x301010101020101000101010101010101010201000103010001010106000107030c230a130827000100010201010001020001040506080f03090e280200000004000b))
        (.tree 0x2010100010101010101000103010001020104000107030c230a1308270100020000050100010301000000050100010100010000050104010300000001050104010200010000050108010500010411030938010002000005010001010000030102010100010000050101010100000301030103000000010501010105000107030c230a1602000000000500010200000401000101010101010100000301010100010001020100000401030105000107030c230a1402000003001308270001000102000003010001020001040506080f03090e1e02000000040000010001020002010001020001040506080f03090e1a0200000004002e0200000004000b))
       (.tree 0x1030003010c01030000030100010200000301080103000003011001040001041103092d0201030004010c0101020003010d0102010003010201020002010f0104000107030c1d010300030101010101020004010001010100000401010103010100040101010300010004010301010200000401020106000107030c230a020002000a240200000000050001000303010c0103000003010001020100030108010300000301100100011401050001041103092d0100020301000101010003010101010001030101010200010301020101010103010201000301020106000107030c230a240200000000050030020000000400130827000100010201010001020001040506080f03090e2e0200000004000b))
      (.cut 4 4
       (.cut 5 4
        (.cut 2 4
         (.tree 0x200000304010c0102010100010201010d010201020102010001030105000107030c1d0100000204010001030000010401010103000201040102010100000004010301010000000401010105000107030c230c02000200010002030100010300010301010103020103010201010000030103010100000301010105000107030c2308020002000a01010203010001010001030102010001030100010d0104000107030c1d020102030100010001010102010201010101010102010201020103010200000301010106000107030c230e0201000a060200000300130827010000000401000103010100040100010301000004010001010000000401040102000001040108010300000104010401060001041103093801000200040100010100000004010d010100000301000100010f0104000107030c1d0a16020000000005000101020004010001010001000401020100010001010101030100010d0105000107030c1d0a01030001000501000101030000000501000102010000040100010300000004010401040001043603092d01000300010006010001010003000000060100010102000000050100010300000004010401040001043603092d0100000002000601000101000201020100010001010000000401030100010d0105000107030c1d0a0802000003000a02000003000b010200000005000e02000003001308270200020100010200000204010001000100010200020204010001040001040506080f030200000301000102010003010001020203030101010102000104010101010100010401030101020001040102010200030301020101000002040100010102020104010101010202010401020102020303010201010203030103010c0001073b050608190c020002000001000102000201000101000203010201030001040506080f032402000000000000000800090e1301000000000000020009002e0200000004000b)
         (.tree 0x10302010101020001030101010100000204010001010101010102000001040101010200000104010201020000000401030107000107030c230201020204010001020101000101000203010d01010001030102010001030105000107030c1d2e020000000000000000090002000000000306010c010201010d010100020301000101000000010501020101000100000501030105000107030c1d010000030401010101000000000106010101010100020002060100010100000000010601020103020000000106010101010000000001060103010102000200000601010107000107030c231802000200020200000205010001010002030100010201010d0101010102010100000301030105000107030c1d28020000000000000000090001030201010101000001040101010102000204010001030000010401010103000001040102010300000104010301010200000401010107000107030c230e0200020002020100030101010101020201000103010201010103010201020103010201030101000201010106000107030c230a020002000a130827020002010001020101000100010001030001040506080f03090e0300020004010001020000010401080100011001030001041103092d010202000401000101020000040100010200020100010102000004010d0102000003010f0105000107030c1d0a12020000000005000300020004010001020100000401080100011001030001041103092d030000020005010001030000000005010001030000000005011001020001000005010801040001041103092d010000020005010001010000000005010001010000000005010d0100010f0104000107030c1d0a100200000000050012020000000005000e020000000400130827140200000000000000000900280200000004000b))
        (.cut 2 4
         (.tree 0x301010001030101040100010801030001041103090d1f010002000005010001010002010005010001010000010005010001030001000005010401020000000005010801030000000005010401060001041103090d390100000000050100010001030103000000000501010103000107030c0d200a0a0200000000050001020000040100010100000004010001010002010301030000000401010104000107030c0d490a08020000000005000100000000050100010204050301040102010201000101000101000501000103000000000501040102020201080102000103010401070001041103090d1f01000000000501000105000002000501010104000002000501030103000107030c0d200a080200000000050001000000040100010500020004010101040002000401030103000107030c0d200a06020000000005001b01000000000000000209000100000301000103000003010401030000030100010702000301040102000003010801050001041103090d1f03000000040204010300000004020001010000000401000103000200040104010100000004010801050001041103090d1f01000000040200010001030101000201010103000107030c0d200a2a040002000005001e0200020000050026040000000205001202000000000500130828)
         (.tree 0x20302010c0101010102010201010d010001000100010f0105000107030c1d01020201000103010201010101000201010103010201030101000201020105000107030c230a020002000a130827020101000100010001020002010001030001040506080f03090e02000201000100010d010001000100010f0104000107030c1d0a130827140200000000000000000900280200000004000b)))
       (.tree 0x1030003010c01030000030100010200000301080103000003011001040001041103092d0201030004010c010102000301000101020003010d0102010003010201020002010f0105000107030c1d0101020004010001010100000401010103010100040101010300010004010301010200000401020105000107030c230a020002000a240200000000050001000303010c0103000003010001020100030108010300000301100100011401050001041103092d020101000305010c01010002030100010101000204010d0101020001040102010100000204010f0102000003010e0106000107030c1d0100030301010101000100020501000101000101000501010101000100010501010103000100010501010103000200010501020103000000010501030101000201000501020108000107030c230e02000200020001000305010c01010100020401000101000203010d01020001030102010201010f0105000107030c1d0100010100050101010100030301010101020100020501000101020100010501010103000100010501010103000200010501020103000000010501030101020201000501020108000107030c230e02000200040201000a240200000000050030020000000400130827000100010201010001020001040506080f03090e2e0200000004000b))))
    (.cut 3 12
     (.cut 1 8
      (.cut 4 4
       (.tree 0x101000004010401010101040101000000040108010300010411033c281601010201040201010100000204030101010000030102010001030104000107034028370a2801000001060102000009001300010001020000030202010002020001040506080f030933030000000200000000000a0000010001010002010001020001040506080f030910010000000000040000000a00020002000401050101000001000501040101010201070102010201050102000000000501050100010a0106000107120506081900010001020400000105020201020001040506080f031c0200000000000000080002000201050101010201070102010201050102020000000501050100010a0105000107120506081900010001020000000105020201020001040506080f03240200000000000000080002020002000200010302020102000003010001020001040506080f030c0200000000000000080002010202020100010001020001040506080f0317010002000000000000000a00090c01000004000000000009000e0b)
       (.tree 0x10001010001040506080f03090e0b))
      (.tree 0x10001020002010001020001040506080f03090e0302000301000102010003010c01010002030100010101010c01040001040514030948010202030100010101020102010200010301020101000203010d0101000203010f0100010e0106000107030c1d0a1314020000030008271402000000000000000009000001000102000003010001020001040506080f0300010001020000000005010001020001040506080f0300010001020101000102000000000006010001030001040506080f0301000200010006010801010002000100060109010200000004010a0101000100000206010b0102000000000206010a010500010712050608195002000000000000000000000b0024020000000000000000000a000001000102010100010100000004010301030001040506080f03220200000000000000080038020000000000000000000a0009000100010200020100010201010001030001040506080f03092c02000000000006000e280200000004000b))
     (.cut 1 8
      (.cut 4 4
       (.cut 5 4
        (.tree 0x10002010101010002010501010002010a01000107010400010712050608190200000004010501020000000005010501020000000005010a0101000000000501070104000107120506081901000000010501020100010001010000000005010201030001040506080f031202000000000000000800010000000401020100010001020001040506080f030f010002000000000000000a0002000103030a01020000000005010501020000000005010a01010000000005010701040001071205060819050001000005020301010000000105010201020000000401000102010000000006010201040001040506080f05000100000502030102000000040100010100010000000007010201030001040506080f0300020100000603080101010001000000070108010303070001000007030b0101010000000106010a01010000000005010a01050001044a28161736020000000000000000000a0016020000000000000000090003140200000000000000080001000000040102010200000004010001020001040506080f030a020000000000000008000d06000007000100050002000b0020010004000000000000000a0009020202010501020101050101010107010201010a010400010703150a0608220201010001020002010001020001040506080f030923010000000000020000000a001301000000040006000e0b)
        (.tree 0x2000303010c010201010e010201010d0100010f0104000107030c1d0100020404010d0102010100010201010e0102000203010d0102000203010f0105000107030c1d010302010101010100020401000102030001040101010100000301010102030001040103010100000301020106000107030c232202000003000a020002000100000404010d010201010e0101020203010f010300010703010103010100010204010001020001010401030102000303010301020003010401030103000201000101020100040100010201000301030102020301040103010100020103010a000125280200000300010003030103010201010e01020202010d0101000003010f0104000107ae0200000000000000000000000c00030c1d06020002000a130827000100010201010001020001040506080f03090e280200000004000b))
       (.cut 5 4
        (.tree 0x10001020002010001020001040506080f030303020004011001020101000401170102000003011401030300000401100104000104114b010102000401050101010000040105010101000004010a01010000030107010400010712051601000002000000000800060819030001000401080101000001040104010101020108010101010004010b0103000000040108010101000004010701060001044a28160303000002000601000101000000010501000103000100020106010001010100010200060103010103000000000601000105000104180819010001010401040102000100000501000101000100000106010201010100030100010400014c28444334020000030001000000010501020103000001010501040101010003010001010000030100010400014c28444314020000000005001c02000000000500170320020000000000000008002e020000000000000000000a0003000003011001010002011401030202030110010201020301170104000104114b0101000301050101010003010a0101030203010501020202010701040001071205360200000000050006081900010001010002020201020001040506080f031e010004000000000000000a000e0104000000000000000900090e0b)
        (.tree 0x1030003010c01030000030100010300000301100100011401040001041103092d0101040004010d01020002010e01020002010f0103000107030c1d010102000401000101000003010101020101000401010102000100040103010200000301020105000107030c231402000003000a240200000000050001000303010c01030000030100010300000301100100011401040001041103092d0101000404010d010201010e010201010f0103000107030c1d0101000204010001010001030101010200000104010201020100010401010102000001040103010201000301020106000107030c232602000003000a240200000000050030020000000400130827000100010201010001020001040506080f03090e2e0200000004000b)))
      (.cut 4 4
       (.tree 0x200000004050102010100000002050103010201010201030001074f4e09010d001804010e050d010c030201010001010000000205010e010201010d010201010f0105000107030c1d2401020000000000000000000b00010002000405010d010201010d0105010200010201010e01020002000105010f010100000504020c01000206000107030c1d02000000000306010c01010000000205010d01010000000205010001010000000205010e010100000404020201020101030106000107030c1d0100000002000307010c010100000002050100010300010000000207010e010201010d010102000000000207010201010200000000020701030106000107030c1d010100000002060100010100030301010103020100000606040101020101000000020701000101020000000106010201030000000001060102010300000000020601030107000107030c2310020100140200020028020000030029f001090300020004060e02020b000100040804020d01020101000102000203010d010102000204010e0102000203010f0105000107030c1d010000020405010d010100000404020d0101000004040200010100000404020e010102000104010201010002000005010001030100000005010f0107000107030c1d01000000020306010c0101000000020501000103010000000206010e0101010002000206010d01010000020001060102010001030106000107030c1d0100010002050100010103020101010201000100020601000101000003010101010300010401010103000103010201010300010401030107000107030c23180201002e020000030005010000000000000400000a000a0200020001000000000306010c0103000000000206010d0103000000000206010e010300000000010601030104000107030c1d0100010000000407010d010100010000030601010101000400000206010e01030000000205010e010301000000000207010d010300030000000207010f01010200020205010d0107000107030c1d0100020100010207010001010000030003020701000103010101010200020001010107010101010200010001020701000102000200000101070102010200000201030107010101020003010401020102000200010006010301010000030101010a000107030c233202000003001c0201000200010304010101030101010101010103010101020200010305010101010102010201000103010200030104010201020103010401010108000107030c23080201000100000304010c010201010e01020102010201020202010d0102000201000101000003010f0106000107030c1d16020000000000000000090001000303010c0101000203010e01020202010d01020202010f0104000107030c1d48020000000000000000000a0006020002000a130827020202010001000100010200000301000102000203010001040001040506080f030202000301000101010201030102000203010001020002010501020002010a01010202010701060001071205060819140200000000000000000900000100010100020103010201010001030001040506080f034802000000000002000800090e280200000004000b)
       (.tree 0x1030003010c01030000030100010102000301100102000003010801040001041103092d0201030004010c0101030003010c01020002010e0101020003010d0102010003010201020002010f0106000107030c1d010001040005010d0101030003010c010200020004010e010201020004010d010202020100050102010200020004010f0106000107030c1d0101010200050100010101000004010101020301010005010101020300010005010301010200000401020105000107030c231802000003000a020002000a240200000000050001000303010c01030000030100010100020301100102010003010801040001041103092d0201000304010c0101000303010c010201010e0101000203010d01020001030102010201010f0106000107030c1d010001000405010d0101000303010c010200000204010e010201000204010d010202020001050102010200000204010f0106000107030c1d01000303010101020101000105010101010101000205010001010101000401010101010001040101010203010001050101010302000104010201020300000105010301010201000401020109000107030c231e02000003000e020002000a240200000000050030020000000400130827000100010201010001020001040506080f03090e2e0200000004000b)))))
   (.cut 2 8
    (.cut 3 12
     (.cut 1 8
      (.cut 4 4
       (.tree 0x200020100010100020107010001050100010b01020002010a010500010703150a0608220001000102000201000102000003010001030001040506080f03090200020301050101010107010001050100010b010201010a010500010703150a06082236020000000000000000000a00460200000000000600020101000100010001020002010001030001040506080f0309020002020005010501020002000205010a01010101030107010200000301050102020201050102000003010a0101000203010b01070001071205060819000100010201010001020000000005010001030001040506080f031a0200000004000001000102010100010200000004010001030001040506080f031602000000040001010103010201010001030102010100020301030102000003010001040001040506080f030e020000000000000008000932020000000000000000000a002602000000000006000e0b)
       (.tree 0x101010001010101050100010701000105010101010a010500010703150a060822010101000100010001020001040506080f03096a01000004000000000009000e0b))
      (.tree 0x10100030100010303000301000101030003010401010100030104010103020004010b01020000000401080106000104110303030003010001010300030104010201010004010401010003020005010801040001041103030302030200060122010200020004012201010102030400060122010101020100000601220101020100040006012301010300000400060122010101020004012301010003020005012201080001071232010003040005010801010300030104010201010004010401010000010200060108010400010411034202000000000006006202000000000000000000000b000701000000020000000800090d39010000000401220102000400040123010200020122010100040004012201030002000401220103000400040122010200020123010700010712320100020100010300020104010300020100010100020104010203000301040101000200040108010600010411030d01000000000200000000000b00090d1f180201000300000001050200010100020101010100000004010301010002010b0101000000010501020105000107030c0d200a0100000004012201030000000100000008012201010200000100000008012201020100000000060122010300020100000000080122010204000100000000080122010100020001000000080123010201000000000601230101000200000002000801220109000107123201000000000006010001010000010000000701000101000000020000000802080102000000000006010401020000000200060108010500010411035303000000000200000000000b00090d1f010000000000000701000103020100000000070101010202000100000007010301030200000000010701020104000107030c0d200a2402000200000500010000000000060100010100020100010100000100050101010100000004010301010000010005010b0101010201020106000107030c0d200a5e02000000020002000009000901020003000100000004020001010000000401020100010301010000000401010104000107030c0d200a12040000020005000300000100010007012201020002000200060122010302000500050007012201020300000000000702220102010002000000070123010100000300010007012201030000020000000701220102000200020006012301010000000000000701220109000107123200010001030002000000060200010103000401030007010801030004010300060104010400010411036601020000000202000000000b00090d1f010000000000060200010100020100010201000301000104000200040102010001030105000107030c0d200a4a0200000004000000000900010000000005010001010002000005010001020200000401030102020200000501020104000107030c0d200a040200000000050001000200000006020001020100030100010100000001050102010001030104000107030c0d200a01010000000000070122010303010000020000080122010300010000000000080122010103020002000000080122010100010200000000080122010201010200000000080123010101000100000001080122010100000000000601230103010102000000000801220102000102000200000801230101000100000000000801220101010000020000070123010100000100020001080122010d00010712320201000200000007020001030000010200000701000103010100000000070100010300010000000107010801010001000000000008010801010100010000060104010600010411030f01000000000200000000000b00090d39010100010000060104010101000000000601000101000001000000000009010801020001000002010008010001040001041103030300010000000000090122010100000000000601220103030201000000000009012201010100000100020001090122010201000102000000000901230101010002000200000009012201010000000000060123010101000101000000010901220103010001020000000009012201010002010000000000090122010a00010712327202000000000000000000000b00090100000004010001010100010000060104010101000000000601000101000100000000000801080101000002010006010001010201000000000008010801060001041103095a02000000000006000d1f180201000d0300000200050001000000000501000100010301000102010100010301010104000107030c0d200a22020002000005001c020000030013010200000000000200000a0028020002000005000001000105040303020001010200010401000101000103010401010001030108010300010301080102010201080102010001040104010200000104010801090001041103090d1f020001000401000100010001020203010401000101010101040104010101010104010801010001030108010103000104010801010003010401080101000103010401090001041103090d391e020000000000000000090001010000040100010300030004010001020000000401080103000000040104010202010004010801050001041103090d39010001000005010001030000000005010001020000000005010801030000000005010401040001041103090d1f01000100000501000101010103010001010102000000000501020104000107030c0d200a1a020000000005002202000000000500040200000300000100010500030302000101000103010401030201030108010101010801020102010401040102000001040108010200020004010801080001041103090d1f020000000401000102020001040100010101000104010401010100010401080101000001040108010101010801060001041103090d391a020000000000000000090001010200040100010300000004010001020002000401080103000200040104010202000004010801050001041103090d1f0101000004010001010002000401010102000003010301020002000401020104000107030c0d200a1c02000000000500060200000300060201001703000200000500130828))
     (.cut 1 8
      (.cut 4 4
       (.tree 0x301010c010201010d0101010102010201010f0104000107030c1d0a130827010002010001010101030101000201050102010100010201010701010202010a010600010703150a0608220200000301000101000103010201060201030101010001010105020303010301030201030103010502030301020107000107032c0a0608220001000101000201000102000100040100010200000204010001040001040506080f0309010001000401020101000000040103010200000004010101020101010104000107034028370a1328020000000000000000000a004a02000000000006006a01000004000000000009000e2e0200000004000b)
       (.tree 0x3000003010001020300030108010300000301100100011401040001041103092d01030003010c0101020003010d0102010003010201020002010f0104000107030c1d0a240200000000050003000003010001020003030108010300000301100100011401040001041103092d01000303010c0101000203010d01020001030102010201010f0102000003010e0105000107030c1d0a240200000000050030020000000400130827010002010001010101030101000201050102010100010201010701010202010a010600010703150a060822000100010102020100010100020100010201010001040001040506080f03096a01000004000000000009000e2e0200000004000b))
      (.tree 0x10002010001020001000401000103000001040204010200000004010801020002010801050001041103090d1f000104010100020100010200010000050100010300000001050204010200000000050108010200020108010100000104010801070001041103090d1f01000000000501000102000201020104000001000501010102000002000501030106000001010501020105000107030c0d200a0a020000000005001002000000000500010000030100010100000301010104010003010101020200030103010001020105000107030c0d200a2202000200000500010100030100010100020100010301000301020101020003010e010001030101000201010106000107030c0d49010002010001010002010e01000102010200000301030101000201010102010003010e0106000107030c0d200c0201000a4e0200000002000200000900010102010100020101010e0102020001030103000107030c0d200ad6040200000006000200000a00130828)))
    (.cut 3 12
     (.cut 1 8
      (.tree 0x10102000402040101010000040104010001040102000100040308010400010411033c28160300000200050104010200000100050108010300000000050104010200000000050108010400010411033c281601000001040301010101000301010101000003010201030100000105030201000103010001020106000107034028370a2a0200000000050028010000010601020000090013020000030202010002020400030100010001000101000003010001040001040506080f030933030000000200000000000a0002000300000501080100010a010100000301030102000003010501040001070315020100000300000701080102000000000006010a01020001000005010301000100010200020000050105010101000301070102010003010a01070001070315010001030000060102010200000004010007020101010000000200000701000101000000000100070102010100000001000007010201060000000401000702010103000000010000070102010101000000000007010301020000000203000702020103000000000100070103010a000107032c0a020002000103000004010201010100020000060101010100020000050100010103000000000601020101030002000006010101010300000000060103010301000100000601020107000107032c100200000004000e020002000a060300000301020102040100040201010102000004010001030100000401020101000000040103010100000004010201010102000401020107000107032c0a06040200020008220001000102000003010001010002010001030001040506080f030946020000000000060010010000000000040000000a0000010001020002000000060100010201010001030001040506080f0302020002000000070105010201000000000107010401020000000000000701050101010000000001070107010200000200000007010a010200000000000207010501060001071205060819010100000000010701020101010000000002070102010200000400000107020201020200000005010001040001040506080f03220200000000000000080026020000000000000000000a0000010001020000010205010201020400000105020201030001040506080f031c0200000000000000080002000000020006010501020000000005010501010102010701020000000005010a0102010201050102020000020501050106000107120506081900010001020000000000060100010101010001030001040506080f031c02000000040000010001020200010205010201020000000105020201030001040506080f032402000000000000000800020200020002010103010201020002010001020001040506080f030c02000000000000000800000100010101020102010201010001030001040506080f0317010002000000000000000a00090c01000004000000000009000e0b)
      (.tree 0x1000403010d01010302010c01020202010e01020202010d0102010103010201020202010f0106000107030c1d0200010301010101010203010001000102010202010301010103010101010202010301030102000201020107000107030c23200200000300010302010c0102010100010201010e010201010d0101010102010201010f0106000107030c1d2a02000000000000000009000a130827040001000401080100010a0102000000040105010201010001010000020401070100010b010200000204010a010700010703150a0608220001000102000201000102010100010200000200000007010001040001040506080f0300010001020000000000020008010001020000000205010001030001040506080f03010002000001000008010801010001000000000008010b0101000201000000000801090102000000000006010a0101000000020006010b01020000000000000008010a01020200000005010a010700010712050608196002000000000000000000000b0034020000000000000000000a000100000000000007010b0102000100000000070109010200000000000007010a010100000000020007010b01020200000005010a01050001071205060819000100010200020100010200000002050100010100020200000007010301040001040506080f032501000002000000000000000b001801020000000000000009000001000102010100010200000200000007010001030001040506080f030101020000010000080108010101000000000007010b0101010200000000000801090102000000000006010a010200000000000207010a0101000200000006010b010200000004010a01070001071205060819000100010200000000000000080100010201010001030001040506080f032602000000000006005a02000000000000000000000b000101020000010000080108010101000000000007010b01010102000000000008010901010000000100000008010a010204000000000007010a010200000004010b010200000004010a01070001071205060819000100010201010001010000000300000008020301030001040506080f036e040002000000000008000001000102010100010100000400000007020301030001040506080f032501000004000000000000000b0020020000000000000008002a020000000000000000000a00094a0200000000000600000100010202000301000102000003010001030001040506080f03091002000000040002000003000000070108010200000004010a010201000000000007010b0102020000040105010100000000050104010102000101020601030106000107030000000401020101000200000001070102010100010100010007010101010000020100000701000101020000000002070100010100000000010007010201020000000000060102010300000002010007010201010201000200030701010103020200020001070102010a0001251402000200010003000000060103010200000004010a0101000201030101010302000006010701020000000005010b0105000107e40200000000000000000000000c0003150a060201020000000601040100010a0101020100000501040101010000000501070102020000040105010201010301070102020003010a01070001070315010200000005010101010000000001060102010100010001000601010101010202000006010101010000000100060102010102020102010300010201000601010103000100000006010201010000000001060103010300000200010601030103000002000106010201010000020102060102010c000107032c0a020002000a0662020000000000000000000a00082200010001020002000401000102000000040100010202000004010001040001040506080f03094802000000000006000101010004020401020002010001020002010501020101000101010201070100010b01020002010a010700010703150a0608010000020005011001030000000005011001090101030005030001040000010005010801060104000005030801060100000005030801040101010005021401070001041103330100020200050100010100000200050105010102040004010301020002010a010101000301040100010a010600010703150a4c02000200000500060824030100000600060004000a00222202000000000000000009002701000200000006000e2c0200000004000b))
     (.cut 1 8
      (.tree 0x1030003010c01030000030100010300000301100102020003011401040001041103092d01030003010c01020002010e0101020003010d01020002010f0104000107030c1d0a240200000000050001000303010c01030000030100010300000301100102000203011401040001041103092d01000303010c010201010e0101000203010d010201010f0104000107030c1d0a2402000000000500300200000004001308270400020208010002010101030101000201050102010100010201010701010202010a010600010703150a06082201000300000501080101000203010701020101000102020000040105010200000004010b010202000204010a0106000107031502000001000502020101000200000501010101000100000501020101020200000501010101000001000501030103020100000501030103020100000501020107000107032c1802000000040001010300000501080100010a010200000204010001060200030105010502020301070106020203010a010600010703150300000301020101000200000501010101000100000501020101000302000501020103000100000501020101000602000501010103000502000501030101000302000501030103000502000501020109000107032c1e0200000004003402000000000000000009000a0608220001000101000201000102020000040100010200000204010001040001040506080f03090302000000050104010201010000050108010100000000050104010201000002050108010300000002050104010500010411033c281601000100000006010001030002000000060104010200010100000601080101000000000006010401010000000401080102000100000206010801030000000002060104010700010411033c281601000200000006010101010000000401030101000000000006010101020001000000060102010200000000020601020105000107034028370a180200000000050022020000000005001328020000000000000000000a004a02000000000006006a01000004000000000009000e2e0200000004000b)
      (.tree 0x1000403010d01010302010c01020202010e01020202010d0102010103010201020202010f0101020003010e0107000107030c1d03010101010200010301010101010203010001020002010101010101010100010201020201030101010202010301030102000201020109000107030c23200200000300010302010c0102010100010201010e010201010d0101010102010201010f0106000107030c1d2a02000000000000000009000a130827040001000401080102000000040105010201010001010000020401070100010b010200000204010a010600010703150a0608220001000102000201000102010100010200000200000007010001040001040506080f0300010001020000000000020008010001020000000205010001020000020200000008010001040001040506080f03010002000001000008010801010001000000000008010b0101000201000000000801090102000000000006010a0101000000020006010b01020000000000000008010a01020200000005010a010700010712050608196002000000000000000000000b0034020000000000000000000a000100000000000007010b0102000100000000070109010200000000000007010a010100020200000007010b01020200000005010a01050001071205060819000100010200020100010200000002050100010100020200000007010301040001040506080f032501000002000000000000000b001801020000000000000009000001000102010100010200000200000007010001030001040506080f0301010200000100000801080101010200000000000801090102000000000006010a010101000000000207010b010200000000000207010a0101000200000006010b010200000004010a01070001071205060819000100010200000000000000080100010201010001030001040506080f032602000000000006005a02000000000000000000000b000101020000010000080108010101000000000007010b01010102000000000008010901010000000100000008010a010204000000000007010a01010000000100000208010a010200000004010b010200000004010a01080001071205060819000100010201010001010000000300000008020301030001040506080f036e040002000000000008000001000102010100010100000400000007020301030001040506080f032501000004000000000000000b0020020000000000000008002a020000000000000000000a00094a02000000000006000202000301000102000003010001020001040506080f03091002000000040002000003000000070108010200000000000007010a010202000004010501020101000101020001010206010301020002020005010a01060001070300000004010201010002000000010701020101000101000100070101010100000201000007010001010200000000020701000101000000000100070102010200000000000601020103000000020100070102010102010002000307010101030202000200010701020101000200020102070102010b00012514020002000100030000000601030100010a0101000201030101010302000006010701020002020005010a0105000107e40200000000000000000000000c0003150a0601020000000501040100010a0101010000000501070102020000040105010201010301070102020003010a010600010703150a0662020000000000000000000a00082200010001020002000401000102000000040100010202000004010001040001040506080f03094802000000000006000101010004020401020002010001020002010501020101000101010201070100010b01020002010a010700010703150a060801000002000501100103000000000501100109010103000503000104000001000501080106010400000503080104010101000502140106000104110333010002020005010001010000020005010501020002010a010100020103010100030004010b010500010703150a4c02000200000500060824030100000600060004000a00222202000000000000000009002701000200000006000e2c0200000004000b)))))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- `ϑ ≤ 15/4`: `s` in column `M - 4`, on the other side; that link at least `4/16`, and the one of gap `M - 3` on the side of `t` at most `4/16`; 11 boxes, 53 leaves. -/
theorem fanAboveInsideWeights_one_b : FanAboveInsideWeightsDone fanAboveInsideCornerBox (fanAboveBothOut 4 false 1) [(0, 16), (0, 16), (0, 4), (0, 16), (0, 8), (0, 16), (14, 16), (4, 16)] := .plan fanAboveInsideWeightsShort (.cut 3 8
  (.cut 5 8
   (.cut 7 8
    (.cut 3 4
     (.tree 0x2010100010201010101010101020102000201030102010201020105000107032c0a0608020202010001020101000101010103010201010a010400010703150a0608200200000000000000000900220001000102000003010001020001040506080f030202000301000102000203010001020002010501020002010a0101010201030105000107120506081918020000000000000000090001010100000501080102010000000501080102020203010001020000000005010a0101000000010501030105000107120506081900010001010000000105010101020001040506080f031c0200000000000000080002000202000501000102000000000501000102020203010001020000000005010501020000000005010a0101000000010501030106000107120506081901000000010501010100010001020001040506080f0338020000000000020008004901000000000200000000000b000001000101000103010101020001040506080f030301020000000000000009002602000000000000000800092602000000000006000e0b)
     (.cut 1 8
      (.tree 0x10001010001040506080f03090e0b)
      (.tree 0x101010001030101000102010108010301010401040001041103090d1f010101000101010101010001030103000107030c0d200a1c02000200000500130828)))
    (.tree 0x10101000102000201000102000201100101020201030100010f01020002011601010202011301010102010b0100011601090001073b3201010100010301010001020102010001030101100102010108010500010411038c02000000000000000800092d030002010001030002010401010002010001020002010801040001041103093801000003020001010101000101010101010100020100010001030105000107030c230a0100000302000103000003020001010000030104010200020301080103040003010801050001041103093829030000020005001c020000000005002c020000000205001308270b))
   (.tree 0x2000002040100010200010004010a010201010501020002010401070102000203010a0105000107031502010100010100000204010101010101020103020001040102010100000004010301010200010401020106000107032c120200020002000203010001020102010301010002010501010002010b010201010a010500010703151602000000000000000009000a020101020401000101010107010001050101000003010b01010202010a0105000107031501000102040100010300010204010101010000000401010103000000040103010300000004010201010002010401020106000107032c0802000200020001020401000100010001010001030107010100000301050100010b0101010203010a0106000107031501020102040100010300010204010101010200000401010103000000040103010300000004010201010202010401020106000107032c0a02000200040201000a2e0200000000050006082202000201000100010001000107010001050100010a010500010703150a060822020002010001020101000100010001030001040506080f03090201000000000000020009002602000000000006000e0b))
  (.cut 5 8
   (.cut 7 8
    (.cut 3 12
     (.cut 1 8
      (.tree 0x10001020002010001020001040506080f030901010203010c01030200030110010200000301080102010303011401030000030110010200000301140101010114010700010411033301020203010501010101070101000203010a010300010703150a1a0200000000050006082228020000000000000000000a00020002010001010102010301020002010a010200020105010201010501050001071205060819020000030105010100010301070102000003010a01020202030105010400010712050608190001000101000103010201020001040506080f0302010002000000000000000a000c0102000000000000000900090e02000000000006000e0b)
      (.tree 0x1000201000101010201000103000201040100010801040001041103090d1f0100020100010001030103000201010103000107030c0d200a1202000000000500010101000100010301010101010103000107030c0d200a2404000200000500130828))
     (.cut 1 8
      (.tree 0x1030003010c01030000030100010200000301080103000003011001040001041103092d01020003010001010100030101010100020103010200000301020104000107030c230a240200000000050001000303010c01030000030100010201000301080103000003011001040001041103092d010002030100010100010301010101010103010201000301020104000107030c230a2402000000000500300200000004001308270001000102000203010001020001040506080f03090101020004010c010101000301140103020000040110010200000004010801020103020401140103000002040110010200000004011401070001041103330101020004010401010100030107010100020004010501020000030105010100020204010a010500010703150a1a0200000000050006082228020000000000000000000a0002000003010001020002030105010101010301030102000203010a010200000301050102000003010a010202020100010202020105010201010a01090001071205060819020000000401050101000102040107010200000004010a010202020204010501040001071205060819000100010100010204010201020001040506080f0302010002000000000000000a000c0102000000000000000900090e02000000000006000e2e0200000004000b)
      (.tree 0x10002010001010102010001020002010801030002010401040001041103090d1f0100020100010001030103000201010103000107030c0d200a1202000000000500010101010101010100010001030103000107030c0d200a2404000200000500130828)))
    (.tree 0x10101000102010108010301010401030001041103090d1f010002010001020002010801030002010401030001041103090d1f0100020100010100020101010001030103000107030c0d200a24020000000005002c02000000000500130828))
   (.tree 0x10101000101010104010101010801030001041103090d1f010102000100010301010101020103000107030c0d200a3804000002000500130828))) (by decide +kernel)

end Trees

/-! ## The plan -/

section Plan

variable {V : Type} {K U M x y h : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {σ e b : Bool} {L : Bool → ℕ → ℝ}

/-- **The links lie in the bounds of the box**, for five gaps and `ϑ ≤ 15/4`, as `fanAboveInsideCorner_box`. -/
theorem fanAboveInsideWeights_box {cl : List (ℕ × ℕ)} (hl : cl.length = 10) (W : FanAboveBetweenWeights fanAboveBetweenWide c w σ (h + 5) U K) (E : FanAboveInsideCornerEnds L c w K) (hK : h + 5 ≤ K) (ha : FanAboveInsideIn cl (fanAboveInsideEnd16 L e h)) :
    FanAboveFourIn 5 false (fanAboveInsideWeightsBox cl) (fanAboveFourLinks c e h 5 w) := by
  have unit : fanAboveFourLinks c e h 5 w 16 = 2 ^ h / 4 := by
    unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  intro l hl'
  have hl' : l < 15 := by simpa using hl'
  have q : (0 : ℝ) < 2 ^ h / 4 := by positivity
  rw [show 3 * 5 + 1 = 16 from rfl, unit]
  by_cases l8 : l < 10
  · have get : (fanAboveInsideWeightsBox cl).getD l (0, 0) = ((cl.getD l (0, 0)).1 * 2 ^ (l / 2) / 4, (15 * (cl.getD l (0, 0)).2 * 2 ^ (l / 2) + 15) / 16) := by
      unfold fanAboveInsideWeightsBox
      rw [List.getD_append _ _ _ _ (by simpa using l8), List.getD_eq_getElem?_getD]
      simp [l8]
    obtain ⟨a1, a2⟩ := ha l (by omega)
    have link : fanAboveFourLinks c e h 5 w l = rungsSide c w (fanAboveFourSide e l) (h + l / 2) := by
      unfold fanAboveFourLinks; rw [ite_eq_left (by omega)]
    have b1 := E.low (fanAboveFourSide e l) (h + l / 2) (by omega)
    have b2 := E.high (fanAboveFourSide e l) (h + l / 2) (by omega)
    rw [get, link]
    unfold fanAboveInsideEnd16 at a1 a2
    have p : (0 : ℝ) < 2 ^ (h + l / 2) := by positivity
    rw [le_div_iff₀ p] at a1
    rw [div_le_iff₀ p] at a2
    rw [pow_add] at a1 a2
    generalize cl.getD l (0, 0) = u at a1 a2 ⊢
    have n1 : ((u.1 * 2 ^ (l / 2) / 4 : ℕ) : ℝ) ≤ u.1 * 2 ^ (l / 2) / 4 := (Nat.cast_div_le (α := ℝ)).trans (le_of_eq (by push_cast; ring))
    have n2 : (15 * u.2 * 2 ^ (l / 2) : ℝ) ≤ 16 * (((15 * u.2 * 2 ^ (l / 2) + 15) / 16 : ℕ) : ℝ) := by
      have : 15 * u.2 * 2 ^ (l / 2) ≤ 16 * ((15 * u.2 * 2 ^ (l / 2) + 15) / 16) := by omega
      exact_mod_cast this
    have m1 := mul_le_mul_of_nonneg_right n1 q.le
    have m2 := mul_le_mul_of_nonneg_right n2 q.le
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  · have link : fanAboveFourLinks c e h 5 w l = rungsRung c w (h + (l - 9)) := by
      unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_left (by omega), show l - 2 * 5 + 1 = l - 9 by omega]
    have b1 := W.rung0 (h + (l - 9)) (by omega)
    have b2 := E.rung (h + (l - 9)) (by omega)
    have get : (fanAboveInsideWeightsBox cl).getD l (0, 0) = [(8, 30), (16, 60), (32, 120), (64, 240), (128, 480)].getD (l - 10) (0, 0) := by
      unfold fanAboveInsideWeightsBox
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp
    rw [get, link]
    rw [pow_add] at b1 b2
    interval_cases l <;> simp only [Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ] <;> norm_num at b1 b2 ⊢ <;> constructor <;> linarith

variable [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {Ok : (Sym2 V → ℝ) → Prop} {T : (Sym2 V → ℝ) → ℝ}

/-- **`s` in column `M - 4` or before it, in the case that `EstimatesFanAboveInsideLeft` leaves out**, `ϑ ≤ 15/4`: the link of gap `M - 1` on the side of `t` is at least `7/8` of the largest size, that of gap `M - 2` at most half of it; and the one of gap `M - 3`, or the other link of gap `M - 1`, is at most a quarter of it. -/
theorem fanAboveInsideWeights_plan (H : RungsLadder G B K c) (size : ∀ a j, 0 < L a j ∧ L a j ≤ 2 ^ j) (W : ∀ w, Ok w → FanAboveBetweenWeights fanAboveBetweenWide c w σ M U K) (E : ∀ w, Ok w → FanAboveInsideCornerEnds L c w K)
    (top : ∀ j, j + 1 = M → 7 / 8 * 2 ^ j ≤ L e j) (short : ∀ j, j + 2 = M → L e j ≤ 1 / 2 * 2 ^ j) (light : ∀ j, j + 3 = M → L e j ≤ 1 / 4 * 2 ^ j ∨ L (!e) (j + 2) ≤ 1 / 4 * 2 ^ (j + 2))
    (hM : x + 4 ≤ M) (hy : M ≤ y) (hy' : y ≤ K) (hU : y ≤ U) (hUK : U ≤ K) (hT : FanAboveThreeGoal G B Ok (c b x) (c e y) T) : FanAboveEndPlan G B Ok (c b x) (c e y) (· ∈ B) T := by
  have le : ∀ (h q l : ℕ), L (fanAboveFourSide e l) (h + l / 2) ≤ (q : ℝ) / 16 * 2 ^ (h + l / 2) → fanAboveInsideEnd16 L e h l ≤ q := fun h q l g => by
    unfold fanAboveInsideEnd16
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- the lower ends of the last four gaps, for a window that begins in column `h`, with `k` more links before them
  have ends : ∀ h k, h + 4 + k / 2 = M → k % 2 = 0 → fanAboveInsideEnd16 L e h (k + 4) ≤ (8 : ℕ) ∧ ((14 : ℕ) : ℝ) ≤ fanAboveInsideEnd16 L e h (k + 6) ∧ (fanAboveInsideEnd16 L e h (k + 2) ≤ (4 : ℕ) ∨ fanAboveInsideEnd16 L e h (k + 7) ≤ (4 : ℕ)) := fun h k hk k2 => by
    have side : ∀ i, i % 2 = 0 → fanAboveFourSide e (k + i) = e := fun i hi => by unfold fanAboveFourSide; rw [ite_eq_left (by omega)]
    have side' : fanAboveFourSide e (k + 7) = !e := by unfold fanAboveFourSide; rw [ite_eq_right (by omega)]
    refine ⟨le _ _ _ ?_, fanAboveInsideCorner_le.2 ?_, ?_⟩
    · rw [side 4 rfl]
      have := short (h + (k + 4) / 2) (by omega)
      push_cast; linarith
    · rw [side 6 rfl]
      have := top (h + (k + 6) / 2) (by omega)
      push_cast; linarith
    · refine (light (h + (k + 2) / 2) (by omega)).imp (fun g => le _ _ _ ?_) fun g => le _ _ _ ?_
      · rw [side 2 rfl]; push_cast; linarith
      · rw [side', show h + (k + 7) / 2 = h + (k + 2) / 2 + 2 by omega]; push_cast; linarith
  by_cases far : x + 5 ≤ M
  · obtain ⟨h, rfl⟩ : ∃ h, M = h + 5 := ⟨M - 5, by omega⟩
    have all := fanAboveInsideCorner_size (e := e) (h := h) size
    obtain ⟨a6, a8, a49⟩ := ends h 2 (by omega) rfl
    have found : ∃ cl A, cl.length = 10 ∧ FanAboveInsideIn cl (fanAboveInsideEnd16 L e h) ∧ fanAboveInsideWeightsGood fanAboveBetweenWide (fanAboveBothLow 5) (fanAboveInsideWeightsBox cl) A = true := by
      rcases le_total (fanAboveInsideEnd16 L e h 9) (4 : ℕ) with a9 | a9
      · refine fanAboveInsideWeights_low_a _ fun l hl => ?_
        have hl : l < 10 := by simpa using hl
        have a := all l
        interval_cases l <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> push_cast at a6 a8 a9 ⊢ <;> first | exact a | exact ⟨a.1, a6⟩ | exact ⟨a8, a.2⟩ | exact ⟨a.1, a9⟩
      · have a4 : fanAboveInsideEnd16 L e h 4 ≤ (4 : ℕ) ∨ fanAboveInsideEnd16 L e h 9 = (4 : ℕ) := a49.imp id fun g => le_antisymm g a9
        rcases a4 with a4 | a9'
        · refine fanAboveInsideWeights_low_b _ fun l hl => ?_
          have hl : l < 10 := by simpa using hl
          have a := all l
          interval_cases l <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> push_cast at a4 a6 a8 a9 ⊢ <;> first | exact a | exact ⟨a.1, a4⟩ | exact ⟨a.1, a6⟩ | exact ⟨a8, a.2⟩ | exact ⟨a9, a.2⟩
        · refine fanAboveInsideWeights_low_a _ fun l hl => ?_
          have hl : l < 10 := by simpa using hl
          have a := all l
          have a9 := a9'.le
          interval_cases l <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> push_cast at a6 a8 a9 ⊢ <;> first | exact a | exact ⟨a.1, a6⟩ | exact ⟨a8, a.2⟩ | exact ⟨a.1, a9⟩
    obtain ⟨cl, A, l1, l2, l3⟩ := found
    exact fanAboveInsideWeights_run_low fanAboveBetween_wide_ok (N := 5) (L := K - (h + 5)) (by norm_num) le_rfl H (by omega) W hUK (by omega) hy hy' hU (fun w hw => fanAboveInsideWeights_box l1 (W w hw) (E w hw) (by omega) l2) l3 hT
  · obtain rfl : M = x + 4 := by omega
    have all := fanAboveInsideCorner_size (e := e) (h := x) size
    obtain ⟨a4, a6, a27⟩ := ends x 0 (by omega) rfl
    rw [Nat.zero_add] at a4 a6
    rw [Nat.zero_add, Nat.zero_add] at a27
    obtain ⟨v, v1, v2, v3, rfl, v5⟩ := fanAboveBoth_number e b (le_refl x) (show x < x + 4 by omega)
    have found : ∃ cl A, cl.length = 8 ∧ FanAboveInsideIn cl (fanAboveInsideEnd16 L e x) ∧ fanAboveInsideWeightsGood fanAboveBetweenWide (fanAboveBothOut 4 false v) (fanAboveInsideCornerBox cl) A = true := by
      have sm : fanAboveInsideEnd16 L e x 7 ≤ (4 : ℕ) ∨ (fanAboveInsideEnd16 L e x 2 ≤ (4 : ℕ) ∧ ((4 : ℕ) : ℝ) ≤ fanAboveInsideEnd16 L e x 7) := by
        rcases le_total (fanAboveInsideEnd16 L e x 7) (4 : ℕ) with g | g
        · exact Or.inl g
        · exact a27.symm.imp id fun g' => ⟨g', g⟩
      obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
      · rcases sm with a7 | ⟨a2, a7⟩
        · refine fanAboveInsideWeights_zero_a _ fun l hl => ?_
          have hl : l < 8 := by simpa using hl
          have a := all l
          interval_cases l <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> push_cast at a4 a6 a7 ⊢ <;> first | exact a | exact ⟨a.1, a4⟩ | exact ⟨a6, a.2⟩ | exact ⟨a.1, a7⟩
        · refine fanAboveInsideWeights_zero_b _ fun l hl => ?_
          have hl : l < 8 := by simpa using hl
          have a := all l
          interval_cases l <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> push_cast at a2 a4 a6 a7 ⊢ <;> first | exact a | exact ⟨a.1, a2⟩ | exact ⟨a.1, a4⟩ | exact ⟨a6, a.2⟩ | exact ⟨a7, a.2⟩
      · rcases sm with a7 | ⟨a2, a7⟩
        · refine fanAboveInsideWeights_one_a _ fun l hl => ?_
          have hl : l < 8 := by simpa using hl
          have a := all l
          interval_cases l <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> push_cast at a4 a6 a7 ⊢ <;> first | exact a | exact ⟨a.1, a4⟩ | exact ⟨a6, a.2⟩ | exact ⟨a.1, a7⟩
        · refine fanAboveInsideWeights_one_b _ fun l hl => ?_
          have hl : l < 8 := by simpa using hl
          have a := all l
          interval_cases l <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> push_cast at a2 a4 a6 a7 ⊢ <;> first | exact a | exact ⟨a.1, a2⟩ | exact ⟨a.1, a4⟩ | exact ⟨a6, a.2⟩ | exact ⟨a7, a.2⟩
    obtain ⟨cl, A, l1, l2, l3⟩ := found
    have key := fanAboveInsideWeights_run_out fanAboveBetween_wide_ok (T := T) (A := A) (L := K - (x + 4)) (v := v) (N := 4) (h := x) (by omega) (by norm_num) H (by omega) W hUK hy hy' hU (fun w hw => fanAboveInsideCorner_box l1 (W w hw) (E w hw) (by omega) l2) l3
    rw [v5] at key
    exact key hT

end Plan

/-! ## The instances -/

section Instances

/-- **Rungs `2 ^ i`, the side links of gap `j` anything in `(0, 2 ^ j]`, any two nodes `s`, `t`, any length, `1 ≤ ϑ ≤ 15/4`, without exception**: the ratio is at most `1999/1000`, by one rule.  `L a j` is the side link of gap `j` on the side `a`. -/
theorem fanAboveInsideWeights_ratio {n : ℕ} {θ : ℝ} {L : Bool → ℕ → ℝ} (size : ∀ a j, 0 < L a j ∧ L a j ≤ 2 ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = L a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ 1999 / 1000 := by
  by_cases left : FanAboveInsideLeftRest L b' x y
  swap
  · exact fanAboveInsideLeft_ratio size h1 h2 b b' hx hy hne (Or.inr left)
  obtain ⟨j₀, j1, j2, j3, j4, j5, j6, light⟩ := left
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := fun i => 2 ^ i) (α := L false) (β := L true) p (fun j => (size false j).1) (fun j => (size true j).1) h1 hx hy hne
  have ends : ∀ a, ∀ j < n, rungsSide c I.lo a j = L a j := fun a j hj => by cases a; exacts [e3 j hj, e2 j hj]
  refine ⟨I, c, H, hv, e1, ends, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  have E : ∀ w, ChordsOk I'.G Finset.univ I'.lo I'.vartheta w → FanAboveInsideCornerEnds L c w n := fun w hw => by
    obtain ⟨k1, k2⟩ := H.ok pos hw
    rw [hv] at k1 k2
    refine ⟨fun a j hj => ?_, fun a j hj => ?_, fun j hj => ?_⟩
    · rw [← ends a j hj]; exact (k1 a j hj).2.1
    · have := (k1 a j hj).2.2
      rw [ends a j hj] at this
      exact this.trans (mul_le_mul_of_nonneg_right h2 (size a j).1.le)
    · have := (k2 j hj).2.2
      rw [e1 j hj] at this
      exact this.trans (mul_le_mul_of_nonneg_right h2 (p j).le)
  have W : ∀ w, ChordsOk I'.G Finset.univ I'.lo I'.vartheta w → FanAboveBetweenWeights fanAboveBetweenWide c w b' (j₀ + 1) y n := fun w hw => by
    obtain ⟨-, k2⟩ := H.ok pos hw
    have u : ((fanAboveBetweenWide.u : ℕ) : ℝ) = 15 := by norm_num [fanAboveBetweenWide]
    obtain ⟨E1, E2, E3⟩ := E w hw
    refine ⟨fun a j hj => (size a j).1.le.trans (E1 a j hj), fun a j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun a j hj hM hj' => ?_, fun j hj => ?_⟩
    · rw [u]; linarith [E2 a j hj, (size a j).2, p j]
    · have := (k2 j hj).2.1
      rwa [e1 j hj] at this
    · rw [u]; linarith [E3 j hj, p j]
    · rw [u]; linarith [E2 a j hj, light j (by omega) hj' a, p j]
    · obtain rfl : j = j₀ := by omega
      exact le_trans (by linarith [p j]) (E1 b' j (by omega))
  have plan : ∀ T, FanAboveThreeGoal I'.G Finset.univ (ChordsOk I'.G Finset.univ I'.lo I'.vartheta) (c b x) (c b' y) T → FanAboveEndPlan I'.G Finset.univ (ChordsOk I'.G Finset.univ I'.lo I'.vartheta) (c b x) (c b' y) (· ∈ Finset.univ) T := fun T hT => by
    refine fanAboveInsideWeights_plan H size W E (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (by omega) (by omega) hy le_rfl hy hT
    · obtain rfl : j = j₀ := by omega
      exact j4.le
    · obtain rfl : j = j₀ - 1 := by omega
      exact j5.le
    · obtain rfl : j₀ = j + 2 := by omega
      exact j6.imp le_of_lt le_of_lt
  obtain ⟨W, hW⟩ := fanAboveBetween_goal H W hx hy (b := b) (b' := b') plan
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **The same as `min(ϑ, 2) - 1/1000`**, for `2 < ϑ ≤ 15/4`, which goes beyond `941/251`: these ladders give no lower bound `2` there. -/
theorem fanAboveInsideWeights_two_ratio {n : ℕ} {θ : ℝ} {L : Bool → ℕ → ℝ} (size : ∀ a j, 0 < L a j ∧ L a j ≤ 2 ^ j) (h1 : 2 < θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = L a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 1000 = 1999 / 1000 by norm_num]
  exact fanAboveInsideWeights_ratio size (by linarith) h2 b b' hx hy hne

end Instances

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInsideWeights
