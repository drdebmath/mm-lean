module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveEnd
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHump
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links and rungs `q ^ min(j, n - j)`, a rule that looks at both middle links, and why fixed walks fail

Hub task #7869 (continues `EstimatesFanAboveHumpFar`, #7843), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are about a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is done**: a rule that sees both middle links before it crosses, with the price of the look.  It is good for large `q` only.
**Item (2) is not proved**: for `q = 2` and `56/25 < ϑ < 941/251` there is no rule here with ratio below `2`.
**Item (3)**: the hand remark of #7843 is proved (no fixed walk below `2` for large `q`, `ϑ > 2`), and also a case with `q = 2`, `ϑ ≥ 51/20`.  Both are about walks that do not depend on the weights.  A lower bound for **every** rule is not proved.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  A rule is **blind** on an instance (`FanAboveHumpLookBlind`) if its walk is the same for all weights in the intervals.

1. `fanAboveHumpLook_ratio`, first part.  Let `n = 2 p ≥ 2`, `q > 1`; rung `i` is `q ^ min(i, n - i)`; one side link of gap `j` is `q ^ min(j, n - j)`, the other one anything in `(0, q ^ min(j, n - j)]`, on either side; but **both links of the middle gap `p` are `q ^ p`**.
   For every `ϑ ≥ 1` and any two different nodes `s`, `t` the rule `fanAboveLastRule β` with `β = 1 + 18 ϑ / (q - 1)`, which follows an online plan with ratio `β` if there is one, has ratio at most `β`; such a plan is the one below.  The bound does not depend on the length and tends to `1` as `q` grows.
2. `fanAboveHumpLook_two`: for `q ≥ 136` and all `2 < ϑ < 941/251` this is at most `3/2 = min(ϑ, 2) - 1/2`.
3. `fanAboveHumpLook_ratio`, second part: **on the same instances** with `ϑ > 2`, `q ≥ 1 + 36 / (ϑ - 2)`, and `s`, `t` on different sides of the middle gap, each blind rule has ratio at least `2` for some weights.  So for these `q` one has to look.
4. `fanAboveHumpLook_three_blind`: `q = 2`, `n = 3`, the longer links on the sides `false`, `true`, `false`, the shorter ones `1/100`, `s` and `t` the end nodes of the side `false`.  For every `ϑ ≥ 51/20` each blind rule has ratio at least `2`.
   So for `q = 2` no rule with a fixed walk, as in `EstimatesFanAboveHumpWide`, can cover all lengths, changes and shorter links for any `ϑ ≥ 51/20`.

`fanAboveHumpLook_plan` is Result 1 for walks and more generally: both middle links in `[δ q ^ p, q ^ p]` give `1 + 18 ϑ / (δ (q - 1))`, both side links of any other gap may be short, and only the first and the last rung are bounded (by `1`).
`fanAboveHumpLook_fixed` and `fanAboveHumpLook_three` are Results 3 and 4 for walks.

## Proof

*The rule that looks* (`fanAboveHumpLook_across`, `fanAboveHumpLook_back`).  Let `s` lie before the middle gap.  A **round trip** (`fanAboveHumpLookTrip`) leads from one node of column `p` over column `0` to the other node of column `p`.  The robot goes up its side to column `p` and makes a round trip.  Now it has finished its half and has seen both middle links, without the rung `p`, which may be dear.
It goes to the cheaper middle link, crosses it, and does the other half in the same way; if `t` lies before the middle gap it comes back over the same link.

*What the look costs.*  At most two round trips up to the look, and one more to reach the cheaper link.  In total the robot pays one middle link and six round trips, or two middle links and eight round trips.  A round trip costs at most `3 ϑ q ^ p / (q - 1)` (`fanAboveHumpLook_trip_le`), as the sizes are a geometric series.

*What a tour pays* (`fanAboveHumpLook_tour`).  It passes the middle gap, and by parity (`fanAboveHumpLook_parity`) at least twice if `s` and `t` lie on the same side.

*Fixed walks, large `q`* (`fanAboveHumpLook_dear`).  A fixed walk uses one of the middle links.  Give this link the weight `ϑ q ^ p` and all others their lower ends.  The rule that looks takes the other link, for `q ^ p (q + 17) / (q - 1)` in total.

*Fixed walks, `q = 2`* (`fanAboveHumpLook_three`).  A link that the walk passes more than twice as often as the tour gets `51/20` times its lower end, the others their lower ends.  Four tours are enough against all walks with at most two passages of each link (`fanAboveHumpLook_check`, a finite check by the kernel); more passages only cost more.

*Blind rules* (`fanAboveHumpLook_blind`): the walk of a blind rule is one tour for all weights.

## By computation (no theorem rests on this)

Local C++ and Python, less than one CPU-minute for all searches of this task.  For `q = 2`, all `s`, `t`, all changes, shorter links `0.001` times the longer ones (for `n ≤ 3` also `1`, for `n ≤ 2` also `1/2`), walks and tours with at most two passages of each link: the least `ϑ` (found by bisection between `2` and `3.75`) at which every fixed walk has ratio at least `2` for some `s`, `t` and changes is about `3.00` for `n = 1` and `n = 2`, `2.50` for `n = 3`, `2.67` for `n = 4` and `n = 5`.
So fixed walks for `q = 2` may still go beyond `56/25`, but not beyond about `5/2`.  Longer ladders and other sizes of the shorter links were not tried.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "sizes" means: `2 (r + 1)` gaps, side links at most `q ^ min(j, n - j)`, the first and the last rung at most `1`.

| source | Lean | status |
|---|---|---|
| (none) round trip | `fanAboveHumpLookTrip` | DEFINED |
| (none) its price | `fanAboveHumpLook_trip_congr`, `fanAboveHumpLook_side`, `fanAboveHumpLook_trip_nonneg` | PROVED (hypotheses: equal nodes up to column `h`; for the others ladder, `h ≤ K`, weights `≥ 0`) |
| (none) walks in one half | `fanAboveHumpLook_around`, `fanAboveHumpLook_move`, `fanAboveHumpLook_start`, `fanAboveHumpLook_home`, `fanAboveHumpLook_cover` | PROVED (hypotheses: ladder, `h ≤ K`, start or end up to column `h`; prices for weights `≥ 0`) |
| (none) **the plan that looks** (item (1)) | `fanAboveHumpLook_cheaper`, `fanAboveHumpLook_across`, `fanAboveHumpLook_back` | PROVED (hypotheses: ladder with `p + 1 + r` gaps, `s` up to column `p`, `t` behind the gap or up to column `p`, weights `≥ 0`) |
| (none) a tour at one gap | `fanAboveHumpLook_parity`, `fanAboveHumpLook_used`, `fanAboveHumpLook_part`, `fanAboveHumpLook_tour` | PROVED (hypotheses: passages of a tour (`FanAboveHumpUse`), gap `p < K`; for the last two ladder and weights `≥ 0`, for the last a tour and `s` up to column `p`) |
| (none) heavy middle gap | `FanAboveHumpLookHeavy`; `FanAboveHumpLookHeavy.turn` | DEFINED; PROVED |
| (none) ratio at a heavy middle gap | `fanAboveHumpLook_half`, `fanAboveHumpLook_heavy` | PROVED (hypotheses: ladder, `FanAboveHumpLookHeavy`, `β ≥ 1`, `6 Y ≤ (β - 1) M`, `x, y ≤ p + 1 + r`; for the first also `x ≤ p`) |
| (none) geometric sizes | `fanAboveHumpLook_sum`, `fanAboveHumpLook_trip_le`, `fanAboveHumpLook_powers` | PROVED (hypotheses: `q > 1`, `p ≥ 1`, `i + t ≤ p`; bounds on the weights as stated there, `θ ≥ 0`) |
| (none) **the plan for these ladders** | `fanAboveHumpLook_plan` | PROVED (hypotheses: ladder, positive, sizes, `q > 1`, `θ ≥ 1`, `δ > 0`, both middle links at least `δ q ^ (r + 1)`, `x, y ≤ n`) |
| (none) weights with given values | `fanAboveHumpLook_weights` | PROVED (hypotheses: ladder, values in `[lo, θ lo]`) |
| (none) **no fixed walk for large `q`** (item (3), the hand remark) | `fanAboveHumpLook_dear`, `fanAboveHumpLook_fixed` | PROVED (hypotheses: ladder, positive, sizes, both middle links exactly `q ^ (r + 1)`, `s` and `t` on different sides of the middle gap; for the first `q > 1`, `θ ≥ 1`, `s` before it; for the second `θ > 2`, `q ≥ 1 + 36 / (θ - 2)`) |
| (none) four tours, the excess of a walk | `fanAboveHumpLookMenu`, `fanAboveHumpLookRung`, `fanAboveHumpLookSide`, `fanAboveHumpLookGain`, `fanAboveHumpLookLoss`, `fanAboveHumpLookExcess` | DEFINED |
| (none) the check for three gaps | `fanAboveHumpLook_check` | PROVED (finite check by the kernel; at most two passages of each link) |
| (none) they are tours; one link | `fanAboveHumpLook_menu`; `fanAboveHumpLook_gain`, `fanAboveHumpLook_loss` | PROVED (hypothesis of the last: weight in `[0, 1/100]`) |
| (none) **no fixed walk for `q = 2`, `ϑ ≥ 51/20`** | `fanAboveHumpLook_three` | PROVED (hypotheses: ladder with `3` gaps, positive, rungs and longer links exactly `2 ^ min(j, 3 - j)`, the longer ones on the sides `false`, `true`, `false`, shorter ones at most `1/100`, `s = (false, 0)`, `t = (false, 3)`, `θ ≥ 51/20`) |
| (none) blind rules | `FanAboveHumpLookBlind`; `fanAboveHumpLook_head`, `fanAboveHumpLook_opt_pos`, `fanAboveHumpLook_blind`, `fanAboveHumpLook_precomputed` (`precomputed` is blind) | DEFINED; PROVED (hypotheses of `fanAboveHumpLook_blind`: the rule is blind and explores all instances with these known data; each tour is `C ≥ 0` times dearer than another one for some weights) |
| (none) instances with intervals `[l, θ l]` | `fanAboveHumpLook_instance`, `fanAboveHumpLook_inside` | PROVED (hypotheses: sizes `> 0`, `θ ≥ 1`, two different nodes; upper ends `θ lo`) |
| (none) **the rule that looks, and blind rules, on the same instances** | `fanAboveHumpLook_ratio` | PROVED (hypotheses: `n = 2 p`, `p ≥ 1`, `q > 1`, `θ ≥ 1`, shorter links in `(0, q ^ min(j, n - j)]`, the middle one `q ^ p`, `x, y ≤ n`, two different nodes; for blind rules also `θ > 2`, `q ≥ 1 + 36 / (θ - 2)`, `s` and `t` on different sides of the middle gap, the rule explores all these instances) |
| (none) **ratio `3/2` for `q ≥ 136`** | `fanAboveHumpLook_two` | PROVED (the hypotheses of the first part, `q ≥ 136`, `2 < θ < 941/251`) |
| (none) **blind rules for `q = 2`** | `fanAboveHumpLook_three_blind` | PROVED (hypotheses: `θ ≥ 51/20`; the rule is blind and explores all these instances) |
| (none) `q = 2`, `56/25 < ϑ < 941/251`, a rule below `2` (item (2)) | none | NOT STATED: no rule proved |
| (none) a lower bound for every rule at some `ϑ < 941/251` (rest of item (3)) | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Links and rungs `2 ^ min(j, n - j)` with `56/25 < ϑ < 941/251`** (item (2)): no rule with ratio below `2`, and no lower bound for rules that look.  Result 1 says nothing useful for `q = 2`: its bound is `1 + 18 ϑ`.
   Fixed walks for `q = 2` are excluded only for `ϑ ≥ 51/20`, by one ladder with three gaps; for `56/25 < ϑ < 51/20` nothing is proved about them.
2. **An odd number of gaps with large `q`**: there two gaps and two rungs have the largest size, and seeing both links of one of them is not enough.  Neither the rule nor the remark on fixed walks is proved there.
3. **A middle gap with a much shorter link** (`δ` small): then the bound of `fanAboveHumpLook_plan` is large, since a tour may pay little at the middle gap.  The remark on fixed walks is proved only for two equal middle links.
4. **`s` and `t` on the same side of the middle gap**: the rule covers this, the remark on fixed walks does not.
5. **`q` between**: `1 + 18 ϑ / (q - 1)` is below `2` only for `q > 1 + 18 ϑ`; for smaller `q` and `ϑ > 2` only the ranges of `EstimatesFanAboveHumpWide` and `EstimatesFanAboveHumpFar` are known.
   Blind rules for `ϑ > 2` and `q < 1 + 36 / (ϑ - 2)` are not excluded here, except in the case of Result 4.
6. The case `s = t` in the theorems on instances, and the ladder with one column (`n = 0`).
7. The growing ladder (another task); graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump

/-! ## Walks in one half of the ladder -/

section Walks

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K h x y : ℕ} {c d : Bool → ℕ → V} {w : Sym2 V → ℝ} {b b' : Bool}

/-- **The round trip** from column `h` over column `0`: both side links of each gap before column `h`, and rung `0`. -/
noncomputable def fanAboveHumpLookTrip (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (h : ℕ) : ℝ := ∑ j ∈ Finset.range h, rungsBoth c w j + rungsRung c w 0

/-- Only the columns up to `h` matter. -/
theorem fanAboveHumpLook_trip_congr (hc : ∀ a, ∀ j ≤ h, c a j = d a j) : fanAboveHumpLookTrip c w h = fanAboveHumpLookTrip d w h := by
  unfold fanAboveHumpLookTrip rungsBoth rungsSide rungsRung
  rw [hc false 0 (Nat.zero_le _), hc true 0 (Nat.zero_le _)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [hc false j (by omega), hc true j (by omega), hc false (j + 1) (by omega), hc true (j + 1) (by omega)]

/-- A part of one side costs at most a round trip. -/
theorem fanAboveHumpLook_side (H : RungsLadder G B K c) (hh : h ≤ K) (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (a : Bool) (x : ℕ) : ∑ m ∈ Finset.Ico x h, rungsSide c w a m ≤ fanAboveHumpLookTrip c w h := by
  have p : ∀ a, ∀ j < h, 0 ≤ rungsSide c w a j := fun a j hj => nn _ _ (H.side a (by omega))
  have r : 0 ≤ rungsRung c w 0 := nn _ _ (H.rung false (Nat.zero_le K))
  have h1 : ∑ m ∈ Finset.Ico x h, rungsSide c w a m ≤ ∑ m ∈ Finset.range h, rungsSide c w a m := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le x)) fun j hj _ => p a j (Finset.mem_Ico.1 hj).2
  have h2 : ∑ m ∈ Finset.range h, rungsSide c w a m ≤ ∑ m ∈ Finset.range h, rungsBoth c w m := Finset.sum_le_sum fun j hj => by
    rw [rungs_both w a j]
    linarith [p (!a) j (Finset.mem_range.1 hj)]
  unfold fanAboveHumpLookTrip
  linarith

/-- A round trip costs something. -/
theorem fanAboveHumpLook_trip_nonneg (H : RungsLadder G B K c) (hh : h ≤ K) (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) : 0 ≤ fanAboveHumpLookTrip c w h := by
  simpa using fanAboveHumpLook_side H hh nn false h

/-- **The round trip as a walk**, through all columns up to `h`. -/
theorem fanAboveHumpLook_around (H : RungsLadder G B K c) (hh : h ≤ K) (a : Bool) : ∃ l, LooksWay G B (c a h) (c (!a) h) l ∧ (∀ w, walkWeight w l = fanAboveHumpLookTrip c w h) ∧ ∀ e, ∀ j ≤ h, c e j ∈ l := by
  obtain ⟨l1, a1, a2, a3⟩ := fanAbove_up H a (Nat.zero_le h) hh
  obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H (!a) (Nat.zero_le h) hh
  obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue (ladders_reverse a1) (rungs_pair (H.rung a (Nat.zero_le K)))
  obtain ⟨M2, n1, n2, n3⟩ := longRungs_glue m1 b1
  refine ⟨M2, n1, fun w => ?_, fun e j hj => ?_⟩
  · rw [n2, m2, looks_reverse, a2, b2, rungs_pair_weight, rungs_rung (c := c) w a 0, fanAboveHumpLookTrip, Finset.range_eq_Ico, Finset.sum_congr rfl fun j _ => rungs_both w a j, Finset.sum_add_distrib]
    ring
  · by_cases ha : e = a
    · subst ha
      exact (n3 _).2 (Or.inl ((m3 _).2 (Or.inl (List.mem_reverse.2 (a3 j (Nat.zero_le _) hj)))))
    · obtain rfl : e = !a := by revert ha; cases a <;> cases e <;> simp
      exact (n3 _).2 (Or.inr (b3 j (Nat.zero_le _) hj))

/-- From one node of column `h` to any node of this column, for at most a round trip. -/
theorem fanAboveHumpLook_move (H : RungsLadder G B K c) (hh : h ≤ K) (a e : Bool) : ∃ l, LooksWay G B (c a h) (c e h) l ∧ ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w l ≤ fanAboveHumpLookTrip c w h := by
  by_cases ha : e = a
  · subst ha
    exact ⟨[c e h], ⟨rfl, rfl, by simp, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node e hh⟩, fun w nn => fanAboveHumpLook_trip_nonneg H hh nn⟩
  · obtain rfl : e = !a := by revert ha; cases a <;> cases e <;> simp
    obtain ⟨l, l1, l2, -⟩ := fanAboveHumpLook_around H hh a
    exact ⟨l, l1, fun w _ => (l2 w).le⟩

/-- **The first walk of the robot**: up its side to column `h`, then round to the other node of column `h`.  It costs at most two round trips, and shows both links behind column `h`. -/
theorem fanAboveHumpLook_start (H : RungsLadder G B K c) (hh : h ≤ K) (b : Bool) (hx : x ≤ h) : ∃ l, LooksWay G B (c b x) (c (!b) h) l ∧ (∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w l ≤ 2 * fanAboveHumpLookTrip c w h) ∧ ∀ e, ∀ j ≤ h, c e j ∈ l := by
  obtain ⟨l1, a1, a2, -⟩ := fanAbove_up H b hx hh
  obtain ⟨l2, b1, b2, b3⟩ := fanAboveHumpLook_around H hh b
  obtain ⟨M, m1, m2, m3⟩ := longRungs_glue a1 b1
  refine ⟨M, m1, fun w nn => ?_, fun e j hj => (m3 _).2 (Or.inr (b3 e j hj))⟩
  rw [m2, a2, b2]
  linarith [fanAboveHumpLook_side H hh nn b x]

/-- From column `h` straight to a node before it, for at most two round trips. -/
theorem fanAboveHumpLook_home (H : RungsLadder G B K c) (hh : h ≤ K) (e b' : Bool) (hy : y ≤ h) : ∃ l, LooksWay G B (c e h) (c b' y) l ∧ ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w l ≤ 2 * fanAboveHumpLookTrip c w h := by
  obtain ⟨l1, a1, a2⟩ := fanAboveHumpLook_move H hh e b'
  obtain ⟨l2, b1, b2, -⟩ := fanAbove_up H b' hy hh
  obtain ⟨M, m1, m2, -⟩ := longRungs_glue a1 (ladders_reverse b1)
  refine ⟨M, m1, fun w nn => ?_⟩
  rw [m2, looks_reverse, b2]
  linarith [fanAboveHumpLook_side H hh nn b' y, a2 w nn]

/-- From column `h` through all columns up to `h` and to any node there, for at most three round trips. -/
theorem fanAboveHumpLook_cover (H : RungsLadder G B K c) (hh : h ≤ K) (e b' : Bool) (hy : y ≤ h) : ∃ l, LooksWay G B (c e h) (c b' y) l ∧ (∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w l ≤ 3 * fanAboveHumpLookTrip c w h) ∧ ∀ e, ∀ j ≤ h, c e j ∈ l := by
  obtain ⟨l1, a1, a2, a3⟩ := fanAboveHumpLook_around H hh e
  obtain ⟨l2, b1, b2⟩ := fanAboveHumpLook_home H hh (!e) b' hy
  obtain ⟨M, m1, m2, m3⟩ := longRungs_glue a1 b1
  refine ⟨M, m1, fun w nn => ?_, fun e j hj => (m3 _).2 (Or.inl (a3 e j hj))⟩
  rw [m2, a2]
  linarith [b2 w nn]

end Walks

/-! ## The plan that looks at both middle links -/

section Look

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {p r x y : ℕ} {c : Bool → ℕ → V} {b b' : Bool} {Kn : (Sym2 V → ℝ) → Prop}

/-- One of the two middle links is the cheaper one. -/
theorem fanAboveHumpLook_cheaper (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (p : ℕ) : ∃ e, rungsSide c w e p = min (rungsSide c w false p) (rungsSide c w true p) := by
  rcases le_total (rungsSide c w false p) (rungsSide c w true p) with h | h
  · exact ⟨false, (min_eq_left h).symm⟩
  · exact ⟨true, (min_eq_right h).symm⟩

/-- **The plan, `t` behind the middle gap.**  The robot finishes its half, sees both middle links, and crosses the cheaper one. -/
theorem fanAboveHumpLook_across (H : RungsLadder G B (p + 1 + r) c) (hx : x ≤ p) (hy : p + 1 ≤ y) (hy' : y ≤ p + 1 + r) (h0 : ∀ w, Kn w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) :
    FanAboveEndPlan G B Kn (c b x) (c b' y) (· ∈ B) fun w => min (rungsSide c w false p) (rungsSide c w true p) + 3 * fanAboveHumpLookTrip c w p + 3 * fanAboveHumpLookTrip (fun a j => c a (p + 1 + r - j)) w r := by
  obtain ⟨L, l1, l2, l3⟩ := fanAboveHumpLook_start H (show p ≤ p + 1 + r by omega) b hx
  refine fanAboveEnd_after l1 (U₁ := fun v => ∃ a j, p + 1 ≤ j ∧ j ≤ p + 1 + r ∧ v = c a j) (fun ν => ?_) fun v hv => ?_
  · obtain ⟨e, he⟩ := fanAboveHumpLook_cheaper c ν p
    obtain ⟨M, m1, m2⟩ := fanAboveHumpLook_move H (show p ≤ p + 1 + r by omega) (!b) e
    obtain ⟨F, f1, f2, f3⟩ := fanAboveHumpLook_cover H.turn (show r ≤ p + 1 + r by omega) e b' (show p + 1 + r - y ≤ r by omega)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hy'] at f1
    obtain ⟨T1, t1, t2, -⟩ := longRungs_glue m1 (rungs_pair (H.side e (show p < p + 1 + r by omega)))
    obtain ⟨T, s1, s2, s3⟩ := longRungs_glue t1 f1
    refine fanAboveEnd_fixed s1 (fun v hv => ?_) fun w hw => ?_
    · obtain ⟨a, j, j1, j2, rfl⟩ := hv
      have := f3 a (p + 1 + r - j) (by omega)
      rw [Nat.sub_sub_self j2] at this
      exact (s3 _).2 (Or.inr this)
    · have nn := h0 w hw.1
      have same : ∀ a, rungsSide c w a p = rungsSide c ν a p := fun a => hw.2 _ ⟨_, l3 a p le_rfl, by simp⟩
      have e1 : w s(c e p, c e (p + 1)) = min (rungsSide c w false p) (rungsSide c w true p) := by rw [same, same, ← he, ← same]; rfl
      rw [s2, t2, rungs_pair_weight, e1]
      linarith [l2 w nn, m2 w nn, f2 w nn]
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    by_cases hp : j ≤ p
    · exact Or.inl (l3 a j hp)
    · exact Or.inr ⟨a, j, by omega, hj, rfl⟩

/-- **The plan, `s` and `t` before the middle gap.**  The robot crosses the cheaper middle link twice. -/
theorem fanAboveHumpLook_back (H : RungsLadder G B (p + 1 + r) c) (hx : x ≤ p) (hy : y ≤ p) (h0 : ∀ w, Kn w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) :
    FanAboveEndPlan G B Kn (c b x) (c b' y) (· ∈ B) fun w => 2 * min (rungsSide c w false p) (rungsSide c w true p) + 5 * fanAboveHumpLookTrip c w p + 3 * fanAboveHumpLookTrip (fun a j => c a (p + 1 + r - j)) w r := by
  obtain ⟨L, l1, l2, l3⟩ := fanAboveHumpLook_start H (show p ≤ p + 1 + r by omega) b hx
  refine fanAboveEnd_after l1 (U₁ := fun v => ∃ a j, p + 1 ≤ j ∧ j ≤ p + 1 + r ∧ v = c a j) (fun ν => ?_) fun v hv => ?_
  · obtain ⟨e, he⟩ := fanAboveHumpLook_cheaper c ν p
    obtain ⟨M, m1, m2⟩ := fanAboveHumpLook_move H (show p ≤ p + 1 + r by omega) (!b) e
    obtain ⟨F, f1, f2, f3⟩ := fanAboveHumpLook_cover H.turn (show r ≤ p + 1 + r by omega) e e (le_refl r)
    obtain ⟨D, d1, d2⟩ := fanAboveHumpLook_home H (show p ≤ p + 1 + r by omega) e b' hy
    simp only [Nat.add_sub_cancel] at f1
    have go := rungs_pair (H.side e (show p < p + 1 + r by omega))
    obtain ⟨T1, t1, t2, -⟩ := longRungs_glue m1 go
    obtain ⟨T2, s1, s2, s3⟩ := longRungs_glue t1 f1
    obtain ⟨T3, a1, a2, a3⟩ := longRungs_glue s1 (ladders_reverse go)
    obtain ⟨T, u1, u2, u3⟩ := longRungs_glue a1 d1
    refine fanAboveEnd_fixed u1 (fun v hv => ?_) fun w hw => ?_
    · obtain ⟨a, j, j1, j2, rfl⟩ := hv
      have := f3 a (p + 1 + r - j) (by omega)
      rw [Nat.sub_sub_self j2] at this
      exact (u3 _).2 (Or.inl ((a3 _).2 (Or.inl ((s3 _).2 (Or.inr this)))))
    · have nn := h0 w hw.1
      have same : ∀ a, rungsSide c w a p = rungsSide c ν a p := fun a => hw.2 _ ⟨_, l3 a p le_rfl, by simp⟩
      have e1 : w s(c e p, c e (p + 1)) = min (rungsSide c w false p) (rungsSide c w true p) := by rw [same, same, ← he, ← same]; rfl
      rw [u2, a2, s2, t2, looks_reverse, rungs_pair_weight, e1]
      linarith [l2 w nn, m2 w nn, f2 w nn, d2 w nn]
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    by_cases hp : j ≤ p
    · exact Or.inl (l3 a j hp)
    · exact Or.inr ⟨a, j, by omega, hj, rfl⟩

end Look

/-! ## What a tour pays at the middle gap -/

section Tour

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K p x y : ℕ} {c : Bool → ℕ → V} {b b' : Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- **Parity at a gap**: the passages of gap `j`, together with the ends `s`, `t` before it, are an even number. -/
theorem fanAboveHumpLook_parity (u : FanAboveHumpUse K (b, x) (b', y) m n) : ∀ j : ℕ, (m false j + m true j + (if x ≤ j then 1 else 0) + if y ≤ j then 1 else 0) % 2 = 0
  | 0 => by
    have h1 := Nat.even_iff.1 (u.even (false, 0))
    have h2 := Nat.even_iff.1 (u.even (true, 0))
    simp only [fanStatesDeg, Prod.mk.injEq, ite_true] at h1 h2
    cases b <;> cases b' <;> simp only [true_and, false_and, ite_false, reduceCtorEq] at h1 h2 <;> split_ifs at h1 h2 ⊢ <;> omega
  | j + 1 => by
    have ih := fanAboveHumpLook_parity u j
    have h1 := Nat.even_iff.1 (u.even (false, j + 1))
    have h2 := Nat.even_iff.1 (u.even (true, j + 1))
    simp only [fanStatesDeg, Prod.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at h1 h2
    cases b <;> cases b' <;> simp only [true_and, false_and, ite_false, reduceCtorEq] at h1 h2 <;> split_ifs at ih h1 h2 ⊢ <;> omega

/-- The middle gap is used. -/
theorem fanAboveHumpLook_used (u : FanAboveHumpUse K (b, x) (b', y) m n) (hp : p < K) : ∃ a, m a p ≠ 0 := by
  by_contra hc
  push Not at hc
  have := u.all (fun _ i => i ≤ p) ⟨fun a j hj => by
    have : j ≠ p := fun e => hj (e ▸ hc a)
    constructor <;> intro h <;> omega, fun i _ => Iff.rfl⟩ false 0 false K (Nat.zero_le _) le_rfl
  exact absurd (this.1 (Nat.zero_le _)) (by omega)

omit [DecidableEq V] in
/-- What is paid at one gap is at most the price of all passages. -/
theorem fanAboveHumpLook_part (H : RungsLadder G B K c) {w : Sym2 V → ℝ} (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (hp : p < K) : (m false p : ℝ) * rungsSide c w false p + (m true p : ℝ) * rungsSide c w true p ≤ fanStatesCost K c w m n := by
  have q : ∀ j < K, 0 ≤ (m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j := fun j hj =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (nn _ _ (H.side false hj))) (mul_nonneg (Nat.cast_nonneg _) (nn _ _ (H.side true hj)))
  have h1 := Finset.single_le_sum (f := fun j => (m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j) (fun j hj => q j (Finset.mem_range.1 hj)) (Finset.mem_range.2 hp)
  have h2 : 0 ≤ ∑ i ∈ Finset.range (K + 1), (n i : ℝ) * rungsRung c w i := Finset.sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (nn _ _ (H.rung false (by have := Finset.mem_range.1 hi; omega)))
  unfold fanStatesCost
  linarith

/-- **A tour pays the cheaper middle link**, and twice if `s` and `t` lie before the middle gap. -/
theorem fanAboveHumpLook_tour (H : RungsLadder G B K c) (hx : x ≤ K) (hy : y ≤ K) (hp : p < K) (hxp : x ≤ p) {w : Sym2 V → ℝ} (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) :
    (if y ≤ p then 2 else 1) * min (rungsSide c w false p) (rungsSide c w true p) ≤ walkWeight w Q := by
  obtain ⟨m, n, u, -, -, h⟩ := fanAboveHump_use H hx hy hQ
  have h1 := (fanAboveHumpLook_part (n := n) (m := m) H nn hp).trans (h w nn)
  obtain ⟨a, ha⟩ := fanAboveHumpLook_used u hp
  have par := fanAboveHumpLook_parity u p
  have pos : m a p ≤ m false p + m true p := by cases a <;> omega
  have num : (if y ≤ p then 2 else 1) ≤ m false p + m true p := by
    split_ifs at par ⊢ <;> omega
  have num' : (if y ≤ p then (2 : ℝ) else 1) ≤ (m false p : ℝ) + m true p := by
    have : (((if y ≤ p then 2 else 1 : ℕ)) : ℝ) ≤ ((m false p + m true p : ℕ) : ℝ) := by exact_mod_cast num
    push_cast at this
    exact this
  have z : 0 ≤ min (rungsSide c w false p) (rungsSide c w true p) := le_min (nn _ _ (H.side false hp)) (nn _ _ (H.side true hp))
  have h2 := mul_le_mul_of_nonneg_right num' z
  have h3 := mul_le_mul_of_nonneg_left (min_le_left (rungsSide c w false p) (rungsSide c w true p)) (Nat.cast_nonneg (α := ℝ) (m false p))
  have h4 := mul_le_mul_of_nonneg_left (min_le_right (rungsSide c w false p) (rungsSide c w true p)) (Nat.cast_nonneg (α := ℝ) (m true p))
  linarith

end Tour

/-! ## The ratio of the plan -/

section Ratio

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {p r x y : ℕ} {c : Bool → ℕ → V} {b b' : Bool} {Ok : (Sym2 V → ℝ) → Prop} {Y M β : ℝ}

/-- **Heavy middle gap**: gap `p` is the middle one of `p + 1 + r`; the round trips of both halves cost at most `Y`, each middle link at least `M`. -/
structure FanAboveHumpLookHeavy (G : SimpleGraph V) (B : Finset V) (Ok : (Sym2 V → ℝ) → Prop) (c : Bool → ℕ → V) (p r : ℕ) (Y M : ℝ) : Prop where
  nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)
  left : ∀ w, Ok w → fanAboveHumpLookTrip c w p ≤ Y
  right : ∀ w, Ok w → fanAboveHumpLookTrip (fun a j => c a (p + 1 + r - j)) w r ≤ Y
  mid : ∀ w, Ok w → ∀ a, M ≤ rungsSide c w a p

omit [DecidableEq V] in
/-- The same, read from the other end. -/
theorem FanAboveHumpLookHeavy.turn (h : FanAboveHumpLookHeavy G B Ok c p r Y M) : FanAboveHumpLookHeavy G B Ok (fun a j => c a (p + 1 + r - j)) r p Y M := by
  refine ⟨h.nn, h.right, fun w hw => ?_, fun w hw a => ?_⟩
  · rw [fanAboveHumpLook_trip_congr (d := c) fun a j hj => by show c a (p + 1 + r - (r + 1 + p - j)) = c a j; rw [show p + 1 + r - (r + 1 + p - j) = j by omega]]
    exact h.left w hw
  · have e : rungsSide (fun a j => c a (p + 1 + r - j)) w a r = rungsSide c w a p := by
      show w s(c a (p + 1 + r - r), c a (p + 1 + r - (r + 1))) = w s(c a p, c a (p + 1))
      rw [show p + 1 + r - r = p + 1 by omega, show p + 1 + r - (r + 1) = p by omega, Sym2.eq_swap]
    rw [e]; exact h.mid w hw a

/-- **The plan has ratio `β`** if `6 Y ≤ (β - 1) M`, for `s` before the middle gap. -/
theorem fanAboveHumpLook_half (H : RungsLadder G B (p + 1 + r) c) (h : FanAboveHumpLookHeavy G B Ok c p r Y M) (hβ : 1 ≤ β) (hY : 6 * Y ≤ (β - 1) * M) (hx : x ≤ p) (hy : y ≤ p + 1 + r) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) β W := by
  by_cases hp : y ≤ p
  · obtain ⟨W, w1, w2⟩ := fanAboveHumpLook_back (b := b) (b' := b') H hx hp h.nn
    refine ⟨W, w1, fun w => (w2 w).1.tour (w2 w).2.1, fun w hw Q hQ => ((w2 w).2.2 hw).trans ?_⟩
    have t := fanAboveHumpLook_tour H (by omega) hy (show p < p + 1 + r by omega) hx (h.nn w hw) hQ
    rw [ite_eq_left hp] at t
    have m1 : M ≤ min (rungsSide c w false p) (rungsSide c w true p) := le_min (h.mid w hw _) (h.mid w hw _)
    have a1 := mul_le_mul_of_nonneg_left m1 (sub_nonneg.2 hβ)
    have a2 := mul_le_mul_of_nonneg_left t (show 0 ≤ β by linarith)
    have a3 := fanAboveHumpLook_trip_nonneg H (show p ≤ p + 1 + r by omega) (h.nn w hw)
    linarith [h.left w hw, h.right w hw]
  · obtain ⟨W, w1, w2⟩ := fanAboveHumpLook_across (b := b) (b' := b') H hx (by omega) hy h.nn
    refine ⟨W, w1, fun w => (w2 w).1.tour (w2 w).2.1, fun w hw Q hQ => ((w2 w).2.2 hw).trans ?_⟩
    have t := fanAboveHumpLook_tour H (by omega) hy (show p < p + 1 + r by omega) hx (h.nn w hw) hQ
    rw [ite_eq_right hp, one_mul] at t
    have m1 : M ≤ min (rungsSide c w false p) (rungsSide c w true p) := le_min (h.mid w hw _) (h.mid w hw _)
    have a1 := mul_le_mul_of_nonneg_left m1 (sub_nonneg.2 hβ)
    have a2 := mul_le_mul_of_nonneg_left t (show 0 ≤ β by linarith)
    linarith [h.left w hw, h.right w hw]

/-- **The same for `s` and `t` any two nodes.** -/
theorem fanAboveHumpLook_heavy (H : RungsLadder G B (p + 1 + r) c) (h : FanAboveHumpLookHeavy G B Ok c p r Y M) (hβ : 1 ≤ β) (hY : 6 * Y ≤ (β - 1) * M) (hx : x ≤ p + 1 + r) (hy : y ≤ p + 1 + r) (b b' : Bool) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) β W := by
  by_cases hp : x ≤ p
  · exact fanAboveHumpLook_half H h hβ hY hp hy
  · have H' := H.turn
    have h' := h.turn
    obtain ⟨d, hd⟩ : ∃ d : Bool → ℕ → V, d = fun a j => c a (p + 1 + r - j) := ⟨_, rfl⟩
    rw [← hd] at H' h'
    rw [show p + 1 + r = r + 1 + p by omega] at H'
    have := fanAboveHumpLook_half (b := b) (b' := b') H' h' hβ hY (show p + 1 + r - x ≤ r by omega) (show p + 1 + r - y ≤ r + 1 + p by omega)
    rw [hd] at this
    simpa only [Nat.sub_sub_self hx, Nat.sub_sub_self hy] using this

end Ratio

/-! ## Links `q ^ min(j, n - j)` -/

section Powers

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {r x y : ℕ} {c : Bool → ℕ → V} {b b' : Bool} {Ok : (Sym2 V → ℝ) → Prop} {lo : Sym2 V → ℝ} {M θ q : ℝ}

/-- The sizes before the middle gap add up. -/
theorem fanAboveHumpLook_sum (hq : 1 < q) {p t i : ℕ} (hp : 1 ≤ p) (h : i + t ≤ p) : (q - 1) * (2 * ∑ j ∈ Finset.range t, q ^ (i + j) + 1) ≤ 3 * q ^ p := by
  have h1 : ∑ j ∈ Finset.range t, q ^ (i + j) ≤ ∑ j ∈ Finset.range p, q ^ j := by
    have e := Finset.sum_Ico_eq_sum_range (fun j => q ^ j) i (i + t)
    rw [Nat.add_sub_cancel_left] at e
    rw [← e, Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.zero_le _) h) fun j _ _ => by positivity
  have h2 : (q - 1) * ∑ j ∈ Finset.range p, q ^ j = q ^ p - 1 := mul_geom_sum q p
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ q - 1 by linarith)
  have h4 : q ≤ q ^ p := le_self_pow₀ hq.le (by omega)
  linarith

omit [DecidableEq V] in
/-- A round trip over links of these sizes. -/
theorem fanAboveHumpLook_trip_le (hq : 1 < q) {p t i : ℕ} (hp : 1 ≤ p) (h : i + t ≤ p) (h0 : 0 ≤ θ) {w : Sym2 V → ℝ} (hs : ∀ a, ∀ j < t, rungsSide c w a j ≤ θ * q ^ (i + j)) (hr : rungsRung c w 0 ≤ θ) :
    fanAboveHumpLookTrip c w t ≤ θ * (3 * q ^ p / (q - 1)) := by
  have h1 : fanAboveHumpLookTrip c w t ≤ θ * (2 * ∑ j ∈ Finset.range t, q ^ (i + j) + 1) := by
    unfold fanAboveHumpLookTrip
    have : ∑ j ∈ Finset.range t, rungsBoth c w j ≤ ∑ j ∈ Finset.range t, 2 * θ * q ^ (i + j) := Finset.sum_le_sum fun j hj => by
      have a := hs false j (Finset.mem_range.1 hj)
      have b := hs true j (Finset.mem_range.1 hj)
      unfold rungsBoth
      linarith
    rw [← Finset.mul_sum] at this
    linarith
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ h0)
  rw [le_div_iff₀ (by linarith), mul_comm]
  exact fanAboveHumpLook_sum hq hp h

omit [DecidableEq V] in
/-- **These ladders have a heavy middle gap**: `2 (r + 1)` gaps, side links at most `θ q ^ min(j, n - j)`, the first and the last rung at most `θ`. -/
theorem fanAboveHumpLook_powers (hq : 1 < q) (h0 : 0 ≤ θ) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (hs : ∀ w, Ok w → ∀ a, ∀ j < r + 1 + 1 + r, j ≠ r + 1 → rungsSide c w a j ≤ θ * q ^ min j (r + 1 + 1 + r - j))
    (hr : ∀ w, Ok w → rungsRung c w 0 ≤ θ ∧ rungsRung c w (r + 1 + 1 + r) ≤ θ) (hM : ∀ w, Ok w → ∀ a, M ≤ rungsSide c w a (r + 1)) : FanAboveHumpLookHeavy G B Ok c (r + 1) r (θ * (3 * q ^ (r + 1) / (q - 1))) M := by
  refine ⟨nn, fun w hw => ?_, fun w hw => ?_, hM⟩
  · refine fanAboveHumpLook_trip_le (i := 0) hq (by omega) (by omega) h0 (fun a j hj => ?_) (hr w hw).1
    have := hs w hw a j (by omega) (by omega)
    rwa [show min j (r + 1 + 1 + r - j) = 0 + j by omega] at this
  · refine fanAboveHumpLook_trip_le (i := 1) hq (by omega) (by omega) h0 (fun a j hj => ?_) (hr w hw).2
    have := hs w hw a (r + 1 + 1 + r - (j + 1)) (by omega) (by omega)
    rw [show min (r + 1 + 1 + r - (j + 1)) (r + 1 + 1 + r - (r + 1 + 1 + r - (j + 1))) = 1 + j by omega] at this
    refine le_trans (le_of_eq ?_) this
    unfold rungsSide
    rw [show r + 1 + 1 + r - (j + 1) + 1 = r + 1 + 1 + r - j by omega, Sym2.eq_swap]

/-- **The rule that looks**: `2 (r + 1)` gaps, side links at most `q ^ min(j, n - j)`, both middle links at least `δ q ^ (r + 1)`, the first and the last rung at most `1`; every `θ ≥ 1`, any `s` and `t`.  The ratio is at most `1 + 18 θ / (δ (q - 1))`. -/
theorem fanAboveHumpLook_plan (hq : 1 < q) (h1 : 1 ≤ θ) {δ : ℝ} (hδ : 0 < δ) (H : RungsLadder G B (r + 1 + 1 + r) c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hs : ∀ a, ∀ j < r + 1 + 1 + r, rungsSide c lo a j ≤ q ^ min j (r + 1 + 1 + r - j))
    (hr : rungsRung c lo 0 ≤ 1 ∧ rungsRung c lo (r + 1 + 1 + r) ≤ 1) (hM : ∀ a, δ * q ^ (r + 1) ≤ rungsSide c lo a (r + 1)) (hx : x ≤ r + 1 + 1 + r) (hy : y ≤ r + 1 + 1 + r) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (1 + 18 * θ / (δ * (q - 1))) W := by
  have q1 : 0 < q - 1 := by linarith
  have t0 : 0 ≤ θ := by linarith
  have heavy : FanAboveHumpLookHeavy G B (ChordsOk G B lo θ) c (r + 1) r (θ * (3 * q ^ (r + 1) / (q - 1))) (δ * q ^ (r + 1)) := by
    refine fanAboveHumpLook_powers hq t0 (fun w hw u v h => (hlo u v h).le.trans (hw u v h).1) (fun w hw a j hj _ => ?_) (fun w hw => ?_) fun w hw a => ?_
    · exact ((H.ok hlo hw).1 a j hj).2.2.trans (mul_le_mul_of_nonneg_left (hs a j hj) t0)
    · have a1 := ((H.ok hlo hw).2 0 (Nat.zero_le _)).2.2
      have a2 := ((H.ok hlo hw).2 _ le_rfl).2.2
      exact ⟨a1.trans (by have := mul_le_mul_of_nonneg_left hr.1 t0; linarith), a2.trans (by have := mul_le_mul_of_nonneg_left hr.2 t0; linarith)⟩
    · exact (hM a).trans ((H.ok hlo hw).1 a (r + 1) (by omega)).2.1
  refine fanAboveHumpLook_heavy H heavy ?_ (le_of_eq ?_) hx hy b b'
  · have : 0 ≤ 18 * θ / (δ * (q - 1)) := by positivity
    linarith
  · field_simp
    ring

omit [DecidableEq V] in
/-- **Weights with given values** on a ladder. -/
theorem fanAboveHumpLook_weights {K : ℕ} (H : RungsLadder G B K c) {ρ : ℕ → ℝ} {σ : Bool → ℕ → ℝ} (h1 : ∀ i ≤ K, rungsRung c lo i ≤ ρ i ∧ ρ i ≤ θ * rungsRung c lo i) (h2 : ∀ a, ∀ j < K, rungsSide c lo a j ≤ σ a j ∧ σ a j ≤ θ * rungsSide c lo a j) :
    ∃ w, ChordsOk G B lo θ w ∧ (∀ i ≤ K, rungsRung c w i = ρ i) ∧ ∀ a, ∀ j < K, rungsSide c w a j = σ a j := by
  obtain ⟨w, w1, w2, w3⟩ := fanLadders_list H ρ (σ false) (σ true)
  have w4 : ∀ a, ∀ j < K, rungsSide c w a j = σ a j := fun a => by cases a; exacts [w2, w3]
  refine ⟨w, fun u v huv => ?_, w1, w4⟩
  rcases (H.link u v).1 huv with ⟨f, j, hj, rfl, rfl⟩ | ⟨f, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [rungs_rung w f j, rungs_rung lo f j, w1 j hj]; exact h1 j hj
  · have := h2 f j hj
    rw [← w4 f j hj] at this
    exact this
  · have := h2 f j hj
    rw [← w4 f j hj] at this
    rw [Sym2.eq_swap]
    exact this

/-- **No fixed walk is good for large `q`**, `s` before and `t` behind the middle gap: for every tour `L` there are weights and a tour `Q` such that `L` costs at least `θ (q - 1) / (q + 17)` times `Q`.
Here both middle links have the lower end `q ^ (r + 1)`; the dearer one is a link that `L` uses. -/
theorem fanAboveHumpLook_dear (hq : 1 < q) (h1 : 1 ≤ θ) (H : RungsLadder G B (r + 1 + 1 + r) c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hs : ∀ a, ∀ j < r + 1 + 1 + r, rungsSide c lo a j ≤ q ^ min j (r + 1 + 1 + r - j))
    (hr : rungsRung c lo 0 ≤ 1 ∧ rungsRung c lo (r + 1 + 1 + r) ≤ 1) (hM : ∀ a, rungsSide c lo a (r + 1) = q ^ (r + 1)) (hx : x ≤ r + 1) (hy : r + 1 + 1 ≤ y) (hy' : y ≤ r + 1 + 1 + r) {L : List V} (hL : ModesTour G B (c b x) (c b' y) L) :
    ∃ w, ChordsOk G B lo θ w ∧ ∃ Q, ModesTour G B (c b x) (c b' y) Q ∧ θ * (q - 1) * walkWeight w Q ≤ (q + 17) * walkWeight w L := by
  have q1 : 0 < q - 1 := by linarith
  have P : 0 < q ^ (r + 1) := by positivity
  obtain ⟨m, n, u, -, -, hm⟩ := fanAboveHump_use H (by omega) hy' hL
  obtain ⟨e, he⟩ := fanAboveHumpLook_used u (show r + 1 < r + 1 + 1 + r by omega)
  have l0 : ∀ a, ∀ j < r + 1 + 1 + r, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have r0 : ∀ i ≤ r + 1 + 1 + r, 0 < rungsRung c lo i := fun i hi => hlo _ _ (H.rung false hi)
  obtain ⟨w, ok, w1, w2⟩ := fanAboveHumpLook_weights (θ := θ) (lo := lo) H (ρ := rungsRung c lo) (σ := fun a j => if a = e ∧ j = r + 1 then θ * rungsSide c lo a j else rungsSide c lo a j)
    (fun i hi => ⟨le_rfl, le_mul_of_one_le_left (r0 i hi).le h1⟩) fun a j hj => by
      have := le_mul_of_one_le_left (l0 a j hj).le h1
      split_ifs
      exacts [⟨this, le_rfl⟩, ⟨le_rfl, this⟩]
  have nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v) := fun u v h => (hlo u v h).le.trans (ok u v h).1
  have dear : rungsSide c w e (r + 1) = θ * q ^ (r + 1) := by rw [w2 e _ (by omega), ite_eq_left ⟨rfl, rfl⟩, hM]
  have cheap : rungsSide c w (!e) (r + 1) = q ^ (r + 1) := by rw [w2 _ _ (by omega), ite_eq_right (by simp), hM]
  -- the fixed walk pays the dear link
  have pay : θ * q ^ (r + 1) ≤ walkWeight w L := by
    refine le_trans ?_ ((fanAboveHumpLook_part (n := n) (m := m) H nn (show r + 1 < r + 1 + 1 + r by omega)).trans (hm w nn))
    have g : ∀ a, 0 ≤ (m a (r + 1) : ℝ) * rungsSide c w a (r + 1) := fun a => mul_nonneg (Nat.cast_nonneg _) (nn _ _ (H.side a (by omega)))
    have one : (1 : ℝ) ≤ m e (r + 1) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 he
    have h2 : rungsSide c w e (r + 1) ≤ (m e (r + 1) : ℝ) * rungsSide c w e (r + 1) := le_mul_of_one_le_left (nn _ _ (H.side e (by omega))) one
    rw [← dear]
    have g1 := g false
    have g2 := g true
    cases e <;> linarith
  -- the other walk takes the other link
  have heavy : FanAboveHumpLookHeavy G B (· = w) c (r + 1) r (1 * (3 * q ^ (r + 1) / (q - 1))) 0 := by
    refine fanAboveHumpLook_powers hq zero_le_one (fun _ h => h ▸ nn) (fun _ h a j hj hne => ?_) (fun _ h => ?_) fun _ h a => ?_
    · subst h
      rw [w2 a j hj, ite_eq_right fun h => hne h.2, one_mul]
      exact hs a j hj
    · subst h
      rw [w1 0 (Nat.zero_le _), w1 _ le_rfl]
      exact hr
    · subst h
      exact nn _ _ (H.side a (by omega))
  obtain ⟨W, -, w3⟩ := fanAboveHumpLook_across (b := b) (b' := b') (Kn := (· = w)) H hx hy hy' fun _ h => h ▸ nn
  refine ⟨w, ok, W w, (w3 w).1.tour (w3 w).2.1, ?_⟩
  have cost := (w3 w).2.2 rfl
  have m1 : min (rungsSide c w false (r + 1)) (rungsSide c w true (r + 1)) ≤ q ^ (r + 1) := by
    rw [← cheap]
    cases e
    · exact min_le_right _ _
    · exact min_le_left _ _
  have t1 := heavy.left w rfl
  have t2 := heavy.right w rfl
  have e1 : (q - 1) * (q ^ (r + 1) + 6 * (3 * q ^ (r + 1) / (q - 1))) = (q + 17) * q ^ (r + 1) := by field_simp; ring
  have c1 : walkWeight w (W w) ≤ q ^ (r + 1) + 6 * (3 * q ^ (r + 1) / (q - 1)) := by linarith
  have c2 := mul_le_mul_of_nonneg_left c1 q1.le
  rw [e1] at c2
  have c3 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ θ by linarith)
  have c4 := mul_le_mul_of_nonneg_left pay (show 0 ≤ q + 17 by linarith)
  linarith

/-- **The hand remark of #7843**: for `θ > 2` and `q ≥ 1 + 36 / (θ - 2)` every fixed walk costs at least twice a tour, for some weights.  `s` and `t` lie on different sides of the middle gap. -/
theorem fanAboveHumpLook_fixed (h2 : 2 < θ) (hq : 1 + 36 / (θ - 2) ≤ q) (H : RungsLadder G B (r + 1 + 1 + r) c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hs : ∀ a, ∀ j < r + 1 + 1 + r, rungsSide c lo a j ≤ q ^ min j (r + 1 + 1 + r - j))
    (hr : rungsRung c lo 0 ≤ 1 ∧ rungsRung c lo (r + 1 + 1 + r) ≤ 1) (hM : ∀ a, rungsSide c lo a (r + 1) = q ^ (r + 1)) (hx : x ≤ r + 1 + 1 + r) (hy : y ≤ r + 1 + 1 + r) (hxy : (x ≤ r + 1 ∧ r + 1 + 1 ≤ y) ∨ (y ≤ r + 1 ∧ r + 1 + 1 ≤ x)) {L : List V} (hL : ModesTour G B (c b x) (c b' y) L) :
    ∃ w, ChordsOk G B lo θ w ∧ ∃ Q, ModesTour G B (c b x) (c b' y) Q ∧ 2 * walkWeight w Q ≤ walkWeight w L := by
  have t0 : 0 < θ - 2 := by linarith
  have q1 : 1 < q := by have : 0 < 36 / (θ - 2) := by positivity
                        linarith
  have key : 2 * (q + 17) ≤ θ * (q - 1) := by
    have := (div_le_iff₀ t0).1 (show 36 / (θ - 2) ≤ q - 1 by linarith)
    linarith
  have fin : ∀ {w : Sym2 V → ℝ} {Q L : List V} {s t : V}, ChordsOk G B lo θ w → ModesTour G B s t Q → θ * (q - 1) * walkWeight w Q ≤ (q + 17) * walkWeight w L → 2 * walkWeight w Q ≤ walkWeight w L := fun {w Q L s t} ok hQ h => by
    have z : 0 ≤ walkWeight w Q := walkWeight_nonneg (fun u v h => (hlo u v h).le.trans (ok u v h).1) Q hQ.chain
    have := mul_le_mul_of_nonneg_right key z
    exact le_of_mul_le_mul_left (by linarith) (show 0 < q + 17 by linarith)
  have back : ∀ {s t : V} {Q : List V}, ModesTour G B s t Q → ModesTour G B t s Q.reverse := fun h => (ladders_reverse (looks_way h)).tour fun v hv => List.mem_reverse.2 ((h.mem v).2 hv)
  rcases hxy with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain ⟨w, ok, Q, hQ, h⟩ := fanAboveHumpLook_dear q1 (show 1 ≤ θ by linarith) H hlo hs hr hM h3 h4 hy hL
    exact ⟨w, ok, Q, hQ, fin ok hQ h⟩
  · obtain ⟨w, ok, Q, hQ, h⟩ := fanAboveHumpLook_dear q1 (show 1 ≤ θ by linarith) H hlo hs hr hM h3 h4 hx (back hL)
    have := fin ok hQ h
    refine ⟨w, ok, Q.reverse, back hQ, ?_⟩
    rwa [looks_reverse, ← looks_reverse w L]

end Powers

/-! ## `q = 2`, three gaps: a finite check -/

section Three

/-- Four tours of the ladder with three gaps, by their passages: of the rungs, of the side `false`, of the side `true`. -/
def fanAboveHumpLookMenu : Fin 4 → List ℕ × List ℕ × List ℕ := ![([2, 0, 1, 1], [1, 1, 0], [2, 0, 1]), ([0, 1, 0, 1], [1, 2, 0], [2, 1, 1]), ([1, 0, 0, 1], [2, 2, 0], [1, 1, 1]), ([1, 1, 1, 1], [0, 1, 0], [1, 0, 1])]

/-- Their passages of rung `i`. -/
def fanAboveHumpLookRung (k : Fin 4) (i : ℕ) : ℕ := (fanAboveHumpLookMenu k).1.getD i 0

/-- Their passages of the side links of gap `j`. -/
def fanAboveHumpLookSide (k : Fin 4) (a : Bool) (j : ℕ) : ℕ := (if a then (fanAboveHumpLookMenu k).2.2 else (fanAboveHumpLookMenu k).2.1).getD j 0

/-- In units of `1/100`: `a` passages less twice `b` passages of a link with lower end `1`, at the weight `51/20` or `1` that is worse for the first walk. -/
def fanAboveHumpLookGain (a b : ℕ) : ℤ := if 2 * b < a then 255 * ((a : ℤ) - 2 * b) else 100 * ((a : ℤ) - 2 * b)

/-- The same from below for a link of weight at most `1/100`. -/
def fanAboveHumpLookLoss (a b : ℕ) : ℤ := ((2 * b - a : ℕ) : ℤ)

/-- The excess of a walk over twice the tour `k`; the long links are on the sides `false`, `true`, `false`. -/
def fanAboveHumpLookExcess (n0 n1 n2 n3 f0 f1 f2 t0 t1 t2 : ℕ) (k : Fin 4) : ℤ :=
  fanAboveHumpLookGain n0 (fanAboveHumpLookRung k 0) + 2 * fanAboveHumpLookGain n1 (fanAboveHumpLookRung k 1) + 2 * fanAboveHumpLookGain n2 (fanAboveHumpLookRung k 2) + fanAboveHumpLookGain n3 (fanAboveHumpLookRung k 3) +
    fanAboveHumpLookGain f0 (fanAboveHumpLookSide k false 0) + 2 * fanAboveHumpLookGain t1 (fanAboveHumpLookSide k true 1) + 2 * fanAboveHumpLookGain f2 (fanAboveHumpLookSide k false 2) -
    fanAboveHumpLookLoss t0 (fanAboveHumpLookSide k true 0) - fanAboveHumpLookLoss f1 (fanAboveHumpLookSide k false 1) - fanAboveHumpLookLoss t2 (fanAboveHumpLookSide k true 2)

/-- **The check**: each walk from `(false, 0)` to `(false, 3)`, with at most two passages of each link, loses against one of the four tours.  The last hypothesis says that the walk is connected (`FanAboveHumpWhole`). -/
theorem fanAboveHumpLook_check : ∀ n0 f0 t0 : Fin 3, (n0.1 + f0.1) % 2 = 1 → (n0.1 + t0.1) % 2 = 0 → ∀ n1 f1 t1 : Fin 3, (n1.1 + f0.1 + f1.1) % 2 = 0 → (n1.1 + t0.1 + t1.1) % 2 = 0 → ∀ n2 f2 t2 : Fin 3, (n2.1 + f1.1 + f2.1) % 2 = 0 → (n2.1 + t1.1 + t2.1) % 2 = 0 →
    ∀ n3 : Fin 3, (n3.1 + f2.1) % 2 = 1 → (n3.1 + t2.1) % 2 = 0 → ∀ R L : Bool, fanAboveHumpMid false f1 t1 f1 t1 R L = true →
      fanAboveHumpFits (fanAboveHumpTurn false n2 n2) (fanAboveHumpMeet R n2) f2 t2 f2 t2 = true → fanAboveHumpMeet (fanAboveHumpNext (fanAboveHumpMeet R n2) f2 t2) n3 = true →
      fanAboveHumpFits (fanAboveHumpTurn false n1 n1) (fanAboveHumpMeet L n1) f0 t0 f0 t0 = true → fanAboveHumpMeet (fanAboveHumpNext (fanAboveHumpMeet L n1) f0 t0) n0 = true →
      ∃ k, 0 ≤ fanAboveHumpLookExcess n0 n1 n2 n3 f0 f1 f2 t0 t1 t2 k := by
  decide +kernel

/-- **The four are tours** from `(false, 0)` to `(false, 3)`. -/
theorem fanAboveHumpLook_menu (k : Fin 4) : FanAboveHumpUse 3 (false, 0) (false, 3) (fanAboveHumpLookSide k) (fanAboveHumpLookRung k) := by
  have big : ∀ a j, fanAboveHumpLookSide k a (j + 3) = 0 := fun a j => by fin_cases k <;> cases a <;> simp [fanAboveHumpLookSide, fanAboveHumpLookMenu]
  have big' : ∀ j, fanAboveHumpLookRung k (j + 4) = 0 := fun j => by fin_cases k <;> simp [fanAboveHumpLookRung, fanAboveHumpLookMenu]
  refine ⟨⟨fun a j hj => ?_, fun i hi => ?_⟩, ?_, fun U hU => ?_⟩
  · by_contra hc
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    exact hj (big a i)
  · by_contra hc
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
    exact hi (big' j)
  · rintro ⟨a, _ | _ | _ | _ | j⟩
    · clear big big'; revert k a; decide
    · clear big big'; revert k a; decide
    · clear big big'; revert k a; decide
    · clear big big'; revert k a; decide
    · have e1 : fanAboveHumpLookSide k a (j + 1 + 1 + 1 + 1) = 0 := big a (j + 1)
      have e2 : fanAboveHumpLookSide k a (j + 1 + 1 + 1) = 0 := big a j
      have e3 : fanAboveHumpLookRung k (j + 1 + 1 + 1 + 1) = 0 := big' j
      simp [fanStatesDeg, e1, e2, e3]
  · obtain ⟨h1, h2⟩ := hU
    have key : ∀ a, ∀ i ≤ 3, (U a i ↔ U false 0) := by
      have f0 := h1 false 0
      have f1 := h1 false 1
      have f2 := h1 false 2
      have t0 := h1 true 0
      have t1 := h1 true 1
      have t2 := h1 true 2
      have r0 := h2 0
      have r1 := h2 1
      have r2 := h2 2
      have r3 := h2 3
      intro a i hi
      fin_cases k <;> simp [fanAboveHumpLookSide, fanAboveHumpLookRung, fanAboveHumpLookMenu] at f0 f1 f2 t0 t1 t2 r0 r1 r2 r3 <;> interval_cases i <;> cases a <;> simp_all
    exact fun a i a' i' hi hi' => (key a i hi).trans (key a' i' hi').symm

/-- One link at its bad weight. -/
theorem fanAboveHumpLook_gain (a b : ℕ) (l : ℝ) : (a : ℝ) * (if 2 * b < a then 51 / 20 * l else l) - 2 * ((b : ℝ) * (if 2 * b < a then 51 / 20 * l else l)) = (fanAboveHumpLookGain a b : ℝ) / 100 * l := by
  unfold fanAboveHumpLookGain
  split_ifs <;> push_cast <;> ring

/-- One light link. -/
theorem fanAboveHumpLook_loss (a b : ℕ) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1 / 100) : -(fanAboveHumpLookLoss a b : ℝ) / 100 ≤ (a : ℝ) * l - 2 * ((b : ℝ) * l) := by
  unfold fanAboveHumpLookLoss
  have h : (2 * b : ℝ) ≤ ((2 * b - a : ℕ) : ℝ) + a := by exact_mod_cast (show 2 * b ≤ (2 * b - a) + a by omega)
  have h0 : (0 : ℝ) ≤ ((2 * b - a : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast
  have a1 := mul_le_mul_of_nonneg_right h l0
  have a2 := mul_le_mul_of_nonneg_left l1 h0
  linarith

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- **No fixed walk for `q = 2`**: three gaps, links and rungs `2 ^ min(j, 3 - j)`, the long links on the sides `false`, `true`, `false`, the shorter ones at most `1/100`; `s` and `t` are the end nodes of the side `false`.
For every `θ ≥ 51/20` each walk through all nodes costs at least twice a tour, for some weights. -/
theorem fanAboveHumpLook_three (H : RungsLadder G B 3 c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h1 : 51 / 20 ≤ θ) (hr : ∀ i ≤ 3, rungsRung c lo i = 2 ^ min i (3 - i)) (hl : ∀ j < 3, rungsSide c lo (j == 1) j = 2 ^ min j (3 - j)) (hs : ∀ j < 3, rungsSide c lo (!(j == 1)) j ≤ 1 / 100)
    {L : List V} (hL : ModesTour G B (c false 0) (c false 3) L) : ∃ w, ChordsOk G B lo θ w ∧ ∃ Q, ModesTour G B (c false 0) (c false 3) Q ∧ 2 * walkWeight w Q ≤ walkWeight w L := by
  obtain ⟨m, n, u, n2, m2, hm⟩ := fanAboveHump_use H (by omega) le_rfl hL
  have u' : FanAboveHumpUse (1 + 1 + 1) (false, 0) (false, 3) m n := u
  have wh := u'.whole u' false
  rw [show ((m false 1 + m false 1) % 2 == 1) = false by rw [show (m false 1 + m false 1) % 2 = 0 by omega]; rfl] at wh
  obtain ⟨R, L', w1, ⟨w2, -, w3⟩, w4, -, w5⟩ := wh
  have ev := fun z => Nat.even_iff.1 (u.even z)
  have e0 := ev (false, 0)
  have e1 := ev (false, 1)
  have e2 := ev (false, 2)
  have e3 := ev (false, 3)
  have g0 := ev (true, 0)
  have g1 := ev (true, 1)
  have g2 := ev (true, 2)
  have g3 := ev (true, 3)
  have z : ∀ a, m a 3 = 0 := fun a => by
    by_contra hc
    exact absurd (u.inside.1 a 3 hc) (lt_irrefl _)
  simp [fanStatesDeg, z] at e0 e1 e2 e3 g0 g1 g2 g3
  have lt : ∀ i, n i < 3 := fun i => Nat.lt_succ_of_le (n2 i)
  have lt' : ∀ a i, m a i < 3 := fun a i => Nat.lt_succ_of_le (m2 a i)
  obtain ⟨k, hk⟩ := fanAboveHumpLook_check ⟨n 0, lt 0⟩ ⟨m false 0, lt' _ _⟩ ⟨m true 0, lt' _ _⟩ (by dsimp only; omega) (by dsimp only; omega) ⟨n 1, lt 1⟩ ⟨m false 1, lt' _ _⟩ ⟨m true 1, lt' _ _⟩ (by dsimp only; omega) (by dsimp only; omega)
    ⟨n 2, lt 2⟩ ⟨m false 2, lt' _ _⟩ ⟨m true 2, lt' _ _⟩ (by dsimp only; omega) (by dsimp only; omega) ⟨n 3, lt 3⟩ (by dsimp only; omega) (by dsimp only; omega) R L' w1 w2 w3 w4 w5
  have l0 : ∀ a, ∀ j < 3, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have r0 : ∀ i ≤ 3, 0 < rungsRung c lo i := fun i hi => hlo _ _ (H.rung false hi)
  have up : ∀ {l : ℝ} (P : Prop) [Decidable P], 0 < l → l ≤ (if P then 51 / 20 * l else l) ∧ (if P then 51 / 20 * l else l) ≤ θ * l := fun {l} P _ hl => by
    have := mul_le_mul_of_nonneg_right h1 hl.le
    split_ifs <;> constructor <;> linarith
  obtain ⟨w, ok, v1, v2⟩ := fanAboveHumpLook_weights (θ := θ) (lo := lo) H (ρ := fun i => if 2 * fanAboveHumpLookRung k i < n i then 51 / 20 * rungsRung c lo i else rungsRung c lo i)
    (σ := fun a j => if a = (j == 1) then (if 2 * fanAboveHumpLookSide k a j < m a j then 51 / 20 * rungsSide c lo a j else rungsSide c lo a j) else rungsSide c lo a j) (fun i hi => up _ (r0 i hi)) fun a j hj => by
      by_cases e : a = (j == 1)
      · rw [ite_eq_left e]; exact up _ (l0 a j hj)
      · rw [ite_eq_right e]
        exact ⟨le_rfl, le_mul_of_one_le_left (l0 a j hj).le (by linarith)⟩
  have nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v) := fun u v h => (hlo u v h).le.trans (ok u v h).1
  obtain ⟨Q, q1, q2⟩ := (fanAboveHumpLook_menu k).tour H (by omega) le_rfl (by simp)
  refine ⟨w, ok, Q, q1, ?_⟩
  have c1 := q2 w nn
  have c2 := hm w nn
  have i0 := v1 0 (by omega)
  have i1 := v1 1 (by omega)
  have i2 := v1 2 (by omega)
  have i3 := v1 3 (by omega)
  have f0 := v2 false 0 (by omega)
  have f1 := v2 false 1 (by omega)
  have f2 := v2 false 2 (by omega)
  have t0 := v2 true 0 (by omega)
  have t1 := v2 true 1 (by omega)
  have t2 := v2 true 2 (by omega)
  have a0 := hl 0 (by omega)
  have a1 := hl 1 (by omega)
  have a2 := hl 2 (by omega)
  have s0 := hs 0 (by omega)
  have s1 := hs 1 (by omega)
  have s2 := hs 2 (by omega)
  norm_num at f0 f1 f2 t0 t1 t2 a0 a1 a2 s0 s1 s2
  have b0 := hr 0 (by omega)
  have b1 := hr 1 (by omega)
  have b2 := hr 2 (by omega)
  have b3 := hr 3 (by omega)
  norm_num at b0 b1 b2 b3
  have x0 := fanAboveHumpLook_gain (n 0) (fanAboveHumpLookRung k 0) (rungsRung c lo 0)
  have x1 := fanAboveHumpLook_gain (n 1) (fanAboveHumpLookRung k 1) (rungsRung c lo 1)
  have x2 := fanAboveHumpLook_gain (n 2) (fanAboveHumpLookRung k 2) (rungsRung c lo 2)
  have x3 := fanAboveHumpLook_gain (n 3) (fanAboveHumpLookRung k 3) (rungsRung c lo 3)
  have y0 := fanAboveHumpLook_gain (m false 0) (fanAboveHumpLookSide k false 0) (rungsSide c lo false 0)
  have y1 := fanAboveHumpLook_gain (m true 1) (fanAboveHumpLookSide k true 1) (rungsSide c lo true 1)
  have y2 := fanAboveHumpLook_gain (m false 2) (fanAboveHumpLookSide k false 2) (rungsSide c lo false 2)
  have z0 := fanAboveHumpLook_loss (m true 0) (fanAboveHumpLookSide k true 0) (l0 true 0 (by omega)).le (by linarith)
  have z1 := fanAboveHumpLook_loss (m false 1) (fanAboveHumpLookSide k false 1) (l0 false 1 (by omega)).le (by linarith)
  have z2 := fanAboveHumpLook_loss (m true 2) (fanAboveHumpLookSide k true 2) (l0 true 2 (by omega)).le (by linarith)
  rw [← i0, b0] at x0
  rw [← i1, b1] at x1
  rw [← i2, b2] at x2
  rw [← i3, b3] at x3
  rw [← f0, a0] at y0
  rw [← t1, a1] at y1
  rw [← f2, a2] at y2
  rw [← t0] at z0
  rw [← f1] at z1
  rw [← t2] at z2
  have hk' : (0 : ℝ) ≤ (fanAboveHumpLookExcess (n 0) (n 1) (n 2) (n 3) (m false 0) (m false 1) (m false 2) (m true 0) (m true 1) (m true 2) k : ℝ) := by exact_mod_cast hk
  unfold fanAboveHumpLookExcess at hk'
  push_cast at hk'
  simp only [fanStatesCost, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at c1 c2
  linarith

end Three

/-! ## Rules that do not look, instances, and the ratios -/

section Rule

/-- **A blind rule** on the known data `I`: its walk is the same for all weights in the intervals. -/
def FanAboveHumpLookBlind (A : Algorithm) (I : Known) : Prop :=
  ∀ (w w' : Sym2 (Fin I.n) → ℝ) (h : ∀ e ∈ I.G.edgeSet, I.lo e ≤ w e ∧ w e ≤ I.hi e) (h' : ∀ e ∈ I.G.edgeSet, I.lo e ≤ w' e ∧ w' e ≤ I.hi e) (k : ℕ), run A ⟨I, w, h⟩ k = run A ⟨I, w', h'⟩ k

/-- **There are blind rules**: `precomputed` is one, and it explores every instance (`precomputed_solves`). -/
theorem fanAboveHumpLook_precomputed (I : Known) : FanAboveHumpLookBlind precomputed I := fun w w' h h' k => by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : precomputed.next I (view ⟨I, w, h⟩ (run precomputed ⟨I, w, h⟩ k)) = precomputed.next I (view ⟨I, w', h'⟩ (run precomputed ⟨I, w', h'⟩ k)) := by
      show I.tour.getD (run precomputed ⟨I, w, h⟩ k).length I.t = I.tour.getD (run precomputed ⟨I, w', h'⟩ k).length I.t
      rw [ih]
    simp only [run]
    rw [e, ih]

/-- A run starts in `s`. -/
theorem fanAboveHumpLook_head (A : Algorithm) (J : Instance) : ∀ k, (run A J k).head? = some J.known.s
  | 0 => rfl
  | k + 1 => by
    have ih := fanAboveHumpLook_head A J k
    simp only [run]
    split_ifs
    · rw [List.head?_append, ih]; rfl
    · exact ih

/-- The best tour costs something. -/
theorem fanAboveHumpLook_opt_pos (J : Instance) : 0 < opt J := by
  have hT := shortestWalk_isTour J.known
  have hopt : walkWeight J.known.lo (shortestWalk J.known) ≤ opt J := by
    refine le_csInf ⟨_, shortestWalk J.known, hT, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    refine (shortestWalk_le J.known hP).trans ?_
    have := walkWeight_le_mul (f := J.known.lo) (g := J.w) (c := 1)
      (fun x y (h : J.known.G.Adj x y) => by rw [one_mul]; exact (J.w_mem _ h).1) P hP.2.2.1
    rwa [one_mul] at this
  refine lt_of_lt_of_le ?_ hopt
  obtain ⟨q1, q2, q3, -⟩ := hT
  match shortestWalk J.known, q1, q2, q3 with
  | [], q1, _, _ => simp at q1
  | [x], q1, q2, _ =>
    simp at q1 q2
    exact absurd (q1.symm.trans q2) J.known.s_ne_t
  | x :: y :: l, _, _, q3 =>
    have q4 := List.isChain_cons_cons.1 q3
    have r1 := J.known.lo_pos s(x, y) q4.1
    have r2 := walkWeight_nonneg (f := J.known.lo) (fun x y h => (J.known.lo_pos _ h).le) _ q4.2
    show 0 < J.known.lo s(x, y) + walkWeight J.known.lo (y :: l)
    linarith

/-- **From walks to blind rules**: if every fixed walk is `C` times dearer than a tour for some weights, a blind rule that explores all instances has ratio at least `C` on one of them. -/
theorem fanAboveHumpLook_blind {A : Algorithm} {I : Known} (hA : FanAboveHumpLookBlind A I) (hs : ∀ J : Instance, J.known = I → Solves A J) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ L, ModesTour I.G Finset.univ I.s I.t L → ∃ w, (∀ e ∈ I.G.edgeSet, I.lo e ≤ w e ∧ w e ≤ I.hi e) ∧ ∃ Q, ModesTour I.G Finset.univ I.s I.t Q ∧ C * walkWeight w Q ≤ walkWeight w L) : ∃ J : Instance, J.known = I ∧ C ≤ ratio A J := by
  classical
  have hR : BranchLink I.G Finset.univ = I.G.Adj := by
    funext a b; simp [BranchLink]
  have h0 : ∀ e ∈ I.G.edgeSet, I.lo e ≤ I.lo e ∧ I.lo e ≤ I.hi e := fun e he => ⟨le_rfl, I.lo_le_hi e he⟩
  have s0 : ∃ k, Done I (run A ⟨I, I.lo, h0⟩ k) := hs ⟨I, I.lo, h0⟩ rfl
  obtain ⟨d1, d2⟩ := Nat.find_spec s0
  have ne := run_ne_nil A ⟨I, I.lo, h0⟩ (Nat.find s0)
  obtain ⟨w, hw, Q, hQ, hle⟩ := h (run A ⟨I, I.lo, h0⟩ (Nat.find s0)) ⟨fanAboveHumpLook_head A ⟨I, I.lo, h0⟩ _, by
    rw [List.getLastD_eq_getLast?] at d1
    obtain ⟨z, hz⟩ : ∃ z, (run A ⟨I, I.lo, h0⟩ (Nat.find s0)).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast ne⟩
    rw [hz] at d1 ⊢
    exact congrArg some d1, by rw [hR]; exact run_isChain A ⟨I, I.lo, h0⟩ _, fun v => by simp [d2 v]⟩
  refine ⟨⟨I, w, hw⟩, rfl, ?_⟩
  have s1 : ∃ k, Done I (run A ⟨I, w, hw⟩ k) := hs ⟨I, w, hw⟩ rfl
  have same : Nat.find s1 = Nat.find s0 := Nat.find_congr' fun {k} => by rw [hA w I.lo hw h0 k]
  have tr : travelled A ⟨I, w, hw⟩ = walkWeight w (run A ⟨I, I.lo, h0⟩ (Nat.find s0)) := by
    unfold travelled
    rw [dite_eq_left s1]
    show walkWeight w (run A ⟨I, w, hw⟩ (Nat.find s1)) = _
    rw [same, hA w I.lo hw h0]
  have o1 : opt ⟨I, w, hw⟩ ≤ walkWeight w Q := by
    refine csInf_le ⟨0, ?_⟩ ⟨Q, ⟨hQ.head, hQ.last, hR ▸ hQ.chain, fun v => (hQ.mem v).2 (Finset.mem_univ v)⟩, rfl⟩
    rintro _ ⟨P, hP, rfl⟩
    exact walkWeight_nonneg (fun x y h => (weight_pos ⟨I, w, hw⟩ x y h).le) P hP.2.2.1
  unfold ratio
  rw [le_div_iff₀ (fanAboveHumpLook_opt_pos _), tr]
  exact (mul_le_mul_of_nonneg_left o1 hC).trans hle

/-- **The instances**, with the upper ends: as `fanHubs_instance`, and each interval is `[l, θ l]`. -/
theorem fanAboveHumpLook_instance {n : ℕ} {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {θ : ℝ} (h1 : 1 ≤ θ) {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : (a, i) ≠ (b, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧ I.s = c a i ∧ I.t = c b k := by
  obtain ⟨I, c, H, -, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) hr hα hβ h1 hi hk hne
  obtain ⟨I', hI⟩ : ∃ I' : Known, I' = { I with hi := fun e => θ * I.lo e, lo_le_hi := fun e he => le_mul_of_one_le_left (I.lo_pos e he).le h1 } := ⟨_, rfl⟩
  have hv : I'.vartheta = θ := by
    subst hI
    have : Nonempty I.G.edgeSet := ⟨⟨s(_, _), (H.rung false (Nat.zero_le _)).1⟩⟩
    have e : ∀ E : I.G.edgeSet, θ * I.lo E / I.lo E = θ := fun E => mul_div_cancel_right₀ θ (I.lo_pos _ E.2).ne'
    simp only [Known.vartheta, e, ciSup_const]
  exact ⟨I', by subst hI; exact ⟨c, H, hv, fun e => rfl, e1, e2, e3, g1, g2⟩⟩

/-- Weights as the plans know them, and as an instance has them. -/
theorem fanAboveHumpLook_inside {I : Known} {θ : ℝ} (hi : ∀ e, I.hi e = θ * I.lo e) {w : Sym2 (Fin I.n) → ℝ} (h : ChordsOk I.G Finset.univ I.lo θ w) : ∀ e ∈ I.G.edgeSet, I.lo e ≤ w e ∧ w e ≤ I.hi e := fun e he => by
  induction e with
  | _ a b => rw [hi]; exact h a b ⟨he, Finset.mem_univ _, Finset.mem_univ _⟩

/-- **The ratio of the rule that looks**: links and rungs `q ^ min(j, n - j)` with an even number `n = 2 p ≥ 2` of gaps, both middle links with the lower end `q ^ p`, all other shorter links anything in `(0, q ^ min(j, n - j)]` on either side, every `θ ≥ 1`, any two different nodes: ratio at most `1 + 18 θ / (q - 1)`.
**And no blind rule is good there**: if `θ > 2`, `q ≥ 1 + 36 / (θ - 2)`, and `s`, `t` lie on different sides of the middle gap, every rule that walks the same for all weights has ratio at least `2`. -/
theorem fanAboveHumpLook_ratio {p : ℕ} (hp : 1 ≤ p) {q θ : ℝ} (hq : 1 < q) (h1 : 1 ≤ θ) {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ q ^ min j (2 * p - j)) (hm : σ p = q ^ p) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ 2 * p) (hy : y ≤ 2 * p) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (2 * p) c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ 2 * p, rungsRung c I.lo i = q ^ min i (2 * p - i)) ∧ (∀ j < 2 * p, rungsSide c I.lo true j = if f j then σ j else q ^ min j (2 * p - j)) ∧ (∀ j < 2 * p, rungsSide c I.lo false j = if f j then q ^ min j (2 * p - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1 + 18 * θ / (q - 1))) J ∧ ratio (fanAboveLastRule (1 + 18 * θ / (q - 1))) J ≤ 1 + 18 * θ / (q - 1)) ∧
      (2 < θ → 1 + 36 / (θ - 2) ≤ q → (x ≤ p ∧ p < y) ∨ (y ≤ p ∧ p < x) → ∀ A : Algorithm, FanAboveHumpLookBlind A I → (∀ J : Instance, J.known = I → Solves A J) → ∃ J : Instance, J.known = I ∧ 2 ≤ ratio A J) := by
  have q0 : 0 < q := by linarith
  have pp : ∀ j : ℕ, 0 < q ^ min j (2 * p - j) := fun j => by positivity
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := 2 * p) (r := fun i => q ^ min i (2 * p - i)) (α := fun j => if f j then q ^ min j (2 * p - j) else σ j) (β := fun j => if f j then σ j else q ^ min j (2 * p - j)) pp (fun j => by split_ifs; exacts [pp j, (hσ j).1]) (fun j => by split_ifs; exacts [(hσ j).1, pp j]) h1 hx hy hne
  have side : ∀ a, ∀ j < 2 * p, rungsSide c I.lo a j ≤ q ^ min j (2 * p - j) := fun a j hj => by
    cases a
    · rw [e3 j hj]; split_ifs; exacts [le_rfl, (hσ j).2]
    · rw [e2 j hj]; split_ifs; exacts [(hσ j).2, le_rfl]
  have mid : ∀ a, rungsSide c I.lo a p = q ^ p := fun a => by
    have e : min p (2 * p - p) = p := by omega
    cases a
    · rw [e3 p (by omega), e, hm, ite_self]
    · rw [e2 p (by omega), e, hm, ite_self]
  have ends : rungsRung c I.lo 0 ≤ 1 ∧ rungsRung c I.lo (2 * p) ≤ 1 := by
    rw [e1 0 (Nat.zero_le _), e1 _ le_rfl]
    simp
  have pos : ∀ a b, BranchLink I.G Finset.univ a b → 0 < I.lo s(a, b) := fun a b hab => I.lo_pos _ hab.1
  refine ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2, fun J hJ => ?_, fun t2 hq2 hxy A hA hs => ?_⟩
  · obtain ⟨I', w, h'⟩ := J
    subst hJ
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    have n2 : 2 * (r + 1) = r + 1 + 1 + r := by omega
    rw [n2] at H side ends hx hy
    obtain ⟨W, hW⟩ := fanAboveHumpLook_plan (θ := I'.vartheta) (δ := 1) hq (by rw [hv]; exact h1) one_pos H pos side ends (fun a => by rw [mid a, one_mul]) hx hy b b'
    rw [← g1, ← g2, hv, one_mul] at hW
    have q1 : 0 < q - 1 := by linarith
    have : 0 ≤ 18 * θ / (q - 1) := by positivity
    exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by linarith) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw s(a, b) hab.1).1, (hw s(a, b) hab.1).2.trans (hhi s(a, b)).le⟩⟩
  · obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    have n2 : 2 * (r + 1) = r + 1 + 1 + r := by omega
    rw [n2] at H side ends hx hy
    refine fanAboveHumpLook_blind hA hs (by norm_num) fun L hL => ?_
    rw [g1, g2] at hL ⊢
    obtain ⟨w, ok, Q, hQ, hle⟩ := fanAboveHumpLook_fixed t2 hq2 H pos side ends mid hx hy hxy hL
    exact ⟨w, fanAboveHumpLook_inside hhi ok, Q, hQ, hle⟩

/-- **Every `2 < θ < 941/251`, `q ≥ 136`**: the rule that looks has ratio at most `3/2` for every length. -/
theorem fanAboveHumpLook_two {p : ℕ} (hp : 1 ≤ p) {q θ : ℝ} (hq : 136 ≤ q) (h1 : 2 < θ) (h2 : θ < 941 / 251) {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ q ^ min j (2 * p - j)) (hm : σ p = q ^ p) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ 2 * p) (hy : y ≤ 2 * p) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (2 * p) c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ 2 * p, rungsRung c I.lo i = q ^ min i (2 * p - i)) ∧ (∀ j < 2 * p, rungsSide c I.lo true j = if f j then σ j else q ^ min j (2 * p - j)) ∧ (∀ j < 2 * p, rungsSide c I.lo false j = if f j then q ^ min j (2 * p - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1 + 18 * θ / (q - 1))) J ∧ ratio (fanAboveLastRule (1 + 18 * θ / (q - 1))) J ≤ min θ 2 - 1 / 2 := by
  obtain ⟨I, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := fanAboveHumpLook_ratio hp (by linarith) (by linarith : 1 ≤ θ) hσ hm f b b' hx hy hne
  refine ⟨I, c, a1, a2, a3, a4, a5, a6, a7, a8, fun J hJ => ⟨(a9 J hJ).1, (a9 J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]
  have : 18 * θ / (q - 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- **No blind rule for `q = 2`, `θ ≥ 51/20`**: an instance with three gaps, links and rungs `2 ^ min(j, 3 - j)` and shorter links `1/100`, on which every rule that walks the same for all weights has ratio at least `2`. -/
theorem fanAboveHumpLook_three_blind {θ : ℝ} (h1 : 51 / 20 ≤ θ) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 3 c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ 3, rungsRung c I.lo i = 2 ^ min i (3 - i)) ∧ (∀ j < 3, rungsSide c I.lo (j == 1) j = 2 ^ min j (3 - j)) ∧ (∀ j < 3, rungsSide c I.lo (!(j == 1)) j = 1 / 100) ∧ I.s = c false 0 ∧ I.t = c false 3 ∧
      ∀ A : Algorithm, FanAboveHumpLookBlind A I → (∀ J : Instance, J.known = I → Solves A J) → ∃ J : Instance, J.known = I ∧ 2 ≤ ratio A J := by
  have pp : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (3 - j) := fun j => by positivity
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := 3) (r := fun i => 2 ^ min i (3 - i)) (α := fun j => if j == 1 then 1 / 100 else 2 ^ min j (3 - j)) (β := fun j => if j == 1 then 2 ^ min j (3 - j) else 1 / 100) (θ := θ) (a := false) (b := false) (i := 0) (k := 3) pp
    (fun j => by split_ifs; exacts [by norm_num, pp j]) (fun j => by split_ifs; exacts [pp j, by norm_num]) (by linarith) (by omega) le_rfl (by simp)
  have l1 : ∀ j < 3, rungsSide c I.lo (j == 1) j = 2 ^ min j (3 - j) := fun j hj => by
    have a1 := e2 j hj
    have a2 := e3 j hj
    cases h : (j == 1) <;> simp only [h] at a1 a2 <;> simpa using ‹_›
  have l2 : ∀ j < 3, rungsSide c I.lo (!(j == 1)) j = 1 / 100 := fun j hj => by
    have a1 := e2 j hj
    have a2 := e3 j hj
    cases h : (j == 1) <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at a1 a2 <;> first | exact a1 | exact a2
  refine ⟨I, c, H, hv, hhi, e1, l1, l2, g1, g2, fun A hA hs => ?_⟩
  refine fanAboveHumpLook_blind hA hs (by norm_num) fun L hL => ?_
  rw [g1, g2] at hL ⊢
  obtain ⟨w, ok, Q, hQ, hle⟩ := fanAboveHumpLook_three H (fun a b hab => I.lo_pos _ hab.1) h1 e1 l1 (fun j hj => (l2 j hj).le) hL
  exact ⟨w, fanAboveHumpLook_inside hhi ok, Q, hQ, hle⟩

end Rule

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook
