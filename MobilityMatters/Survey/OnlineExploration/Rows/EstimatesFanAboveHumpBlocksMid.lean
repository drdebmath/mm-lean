module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpBlocks
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpWide
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)` and short side links in the middle: what they save and cost, for all `n` at once, and one short side

Hub task #8147 (continues `EstimatesFanAboveHumpBlocks`, #8132), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**
**Item (1) of the task** (what one short side link, or a run of them, saves and costs, uniformly in `n`) **is proved** (Results 1 and 2).
**Item (2)** (side links at least a quarter of their size, `ϑ` up to `15/4`) **is not proved**, for no `n ≥ 3`.
**Item (3)** (`FanAboveHumpBlocksLeft`) **is not proved in full**: it is reduced to the smaller case `FanAboveHumpBlocksMidLeft` (Result 4).  No family with ratio `2` was found.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  Rungs have their size as lower end, side links a lower end `e a j` in `(0, size]`; upper ends are `ϑ` times the lower ends.  `Size` is the sum of the sizes of all gaps.  A link *lacks* what is missing to `4 ϑ / 15` of its size.

1. **Short links, at any places and on both sides** (`fanAboveHumpBlocksMid_fill`).  Take a plan with ratio `ρ` for longer lower ends `e'`, and let `D` be the sum of all `e' - e`.  In the shorter ladder a tour saves at most `2 D`, and the robot, which follows the old plan, pays at most `2 ρ D` more than `ρ` times a tour.
   So the ratio is `ρ + δ` if `(2 ρ + 2 δ) D ≤ δ X`, where `X` is the least price of a tour for `e'`.  With `ρ = 39/20` this gives `1999/1000` for every `n ≥ 4`, all pairs `s ≠ t` and `ϑ ≤ 15/4`, if all links together lack at most `4 ϑ / 15 · Size / 164` (`fanAboveHumpBlocksMid_few`).
2. **A run of short links on one side** (`fanAboveHumpBlocksMid_side`), up to all links of that side: every `n ≥ 1`, `ϑ ≤ 15/4`, ratio `39/20`, if the links of the side `a` are together at most `Size / 200`, those of the other side have at least `4 ϑ / 15` of their size, and `s`, `t` lie on the side `a`.
   An end on the other side is allowed in small columns: it counts `3/4` of the size of its column in the sum for the side `a`.  The other side may also have short links, as in Result 1 (`fanAboveHumpBlocksMid_side_few`, ratio `1999/1000`).
3. **Small `ϑ`.**  `ϑ` itself is a ratio for any lower ends (`fanAboveHumpBlocksMid_theta`), so `ϑ ≤ 199/100` is settled for all side links.  For `ϑ ≤ 56/25` it is enough that **one** side link of each gap has at least `25 ϑ / 56` of its size (`fanAboveHumpBlocksMid_wide`, ratio `399/200`); this is `fanAboveHumpWide_plan` in another unit.
4. **What is left** (`FanAboveHumpBlocksMidLeft`): the old case, and `ϑ > 199/100`, and (for `n ≠ 3`) the links lack more than in Result 1, and (for `ϑ ≤ 56/25`) some gap has two links below `25 ϑ / 56` of its size, and Result 2 applies to neither side.  Everything else is settled with one constant (`fanAboveHumpBlocksMid_settled`): all `n ≥ 3`, all pairs, `1 ≤ ϑ ≤ 15/4`, ratio at most `1999/1000`.
   The case left is contained in the old one (`fanAboveHumpBlocksMid_left_old`).  In it a side link of a gap of size at least `2 ^ (n / 2 - 8)` is short (`fanAboveHumpBlocksMid_window`, `n ≠ 3`): one of the `17` or `18` middle gaps, where the old case has `28` or `29`.
   For each `n ≥ 3` and `1 ≤ ϑ ≤ 15/4` instances with a short link in **every** gap leave the open case (`fanAboveHumpBlocksMid_example`).

## Proof

*Result 1.*  The robot reads each weight `w` as `max(w, e')`.  A tour can be changed so that it passes each link at most twice (`fanAboveHump_use`), so in the raised weights it costs at most `2 D` more.  If all links have at least `u` times their size, a tour pays at least `u · Size / 2`: it enters each node of the side opposite `s` for the first time over some link (`fanAboveHumpBlocksMid_arrive`, `fanAboveHumpBlocksMid_half`).

*Result 2, the robot* (`fanAboveHumpBlocksMid_robot`).  It walks along the short side `a` to column `n` and back to column `0`; now it knows all rungs.  Then it visits the long side in order (`fanAboveHumpBlocksMid_run`): at its node of column `j` it knows the long link `b j`, and it goes on over this link, or over rung `j`, the short link and rung `j + 1`, whichever is cheaper.  Last it goes over rung `n` and along the side `a` to `t`.
It pays at most `r 0 + r n + ∑ min(b j, r j + r (j + 1))` and four passages of the side `a`.

*Result 2, the tours* (`fanAboveHumpBlocksMid_tour`).  This sum is not a lower bound for a tour: a tour may turn back on the long side, use links twice and leave out a rung.  But the sum and `2/25 · 4 ϑ / 15 · Size` are together at most `39/20` times each tour (`fanAboveHumpBlocksMid_total`).
The proof goes column by column with a potential.  It depends on how often the tour passes the last long link (`0`, `1` or `2` times) and whether the used links before it already lead to a rung (`fanAboveHumpBlocksMidBare`).  The growing half and the falling half, read from the end, have their own constants (`fanAboveHumpBlocksMidUp`, `fanAboveHumpBlocksMidDown`), the same for all `n`; they meet in the middle column or the middle gap.  Used links must lead to a rung somewhere, since the tour is connected (`fanAboveHumpBlocksMid_join`).

## By computation (no theorem rests on this)

The constants of the potential were found by linear programs outside Lean (local Python, less than one CPU-minute for all runs).  The same programs gave, for `n ≤ 5` and a free short side, a largest quotient of the robot's price and a tour of `7/4` (at `n = 2`), and more than `2` for `n = 4` if the long side may be half as long, or if `s` or `t` lies on the long side in a middle column.  So this robot does not settle those cases; it says nothing about other rules.  Lean checks all inequalities that are used.

## Status

"Ladder" means `RungsLadder`; "tour" means `ModesTour`; "plan" means `FanAboveHumpBlocksPlan`; "positive" means weights `≥ 0` on the ladder; "ends" means `s` and `t` in columns `≤ n`, and `s ≠ t`; "sizes" means side links in `(0, size]`.

| source | Lean | status |
|---|---|---|
| (none) the potential | `fanAboveHumpBlocksMidUp`, `fanAboveHumpBlocksMidDown` | DEFINED |
| (none) zero, one or more passages | `fanAboveHumpBlocksMid_count` | PROVED (hypotheses: `r ≥ 0`) |
| (none) one column; the middle column; the middle gap | `fanAboveHumpBlocksMid_step_up`, `fanAboveHumpBlocksMid_step_down`; `fanAboveHumpBlocksMid_step_even`; `fanAboveHumpBlocksMid_step_odd` | PROVED (hypotheses: at most two passages, even degrees, used links lead to a rung, weights between the size and `15/4` times the size, the potential before) |
| (none) used links without a rung; the account; one half | `fanAboveHumpBlocksMidBare`, `fanAboveHumpBlocksMidSum`, `FanAboveHumpBlocksMidHalf`; `fanAboveHumpBlocksMid_bare_zero`, `fanAboveHumpBlocksMid_bare_succ`, `fanAboveHumpBlocksMid_sum_succ` | DEFINED; PROVED (no hypotheses) |
| (none) the potential on each half | `fanAboveHumpBlocksMid_up`, `fanAboveHumpBlocksMid_down` | PROVED (hypotheses: `FanAboveHumpBlocksMidHalf`, `j < m`) |
| (none) a sum read from the end; both halves | `fanAboveHumpBlocksMid_turn`; `fanAboveHumpBlocksMid_total` | PROVED (hypotheses: none; `n ≥ 1`, `u > 0`, rungs and long links between `u` and `15/4 u` times their size, `M j` at most each of the two ways, at most two passages, even degrees, used links lead to a rung) |
| (none) used links of a tour lead to a rung | `fanAboveHumpBlocksMid_join` | PROVED (hypotheses: passages of a tour, column `≤ n`, `N i = 0` only if rung `i` is not used) |
| (none) **every tour against the robot's price** | `fanAboveHumpBlocksMidEnd`; `fanAboveHumpBlocksMid_tour` | DEFINED; PROVED (hypotheses: ladder, positive, `n ≥ 1`, `u > 0`, rungs and links of one side between `u` and `15/4 u` times their size, `s`, `t` in columns `≤ n`, a tour) |
| (none) the robot: the long side in order; walks along a side; to the short side; its whole price | `fanAboveHumpBlocksMid_run`; `fanAboveHumpBlocksMid_along`; `fanAboveHumpBlocksMid_door`; `fanAboveHumpBlocksMid_robot` | PROVED (hypotheses: ladder, columns `≤ n`; for the first also a walk from the last long-side node, and rungs and short side known; the prices of the second and fourth for positive weights) |
| (none) prices of the same passages; raised links | `fanAboveHumpBlocksMid_cost`; `fanAboveHumpBlocksMid_raise` | PROVED (hypotheses: each link at most `κ` times the other weight; rungs not raised, side links raised by at most `D ≥ 0`, at most two passages) |
| (none) a walk pays for each new node; half of the sizes | `fanAboveHumpBlocksMid_arrive`; `fanAboveHumpBlocksMid_half` | PROVED (hypotheses: positive, a walk, a set of its nodes without the first one, `Λ ≥ 0` at most each link to the node; ladder, all links at least `u > 0` times their size, a tour, `s` in a column `≤ n`) |
| (none) an instance with given lower ends | `fanAboveHumpBlocksMid_instance` | PROVED (hypotheses: positive lower ends, ends) |
| (none) **what short links save and cost** (item (1)) | `fanAboveHumpBlocksMid_fill` | PROVED (hypotheses: `1 ≤ θ`, `ρ, δ ≥ 0`, rungs `> 0`, `0 < e ≤ e'`, ends, a plan for `e'`, `X` at most each tour for `e'`, `(2 ρ + 2 δ) D ≤ δ X`) |
| (none) **`ϑ` is a ratio** | `fanAboveHumpBlocksMid_theta` | PROVED (hypotheses: `1 ≤ θ`, positive lower ends, ends) |
| (none) **one long link in each gap, `ϑ ≤ 56/25`** | `fanAboveHumpBlocksMid_wide` | PROVED (hypotheses: `n ≥ 1`, `1 ≤ θ ≤ 56/25`, sizes, in each gap a side link of at least `25 θ / 56` of its size, ends) |
| (none) all sizes, what is lacking, an end off the short side | `fanAboveHumpBlocksMidSize`, `fanAboveHumpBlocksMidLack`, `fanAboveHumpBlocksMidOff`; `fanAboveHumpBlocksMid_raised`, `fanAboveHumpBlocksMid_size_nonneg` | DEFINED; PROVED (no hypotheses) |
| (none) **short links on both sides** (item (1)) | `fanAboveHumpBlocksMid_few` | PROVED (hypotheses: `n ≥ 4`, `1 ≤ θ ≤ 15/4`, sizes, both sides together lack at most `4 θ / 15 · Size / 164`, ends) |
| (none) the weights of such an instance | `fanAboveHumpBlocksMid_near` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, links of the other side between `4 θ / 15` of their size and their size, near) |
| (none) **one short side** (item (1)) | `fanAboveHumpBlocksMid_side` | PROVED (hypotheses: `n ≥ 1`, `1 ≤ θ ≤ 15/4`, side links `> 0`, links of the other side between `4 θ / 15` of their size and their size, `200 ·` short side `+ 150 ·` ends off it `≤ Size`, ends) |
| (none) one short side, and short links on the other | `fanAboveHumpBlocksMid_side_few` | PROVED (hypotheses: `n ≥ 1`, `1 ≤ θ ≤ 15/4`, sizes, `200 ·` short side `+ 150 ·` ends off it `≤ Size`, the other side lacks at most `4 θ / 15 · Size / 164`, ends) |
| (none) what is left, and that it was open before | `FanAboveHumpBlocksMidRun`, `FanAboveHumpBlocksMidLeft`; `fanAboveHumpBlocksMid_left_old` | DEFINED; PROVED (hypothesis: the case itself) |
| (none) **everything else is settled** | `fanAboveHumpBlocksMid_settled` | PROVED (hypotheses: `n ≥ 3`, `1 ≤ θ ≤ 15/4`, sizes, `x, y ≤ n`, two different nodes, not `FanAboveHumpBlocksMidLeft`) |
| (none) sums of sizes | `fanAboveHumpBlocksMid_powers`, `fanAboveHumpBlocksMid_outer`, `fanAboveHumpBlocksMid_inner` | PROVED (hypotheses: none, none, `n / 2 = h + 8`) |
| (none) **only `17` or `18` middle gaps matter** | `fanAboveHumpBlocksMid_window` | PROVED (hypotheses: `n ≠ 3`, `1 ≤ θ`, side links `> 0`, `FanAboveHumpBlocksMidLeft`) |
| (none) a family that leaves the open case | `fanAboveHumpBlocksMid_example` | PROVED (hypotheses: `n ≥ 3`, `1 ≤ θ ≤ 15/4`, links of the side `false` at most `1/200` of their size, those of the side `true` of full size, `s` and `t` on the side `false`) |
| (none) item (2): side links at least a quarter of their size, `ϑ ≤ 15/4`, for any `n ≥ 3` | none | NOT STATED as a result: no rule, no lower bound |
| (none) item (3) in the case `FanAboveHumpBlocksMidLeft` | none | NOT STATED: no rule, no lower bound |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY |

## What is not covered

1. **The case `FanAboveHumpBlocksMidLeft`** for `n ≥ 3`, `199/100 < ϑ ≤ 15/4`.  It contains, among others: short links of the middle gaps on both sides; one short side with an end on the other side in a middle column, or with a longer sum than `Size / 200`; one single link in the very middle that is much shorter than `4 ϑ / 15` of its size, for `ϑ > 56/25`; and `n = 3` with any link below `4 ϑ / 15` of its size (unless Result 2 or 3 applies).
2. **Item (2)**, for every `n ≥ 3`: only its instances outside `FanAboveHumpBlocksMidLeft` are settled.
3. **A lower bound for every rule**, or a family that forces ratios near `2`.
4. Rungs with other lower ends than their sizes, and side links longer than their size (Result 1 and `fanAboveHumpBlocksMid_theta` allow any positive lower ends).
5. `ϑ > 15/4`.
6. Factors other than `2` (`q ^ min(j, n - j)`, `q ≠ 2`).
7. The case `s = t`, and `n = 0`; `n = 1` and `n = 2` with side links of any length are `fanAboveHumpShortAll_one` and `fanAboveHumpShortBoth_two`.
8. The constants `1999/1000`, `1/164`, `1/200`, `3/4` and `8` are not optimised.  The parameter `ρ ≤ 1999/1000` of the rule in `fanAboveHumpBlocksMid_settled` depends on the instance.
9. The growing ladder; graphs that are not ladders; randomised algorithms; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpBlocksMid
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpTwo
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpShort
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEqual
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLong
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpAll
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpCross
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEven
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenFar
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenBoth
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpOddFar
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpOddBoth
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpBlocks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpWide

/-! ### The potential, column by column -/

/-- The potential on the growing half: `k` passages of the last gap, `β`: they are not joined to a rung. -/
noncomputable def fanAboveHumpBlocksMidUp (k : ℕ) (β : Bool) : ℝ := if k = 0 then 41 / 40 else if k = 1 then -(69 / 40) else if β then 19 / 20 else -(45 / 8)

/-- The potential on the falling half, read from the end; behind an unused gap it also contains `11/20` of the next rung. -/
noncomputable def fanAboveHumpBlocksMidDown (k : ℕ) (β : Bool) : ℝ := if k = 0 then 59 / 40 else if k = 1 then -(12 / 5) else if β then -(15 / 8) else -(33 / 4)

theorem fanAboveHumpBlocksMid_count (N : ℕ) {r : ℝ} (hr : 0 ≤ r) : N = 0 ∨ N = 1 ∨ 2 ≤ N ∧ 2 * r ≤ (N : ℝ) * r := by
  rcases Nat.lt_or_ge N 2 with h | h
  · omega
  · exact Or.inr (Or.inr ⟨h, mul_le_mul_of_nonneg_right (by exact_mod_cast h) hr⟩)

/-- One column on the growing half. -/
theorem fanAboveHumpBlocksMid_step_up {β β' : Bool} {k k' N : ℕ} {D P r r' b M : ℝ} (hk : k ≤ 2) (hk' : k' ≤ 2) (par : (k + N + k') % 2 = 0) (hβ : β' = true ↔ N = 0 ∧ (k = 0 ∨ β = true)) (hz : k' = 0 → β' = false)
    (P0 : 0 < P) (hr : 2 * P ≤ r ∧ r ≤ 15 / 4 * (2 * P)) (hr' : 4 * P ≤ r' ∧ r' ≤ 15 / 4 * (4 * P)) (hb : 2 * P ≤ b ∧ b ≤ 15 / 4 * (2 * P)) (hM : M ≤ b ∧ M ≤ r + r') (hD : D ≤ fanAboveHumpBlocksMidUp k β * P) :
    D + (M + 2 / 25 * (2 * P) - 39 / 20 * ((k' : ℝ) * b + (N : ℝ) * r)) ≤ fanAboveHumpBlocksMidUp k' β' * (2 * P) := by
  obtain ⟨r1, r2⟩ := hr; obtain ⟨r3, r4⟩ := hr'; obtain ⟨b1, b2⟩ := hb; obtain ⟨M1, M2⟩ := hM
  have c0 := fanAboveHumpBlocksMid_count N (r := r) (by linarith)
  unfold fanAboveHumpBlocksMidUp at hD ⊢
  have k3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have k3' : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
  rcases c0 with rfl | rfl | ⟨c, c'⟩ <;> rcases k3 with rfl | rfl | rfl <;> rcases k3' with rfl | rfl | rfl
  all_goals first
    | (exfalso; omega)
    | skip
  all_goals cases β <;> cases β'
  all_goals first
    | (exfalso; revert hβ hz; simp <;> omega)
    | (norm_num at hD ⊢; linarith)

/-- One column on the falling half. -/
theorem fanAboveHumpBlocksMid_step_down {β β' : Bool} {k k' N : ℕ} {D P r r' b M : ℝ} (hk : k ≤ 2) (hk' : k' ≤ 2) (par : (k + N + k') % 2 = 0) (hβ : β' = true ↔ N = 0 ∧ (k = 0 ∨ β = true)) (hz : k' = 0 → β' = false)
    (P0 : 0 < P) (hr : 2 * P ≤ r ∧ r ≤ 15 / 4 * (2 * P)) (hr' : 4 * P ≤ r' ∧ r' ≤ 15 / 4 * (4 * P)) (hb : 4 * P ≤ b ∧ b ≤ 15 / 4 * (4 * P)) (hM : M ≤ b ∧ M ≤ r + r') (hD : D ≤ fanAboveHumpBlocksMidDown k β * P + (if k = 0 then 11 / 20 else 0) * r) :
    D + (M + 2 / 25 * (4 * P) - 39 / 20 * ((k' : ℝ) * b + (N : ℝ) * r)) ≤ fanAboveHumpBlocksMidDown k' β' * (2 * P) + (if k' = 0 then 11 / 20 else 0) * r' := by
  obtain ⟨r1, r2⟩ := hr; obtain ⟨r3, r4⟩ := hr'; obtain ⟨b1, b2⟩ := hb; obtain ⟨M1, M2⟩ := hM
  have c0 := fanAboveHumpBlocksMid_count N (r := r) (by linarith)
  unfold fanAboveHumpBlocksMidDown at hD ⊢
  have k3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have k3' : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
  rcases c0 with rfl | rfl | ⟨c, c'⟩ <;> rcases k3 with rfl | rfl | rfl <;> rcases k3' with rfl | rfl | rfl
  all_goals first
    | (exfalso; omega)
    | skip
  all_goals cases β <;> cases β'
  all_goals first
    | (exfalso; revert hβ hz; simp <;> omega)
    | (norm_num at hD ⊢; linarith)

/-- The middle column of an even ladder. -/
theorem fanAboveHumpBlocksMid_step_even {β β' : Bool} {k k' N : ℕ} {D D' P r : ℝ} (hk : k ≤ 2) (hk' : k' ≤ 2) (par : (k + N + k') % 2 = 0) (join : N = 0 → (k = 0 ∨ β = true) → (k' = 0 ∨ β' = true) → False)
    (P0 : 0 < P) (hr : 2 * P ≤ r ∧ r ≤ 15 / 4 * (2 * P)) (hD : D ≤ fanAboveHumpBlocksMidUp k β * P) (hD' : D' ≤ fanAboveHumpBlocksMidDown k' β' * P + (if k' = 0 then 11 / 20 else 0) * r) : D + D' ≤ 39 / 20 * ((N : ℝ) * r) := by
  obtain ⟨r1, r2⟩ := hr
  have c0 := fanAboveHumpBlocksMid_count N (r := r) (by linarith)
  unfold fanAboveHumpBlocksMidUp at hD
  unfold fanAboveHumpBlocksMidDown at hD'
  have k3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have k3' : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
  rcases c0 with rfl | rfl | ⟨c, c'⟩ <;> rcases k3 with rfl | rfl | rfl <;> rcases k3' with rfl | rfl | rfl
  all_goals first
    | (exfalso; omega)
    | skip
  all_goals cases β <;> cases β'
  all_goals first
    | (exfalso; simp at join; done)
    | (norm_num at hD hD' ⊢; linarith)

set_option maxHeartbeats 1000000 in
/-- The middle gap of an odd ladder. -/
theorem fanAboveHumpBlocksMid_step_odd {β β' : Bool} {k k' l N N' : ℕ} {D D' P r r' b M : ℝ} (hk : k ≤ 2) (hk' : k' ≤ 2) (hl : l ≤ 2) (par : (k + N + l) % 2 = 0) (par' : (k' + N' + l) % 2 = 0)
    (j1 : l = 0 → N = 0 → (k = 0 ∨ β = true) → False) (j2 : l = 0 → N' = 0 → (k' = 0 ∨ β' = true) → False) (j3 : N = 0 → N' = 0 → (k = 0 ∨ β = true) → (k' = 0 ∨ β' = true) → False)
    (P0 : 0 < P) (hr : 2 * P ≤ r ∧ r ≤ 15 / 4 * (2 * P)) (hr' : 2 * P ≤ r' ∧ r' ≤ 15 / 4 * (2 * P)) (hb : 2 * P ≤ b ∧ b ≤ 15 / 4 * (2 * P)) (hM : M ≤ b ∧ M ≤ r + r')
    (hD : D ≤ fanAboveHumpBlocksMidUp k β * P) (hD' : D' ≤ fanAboveHumpBlocksMidDown k' β' * P + (if k' = 0 then 11 / 20 else 0) * r') :
    D + D' + (M + 2 / 25 * (2 * P)) ≤ 39 / 20 * ((N : ℝ) * r + (l : ℝ) * b + (N' : ℝ) * r') := by
  obtain ⟨r1, r2⟩ := hr; obtain ⟨r3, r4⟩ := hr'; obtain ⟨b1, b2⟩ := hb; obtain ⟨M1, M2⟩ := hM
  have c0 := fanAboveHumpBlocksMid_count N (r := r) (by linarith)
  have d0 := fanAboveHumpBlocksMid_count N' (r := r') (by linarith)
  have L : (k = 0 ∧ D ≤ 41 / 40 * P) ∨ (k = 1 ∧ D ≤ -(69 / 40) * P) ∨ (k = 2 ∧ β = true ∧ D ≤ 19 / 20 * P) ∨ (k = 2 ∧ D ≤ -(45 / 8) * P) := by
    unfold fanAboveHumpBlocksMidUp at hD
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> cases β <;> simp at hD ⊢ <;> first | exact hD | exact Or.inl hD
  have R : (k' = 0 ∧ D' ≤ 59 / 40 * P + 11 / 20 * r') ∨ (k' = 1 ∧ D' ≤ -(12 / 5) * P) ∨ (k' = 2 ∧ β' = true ∧ D' ≤ -(15 / 8) * P) ∨ (k' = 2 ∧ D' ≤ -(33 / 4) * P) := by
    unfold fanAboveHumpBlocksMidDown at hD'
    have : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
    rcases this with rfl | rfl | rfl <;> cases β' <;> simp at hD' ⊢ <;> first | exact hD' | exact Or.inl hD'
  clear hD hD'
  have l0 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases l0 with rfl | rfl | rfl <;> rcases L with ⟨rfl, x⟩ | ⟨rfl, x⟩ | ⟨rfl, q, x⟩ | ⟨rfl, x⟩ <;> rcases c0 with rfl | rfl | ⟨c, c'⟩
  all_goals first
    | (exfalso; clear par' j1 j2 j3; omega)
    | (exfalso; exact j1 rfl rfl (Or.inl rfl))
    | (exfalso; exact j1 rfl rfl (Or.inr q))
    | skip
  all_goals rcases R with ⟨rfl, y⟩ | ⟨rfl, y⟩ | ⟨rfl, v, y⟩ | ⟨rfl, y⟩ <;> rcases d0 with rfl | rfl | ⟨d, d'⟩
  all_goals first
    | (exfalso; clear par j1 j2 j3; omega)
    | (exfalso; exact j2 rfl rfl (Or.inl rfl))
    | (exfalso; exact j2 rfl rfl (Or.inr v))
    | (exfalso; exact j3 rfl rfl (Or.inl rfl) (Or.inl rfl))
    | (exfalso; exact j3 rfl rfl (Or.inl rfl) (Or.inr v))
    | (exfalso; exact j3 rfl rfl (Or.inr q) (Or.inl rfl))
    | (exfalso; exact j3 rfl rfl (Or.inr q) (Or.inr v))
    | skip
  all_goals clear par par' j1 j2 j3 hk hk' hl
  all_goals push_cast
  all_goals linarith

/-- **Not joined to a rung**: no rung is used at node `i`, nor at a node from which used gaps lead to `i` from the left. -/
def fanAboveHumpBlocksMidBare (k N : ℕ → ℕ) (i : ℕ) : Prop := ∀ i' ≤ i, (∀ g, i' ≤ g → g < i → k g ≠ 0) → N i' = 0

theorem fanAboveHumpBlocksMid_bare_zero {k N : ℕ → ℕ} : fanAboveHumpBlocksMidBare k N 0 ↔ N 0 = 0 :=
  ⟨fun h => h 0 le_rfl fun g _ h2 => absurd h2 (Nat.not_lt_zero g), fun h i' hi _ => by rw [Nat.le_zero.1 hi, h]⟩

theorem fanAboveHumpBlocksMid_bare_succ {k N : ℕ → ℕ} {i : ℕ} : fanAboveHumpBlocksMidBare k N (i + 1) ↔ N (i + 1) = 0 ∧ (k i = 0 ∨ fanAboveHumpBlocksMidBare k N i) := by
  constructor
  · refine fun h => ⟨h _ le_rfl fun g h1 h2 => by omega, or_iff_not_imp_left.2 fun hk i' hi hg => h i' (by omega) fun g h1 h2 => ?_⟩
    rcases Nat.lt_or_ge g i with h3 | h3
    · exact hg g h1 h3
    · rwa [show g = i by omega]
  · rintro ⟨h1, h2⟩ i' hi hg
    rcases Nat.lt_or_ge i i' with h3 | h3
    · rwa [show i' = i + 1 by omega]
    · exact (h2.resolve_left (hg i h3 (by omega))) i' h3 fun g g1 g2 => hg g g1 (by omega)

/-- The account of the columns before node `i`: what the robot pays there, a little of the sizes, less `39/20` times the passages. -/
noncomputable def fanAboveHumpBlocksMidSum (u : ℝ) (p : ℕ) (r b M : ℕ → ℝ) (k N : ℕ → ℕ) (i : ℕ) : ℝ :=
  r 0 + ∑ j ∈ Finset.range i, (M j + 2 / 25 * (u * 2 ^ (j + p)) - 39 / 20 * ((k j : ℝ) * b j + (N j : ℝ) * r j))

/-- **One half of the ladder** (`p = 0` growing, `p = 1` falling and read from the end): rungs `r`, long links `b`, the robot's prices `M`, passages `k` and `N`. -/
structure FanAboveHumpBlocksMidHalf (u : ℝ) (p m : ℕ) (r b M : ℕ → ℝ) (k N : ℕ → ℕ) : Prop where
  pos : 0 < u
  rung : ∀ i ≤ m, u * 2 ^ i ≤ r i ∧ r i ≤ 15 / 4 * (u * 2 ^ i)
  side : ∀ j < m, u * 2 ^ (j + p) ≤ b j ∧ b j ≤ 15 / 4 * (u * 2 ^ (j + p))
  least : ∀ j < m, M j ≤ b j ∧ M j ≤ r j + r (j + 1)
  few : ∀ j < m, k j ≤ 2
  start : 0 < m → (N 0 + k 0) % 2 = 0
  even : ∀ j, j + 1 < m → (k j + N (j + 1) + k (j + 1)) % 2 = 0
  join : ∀ j < m, k j = 0 → ¬fanAboveHumpBlocksMidBare k N j

theorem fanAboveHumpBlocksMid_sum_succ (u : ℝ) (p : ℕ) (r b M : ℕ → ℝ) (k N : ℕ → ℕ) (i : ℕ) :
    fanAboveHumpBlocksMidSum u p r b M k N (i + 1) = fanAboveHumpBlocksMidSum u p r b M k N i + (M i + 2 / 25 * (u * 2 ^ (i + p)) - 39 / 20 * ((k i : ℝ) * b i + (N i : ℝ) * r i)) := by
  unfold fanAboveHumpBlocksMidSum; rw [Finset.sum_range_succ]; ring

open Classical in
/-- **The potential on the growing half.** -/
theorem fanAboveHumpBlocksMid_up {u : ℝ} {m : ℕ} {r b M : ℕ → ℝ} {k N : ℕ → ℕ} (H : FanAboveHumpBlocksMidHalf u 0 m r b M k N) : ∀ j < m,
    fanAboveHumpBlocksMidSum u 0 r b M k N (j + 1) ≤ fanAboveHumpBlocksMidUp (k j) (decide (fanAboveHumpBlocksMidBare k N j)) * (u * 2 ^ j)
  | 0, hm => by
    have u0 := H.pos
    obtain ⟨r1, r2⟩ := H.rung 0 (Nat.zero_le _)
    obtain ⟨r3, r4⟩ := H.rung 1 hm
    obtain ⟨b1, b2⟩ := H.side 0 hm
    obtain ⟨M1, M2⟩ := H.least 0 hm
    have e0 := H.start hm
    have f0 := H.few 0 hm
    have j0 := H.join 0 hm
    rw [fanAboveHumpBlocksMid_bare_zero] at j0
    simp only [fanAboveHumpBlocksMid_bare_zero, fanAboveHumpBlocksMidSum, Finset.sum_range_one, Nat.zero_add, pow_zero, pow_one, mul_one, Nat.add_zero] at *
    have c0 := fanAboveHumpBlocksMid_count (N 0) (r := r 0) (by linarith)
    generalize N 0 = N0 at *
    generalize k 0 = k0 at *
    unfold fanAboveHumpBlocksMidUp
    have k3 : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 := by omega
    rcases c0 with rfl | rfl | ⟨c, c'⟩ <;> rcases k3 with rfl | rfl | rfl
    all_goals first
      | (exfalso; omega)
      | (norm_num; linarith)
      | (have : N0 ≠ 0 := by omega
         norm_num [this]; linarith)
  | j + 1, hm => by
    have ih := fanAboveHumpBlocksMid_up H j (by omega)
    have r0 := H.rung (j + 1) hm.le
    have r1 := H.rung (j + 1 + 1) hm
    have b0 := H.side (j + 1) hm
    have s1 : u * 2 ^ (j + 1) = 2 * (u * 2 ^ j) := by ring
    have s2 : u * 2 ^ (j + 1 + 1) = 4 * (u * 2 ^ j) := by ring
    rw [fanAboveHumpBlocksMid_sum_succ _ _ _ _ _ _ _ (j + 1)]
    simp only [Nat.add_zero, s1, s2] at r0 r1 b0 ⊢
    exact fanAboveHumpBlocksMid_step_up (H.few j (by omega)) (H.few _ hm) (H.even j hm) (by simp only [decide_eq_true_eq]; exact fanAboveHumpBlocksMid_bare_succ) (fun h => decide_eq_false (H.join _ hm h)) (mul_pos H.pos (by positivity)) r0 r1 b0 (H.least _ hm) ih

open Classical in
/-- **The potential on the falling half**, read from the end. -/
theorem fanAboveHumpBlocksMid_down {u : ℝ} {m : ℕ} {r b M : ℕ → ℝ} {k N : ℕ → ℕ} (H : FanAboveHumpBlocksMidHalf u 1 m r b M k N) : ∀ j < m,
    fanAboveHumpBlocksMidSum u 1 r b M k N (j + 1) ≤ fanAboveHumpBlocksMidDown (k j) (decide (fanAboveHumpBlocksMidBare k N j)) * (u * 2 ^ j) + (if k j = 0 then 11 / 20 else 0) * r (j + 1)
  | 0, hm => by
    have u0 := H.pos
    obtain ⟨r1, r2⟩ := H.rung 0 (Nat.zero_le _)
    obtain ⟨r3, r4⟩ := H.rung 1 hm
    obtain ⟨b1, b2⟩ := H.side 0 hm
    obtain ⟨M1, M2⟩ := H.least 0 hm
    have e0 := H.start hm
    have f0 := H.few 0 hm
    have j0 := H.join 0 hm
    rw [fanAboveHumpBlocksMid_bare_zero] at j0
    simp only [fanAboveHumpBlocksMid_bare_zero, fanAboveHumpBlocksMidSum, Finset.sum_range_one, Nat.zero_add, pow_zero, pow_one, mul_one] at *
    have c0 := fanAboveHumpBlocksMid_count (N 0) (r := r 0) (by linarith)
    generalize N 0 = N0 at *
    generalize k 0 = k0 at *
    unfold fanAboveHumpBlocksMidDown
    have k3 : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 := by omega
    rcases c0 with rfl | rfl | ⟨c, c'⟩ <;> rcases k3 with rfl | rfl | rfl
    all_goals first
      | (exfalso; omega)
      | (norm_num; linarith)
      | (have : N0 ≠ 0 := by omega
         norm_num [this]; linarith)
  | j + 1, hm => by
    have ih := fanAboveHumpBlocksMid_down H j (by omega)
    have r0 := H.rung (j + 1) hm.le
    have r1 := H.rung (j + 1 + 1) hm
    have b0 := H.side (j + 1) hm
    have s1 : u * 2 ^ (j + 1) = 2 * (u * 2 ^ j) := by ring
    have s2 : u * 2 ^ (j + 1 + 1) = 4 * (u * 2 ^ j) := by ring
    rw [fanAboveHumpBlocksMid_sum_succ _ _ _ _ _ _ _ (j + 1)]
    simp only [s1, s2] at r0 r1 b0 ⊢
    exact fanAboveHumpBlocksMid_step_down (H.few j (by omega)) (H.few _ hm) (H.even j hm) (by simp only [decide_eq_true_eq]; exact fanAboveHumpBlocksMid_bare_succ) (fun h => decide_eq_false (H.join _ hm h)) (mul_pos H.pos (by positivity)) r0 r1 b0 (H.least _ hm) ih

/-- A sum, its second part read from the end. -/
theorem fanAboveHumpBlocksMid_turn (p q : ℕ) (f : ℕ → ℝ) : ∑ j ∈ Finset.range (p + q), f j = ∑ j ∈ Finset.range p, f j + ∑ j ∈ Finset.range q, f (p + q - 1 - j) := by
  rw [Finset.sum_range_add, ← Finset.sum_range_reflect (fun x => f (p + x)) q]
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  have := Finset.mem_range.1 hj
  exact congrArg f (by omega)

open Classical in
/-- **The robot's price against the passages of any tour**, for every `n ≥ 1`: `r` the rungs, `b` the long side links, `M j` at most the long link of gap `j` and at most the two rungs next to it. -/
theorem fanAboveHumpBlocksMid_total {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) {r b M : ℕ → ℝ} {k N : ℕ → ℕ} (hr : ∀ i ≤ n, u * 2 ^ min i (n - i) ≤ r i ∧ r i ≤ 15 / 4 * (u * 2 ^ min i (n - i)))
    (hb : ∀ j < n, u * 2 ^ min j (n - j) ≤ b j ∧ b j ≤ 15 / 4 * (u * 2 ^ min j (n - j))) (hM : ∀ j < n, M j ≤ b j ∧ M j ≤ r j + r (j + 1)) (few : ∀ j, k j ≤ 2) (last : k n = 0)
    (par : ∀ i ≤ n, (N i + (if i = 0 then 0 else k (i - 1)) + k i) % 2 = 0)
    (join : ∀ i ≤ n, ¬(fanAboveHumpBlocksMidBare k N i ∧ fanAboveHumpBlocksMidBare (fun j => k (n - 1 - j)) (fun i => N (n - i)) (n - i))) :
    r 0 + r n + ∑ j ∈ Finset.range n, (M j + 2 / 25 * (u * 2 ^ min j (n - j))) ≤ 39 / 20 * (∑ j ∈ Finset.range n, (k j : ℝ) * b j + ∑ i ∈ Finset.range (n + 1), (N i : ℝ) * r i) := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    obtain ⟨r1, r2⟩ := hr 0 (by omega)
    obtain ⟨r3, r4⟩ := hr 1 (by omega)
    obtain ⟨b1, b2⟩ := hb 0 (by omega)
    obtain ⟨M1, M2⟩ := hM 0 (by omega)
    have p0 := par 0 (by omega)
    have p1 := par 1 (by omega)
    have f0 := few 0
    have j0 := join 0 (by omega)
    have j1 := join (0 + 1) (by omega)
    simp only [fanAboveHumpBlocksMid_bare_zero, fanAboveHumpBlocksMid_bare_succ (i := 0), show (1 : ℕ) - 0 = 0 + 1 from rfl, show 1 - (0 + 1) = 0 from rfl, last] at j0 j1 p1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self, Nat.zero_min, Nat.min_zero, pow_zero, mul_one, zero_add, ite_true, one_ne_zero, ite_false, Nat.add_zero] at *
    have c0 := fanAboveHumpBlocksMid_count (N 0) (r := r 0) (by linarith)
    have c1 := fanAboveHumpBlocksMid_count (N 1) (r := r 1) (by linarith)
    have k3 : k 0 = 0 ∨ k 0 = 1 ∨ k 0 = 2 := by omega
    rcases c0 with c | c | ⟨c, c'⟩ <;> rcases k3 with q | q | q <;> rcases c1 with d | d | ⟨d, d'⟩
    all_goals first
      | (exfalso; omega)
      | (exfalso; simp [c, d, q] at j0; done)
      | (exfalso; simp [c, d, q] at j1; done)
      | skip
    all_goals rw [q]
    all_goals try rw [c]
    all_goals try rw [d]
    all_goals push_cast
    all_goals linarith
  -- the two halves
  have k1 : ∀ {j}, k (n - 1 - j) = 0 → j < n → fanAboveHumpBlocksMidBare (fun j => k (n - 1 - j)) (fun i => N (n - i)) j → False := fun {j} h hj hB => by
    refine join (n - j) (by omega) ⟨?_, by rwa [show n - (n - j) = j by omega]⟩
    rw [show n - j = n - 1 - j + 1 by omega, fanAboveHumpBlocksMid_bare_succ]
    refine ⟨?_, Or.inl h⟩
    have := hB j le_rfl fun g h1 h2 => by omega
    simpa [show n - 1 - j + 1 = n - j by omega] using this
  have k2 : ∀ {j}, k j = 0 → j < n → fanAboveHumpBlocksMidBare k N j → False := fun {j} h hj hB => by
    refine join j (by omega) ⟨hB, ?_⟩
    rw [show n - j = n - 1 - j + 1 by omega, fanAboveHumpBlocksMid_bare_succ]
    have := hB j le_rfl fun g h1 h2 => by omega
    exact ⟨by simpa [show n - (n - 1 - j + 1) = j by omega] using this, Or.inl (by simpa [show n - 1 - (n - 1 - j) = j by omega] using h)⟩
  have halves : ∀ m, 2 * m ≤ n → FanAboveHumpBlocksMidHalf u 0 m r b M k N ∧ FanAboveHumpBlocksMidHalf u 1 m (fun i => r (n - i)) (fun j => b (n - 1 - j)) (fun j => M (n - 1 - j)) (fun j => k (n - 1 - j)) (fun i => N (n - i)) := fun m hm => by
    refine ⟨⟨hu, fun i hi => ?_, fun j hj => ?_, fun j hj => hM j (by omega), fun j _ => few j, fun h => ?_, fun j hj => ?_, fun j hj h => k2 h (by omega)⟩, ⟨hu, fun i hi => ?_, fun j hj => ?_, fun j hj => ?_, fun j _ => few _, fun h => ?_, fun j hj => ?_, fun j hj h => k1 h (by omega)⟩⟩
    · have := hr i (by omega); rwa [show min i (n - i) = i by omega] at this
    · have := hb j (by omega); rwa [show min j (n - j) = j + 0 by omega] at this
    · have := par 0 (by omega); simpa using this
    · have := par (j + 1) (by omega); simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at this; omega
    · have := hr (n - i) (by omega); rwa [show min (n - i) (n - (n - i)) = i by omega] at this
    · have := hb (n - 1 - j) (by omega); rwa [show min (n - 1 - j) (n - (n - 1 - j)) = j + 1 by omega] at this
    · have := hM (n - 1 - j) (by omega)
      rw [show n - 1 - j + 1 = n - j by omega, show n - 1 - j = n - (j + 1) by omega] at this
      exact ⟨by rw [show n - 1 - j = n - (j + 1) by omega]; exact this.1, by rw [show n - 1 - j = n - (j + 1) by omega]; linarith [this.2]⟩
    · have := par n le_rfl; rw [ite_eq_right (by omega), last] at this; simpa using this
    · have := par (n - (j + 1)) (by omega)
      rw [ite_eq_right (by omega), show n - (j + 1) - 1 = n - 1 - (j + 1) by omega, show k (n - (j + 1)) = k (n - 1 - j) by congr 1; omega] at this
      show (k (n - 1 - j) + N (n - (j + 1)) + k (n - 1 - (j + 1))) % 2 = 0
      omega
  have pw : ∀ m, u * 2 ^ (m + 1) = 2 * (u * 2 ^ m) := fun m => by ring
  obtain ⟨m, o⟩ : ∃ m, n = m + 1 + (m + 1) ∨ n = m + 1 + 1 + (m + 1) := ⟨n / 2 - 1, by omega⟩
  obtain ⟨H, H'⟩ := halves (m + 1) (by omega)
  have A := fanAboveHumpBlocksMid_up H m (by omega)
  have B := fanAboveHumpBlocksMid_down H' m (by omega)
  have P0 : 0 < u * 2 ^ m := mul_pos hu (by positivity)
  have r0 := H.rung (m + 1) le_rfl
  have r1 := H'.rung (m + 1) le_rfl
  rw [pw] at r0 r1
  have left : N (m + 1) = 0 → (k m = 0 ∨ decide (fanAboveHumpBlocksMidBare k N m) = true) → fanAboveHumpBlocksMidBare k N (m + 1) := fun h1 h2 => fanAboveHumpBlocksMid_bare_succ.2 ⟨h1, by simpa using h2⟩
  have right : N (n - (m + 1)) = 0 → (k (n - 1 - m) = 0 ∨ decide (fanAboveHumpBlocksMidBare (fun j => k (n - 1 - j)) (fun i => N (n - i)) m) = true) → fanAboveHumpBlocksMidBare (fun j => k (n - 1 - j)) (fun i => N (n - i)) (m + 1) := fun h1 h2 => fanAboveHumpBlocksMid_bare_succ.2 ⟨h1, by simpa using h2⟩
  have eL : fanAboveHumpBlocksMidSum u 0 r b M k N (m + 1) = r 0 + (∑ j ∈ Finset.range (m + 1), (M j + 2 / 25 * (u * 2 ^ min j (n - j))) - 39 / 20 * (∑ j ∈ Finset.range (m + 1), (k j : ℝ) * b j + ∑ j ∈ Finset.range (m + 1), (N j : ℝ) * r j)) := by
    unfold fanAboveHumpBlocksMidSum
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    have := Finset.mem_range.1 hj
    rw [show min j (n - j) = j + 0 by omega]
  have eR : fanAboveHumpBlocksMidSum u 1 (fun i => r (n - i)) (fun j => b (n - 1 - j)) (fun j => M (n - 1 - j)) (fun j => k (n - 1 - j)) (fun i => N (n - i)) (m + 1) = r n + (∑ j ∈ Finset.range (m + 1), (M (n - 1 - j) + 2 / 25 * (u * 2 ^ min (n - 1 - j) (n - (n - 1 - j)))) - 39 / 20 * (∑ j ∈ Finset.range (m + 1), (k (n - 1 - j) : ℝ) * b (n - 1 - j) + ∑ j ∈ Finset.range (m + 1), (N (n - j) : ℝ) * r (n - j))) := by
    unfold fanAboveHumpBlocksMidSum
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    have := Finset.mem_range.1 hj
    rw [show min (n - 1 - j) (n - (n - 1 - j)) = j + 1 by omega]
  rcases o with o | o
  · have g1 := fanAboveHumpBlocksMid_turn (m + 1) (m + 1) fun j => M j + 2 / 25 * (u * 2 ^ min j (n - j))
    have g2 := fanAboveHumpBlocksMid_turn (m + 1) (m + 1) fun j => (k j : ℝ) * b j
    have g3 := fanAboveHumpBlocksMid_turn (m + 1 + 1) (m + 1) fun j => (N j : ℝ) * r j
    rw [← o] at g1 g2
    rw [show m + 1 + 1 + (m + 1) = n + 1 by omega, Finset.sum_range_succ _ (m + 1), Nat.add_sub_cancel] at g3
    have e1 : n - (m + 1) = m + 1 := by omega
    have := fanAboveHumpBlocksMid_step_even (N := N (m + 1)) (H.few m (by omega)) (H'.few m (by omega)) (by
      have := par (m + 1) (by omega)
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at this
      show (k m + N (m + 1) + k (n - 1 - m)) % 2 = 0
      rw [show n - 1 - m = m + 1 by omega]; omega) (fun h1 h2 h3 => join (m + 1) (by omega) ⟨left h1 h2, by rw [e1]; exact right (by rw [e1]; exact h1) h3⟩) P0 r0 A (by simpa only [e1] using B)
    rw [eL, eR] at this
    rw [g1, g2, g3]
    linarith
  · have g1 := fanAboveHumpBlocksMid_turn (m + 1 + 1) (m + 1) fun j => M j + 2 / 25 * (u * 2 ^ min j (n - j))
    have g2 := fanAboveHumpBlocksMid_turn (m + 1 + 1) (m + 1) fun j => (k j : ℝ) * b j
    have g3 := fanAboveHumpBlocksMid_turn (m + 1 + 1 + 1) (m + 1) fun j => (N j : ℝ) * r j
    rw [← o, Finset.sum_range_succ _ (m + 1)] at g1 g2
    rw [show m + 1 + 1 + 1 + (m + 1) = n + 1 by omega, Finset.sum_range_succ _ (m + 1 + 1), Finset.sum_range_succ _ (m + 1), Nat.add_sub_cancel] at g3
    have e1 : n - (m + 1) = m + 1 + 1 := by omega
    have e2 : n - 1 - m = m + 1 + 1 := by omega
    have e3 : min (m + 1) (n - (m + 1)) = m + 1 := by omega
    have b0 := hb (m + 1) (by omega)
    rw [e3, pw] at b0
    simp only [e1] at r1
    rw [e1, e2] at right
    have := fanAboveHumpBlocksMid_step_odd (N := N (m + 1)) (N' := N (m + 1 + 1)) (l := k (m + 1)) (M := M (m + 1)) (H.few m (by omega)) (H'.few m (by omega)) (few _) (by
      have := par (m + 1) (by omega)
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at this; omega) (by
      have := par (m + 1 + 1) (by omega)
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at this
      show (k (n - 1 - m) + N (m + 1 + 1) + k (m + 1)) % 2 = 0
      rw [e2]; omega)
      (fun h0 h1 h2 => k2 h0 (by omega) (left h1 h2))
      (fun h0 h1 h2 => join (m + 1 + 1) (by omega) ⟨fanAboveHumpBlocksMid_bare_succ.2 ⟨h1, Or.inl h0⟩, by rw [show n - (m + 1 + 1) = m + 1 by omega]; exact right h1 (by simpa only [e2] using h2)⟩)
      (fun h0 h1 h2 h3 => join (m + 1 + 1) (by omega) ⟨fanAboveHumpBlocksMid_bare_succ.2 ⟨h1, Or.inr (left h0 h2)⟩, by rw [show n - (m + 1 + 1) = m + 1 by omega]; exact right h1 (by simpa only [e2] using h3)⟩)
      P0 r0 r1 b0 (hM (m + 1) (by omega)) A (by simpa only [e1] using B)
    rw [eL, eR] at this
    rw [g1, g2, g3, e3, pw]
    linarith

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K n : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {p q : V}

/-! ### Every tour, seen from the long side -/

omit [DecidableEq V] in
/-- **At each node of a side, used gaps lead to a rung**, or to an end of the tour. -/
theorem fanAboveHumpBlocksMid_join {s t : Bool × ℕ} {m : Bool → ℕ → ℕ} {ν N : ℕ → ℕ} (u : FanAboveHumpUse n s t m ν) (b : Bool) (hN : ∀ i, N i = 0 → ν i = 0) {i : ℕ} (hi : i ≤ n) :
    ¬(fanAboveHumpBlocksMidBare (m b) N i ∧ fanAboveHumpBlocksMidBare (fun j => m b (n - 1 - j)) (fun i => N (n - i)) (n - i)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨U, hU⟩ : ∃ U : Bool → ℕ → Prop, ∀ a j, U a j ↔ a = b ∧ j ≤ n ∧ ∀ g, min i j ≤ g → g < max i j → m b g ≠ 0 := ⟨_, fun _ _ => Iff.rfl⟩
  have bare : ∀ j, U b j → N j = 0 := fun j h => by
    obtain ⟨-, hj, h⟩ := (hU _ _).1 h
    rcases Nat.le_total j i with k | k
    · exact h1 j k fun g g1 g2 => h g (by omega) (by omega)
    · have := h2 (n - j) (by omega) fun g g1 g2 => h (n - 1 - g) (by omega) (by omega)
      simpa only [show n - (n - j) = j by omega] using this
  have cl : FanStatesClosed m ν U := by
    refine ⟨fun a j hj => ?_, fun j hj => ?_⟩
    · have jn := u.inside.1 a j hj
      rw [hU, hU]
      constructor
      · rintro ⟨rfl, -, h⟩
        refine ⟨rfl, by omega, fun g g1 g2 => ?_⟩
        by_cases e : g = j
        · rwa [e]
        · exact h g (by omega) (by omega)
      · rintro ⟨rfl, -, h⟩
        refine ⟨rfl, by omega, fun g g1 g2 => ?_⟩
        by_cases e : g = j
        · rwa [e]
        · exact h g (by omega) (by omega)
    · have nb : ¬U b j := fun h => hj (hN j (bare j h))
      have na : ¬U (!b) j := fun h => by have := ((hU _ _).1 h).1; cases b <;> simp at this
      cases b
      · exact iff_of_false nb na
      · exact iff_of_false na nb
  have h := u.all U cl b i (!b) i hi hi
  have h3 : U b i := (hU _ _).2 ⟨rfl, hi, fun g g1 g2 => by omega⟩
  have := ((hU _ _).1 (h.1 h3)).1
  cases b <;> simp at this

/-- The rung at an end of the tour, if this end lies on the side `b`. -/
noncomputable def fanAboveHumpBlocksMidEnd (b : Bool) (f : ℕ → ℝ) (s : Bool × ℕ) : ℝ := if s.1 = b then f s.2 else 0

/-- **Every tour of a ladder whose links on the side `b` have about their size** (`u` times the size, up to the factor `15/4`; rungs too): any links on the other side. -/
theorem fanAboveHumpBlocksMid_tour (H : RungsLadder G B n c) (nn : ∀ x y, BranchLink G B x y → 0 ≤ w s(x, y)) (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) (b : Bool)
    (hr : ∀ i ≤ n, u * 2 ^ min i (n - i) ≤ rungsRung c w i ∧ rungsRung c w i ≤ 15 / 4 * (u * 2 ^ min i (n - i))) (hb : ∀ j < n, u * 2 ^ min j (n - j) ≤ rungsSide c w b j ∧ rungsSide c w b j ≤ 15 / 4 * (u * 2 ^ min j (n - j)))
    {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) {Q : List V} (hQ : ModesTour G B (c s.1 s.2) (c t.1 t.2) Q) :
    rungsRung c w 0 + rungsRung c w n + ∑ j ∈ Finset.range n, min (rungsSide c w b j) (rungsRung c w j + rungsRung c w (j + 1)) + 2 / 25 * u * ∑ j ∈ Finset.range n, (2 : ℝ) ^ min j (n - j) ≤
      39 / 20 * (walkWeight w Q + fanAboveHumpBlocksMidEnd b (rungsRung c w) s + fanAboveHumpBlocksMidEnd b (rungsRung c w) t) := by
  obtain ⟨m, ν, U, n2, m2, hT⟩ := fanAboveHump_use H hs ht hQ
  have cost := hT w nn
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ i, N i = ν i + (if (b, i) = s then 1 else 0) + if (b, i) = t then 1 else 0 := ⟨_, fun _ => rfl⟩
  have key := fanAboveHumpBlocksMid_total hn hu (k := m b) (N := N) (M := fun j => min (rungsSide c w b j) (rungsRung c w j + rungsRung c w (j + 1))) hr hb (fun j _ => ⟨min_le_left _ _, min_le_right _ _⟩) (m2 b) (by
    by_contra h; exact absurd (U.inside.1 b n h) (lt_irrefl _)) (fun i _ => by
    have := U.even (b, i)
    rw [Nat.even_iff] at this
    unfold fanStatesDeg at this
    simp only [Prod.mk.eta] at this
    rw [hN]
    generalize (if (b, i) = s then 1 else 0) = z1 at *
    generalize (if (b, i) = t then 1 else 0) = z2 at *
    omega) fun i hi => fanAboveHumpBlocksMid_join U b (fun i h => by rw [hN] at h; omega) hi
  have ends : ∀ z : Bool × ℕ, z.2 ≤ n → ∑ i ∈ Finset.range (n + 1), (if (b, i) = z then (1 : ℝ) else 0) * rungsRung c w i = fanAboveHumpBlocksMidEnd b (rungsRung c w) z := fun z hz => by
    obtain ⟨a, x⟩ := z
    unfold fanAboveHumpBlocksMidEnd
    by_cases h : a = b
    · subst h
      rw [Finset.sum_eq_single x (fun i _ h => by rw [ite_eq_right (fun e => h (congrArg Prod.snd e)), zero_mul]) fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hz)) h]
      simp
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (fun e => h (congrArg Prod.fst e).symm), zero_mul]
  have split : ∑ i ∈ Finset.range (n + 1), (N i : ℝ) * rungsRung c w i = ∑ i ∈ Finset.range (n + 1), (ν i : ℝ) * rungsRung c w i + fanAboveHumpBlocksMidEnd b (rungsRung c w) s + fanAboveHumpBlocksMidEnd b (rungsRung c w) t := by
    rw [← ends s hs, ← ends t ht, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hN]; push_cast; ring
  have low : ∑ j ∈ Finset.range n, (m b j : ℝ) * rungsSide c w b j + ∑ i ∈ Finset.range (n + 1), (ν i : ℝ) * rungsRung c w i ≤ fanStatesCost n c w m ν := by
    unfold fanStatesCost
    refine add_le_add_left (Finset.sum_le_sum fun j hj => ?_) _
    have pos : ∀ a, 0 ≤ (m a j : ℝ) * rungsSide c w a j := fun a => mul_nonneg (Nat.cast_nonneg _) (nn _ _ (H.side a (Finset.mem_range.1 hj)))
    cases b
    · linarith [pos true]
    · linarith [pos false]
  rw [split, Finset.sum_add_distrib] at key
  have e : ∑ j ∈ Finset.range n, 2 / 25 * (u * (2 : ℝ) ^ min j (n - j)) = 2 / 25 * u * ∑ j ∈ Finset.range n, (2 : ℝ) ^ min j (n - j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e] at key
  linarith

/-! ### The robot walks along the short side, then visits the long side in order -/

omit [DecidableEq V] in
/-- **The long side in order**: if the rungs and the short side are known, the robot goes from each node of the long side to the next one on the cheaper of two ways. -/
theorem fanAboveHumpBlocksMid_run (H : RungsLadder G B n c) (b : Bool) {ρ α : ℕ → ℝ} {T : List V} (hT : LooksWay G B (c b n) q T) : ∀ d j, j + d = n → ∀ Kn : (Sym2 V → ℝ) → Prop,
    (∀ w, Kn w → (∀ i ≤ n, rungsRung c w i = ρ i) ∧ ∀ i < n, rungsSide c w (!b) i = α i) →
    FanAboveEndPlan G B Kn (c b j) q (fun v => ∃ i, j ≤ i ∧ i ≤ n ∧ v = c b i) fun w => ∑ i ∈ Finset.Ico j n, min (rungsSide c w b i) (rungsRung c w i + rungsSide c w (!b) i + rungsRung c w (i + 1)) + walkWeight w T
  | 0, j, hj, Kn, _ => by
    obtain rfl : j = n := hj
    refine fanAboveEnd_fixed hT (fun v hv => ?_) fun w _ => by simp
    obtain ⟨i, h1, h2, rfl⟩ := hv
    rw [show i = j by omega]; exact List.mem_of_mem_head? hT.head
  | d + 1, j, hj, Kn, known => by
    have jn : j < n := by omega
    have one : LooksWay G B (c b j) (c b j) [c b j] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ jn.le⟩
    refine fanAboveEnd_after one (U₁ := fun v => ∃ i, j ≤ i ∧ i ≤ n ∧ v = c b i) (fun ν => ?_) fun v hv => Or.inr hv
    have seen : ∀ w, (Kn w ∧ ∀ e, (∃ x ∈ [c b j], x ∈ e) → w e = ν e) → rungsSide c w b j = ν s(c b j, c b (j + 1)) := fun w hw => hw.2 _ ⟨c b j, List.mem_singleton_self _, by simp⟩
    have sum : ∀ w, ∑ i ∈ Finset.Ico j n, min (rungsSide c w b i) (rungsRung c w i + rungsSide c w (!b) i + rungsRung c w (i + 1)) = min (rungsSide c w b j) (rungsRung c w j + rungsSide c w (!b) j + rungsRung c w (j + 1)) + ∑ i ∈ Finset.Ico (j + 1) n, min (rungsSide c w b i) (rungsRung c w i + rungsSide c w (!b) i + rungsRung c w (i + 1)) := fun w => Finset.sum_eq_sum_Ico_succ_bot jn _
    have z : ∀ w : Sym2 V → ℝ, walkWeight w [c b j] = 0 := fun w => by simp [walkWeight]
    have go : ∀ L : List V, LooksWay G B (c b j) (c b (j + 1)) L → (∀ w, (Kn w ∧ ∀ e, (∃ x ∈ [c b j], x ∈ e) → w e = ν e) → walkWeight w L ≤ min (rungsSide c w b j) (rungsRung c w j + rungsSide c w (!b) j + rungsRung c w (j + 1))) →
        FanAboveEndPlan G B (fun w => Kn w ∧ ∀ e, (∃ x ∈ [c b j], x ∈ e) → w e = ν e) (c b j) q (fun v => ∃ i, j ≤ i ∧ i ≤ n ∧ v = c b i) fun w => ∑ i ∈ Finset.Ico j n, min (rungsSide c w b i) (rungsRung c w i + rungsSide c w (!b) i + rungsRung c w (i + 1)) + walkWeight w T - walkWeight w [c b j] := fun L hL hc => by
      refine fanAboveEnd_after hL (U₁ := fun v => ∃ i, j + 1 ≤ i ∧ i ≤ n ∧ v = c b i) (fun ν' => ?_) fun v hv => ?_
      · refine (fanAboveHumpBlocksMid_run H b hT d (j + 1) (by omega) Kn known).mono (fun w hw => hw.1.1) (fun v hv => hv) fun w hw => ?_
        have := hc w hw.1
        rw [sum, z]; linarith
      · obtain ⟨i, h1, h2, rfl⟩ := hv
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact Or.inl (List.mem_of_mem_head? hL.head)
        · exact Or.inr ⟨i, h1, h2, rfl⟩
    by_cases h : ν s(c b j, c b (j + 1)) ≤ ρ j + α j + ρ (j + 1)
    · refine go _ (rungs_pair (H.side b jn)) fun w hw => ?_
      obtain ⟨k1, k2⟩ := known w hw.1
      rw [rungs_pair_weight, k1 j jn.le, k1 (j + 1) jn, k2 j jn, seen w hw, min_eq_left h]
      exact (seen w hw).le
    · have k3 := H.rung (!b) (show j + 1 ≤ n from jn)
      rw [Bool.not_not] at k3
      obtain ⟨L₁, a1, a2, -⟩ := longRungs_glue (rungs_pair (H.rung b jn.le)) (rungs_pair (H.side (!b) jn))
      obtain ⟨L, b1, b2, -⟩ := longRungs_glue a1 (rungs_pair k3)
      refine go L b1 fun w hw => ?_
      obtain ⟨k1, k2⟩ := known w hw.1
      have e1 := rungs_rung (c := c) w b j
      have e2 := rungs_rung (c := c) w (!b) (j + 1)
      rw [Bool.not_not] at e2
      rw [b2, a2, rungs_pair_weight, rungs_pair_weight, rungs_pair_weight, e1, e2, show w s(c (!b) j, c (!b) (j + 1)) = rungsSide c w (!b) j from rfl]
      refine le_min ?_ le_rfl
      rw [k1 j jn.le, k1 (j + 1) jn, k2 j jn, seen w hw]
      exact (not_le.1 h).le

omit [DecidableEq V] in
/-- A walk along a side. -/
theorem fanAboveHumpBlocksMid_along (H : RungsLadder G B n c) (a : Bool) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ∃ l, LooksWay G B (c a i) (c a j) l ∧ (∀ k, min i j ≤ k → k ≤ max i j → c a k ∈ l) ∧ ∀ w : Sym2 V → ℝ, (∀ x y, BranchLink G B x y → 0 ≤ w s(x, y)) → walkWeight w l ≤ ∑ k ∈ Finset.range n, rungsSide c w a k := by
  have key : ∀ i j, i ≤ j → j ≤ n → ∃ l, LooksWay G B (c a i) (c a j) l ∧ (∀ k, i ≤ k → k ≤ j → c a k ∈ l) ∧ ∀ w : Sym2 V → ℝ, (∀ x y, BranchLink G B x y → 0 ≤ w s(x, y)) → walkWeight w l ≤ ∑ k ∈ Finset.range n, rungsSide c w a k := fun i j h hj => by
    obtain ⟨l, h1, h2, h3⟩ := fanAbove_up H a h hj
    refine ⟨l, h1, h3, fun w nn => ?_⟩
    rw [h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [Finset.mem_Ico] at hk; exact Finset.mem_range.2 (by omega)) fun k hk _ => nn _ _ (H.side a (Finset.mem_range.1 hk))
  rcases Nat.le_total i j with h | h
  · obtain ⟨l, h1, h2, h3⟩ := key i j h hj
    exact ⟨l, h1, fun k k1 k2 => h2 k (by omega) (by omega), h3⟩
  · obtain ⟨l, h1, h2, h3⟩ := key j i h hi
    exact ⟨l.reverse, ladders_reverse h1, fun k k1 k2 => List.mem_reverse.2 (h2 k (by omega) (by omega)), fun w nn => by rw [looks_reverse]; exact h3 w nn⟩

omit [DecidableEq V] in
/-- From a node to the side `a`, and back. -/
theorem fanAboveHumpBlocksMid_door (H : RungsLadder G B n c) (a : Bool) {z : Bool × ℕ} (hz : z.2 ≤ n) :
    ∃ l l', LooksWay G B (c z.1 z.2) (c a z.2) l ∧ LooksWay G B (c a z.2) (c z.1 z.2) l' ∧ ∀ w : Sym2 V → ℝ, walkWeight w l = fanAboveHumpBlocksMidEnd (!a) (rungsRung c w) z ∧ walkWeight w l' = fanAboveHumpBlocksMidEnd (!a) (rungsRung c w) z := by
  obtain ⟨b, x⟩ := z
  dsimp only at hz ⊢
  unfold fanAboveHumpBlocksMidEnd
  by_cases h : b = a
  · subst h
    have one : LooksWay G B (c b x) (c b x) [c b x] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ hz⟩
    refine ⟨_, _, one, one, fun w => ?_⟩
    have : ¬b = !b := by cases b <;> simp
    simp [walkWeight, this]
  · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
    have k := H.rung (!a) hz
    rw [Bool.not_not] at k
    refine ⟨_, _, rungs_pair k, rungs_pair (H.rung a hz), fun w => ?_⟩
    have e := rungs_rung (c := c) w (!a) x
    rw [Bool.not_not] at e
    rw [rungs_pair_weight, rungs_pair_weight, e, rungs_rung (c := c) w a x, ite_eq_left rfl]
    exact ⟨rfl, rfl⟩

omit [DecidableEq V] in
/-- **The robot's price**: at most four passages of the short side. -/
theorem fanAboveHumpBlocksMid_robot (H : RungsLadder G B n c) (a : Bool) {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) :
    ∃ W, ModesOnline W ∧ ∀ w, ModesTour G B (c s.1 s.2) (c t.1 t.2) (W w) ∧ ((∀ x y, BranchLink G B x y → 0 ≤ w s(x, y)) → walkWeight w (W w) ≤ rungsRung c w 0 + rungsRung c w n + ∑ j ∈ Finset.range n, min (rungsSide c w (!a) j) (rungsRung c w j + rungsRung c w (j + 1)) +
      4 * ∑ j ∈ Finset.range n, rungsSide c w a j + fanAboveHumpBlocksMidEnd (!a) (rungsRung c w) s + fanAboveHumpBlocksMidEnd (!a) (rungsRung c w) t) := by
  obtain ⟨l0, _, a0, _, a1⟩ := fanAboveHumpBlocksMid_door H a hs
  obtain ⟨_, l1, _, b0, b1⟩ := fanAboveHumpBlocksMid_door H a ht
  obtain ⟨l2, c0, -, c2⟩ := fanAboveHumpBlocksMid_along H a hs le_rfl
  obtain ⟨l3, d0, d1, d2⟩ := fanAboveHumpBlocksMid_along H a (le_refl n) (Nat.zero_le n)
  obtain ⟨l4, e0, -, e2⟩ := fanAboveHumpBlocksMid_along H a (le_refl n) ht
  obtain ⟨L1, f0, f1, -⟩ := longRungs_glue a0 c0
  obtain ⟨L2, g0, g1, g2⟩ := longRungs_glue f0 d0
  obtain ⟨L, h0, h1, h2⟩ := longRungs_glue g0 (rungs_pair (H.rung a (Nat.zero_le n)))
  have k := H.rung (!a) (le_refl n)
  rw [Bool.not_not] at k
  obtain ⟨T1, i0, i1, -⟩ := longRungs_glue (rungs_pair k) e0
  obtain ⟨T, j0, j1, -⟩ := longRungs_glue i0 b0
  have on : ∀ i ≤ n, c a i ∈ L := fun i hi => (h2 _).2 (Or.inl ((g2 _).2 (Or.inr (d1 i (by omega) (by omega)))))
  obtain ⟨W, w1, w2⟩ : FanAboveEndPlan G B (fun w => ∀ x y, BranchLink G B x y → 0 ≤ w s(x, y)) (c s.1 s.2) (c t.1 t.2) (fun v => v ∈ B) fun w => walkWeight w L + (∑ j ∈ Finset.Ico 0 n, min (rungsSide c w (!a) j) (rungsRung c w j + rungsSide c w (!!a) j + rungsRung c w (j + 1)) + walkWeight w T) := by
    refine fanAboveEnd_after h0 (U₁ := fun v => ∃ i, 0 ≤ i ∧ i ≤ n ∧ v = c (!a) i) (fun ν => ?_) fun v hv => ?_
    · refine (fanAboveHumpBlocksMid_run H (!a) (ρ := fun i => ν s(c false i, c true i)) (α := fun i => ν s(c a i, c a (i + 1))) j0 n 0 (Nat.zero_add n) (fun w => (∀ x y, BranchLink G B x y → 0 ≤ w s(x, y)) ∧ ∀ e, (∃ x ∈ L, x ∈ e) → w e = ν e) fun w hw => ⟨fun i hi => hw.2 _ ⟨c a i, on i hi, by cases a <;> simp⟩, fun i hi => ?_⟩).mono (fun w hw => hw) (fun v hv => hv) fun w _ => by linarith
      rw [Bool.not_not]; exact hw.2 _ ⟨c a i, on i hi.le, by simp⟩
    · obtain ⟨b, i, hi, rfl⟩ := (H.mem v).1 hv
      by_cases h : b = a
      · subst h; exact Or.inl (on i hi)
      · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
        exact Or.inr ⟨i, Nat.zero_le _, hi, rfl⟩
  refine ⟨W, w1, fun w => ⟨(w2 w).1.tour (w2 w).2.1, fun nn => ?_⟩⟩
  have := (w2 w).2.2 nn
  dsimp only at this
  rw [h1, g1, f1, j1, i1, rungs_pair_weight, rungs_pair_weight, (a1 w).1, (b1 w).2, rungs_rung (c := c) w a 0, show w s(c (!a) n, c a n) = rungsRung c w n by have := rungs_rung (c := c) w (!a) n; rwa [Bool.not_not] at this, Bool.not_not, ← Finset.range_eq_Ico] at this
  have up : ∑ j ∈ Finset.range n, min (rungsSide c w (!a) j) (rungsRung c w j + rungsSide c w a j + rungsRung c w (j + 1)) ≤ ∑ j ∈ Finset.range n, min (rungsSide c w (!a) j) (rungsRung c w j + rungsRung c w (j + 1)) + ∑ j ∈ Finset.range n, rungsSide c w a j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have := nn _ _ (H.side a (Finset.mem_range.1 hj))
    rcases min_cases (rungsSide c w (!a) j) (rungsRung c w j + rungsRung c w (j + 1)) with h | h
    · rw [h.1]; exact (min_le_left _ _).trans (le_add_of_nonneg_right this)
    · rw [h.1]; exact (min_le_right _ _).trans (by linarith)
  linarith [c2 w nn, d2 w nn, e2 w nn]


/-! ### Prices of passages, and the least price of a tour -/

omit [DecidableEq V] in
/-- Prices of the same passages for two weight functions. -/
theorem fanAboveHumpBlocksMid_cost {w w' : Sym2 V → ℝ} {κ : ℝ} (hr : ∀ i ≤ n, rungsRung c w i ≤ κ * rungsRung c w' i) (hs : ∀ a, ∀ j < n, rungsSide c w a j ≤ κ * rungsSide c w' a j) (m : Bool → ℕ → ℕ) (ν : ℕ → ℕ) : fanStatesCost n c w m ν ≤ κ * fanStatesCost n c w' m ν := by
  unfold fanStatesCost
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun i hi => ?_)
  · have k : ∀ a, (m a j : ℝ) * rungsSide c w a j ≤ κ * ((m a j : ℝ) * rungsSide c w' a j) := fun a => by
      have := mul_le_mul_of_nonneg_left (hs a j (Finset.mem_range.1 hj)) (Nat.cast_nonneg (α := ℝ) (m a j))
      linarith
    linarith [k false, k true]
  · have := mul_le_mul_of_nonneg_left (hr i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (Nat.cast_nonneg (α := ℝ) (ν i))
    linarith

/-- **A walk pays for each new node** at least the least weight of a link to it. -/
theorem fanAboveHumpBlocksMid_arrive (nn : ∀ x y, BranchLink G B x y → 0 ≤ w s(x, y)) {Λ : V → ℝ} (h0 : ∀ v, 0 ≤ Λ v) : ∀ (l : List V) (p : V), l.head? = some p → l.IsChain (BranchLink G B) →
    ∀ S : Finset V, p ∉ S → (∀ v ∈ S, v ∈ l) → (∀ v ∈ S, ∀ z, BranchLink G B z v → Λ v ≤ w s(z, v)) → ∑ v ∈ S, Λ v ≤ walkWeight w l
  | [], p, h, _, _, _, _, _ => by simp at h
  | [x], p, h, _, S, hp, hS, _ => by
    obtain rfl : x = p := by simpa using h
    have : S = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => hp (List.mem_singleton.1 (hS v hv) ▸ hv)
    simp [this, walkWeight]
  | x :: y :: l, p, h, hc, S, hp, hS, hΛ => by
    obtain rfl : x = p := by simpa using h
    rw [List.isChain_cons_cons] at hc
    have ih := fanAboveHumpBlocksMid_arrive nn h0 (y :: l) y rfl hc.2 (S.erase y) (Finset.notMem_erase _ _) (fun v hv => by
      have k := Finset.mem_erase.1 hv
      exact (List.mem_cons.1 (hS v k.2)).resolve_left fun e => hp (e ▸ k.2)) fun v hv => hΛ v (Finset.mem_erase.1 hv).2
    simp only [walkWeight]
    by_cases hy : y ∈ S
    · rw [← Finset.add_sum_erase _ _ hy]
      exact add_le_add (hΛ y hy x hc.1) ih
    · rw [Finset.erase_eq_of_notMem hy] at ih
      linarith [nn _ _ hc.1]

/-- **A tour pays at least half of the sizes**, if all links weigh at least `u` times their size. -/
theorem fanAboveHumpBlocksMid_half (H : RungsLadder G B n c) {u : ℝ} (hu : 0 < u) (hr : ∀ i ≤ n, u * 2 ^ min i (n - i) ≤ rungsRung c w i) (hs : ∀ a, ∀ j < n, u * 2 ^ min j (n - j) ≤ rungsSide c w a j)
    {s : Bool × ℕ} (hs' : s.2 ≤ n) {Q : List V} (hQ : ModesTour G B (c s.1 s.2) q Q) : u / 2 * ∑ j ∈ Finset.range n, (2 : ℝ) ^ min j (n - j) ≤ walkWeight w Q := by
  classical
  have pos : ∀ j : ℕ, 0 < u * 2 ^ min j (n - j) := fun j => mul_pos hu (by positivity)
  have nn : ∀ x y, BranchLink G B x y → 0 ≤ w s(x, y) := fun x y hxy => by
    rcases (H.link x y).1 hxy with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [rungs_rung (c := c) w a j]; exact (pos j).le.trans (hr j hj)
    · exact (pos j).le.trans (hs a j hj)
    · rw [Sym2.eq_swap]; exact (pos j).le.trans (hs a j hj)
  obtain ⟨φ, hφ⟩ : ∃ φ : V → ℕ, ∀ i ≤ n, φ (c (!s.1) i) = i := by
    refine ⟨fun v => if h : ∃ i ≤ n, c (!s.1) i = v then h.choose else 0, fun i hi => ?_⟩
    have h : ∃ i' ≤ n, c (!s.1) i' = c (!s.1) i := ⟨i, hi, rfl⟩
    simp only [dite_eq_left h]
    exact (H.inj _ _ _ _ h.choose_spec.1 hi h.choose_spec.2).2
  have key := fanAboveHumpBlocksMid_arrive nn (Λ := fun v => u / 2 * 2 ^ min (φ v) (n - φ v)) (fun v => by positivity) Q _ hQ.head hQ.chain ((Finset.range n).image fun i => c (!s.1) i) (fun h => by
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
    have := (H.inj _ _ _ _ (Finset.mem_range.1 hi).le hs' e).1
    revert this; cases s.1 <;> simp) (fun v hv => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact (hQ.mem _).2 (H.node _ (Finset.mem_range.1 hi).le)) fun v hv z hz => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    have hi := Finset.mem_range.1 hi
    rw [hφ i hi.le]
    have pi := pos i
    rcases (H.link _ _).1 hz with ⟨a, j, hj, rfl, e⟩ | ⟨a, j, hj, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩
    · obtain ⟨-, rfl⟩ := H.inj _ _ _ _ hi.le hj e
      rw [e, rungs_rung (c := c) w a i]; linarith [hr i hj]
    · obtain ⟨ea, rfl⟩ := H.inj _ _ _ _ hi.le hj e
      have k : (2 : ℝ) ^ min (j + 1) (n - (j + 1)) ≤ 2 * 2 ^ min j (n - j) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have k2 := mul_le_mul_of_nonneg_left k (show 0 ≤ u / 2 by positivity)
      have k1 : u * 2 ^ min j (n - j) ≤ w s(c a j, c a (j + 1)) := hs a j hj
      rw [e]; linarith
    · obtain ⟨ea, rfl⟩ := H.inj _ _ _ _ hi.le hj.le e
      have k1 : u * 2 ^ min i (n - i) ≤ w s(c a i, c a (i + 1)) := hs a i hj
      rw [e, Sym2.eq_swap]; linarith
  rw [Finset.sum_image fun i hi j hj e => (H.inj _ _ _ _ (Finset.mem_range.1 hi).le (Finset.mem_range.1 hj).le e).2] at key
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) key
  rw [hφ i (Finset.mem_range.1 hi).le]

/-! ### Plans by lower ends -/

/-- An instance with given lower ends. -/
theorem fanAboveHumpBlocksMid_instance {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j) {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ (∀ i ≤ n, rungsRung c I.lo i = f i) ∧ ∀ a, ∀ j < n, rungsSide c I.lo a j = e a j := by
  have pos : ∀ a j, 0 < (if j < n then e a j else 1) := fun a j => by split_ifs with h; exacts [he a j h, one_pos]
  obtain ⟨I, c, H, -, -, e1, e2, e3, -, -⟩ := fanAboveHumpLook_instance (n := n) hf (pos false) (pos true) (le_refl (1 : ℝ)) (a := s.1) (b := t.1) hs ht hst
  refine ⟨I, c, H, e1, fun a j hj => ?_⟩
  cases a
  exacts [(e3 j hj).trans (ite_eq_left hj), (e2 j hj).trans (ite_eq_left hj)]

omit [DecidableEq V] in
/-- The sum of the raises, at most two passages of each link. -/
theorem fanAboveHumpBlocksMid_raise {w w' : Sym2 V → ℝ} {D : Bool → ℕ → ℝ} (hr : ∀ i ≤ n, rungsRung c w' i ≤ rungsRung c w i) (hD : ∀ a, ∀ j < n, 0 ≤ D a j) (hs : ∀ a, ∀ j < n, rungsSide c w' a j ≤ rungsSide c w a j + D a j) {m : Bool → ℕ → ℕ} (hm : ∀ a j, m a j ≤ 2) (ν : ℕ → ℕ) :
    fanStatesCost n c w' m ν ≤ fanStatesCost n c w m ν + 2 * ∑ j ∈ Finset.range n, (D false j + D true j) := by
  unfold fanStatesCost
  rw [Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hr i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (Nat.cast_nonneg _))
  have hj := Finset.mem_range.1 hj
  have k : ∀ a, (m a j : ℝ) * rungsSide c w' a j ≤ (m a j : ℝ) * rungsSide c w a j + 2 * D a j := fun a => by
    have k1 := mul_le_mul_of_nonneg_left (hs a j hj) (Nat.cast_nonneg (α := ℝ) (m a j))
    have k2 : (m a j : ℝ) * D a j ≤ 2 * D a j := mul_le_mul_of_nonneg_right (by exact_mod_cast hm a j) (hD a j hj)
    linarith
  linarith [k false, k true]

/-- **What short side links save and cost.**  A plan for the longer lower ends `e'` with ratio `ρ` serves the lower ends `e ≤ e'` with ratio `ρ + δ`, if `(2 ρ + 2 δ)` times the sum of all `e' - e` is at most `δ` times the least price `X` of a tour for `e'`. -/
theorem fanAboveHumpBlocksMid_fill {θ ρ δ X : ℝ} (h1 : 1 ≤ θ) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) {e e' : Bool → ℕ → ℝ} {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ e' a j) {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t)
    (P : FanAboveHumpBlocksPlan n θ ρ e' f s t)
    (low : ∀ (M : ℕ) (G : SimpleGraph (Fin M)) (c : Bool → ℕ → Fin M) (w : Sym2 (Fin M) → ℝ) (Q : List (Fin M)), RungsLadder G Finset.univ n c → FanAboveHumpBlocksNear n θ e' f c w → ModesTour G Finset.univ (c s.1 s.2) (c t.1 t.2) Q → X ≤ walkWeight w Q)
    (small : (2 * ρ + 2 * δ) * ∑ j ∈ Finset.range n, ((e' false j - e false j) + (e' true j - e true j)) ≤ δ * X) : FanAboveHumpBlocksPlan n θ (ρ + δ) e f s t := by
  have pos : ∀ a, ∀ j < n, 0 < e' a j := fun a j hj => (he a j hj).1.trans_le (he a j hj).2
  obtain ⟨I, c, H, e1, side⟩ := fanAboveHumpBlocksMid_instance hf pos hs ht hst
  obtain ⟨W, hW⟩ := fanAboveHumpBlocks_move (κ := 1) (θ' := θ) (e' := e') (f' := f) P H hs ht hst hρ one_pos (fun i _ => ⟨(hf i).le, by rw [one_mul], by rw [one_mul]⟩) fun a j hj => ⟨(pos a j hj).le, by rw [one_mul], by rw [one_mul]⟩
  refine ⟨I.n, I.G, c, fun w => W fun E => max (w E) (I.lo E), H, fun w w' => ?_, fun w => hW.tour _, fun w hw Q hQ => ?_⟩
  · rcases hW.online (fun E => max (w E) (I.lo E)) (fun E => max (w' E) (I.lo E)) with a | ⟨p, E, a1, a2, a3, a4⟩
    · exact Or.inl a
    · exact Or.inr ⟨p, E, a1, a2, a3, fun k => a4 (by rw [k])⟩
  · obtain ⟨w', hw'⟩ : ∃ w' : Sym2 (Fin I.n) → ℝ, w' = fun E => max (w E) (I.lo E) := ⟨_, rfl⟩
    rw [← hw']
    have r' : ∀ i ≤ n, rungsRung c w' i = rungsRung c w i := fun i hi => by
      rw [hw']; exact max_eq_left (((e1 i hi).le).trans (hw.1 i hi).1)
    have s' : ∀ a, ∀ j < n, rungsSide c w' a j = max (rungsSide c w a j) (e' a j) := fun a j hj => by
      rw [hw', ← side a j hj]; rfl
    have near : FanAboveHumpBlocksNear n θ e' f c w' := ⟨fun i hi => by rw [r' i hi]; exact hw.1 i hi, fun a j hj => by
      rw [s' a j hj]
      exact ⟨le_max_right _ _, max_le ((hw.2 a j hj).2.trans (mul_le_mul_of_nonneg_left (he a j hj).2 (by linarith))) (le_mul_of_one_le_left (pos a j hj).le h1)⟩⟩
    have nn := fanAboveHumpBlocks_near_nonneg H (fun i _ => (hf i).le) (fun a j hj => (he a j hj).1.le) hw
    have nn' := fanAboveHumpBlocks_near_nonneg H (fun i _ => (hf i).le) (fun a j hj => (pos a j hj).le) near
    obtain ⟨m, ν, u, -, m2, hT⟩ := fanAboveHump_use H hs ht hQ
    obtain ⟨Q', q1, q2⟩ := u.tour H hs ht hst
    have a1 := fanAboveHumpEqual_weight (L := 1) (R := BranchLink I.G Finset.univ) (v := w') (w := w) (fun x y _ => by rw [hw', one_mul]; exact le_max_left _ _) _ (hW.tour w').chain
    have a2 := hW.cost w' near Q' q1
    have a3 := fanAboveHumpBlocksMid_raise (n := n) (c := c) (w := w) (w' := w') (D := fun a j => e' a j - e a j) (fun i hi => (r' i hi).le) (fun a j hj => sub_nonneg.2 (he a j hj).2) (fun a j hj => by
      rw [s' a j hj]
      have := (hw.2 a j hj).1
      exact max_le (by linarith [(he a j hj).2]) (by linarith)) m2 ν
    have a4 := q2 w' nn'
    have a5 := hT w nn
    have a6 := low _ _ c w' Q' H near q1
    generalize ∑ j ∈ Finset.range n, ((e' false j - e false j) + (e' true j - e true j)) = D at *
    have b1 := mul_le_mul_of_nonneg_left (a4.trans (a3.trans (add_le_add_left a5 _))) hρ
    have b2 := mul_le_mul_of_nonneg_left (a6.trans (a4.trans (a3.trans (add_le_add_left a5 _)))) hδ
    linarith

/-- **`ϑ` itself is a ratio**: follow a cheapest tour for the lower ends. -/
theorem fanAboveHumpBlocksMid_theta {θ : ℝ} (h1 : 1 ≤ θ) {e : Bool → ℕ → ℝ} {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) (he : ∀ a, ∀ j < n, 0 < e a j) {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t) : FanAboveHumpBlocksPlan n θ θ e f s t := by
  obtain ⟨I, c, H, e1, side⟩ := fanAboveHumpBlocksMid_instance hf he hs ht hst
  obtain ⟨L₁, hL₁, -⟩ := fanAboveLast_walk H hs ht s.1 t.1
  obtain ⟨m₁, n₁, w1, w2, w3, -⟩ := fanAboveHump_use H hs ht hL₁
  obtain ⟨m₀, n₀, u₀, -, least⟩ := fanAboveHumpWide_least (fun ν m => fanStatesCost n c I.lo m ν) ⟨m₁, n₁, w1, w2, w3⟩
  obtain ⟨l, hl1, hl2⟩ := u₀.tour H hs ht hst
  refine ⟨I.n, I.G, c, fun _ => l, H, fun _ _ => Or.inl rfl, fun _ => hl1, fun w hw Q hQ => ?_⟩
  have nn := fanAboveHumpBlocks_near_nonneg H (fun i _ => (hf i).le) (fun a j hj => (he a j hj).le) hw
  obtain ⟨m, ν, u, t1, t2, hT⟩ := fanAboveHump_use H hs ht hQ
  have a1 := fanAboveHumpBlocksMid_cost (n := n) (c := c) (w := w) (w' := I.lo) (κ := θ) (fun i hi => by rw [e1 i hi]; exact (hw.1 i hi).2) (fun a j hj => by rw [side a j hj]; exact (hw.2 a j hj).2) m₀ n₀
  have a2 := fanAboveHumpBlocksMid_cost (n := n) (c := c) (w := I.lo) (w' := w) (κ := 1) (fun i hi => by rw [e1 i hi, one_mul]; exact (hw.1 i hi).1) (fun a j hj => by rw [side a j hj, one_mul]; exact (hw.2 a j hj).1) m ν
  have a3 := least m ν u ⟨t1, t2⟩
  have a4 := mul_le_mul_of_nonneg_left (a3.trans a2) (show 0 ≤ θ by linarith)
  have a5 := mul_le_mul_of_nonneg_left (hT w nn) (show 0 ≤ θ by linarith)
  linarith [hl2 w nn]

/-- **One long link in each gap is enough for `ϑ ≤ 56/25`**: the longer side link of each gap is at least `25 ϑ / 56` of its size, the other one has any length. -/
theorem fanAboveHumpBlocksMid_wide (hn : 1 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 56 / 25) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j)) (long : ∀ j < n, ∃ a, 25 / 56 * θ * 2 ^ min j (n - j) ≤ e a j)
    {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t) : FanAboveHumpBlocksPlan n θ (399 / 200) e (fun i => 2 ^ min i (n - i)) s t := by
  classical
  obtain ⟨h, hh⟩ : ∃ h : ℕ → Bool, ∀ j < n, 25 / 56 * θ * 2 ^ min j (n - j) ≤ e (h j) j := ⟨fun j => if hj : j < n then (long j hj).choose else false, fun j hj => by simp only [dite_eq_left hj]; exact (long j hj).choose_spec⟩
  have pp : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  obtain ⟨e₀, h₀⟩ : ∃ e₀ : Bool → ℕ → ℝ, ∀ a j, e₀ a j = if a = h j then 2 ^ min j (n - j) else e a j := ⟨_, fun _ _ => rfl⟩
  have pos : ∀ a, ∀ j < n, 0 < e₀ a j := fun a j hj => by rw [h₀]; split_ifs; exacts [pp j, (he a j hj).1]
  obtain ⟨I, c, H, e1, side⟩ := fanAboveHumpBlocksMid_instance (n := n) (f := fun i => 2 ^ min i (n - i)) pp pos hs ht hst
  obtain ⟨W, hW⟩ := fanAboveHumpWide_plan (θ := 56 / 25) (h := h) hn H (fun a b hab => I.lo_pos _ hab.1) le_rfl e1 (fun j hj => by rw [side _ j hj, h₀, ite_eq_left rfl]) (fun j hj => by
    rw [side _ j hj, h₀, ite_eq_right (by cases h j <;> simp)]; exact (he _ j hj).2) hs ht (b := s.1) (b' := t.1) hst
  have P : FanAboveHumpBlocksPlan n (56 / 25) (399 / 200) e₀ (fun i => 2 ^ min i (n - i)) s t := by
    refine ⟨I.n, I.G, c, W, H, hW.online, hW.tour, fun w hw => hW.cost w fun x y hxy => ?_⟩
    rcases (H.link x y).1 hxy with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [rungs_rung (c := c) w a j, rungs_rung (c := c) I.lo a j, e1 j hj]; exact hw.1 j hj
    · have := hw.2 a j hj; rw [← side a j hj] at this; exact this
    · rw [Sym2.eq_swap]; have := hw.2 a j hj; rw [← side a j hj] at this; exact this
  refine fanAboveHumpBlocks_shrink P hs ht hst (by norm_num) (show 0 < 25 / 56 * θ by linarith) (fun i _ => ⟨(pp i).le, mul_le_of_le_one_left (pp i).le (by linarith), le_of_eq (by ring)⟩) fun a j hj => ⟨(pos a j hj).le, ?_, ?_⟩
  · rw [h₀]; split_ifs with k
    · rw [k]; exact hh j hj
    · exact mul_le_of_le_one_left (he a j hj).1.le (by linarith)
  · have : e a j ≤ e₀ a j := by rw [h₀]; split_ifs; exacts [(he a j hj).2, le_rfl]
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ θ by linarith)
    linarith

/-! ### Which short side links are settled -/

/-- The sizes of all gaps together. -/
noncomputable def fanAboveHumpBlocksMidSize (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, (2 : ℝ) ^ min j (n - j)

/-- What the side links of one side lack to `4 θ / 15` of their sizes, all gaps together. -/
noncomputable def fanAboveHumpBlocksMidLack (n : ℕ) (θ : ℝ) (e : Bool → ℕ → ℝ) (a : Bool) : ℝ := ∑ j ∈ Finset.range n, max 0 (4 / 15 * θ * 2 ^ min j (n - j) - e a j)

/-- The size of the column of `s` if `s` does not lie on the side `a`. -/
noncomputable def fanAboveHumpBlocksMidOff (n : ℕ) (a : Bool) (s : Bool × ℕ) : ℝ := fanAboveHumpBlocksMidEnd (!a) (fun i => 2 ^ min i (n - i)) s

theorem fanAboveHumpBlocksMid_raised (x y : ℝ) : max x y - x = max 0 (y - x) := by rcases le_total x y with h | h <;> simp [h]

theorem fanAboveHumpBlocksMid_size_nonneg (n : ℕ) : 0 ≤ fanAboveHumpBlocksMidSize n := Finset.sum_nonneg fun j _ => by positivity

/-- **Short links anywhere, on both sides**: together they lack at most `1/164` of `4 θ / 15` of all sizes. -/
theorem fanAboveHumpBlocksMid_few {n : ℕ} (hn : 4 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j))
    (small : 164 * (fanAboveHumpBlocksMidLack n θ e false + fanAboveHumpBlocksMidLack n θ e true) ≤ 4 / 15 * θ * fanAboveHumpBlocksMidSize n) {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t) :
    FanAboveHumpBlocksPlan n θ (1999 / 1000) e (fun i => 2 ^ min i (n - i)) s t := by
  have pp : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  obtain ⟨ρ, -, -, r, C⟩ := fanAboveHumpBlocks_full (show 3 ≤ n by omega) h1 h2
  obtain rfl := r (by omega)
  have u0 : 0 < 4 / 15 * θ := by linarith
  have P := C (fun a j => max (e a j) (4 / 15 * θ * 2 ^ min j (n - j))) (fun a j hj => ⟨(he a j hj).1.trans_le (le_max_left _ _), le_max_right _ _, max_le (he a j hj).2 (mul_le_of_le_one_left (pp j).le (by linarith))⟩) s t hs ht hst
  have := fanAboveHumpBlocksMid_fill (δ := 49 / 1000) (X := 4 / 15 * θ / 2 * fanAboveHumpBlocksMidSize n) h1 (by norm_num) (by norm_num) pp (fun a j hj => ⟨(he a j hj).1, le_max_left _ _⟩) hs ht hst P
    (fun M G c w Q H hw hQ => fanAboveHumpBlocksMid_half H u0 (fun i hi => (mul_le_of_le_one_left (pp i).le (by linarith)).trans (hw.1 i hi).1) (fun a j hj => (le_max_right _ _).trans (hw.2 a j hj).1) hs hQ) (by
      simp only [fanAboveHumpBlocksMid_raised]
      rw [Finset.sum_add_distrib]
      change _ * (fanAboveHumpBlocksMidLack n θ e false + fanAboveHumpBlocksMidLack n θ e true) ≤ _
      have := mul_nonneg u0.le (fanAboveHumpBlocksMid_size_nonneg n)
      linarith)
  norm_num at this ⊢
  exact this

/-- What the instance is: the side `a` is short, all links of the other side have at least `4 θ / 15` of their size. -/
theorem fanAboveHumpBlocksMid_near {n : ℕ} {V : Type} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} {a : Bool} (long : ∀ j < n, 4 / 15 * θ * 2 ^ min j (n - j) ≤ e (!a) j ∧ e (!a) j ≤ 2 ^ min j (n - j))
    (hw : FanAboveHumpBlocksNear n θ e (fun i => 2 ^ min i (n - i)) c w) :
    (∀ i ≤ n, 4 / 15 * θ * 2 ^ min i (n - i) ≤ rungsRung c w i ∧ rungsRung c w i ≤ 15 / 4 * (4 / 15 * θ * 2 ^ min i (n - i))) ∧ (∀ j < n, 4 / 15 * θ * 2 ^ min j (n - j) ≤ rungsSide c w (!a) j ∧ rungsSide c w (!a) j ≤ 15 / 4 * (4 / 15 * θ * 2 ^ min j (n - j))) ∧
      ∀ s : Bool × ℕ, s.2 ≤ n → 0 ≤ fanAboveHumpBlocksMidEnd (!a) (rungsRung c w) s ∧ fanAboveHumpBlocksMidEnd (!a) (rungsRung c w) s ≤ θ * fanAboveHumpBlocksMidOff n a s := by
  have pp : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  refine ⟨fun i hi => ⟨(mul_le_of_le_one_left (pp i).le (by linarith)).trans (hw.1 i hi).1, (hw.1 i hi).2.trans (le_of_eq (by ring))⟩, fun j hj => ⟨(long j hj).1.trans (hw.2 _ j hj).1, ?_⟩, fun s hs => ?_⟩
  · have := mul_le_mul_of_nonneg_left (long j hj).2 (show 0 ≤ θ by linarith)
    linarith [(hw.2 (!a) j hj).2]
  · unfold fanAboveHumpBlocksMidOff fanAboveHumpBlocksMidEnd
    split_ifs
    · exact ⟨(pp _).le.trans (hw.1 _ hs).1, (hw.1 _ hs).2⟩
    · simp

/-- **One side short, the other one near its size**: ratio `39/20` for every `n ≥ 1`.  The links of the side `a` are together at most `1/200` of all sizes; an end on the other side costs `3/4` of the size of its column. -/
theorem fanAboveHumpBlocksMid_side {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j) (a : Bool) (long : ∀ j < n, 4 / 15 * θ * 2 ^ min j (n - j) ≤ e (!a) j ∧ e (!a) j ≤ 2 ^ min j (n - j))
    {s t : Bool × ℕ} (short : 200 * ∑ j ∈ Finset.range n, e a j + 150 * (fanAboveHumpBlocksMidOff n a s + fanAboveHumpBlocksMidOff n a t) ≤ fanAboveHumpBlocksMidSize n) (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t) :
    FanAboveHumpBlocksPlan n θ (39 / 20) e (fun i => 2 ^ min i (n - i)) s t := by
  have pp : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  obtain ⟨I, c, H, -, -⟩ := fanAboveHumpBlocksMid_instance (n := n) pp he hs ht hst
  obtain ⟨W, w1, w2⟩ := fanAboveHumpBlocksMid_robot H a hs ht
  refine ⟨I.n, I.G, c, W, H, w1, fun w => (w2 w).1, fun w hw Q hQ => ?_⟩
  have nn := fanAboveHumpBlocks_near_nonneg H (fun i _ => (pp i).le) (fun a j hj => (he a j hj).le) hw
  obtain ⟨g1, g2, g3⟩ := fanAboveHumpBlocksMid_near h1 h2 long hw
  have a1 := (w2 w).2 nn
  have a2 := fanAboveHumpBlocksMid_tour H nn hn (show 0 < 4 / 15 * θ by linarith) (!a) g1 g2 hs ht hQ
  have a3 : ∑ j ∈ Finset.range n, rungsSide c w a j ≤ θ * ∑ j ∈ Finset.range n, e a j := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj => (hw.2 a j (Finset.mem_range.1 hj)).2
  have a4 := mul_le_mul_of_nonneg_left short (show 0 ≤ θ by linarith)
  unfold fanAboveHumpBlocksMidSize at a4
  have := g3 s hs
  have := g3 t ht
  have := mul_nonneg (show 0 ≤ θ by linarith) (fanAboveHumpBlocksMid_size_nonneg n)
  unfold fanAboveHumpBlocksMidSize at this
  linarith

/-- **One side short, on the other one links may be missing too**: together they lack at most `1/164` of `4 θ / 15` of all sizes. -/
theorem fanAboveHumpBlocksMid_side_few {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j)) (a : Bool)
    {s t : Bool × ℕ} (short : 200 * ∑ j ∈ Finset.range n, e a j + 150 * (fanAboveHumpBlocksMidOff n a s + fanAboveHumpBlocksMidOff n a t) ≤ fanAboveHumpBlocksMidSize n) (small : 164 * fanAboveHumpBlocksMidLack n θ e (!a) ≤ 4 / 15 * θ * fanAboveHumpBlocksMidSize n)
    (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t) : FanAboveHumpBlocksPlan n θ (1999 / 1000) e (fun i => 2 ^ min i (n - i)) s t := by
  have pp : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  have u0 : 0 < 4 / 15 * θ := by linarith
  have ne : ¬a = !a := by cases a <;> simp
  obtain ⟨e', h'⟩ : ∃ e' : Bool → ℕ → ℝ, ∀ d j, e' d j = if d = !a then max (e d j) (4 / 15 * θ * 2 ^ min j (n - j)) else e d j := ⟨_, fun _ _ => rfl⟩
  have up : ∀ d, ∀ j < n, 0 < e d j ∧ e d j ≤ e' d j := fun d j hj => ⟨(he d j hj).1, by rw [h']; split_ifs; exacts [le_max_left _ _, le_rfl]⟩
  have long : ∀ j < n, 4 / 15 * θ * 2 ^ min j (n - j) ≤ e' (!a) j ∧ e' (!a) j ≤ 2 ^ min j (n - j) := fun j hj => by
    rw [h', ite_eq_left rfl]; exact ⟨le_max_right _ _, max_le (he _ j hj).2 (mul_le_of_le_one_left (pp j).le (by linarith))⟩
  have same : ∀ j, e' a j = e a j := fun j => by rw [h', ite_eq_right ne]
  have P := fanAboveHumpBlocksMid_side hn h1 h2 (fun d j hj => (up d j hj).1.trans_le (up d j hj).2) a long (by simpa only [same] using short) hs ht hst
  have S0 := mul_nonneg (show 0 ≤ θ by linarith) (fanAboveHumpBlocksMid_size_nonneg n)
  have := fanAboveHumpBlocksMid_fill (δ := 49 / 1000) (X := 4 / 15 * θ / 2 * fanAboveHumpBlocksMidSize n) h1 (by norm_num) (by norm_num) pp up hs ht hst P (fun M G c w Q H hw hQ => ?_) (by
      have k : ∑ j ∈ Finset.range n, ((e' false j - e false j) + (e' true j - e true j)) = fanAboveHumpBlocksMidLack n θ e (!a) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have k1 : e' (!a) j - e (!a) j = max 0 (4 / 15 * θ * 2 ^ min j (n - j) - e (!a) j) := by rw [h', ite_eq_left rfl, fanAboveHumpBlocksMid_raised]
        have k2 := same j
        cases a
        · rw [k2, sub_self, zero_add]; exact k1
        · rw [k2, sub_self, add_zero]; exact k1
      rw [k]
      linarith)
  · norm_num at this ⊢
    exact this
  · have nn := fanAboveHumpBlocks_near_nonneg H (fun i _ => (pp i).le) (fun d j hj => ((up d j hj).1.trans_le (up d j hj).2).le) hw
    obtain ⟨g1, g2, g3⟩ := fanAboveHumpBlocksMid_near h1 h2 long hw
    have a2 := fanAboveHumpBlocksMid_tour H nn hn u0 (!a) g1 g2 hs ht hQ
    have a3 : 4 / 15 * θ * ∑ j ∈ Finset.range n, (2 : ℝ) ^ min j (n - j) ≤ ∑ j ∈ Finset.range n, min (rungsSide c w (!a) j) (rungsRung c w j + rungsRung c w (j + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      have := mul_pos u0 (pp (j + 1))
      exact le_min (g2 j hj).1 (by linarith [(g1 j hj.le).1, (g1 (j + 1) hj).1])
    have a5 := (g1 0 (Nat.zero_le n)).1
    have a6 := (g1 n le_rfl).1
    have a7 := mul_pos u0 (pp 0)
    have a8 := mul_pos u0 (pp n)
    have a4 := mul_le_mul_of_nonneg_left short (show 0 ≤ θ by linarith)
    have a9 : 0 ≤ θ * ∑ j ∈ Finset.range n, e a j := mul_nonneg (by linarith) (Finset.sum_nonneg fun j hj => (he a j (Finset.mem_range.1 hj)).1.le)
    have := g3 s hs
    have := g3 t ht
    unfold fanAboveHumpBlocksMidSize at *
    linarith

/-! ### What is left -/

/-- The side `a` is short, the other one is near its size, and `s`, `t` lie on the side `a` or in small columns. -/
def FanAboveHumpBlocksMidRun (n : ℕ) (θ : ℝ) (e : Bool → ℕ → ℝ) (s t : Bool × ℕ) (a : Bool) : Prop :=
  200 * ∑ j ∈ Finset.range n, e a j + 150 * (fanAboveHumpBlocksMidOff n a s + fanAboveHumpBlocksMidOff n a t) ≤ fanAboveHumpBlocksMidSize n ∧ 164 * fanAboveHumpBlocksMidLack n θ e (!a) ≤ 4 / 15 * θ * fanAboveHumpBlocksMidSize n

/-- **What is left** of `FanAboveHumpBlocksLeft`: `ϑ > 199/100`; the short links lack more than a fixed part of all sizes (for `n ≠ 3`); for `ϑ ≤ 56/25` some gap has two short links; and no side is a short side in the sense of `FanAboveHumpBlocksMidRun`. -/
def FanAboveHumpBlocksMidLeft (n : ℕ) (θ : ℝ) (e : Bool → ℕ → ℝ) (s t : Bool × ℕ) : Prop :=
  FanAboveHumpBlocksLeft n θ e ∧ 199 / 100 < θ ∧ (n ≠ 3 → 4 / 15 * θ * fanAboveHumpBlocksMidSize n < 164 * (fanAboveHumpBlocksMidLack n θ e false + fanAboveHumpBlocksMidLack n θ e true)) ∧
    (θ ≤ 56 / 25 → ∃ j < n, ∀ a, e a j < 25 / 56 * θ * 2 ^ min j (n - j)) ∧ ∀ a, ¬FanAboveHumpBlocksMidRun n θ e s t a

/-- What is left was open before. -/
theorem fanAboveHumpBlocksMid_left_old {n : ℕ} {θ : ℝ} {e : Bool → ℕ → ℝ} {s t : Bool × ℕ} (h : FanAboveHumpBlocksMidLeft n θ e s t) : FanAboveHumpBlocksLeft n θ e := h.1

/-- **Every `n ≥ 3`, all pairs `s ≠ t`, side links of any length up to their size, one constant, outside `FanAboveHumpBlocksMidLeft`**: ratio at most `1999/1000` for `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpBlocksMid_settled {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y))
    (left : ¬FanAboveHumpBlocksMidLeft n θ e (b, x) (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∃ ρ ≤ (1999 / 1000 : ℝ), (∃ W, ModesGlobal I ρ W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule ρ) J ∧ ratio (fanAboveLastRule ρ) J ≤ ρ := by
  have pp : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  have go : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1999 / 1000 → FanAboveHumpBlocksPlan n θ ρ e (fun i => 2 ^ min i (n - i)) (b, x) (b', y) → ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∃ ρ ≤ (1999 / 1000 : ℝ), (∃ W, ModesGlobal I ρ W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule ρ) J ∧ ratio (fanAboveLastRule ρ) J ≤ ρ := fun ρ r0 r1 P => by
    obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, W, k⟩ := fanAboveHumpBlocks_ratio h1 r0 pp (fun a j hj => (he a j hj).1) hx hy hne P
    exact ⟨I, c, H, hv, h0, e1, e2, g1, g2, ρ, r1, W, k⟩
  by_cases l1 : FanAboveHumpBlocksLeft n θ e
  · by_cases l2 : 199 / 100 < θ
    · by_cases l3 : n ≠ 3 → 4 / 15 * θ * fanAboveHumpBlocksMidSize n < 164 * (fanAboveHumpBlocksMidLack n θ e false + fanAboveHumpBlocksMidLack n θ e true)
      · by_cases l4 : θ ≤ 56 / 25 → ∃ j < n, ∀ a, e a j < 25 / 56 * θ * 2 ^ min j (n - j)
        · have l5 : ∃ a, FanAboveHumpBlocksMidRun n θ e (b, x) (b', y) a := by
            by_contra h; exact left ⟨l1, l2, l3, l4, not_exists.1 h⟩
          obtain ⟨a, r1, r2⟩ := l5
          exact go _ (by norm_num) le_rfl (fanAboveHumpBlocksMid_side_few (by omega) h1 h2 he a r1 r2 hx hy hne)
        · push Not at l4
          exact go _ (by norm_num) (by norm_num) (fanAboveHumpBlocksMid_wide (by omega) h1 l4.1 he l4.2 hx hy hne)
      · push Not at l3
        exact go _ (by norm_num) le_rfl (fanAboveHumpBlocksMid_few (by omega) h1 h2 he l3.2 hx hy hne)
    · exact go θ (by linarith) (by linarith [not_lt.1 l2]) (fanAboveHumpBlocksMid_theta h1 pp (fun a j hj => (he a j hj).1) hx hy hne)
  · obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, ρ, r1, W, k⟩ := fanAboveHumpBlocks_middle hn h1 h2 he l1 b b' hx hy hne
    exact ⟨I, c, H, hv, h0, e1, e2, g1, g2, ρ, r1.trans (by norm_num), W, k⟩

/-! ### Only `17` or `18` middle gaps matter, and a family that is settled -/

theorem fanAboveHumpBlocksMid_powers (h : ℕ) : ∀ N : ℕ, ∑ j ∈ Finset.range N, (if j < h then (2 : ℝ) ^ j else 0) ≤ 2 ^ min N h
  | 0 => by simp
  | N + 1 => by
    have ih := fanAboveHumpBlocksMid_powers h N
    rw [Finset.sum_range_succ]
    split_ifs with k
    · rw [show min N h = N by omega] at ih
      rw [show min (N + 1) h = N + 1 by omega, pow_succ]; linarith
    · rw [show min N h = h by omega] at ih
      rw [show min (N + 1) h = h by omega]; linarith

/-- The gaps with a size below `2 ^ h` are together at most `2 · 2 ^ h`. -/
theorem fanAboveHumpBlocksMid_outer (n h : ℕ) : ∑ j ∈ Finset.range n, (if min j (n - j) < h then (2 : ℝ) ^ min j (n - j) else 0) ≤ 2 * 2 ^ h := by
  have pw : ∀ N : ℕ, (2 : ℝ) ^ min N h ≤ 2 ^ h := fun N => pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
  have a1 := (fanAboveHumpBlocksMid_powers h n).trans (pw n)
  have a2 := (fanAboveHumpBlocksMid_powers h (n + 1)).trans (pw (n + 1))
  rw [Finset.sum_range_succ'] at a2
  have z : (0 : ℝ) ≤ if 0 < h then 2 ^ 0 else 0 := by split_ifs <;> norm_num
  rw [← Finset.sum_range_reflect] at a2
  have a3 : ∑ j ∈ Finset.range n, (if min j (n - j) < h then (2 : ℝ) ^ min j (n - j) else 0) ≤ ∑ j ∈ Finset.range n, ((if j < h then (2 : ℝ) ^ j else 0) + if n - 1 - j + 1 < h then (2 : ℝ) ^ (n - 1 - j + 1) else 0) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have p1 : (0 : ℝ) ≤ if j < h then (2 : ℝ) ^ j else 0 := by split_ifs <;> positivity
    have p2 : (0 : ℝ) ≤ if n - 1 - j + 1 < h then (2 : ℝ) ^ (n - 1 - j + 1) else 0 := by split_ifs <;> positivity
    rcases Nat.le_total j (n - j) with k | k
    · rw [min_eq_left k]; linarith
    · rw [min_eq_right k, show n - j = n - 1 - j + 1 by omega]; linarith
  rw [Finset.sum_add_distrib] at a3
  linarith

/-- The middle gaps have at least `656 · 2 ^ h` together, `h = n / 2 - 8`. -/
theorem fanAboveHumpBlocksMid_inner {n h : ℕ} (hn : n / 2 = h + 8) : 656 * (2 : ℝ) ^ h ≤ fanAboveHumpBlocksMidSize n := by
  have a1 : ∑ j ∈ Finset.Ico (h + 5) (h + 12), (2 : ℝ) ^ min j (n - j) ≤ fanAboveHumpBlocksMidSize n :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by rw [Finset.mem_Ico] at hj; exact Finset.mem_range.2 (by omega)) fun j _ _ => by positivity
  rw [Finset.sum_Ico_eq_sum_range, show h + 12 - (h + 5) = 7 by omega] at a1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a1
  have k : ∀ i m : ℕ, h + m ≤ min (h + 5 + i) (n - (h + 5 + i)) → (2 : ℝ) ^ h * 2 ^ m ≤ 2 ^ min (h + 5 + i) (n - (h + 5 + i)) := fun i m hm => by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hm
  have k0 := k 0 5 (by omega)
  have k1 := k 1 6 (by omega)
  have k2 := k 2 7 (by omega)
  have k3 := k 3 8 (by omega)
  have k4 := k 4 7 (by omega)
  have k5 := k 5 6 (by omega)
  have k6 := k 6 5 (by omega)
  have p0 : (0 : ℝ) < 2 ^ h := by positivity
  norm_num at k0 k1 k2 k3 k4 k5 k6 a1 ⊢
  linarith

/-- **In the case that is left a side link of size at least `2 ^ (n / 2 - 8)` is short** (`n ≠ 3`): one of the `17` (even `n`) or `18` (odd `n`) middle gaps; before these were `28` or `29`. -/
theorem fanAboveHumpBlocksMid_window {n : ℕ} (hn : n ≠ 3) {θ : ℝ} (h1 : 1 ≤ θ) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j) {s t : Bool × ℕ} (h : FanAboveHumpBlocksMidLeft n θ e s t) :
    ∃ a, ∃ j < n, n / 2 - 8 ≤ min j (n - j) ∧ e a j < 4 / 15 * θ * 2 ^ min j (n - j) := by
  by_contra hc
  push Not at hc
  have u0 : 0 < 4 / 15 * θ := by linarith
  have k := h.2.2.1 hn
  have lack : ∀ a, fanAboveHumpBlocksMidLack n θ e a ≤ 4 / 15 * θ * ∑ j ∈ Finset.range n, (if min j (n - j) < n / 2 - 8 then (2 : ℝ) ^ min j (n - j) else 0) := fun a => by
    unfold fanAboveHumpBlocksMidLack
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    split_ifs with q
    · exact max_le (by positivity) (by linarith [he a j hj])
    · rw [mul_zero]; exact max_le le_rfl (by linarith [hc a j hj (not_lt.1 q)])
  rcases Nat.eq_zero_or_pos (n / 2 - 8) with z | z
  · simp only [z, Nat.not_lt_zero, ite_false, Finset.sum_const_zero, mul_zero] at lack
    linarith [lack false, lack true, mul_nonneg u0.le (fanAboveHumpBlocksMid_size_nonneg n)]
  · have o := mul_le_mul_of_nonneg_left (fanAboveHumpBlocksMid_outer n (n / 2 - 8)) u0.le
    have i := mul_le_mul_of_nonneg_left (fanAboveHumpBlocksMid_inner (n := n) (h := n / 2 - 8) (by omega)) u0.le
    linarith [lack false, lack true]

/-- **A family with a short link in every gap, taken out of the open case**: the side links of the side `false` are `1/200` of their size (or shorter), those of the side `true` have their size, `s` and `t` lie on the side `false`.  Each of these instances with `n ≥ 3` was in `FanAboveHumpBlocksLeft`, none is in `FanAboveHumpBlocksMidLeft`. -/
theorem fanAboveHumpBlocksMid_example {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) {ε : ℕ → ℝ} (hε : ∀ j, ε j ≤ 1 / 200 * 2 ^ min j (n - j)) (h2 : θ ≤ 15 / 4) (x y : ℕ) :
    FanAboveHumpBlocksLeft n θ (fun a j => if a then 2 ^ min j (n - j) else ε j) ∧ ¬FanAboveHumpBlocksMidLeft n θ (fun a j => if a then 2 ^ min j (n - j) else ε j) (false, x) (false, y) := by
  have pp : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  refine ⟨⟨false, n / 2, by omega, by omega, ?_⟩, fun h => h.2.2.2.2 false ⟨?_, ?_⟩⟩
  · have := pp (n / 2)
    have := mul_le_mul_of_nonneg_right h1 this.le
    simp only [Bool.false_eq_true, ite_false]
    linarith [hε (n / 2)]
  · have : ∑ j ∈ Finset.range n, ε j ≤ 1 / 200 * fanAboveHumpBlocksMidSize n := by
      unfold fanAboveHumpBlocksMidSize; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hε j
    simp only [fanAboveHumpBlocksMidOff, fanAboveHumpBlocksMidEnd, Bool.not_false, Bool.false_eq_true, ite_false]
    linarith
  · have z : fanAboveHumpBlocksMidLack n θ (fun a j => if a then 2 ^ min j (n - j) else ε j) (!false) = 0 := Finset.sum_eq_zero fun j _ => by
      simp only [Bool.not_false, ite_true]
      exact max_eq_left (by linarith [mul_le_mul_of_nonneg_right (show 4 / 15 * θ ≤ 1 by linarith) (pp j).le])
    rw [z]
    have := mul_nonneg (show 0 ≤ 4 / 15 * θ by linarith) (fanAboveHumpBlocksMid_size_nonneg n)
    linarith

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpBlocksMid
