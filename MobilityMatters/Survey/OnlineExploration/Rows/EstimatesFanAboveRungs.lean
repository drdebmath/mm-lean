module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveEnd
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveLast
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links and rungs `2 ^ i`, `s` and `t` any two nodes, `3 ≤ ϑ ≤ 25/8`

Hub task #7821 (continues `EstimatesFanAboveLast`, #7814), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (2) of the task is proved, with the value `25/8`**: for `3 ≤ ϑ ≤ 25/8` a rule that looks at the revealed weights has ratio at most `199/100`, for every length, `t` in any column and `s` anywhere.
**Item (1) is not proved**: for `25/8 < ϑ < 941/251` and `t` in one of the last columns there is neither a rule nor a lower bound here.  A computation (below) says that such a rule exists up to `15/4`.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  One side link of gap `j` is `2 ^ j`, the other one anything in `(0, 2 ^ j]`, on either side; rung `i` is `2 ^ i`.

1. `fanAboveRungs_ratio`: for `1 ≤ ϑ ≤ 25/8` and any two different nodes `s`, `t`, the rule `fanAboveLastRule (199 / 100)` has ratio at most `199/100`.
2. `fanAboveRungs_two`: for `2 < ϑ ≤ 25/8` this is `min(ϑ, 2) - 1/100`.  (For `ϑ < 3` the bound of `fanAboveLast_two` is below `2` as well, but it tends to `2` as `ϑ` tends to `3`; here the gain does not depend on `ϑ`.)

## Proof

*The rule.*  Let `K` be the last column, `K = h + 2`.  The robot takes the fixed walk of `EstimatesFanAboveLast` (along the sides and over rung `0`), but for three cases; `e` is the side of the end in the last column.
* `s = (e, K)`, `t` before the last column and not opposite in column `K - 1` (`fanAboveRungs_plan_out`): if the last link on the side `e` is at least `9/2 · 2 ^ h` and the last rung at most `11/2 · 2 ^ h`, it goes over the last rung and round, and never uses that link.  It sees both weights in `s`.
* `s = (e, K - 1)`, `t = (e, K)` (`fanAboveRungs_plan_near`): the same two walks, backwards.  They agree up to the other node of the last column, and there both weights are known.
* `t = (e, K)`, `s` in the columns up to `h` (`fanAboveRungs_plan_far`): the robot climbs the other side to column `h`.  If the next link on this side is at least `27/10 · 2 ^ h`, it turns there: back to column `0`, out on the side `e` to column `K - 1`, over the rung, to the last column, and home over the last rung or the way back, whichever is cheaper.

*The gaps before column `h`* (`FanAboveRungsAt`, `fanAboveRungs_step`, `fanAboveRungs_below`).  The bound of `FanAboveLastAt` fails for `ϑ > 3`: a tour may gain `4 ϑ - 6 β` on two gaps.  Here the bound keeps a reserve in proportion to the size of the gap.  The gaps double, so half of the reserve of a gap pays for the gap before it.  With `β = 199/100` and `ϑ ≤ 25/8` the four numbers are `21/100`, `25/4`, `31/25`, `25/8`.
All walks above pass the links before column `h` like a fixed walk, if need be with another start in the last column.

*The last two gaps* (`FanAboveRungsTop`, `fanAboveRungs_top` and the eleven theorems `fanAboveRungs_top_…`).  The passages of a tour are reduced to `0`, `1`, `2`; for each pattern the bound at column `h` is a linear inequality in the six weights.

*One gap* (`fanAboveRungs_plan_one`): the fixed walk.

## By computation (no theorem rests on this)

Local Python and C++, by estimate less than `25` CPU-minutes in total.  The gaps before the last two or three were replaced by the largest gain of a tour there (a recursion over up to `12` gaps); every weight was one of a few values between its ends; shorter links `0.001` or `1` times the longer ones.
* **Two gaps are not enough above about `13/4`.**  Excess of the best robot over twice the tour, in units of gap `K - 1`, with `t` in the last column and `s` far away, in the worst pattern of the shorter links: `-0.32` at `ϑ = 3.1`, `-0.04` at `3.25`, `+0.42` at `3.5`, `+0.87` at `3.75` (up to `9` values per weight for the first two, `3` for the others).
* **Three gaps are enough up to `ϑ = 15/4`** on these grids, also for a robot that climbs one side and turns once: `-0.38` or less in all `27` patterns of the shorter links with two values per weight, and in the four worst ones also with five values per weight.  So item (1) seems to be true with a rule that looks at the last three gaps.
* The menus of walks found for three gaps are long (`12` and more walks in the worst patterns), and depend on the lower ends of the shorter links.  The menus tried by hand, with up to eleven walks, reached `ϑ = 3.2` but not `3.3` in the worst pattern (four values per weight).
* For the rule proved here `25/8` is nearly the end: the threshold `27/10` leaves `0.016` (in units of gap `h`), and at `ϑ = 3.2` no threshold works.  A second turn one column later does not repair this: it loses against a tour that takes a light last link on the side of `t`.

## Status

"Ladder" means `RungsLadder`, "weights" means `FanAboveRungsWeights`, "sizes" means `FanAboveRungsSizes`, "passages" means `FanAboveRungsTop`.

| source | Lean | status |
|---|---|---|
| (none) the bound behind a gap | `FanAboveRungsAt` | DEFINED |
| (none) **one gap and its rung**; column `0`; parity | `fanAboveRungs_step`, `fanAboveRungs_end`, `FanAboveRungsAt.congr` | PROVED (hypotheses: about numbers only, as stated there) |
| (none) a tour in the last two gaps; their weights | `FanAboveRungsTop`, `FanAboveRungsSizes` | DEFINED |
| (none) at most two passages are enough | `fanAboveRungs_small`, `fanAboveRungs_top` | PROVED (hypotheses: sizes, passages) |
| (none) **the fixed walk in the last two gaps**, seven places of `s` and `t` | `fanAboveRungs_top_low`, `_one`, `_both`, `_opposite`, `_last`, `_far`, `_near` | PROVED (hypotheses: sizes, passages; for `_far` a last link at most `9/2`, or a last rung at least `11/2`, or a link of the other side at most `27/10`; for `_near` one of the first two) |
| (none) **over the last rung and round** | `fanAboveRungs_top_far_round`, `fanAboveRungs_top_near_round` | PROVED (hypotheses: sizes, passages, last link at least `9/2`, last rung at most `11/2`) |
| (none) **the walk that turns** | `fanAboveRungs_top_turn_over`, `fanAboveRungs_top_turn_back` | PROVED (hypotheses: sizes, passages, the link at least `27/10`, the cheaper way home) |
| (none) weights; ends of a tour | `FanAboveRungsWeights`, `fanAboveRungsEnds` | DEFINED |
| (none) **the gaps before column `h`** | `fanAboveRungs_below` | PROVED (hypotheses: weights, passages of a tour, the bound at column `h`, the same ends up to column `h`) |
| (none) the last two gaps of a tour; their weights | `fanAboveRungs_use`, `fanAboveRungs_sizes` | PROVED (hypotheses: passages of a tour; weights) |
| (none) price against a tour | `fanAboveRungs_compare` | PROVED (hypotheses: ladder, weights, `x, y ≤ h + 2`, the bound for the last two gaps, a tour) |
| (none) price of the fixed walk | `fanAboveRungs_price`, `fanAboveRungs_price_comm` | PROVED |
| (none) a shorter ladder; ways in it | `fanAboveRungs_cut`, `fanAboveRungs_way` | PROVED (hypotheses: ladder, `j ≤ K`; a part of the nodes) |
| (none) the walks | `fanAboveRungs_round`, `fanAboveRungs_turn`, `fanAboveRungs_climb` | PROVED (hypotheses: ladder, the columns in range) |
| (none) **the three walks against a tour** | `fanAboveRungs_fixed`, `fanAboveRungs_rounded`, `fanAboveRungs_turned` | PROVED (hypotheses: ladder, weights, the places of `s` and `t`, the conditions on the weights above, a tour) |
| (none) what is seen | `fanAboveRungs_seen` | PROVED |
| (none) **the online plans** | `fanAboveRungs_turn_plan`, `fanAboveRungs_plan_far`, `fanAboveRungs_plan_out`, `fanAboveRungs_plan_near` | PROVED (hypotheses: ladder, the places of `s` and `t`) |
| (none) a plan with a ratio; a tour backwards | `fanAboveRungs_finish`, `fanAboveRungs_back` | PROVED (hypotheses: an online plan with small price; a tour) |
| (none) **the plan** for two gaps or more, and for one | `fanAboveRungs_plan`, `fanAboveRungs_plan_one` | PROVED (hypotheses: ladder, weights, two different nodes; for one gap any two) |
| (none) **links and rungs `2 ^ i`, `1 ≤ ϑ ≤ 25/8`, any `s`, `t`** | `fanAboveRungs_ratio` | PROVED (hypotheses: shorter links in `(0, 2 ^ j]`, rungs exactly `2 ^ i`, two different nodes) |
| (none) **the same as `min(ϑ, 2) - 1/100`** (item (2)) | `fanAboveRungs_two` | PROVED (hypotheses: the same, `2 < ϑ ≤ 25/8`) |
| (none) `25/8 < ϑ < 941/251`, `t` in one of the last columns (item (1)) | none | NOT STATED: no rule proved, and no lower bound |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Rungs `2 ^ i` with `25/8 < ϑ < 941/251` and `t` in the columns `n - 11, …, n + 1`** (item (1) but for `ϑ ≤ 25/8`).  For `t` before them see `fanAboveEnd_two`.
2. Rungs that are not exactly `2 ^ i`: for longer rungs see `fanAboveLast_rungs`; shorter rungs are open.
3. Gaps in which both side links are below `2 ^ j` (for `ϑ < 3` see `fanAboveLast_ratio`).
4. Growing links with a factor other than `2`; graphs that are not ladders; randomised algorithms; lower bounds; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveRungs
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

/-! ## The potential -/

section Numbers

/-- **The bound behind a gap of size `l`**, for the ratio `199/100` and weights up to `25/8` times their lower ends.  `X` is what the robot pays behind column `j`, less `199/100` of what the tour pays there; `d` is the number of passages of one side of the gap by both together; `Z` says that the tour uses both sides of the gap and joins them behind it.
Other than `FanAboveLastAt` it keeps a reserve of `21/100 l` if the parities agree. -/
structure FanAboveRungsAt (l X : ℝ) (d : ℕ) (Z : Prop) : Prop where
  even : d % 2 = 0 → X ≤ -(21 / 100 * l)
  even_joined : d % 2 = 0 → Z → X ≤ -(25 / 4 * l)
  odd : d % 2 = 1 → X ≤ -(31 / 25 * l)
  odd_joined : d % 2 = 1 → Z → X ≤ -(25 / 8 * l)

variable {l X S T r : ℝ} {p q n d d' : ℕ} {Z Z' : Prop}

/-- **One gap and the rung behind it.**  `S` and `T` are the robot less `199/100` of the tour on the two side links, `r` is the weight of the rung. -/
theorem fanAboveRungs_step (l0 : 0 < l) (h : FanAboveRungsAt (2 * l) X d Z) (hr : 2 * l ≤ r) (hd : (d + n + d') % 2 = 0)
    (hS : (d' % 2 = 0 → (p ≠ 0 → S ≤ 0) ∧ S ≤ 2 * (25 / 8 * l)) ∧ (d' % 2 = 1 → (p ≠ 0 → S ≤ 1 / 32 * l) ∧ S ≤ 25 / 8 * l))
    (hT : (d' % 2 = 0 → (q ≠ 0 → T ≤ 0) ∧ T ≤ 2 * (25 / 8 * l)) ∧ (d' % 2 = 1 → (q ≠ 0 → T ≤ 1 / 32 * l) ∧ T ≤ 25 / 8 * l))
    (used : ¬ (p = 0 ∧ q = 0)) (j1 : p = 0 ∨ q = 0 → n ≠ 0 ∨ Z) (j2 : Z' → p ≠ 0 ∧ q ≠ 0 ∧ (n ≠ 0 ∨ Z)) : FanAboveRungsAt l (S + T - n * (199 / 100 * r) + X) d' Z' := by
  have mul : ∀ i : ℕ, i ≤ n → (i : ℝ) * (199 / 100 * r) ≤ n * (199 / 100 * r) := fun i h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have even : d' % 2 = 0 → X - n * (199 / 100 * r) ≤ -(21 / 100 * l) ∧ (n ≠ 0 ∨ Z → X - n * (199 / 100 * r) ≤ -(323 / 50 * l)) := fun e => by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · have := h.even (by omega)
        refine ⟨by push_cast; linarith, fun z => ?_⟩
        have := h.even_joined (by omega) (z.resolve_left fun h => h rfl)
        push_cast; linarith
      · have := h.odd (by omega)
        exact ⟨by push_cast; linarith, fun _ => by push_cast; linarith⟩
    · have m2 := mul 2 h2
      push_cast at m2
      have : X ≤ 0 := by
        rcases Nat.mod_two_eq_zero_or_one d with hd | hd
        · linarith [h.even hd]
        · linarith [h.odd hd]
      exact ⟨by linarith, fun _ => by linarith⟩
  have odd : d' % 2 = 1 → X - n * (199 / 100 * r) ≤ -(62 / 25 * l) ∧ (n ≠ 0 ∨ Z → X - n * (199 / 100 * r) ≤ -(22 / 5 * l)) := fun e => by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · have := h.odd (by omega)
        refine ⟨by push_cast; linarith, fun z => ?_⟩
        have := h.odd_joined (by omega) (z.resolve_left fun h => h rfl)
        push_cast; linarith
      · have := h.even (by omega)
        exact ⟨by push_cast; linarith, fun _ => by push_cast; linarith⟩
    · have m2 := mul 2 h2
      push_cast at m2
      have : X ≤ 0 := by
        rcases Nat.mod_two_eq_zero_or_one d with hd | hd
        · linarith [h.even hd]
        · linarith [h.odd hd]
      exact ⟨by linarith, fun _ => by linarith⟩
  refine ⟨fun e => ?_, fun e z => ?_, fun e => ?_, fun e z => ?_⟩
  · obtain ⟨s1, s2⟩ := hS.1 e
    obtain ⟨t1, t2⟩ := hT.1 e
    obtain ⟨x1, x2⟩ := even e
    by_cases hp : p = 0
    · linarith [t1 fun hq => used ⟨hp, hq⟩, x2 (j1 (Or.inl hp))]
    · by_cases hq : q = 0
      · linarith [s1 hp, x2 (j1 (Or.inr hq))]
      · linarith [s1 hp, t1 hq]
  · obtain ⟨hp, hq, z⟩ := j2 z
    linarith [(hS.1 e).1 hp, (hT.1 e).1 hq, (even e).2 z]
  · obtain ⟨s1, s2⟩ := hS.2 e
    obtain ⟨t1, t2⟩ := hT.2 e
    obtain ⟨x1, x2⟩ := odd e
    by_cases hp : p = 0
    · linarith [t1 fun hq => used ⟨hp, hq⟩, x2 (j1 (Or.inl hp))]
    · by_cases hq : q = 0
      · linarith [s1 hp, x2 (j1 (Or.inr hq))]
      · linarith [s1 hp, t1 hq]
  · obtain ⟨hp, hq, z⟩ := j2 z
    linarith [(hS.2 e).1 hp, (hT.2 e).1 hq, (odd e).2 z]

/-- **Column `0`**: `S` is the robot less `199/100` of the tour on rung `0`, which the tour passes `n` times. -/
theorem fanAboveRungs_end (l0 : 0 < l) (h : FanAboveRungsAt l X d Z) (hS : (d % 2 = 0 → (n ≠ 0 → S ≤ 0) ∧ S ≤ 2 * (25 / 8 * l)) ∧ (d % 2 = 1 → (n ≠ 0 → S ≤ 1 / 32 * l) ∧ S ≤ 25 / 8 * l)) (hn : n ≠ 0 ∨ Z) : S + X ≤ 0 := by
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · rcases hn with hn | z
    · linarith [(hS.1 hd).1 hn, h.even hd]
    · linarith [(hS.1 hd).2, h.even_joined hd z]
  · rcases hn with hn | z
    · linarith [(hS.2 hd).1 hn, h.odd hd]
    · linarith [(hS.2 hd).2, h.odd_joined hd z]

end Numbers

/-! ## The last two gaps -/

section Top

/-- **What a tour does in the last two gaps**, seen from the side `e`: `p`, `q` are its passages of the links of `e` and of the other side in the first of the two gaps, `u`, `v` those in the last gap, `n` and `k` those of the rungs behind the two gaps.
`σ₁`, `σ₂` count the ends of the tour at the two nodes between the gaps, `σ₃`, `σ₄` those in the last column (first the side `e`). -/
structure FanAboveRungsTop (p q n u v k σ₁ σ₂ σ₃ σ₄ : ℕ) (Z : Prop) : Prop where
  one : (n + p + u + σ₁) % 2 = 0
  two : (n + q + v + σ₂) % 2 = 0
  three : (k + u + σ₃) % 2 = 0
  four : (k + v + σ₄) % 2 = 0
  used : ¬ (p = 0 ∧ q = 0)
  used' : ¬ (u = 0 ∧ v = 0)
  joined' : u = 0 ∨ v = 0 → k ≠ 0
  joined : p = 0 ∨ q = 0 → n ≠ 0 ∨ (u ≠ 0 ∧ v ≠ 0 ∧ k ≠ 0)
  behind : Z → p ≠ 0 ∧ q ≠ 0 ∧ (n ≠ 0 ∨ (u ≠ 0 ∧ v ≠ 0 ∧ k ≠ 0))

/-- **The weights of the last two gaps**, `l` is the size of the first: `P`, `Q` its side links, `N` the rung behind it, `U`, `V` the side links of the last gap, `R` the last rung. -/
structure FanAboveRungsSizes (l P Q N U V R : ℝ) : Prop where
  pos : 0 < l
  P0 : 0 ≤ P
  Q0 : 0 ≤ Q
  U0 : 0 ≤ U
  V0 : 0 ≤ V
  P1 : P ≤ 25 / 8 * l
  Q1 : Q ≤ 25 / 8 * l
  U1 : U ≤ 25 / 4 * l
  V1 : V ≤ 25 / 4 * l
  PQ : l ≤ P + Q
  UV : 2 * l ≤ U + V
  N0 : 2 * l ≤ N
  N1 : N ≤ 25 / 4 * l
  R0 : 4 * l ≤ R

/-- Two passages count as many as all larger numbers of the same parity. -/
theorem fanAboveRungs_small (p : ℕ) : ∃ p', p' ≤ 2 ∧ p' ≤ p ∧ p' % 2 = p % 2 ∧ (p' = 0 ↔ p = 0) := by
  rcases Nat.lt_or_ge p 3 with h | h
  · exact ⟨p, by omega, le_rfl, rfl, Iff.rfl⟩
  · rcases Nat.mod_two_eq_zero_or_one p with e | e
    · exact ⟨2, le_rfl, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega, by omega⟩

variable {l P Q N U V R C : ℝ} {p q n u v k σ₁ σ₂ σ₃ σ₄ d : ℕ} {Z : Prop}

/-- It is enough to look at tours that pass every link at most twice. -/
theorem fanAboveRungs_top (s : FanAboveRungsSizes l P Q N U V R) (t : FanAboveRungsTop p q n u v k σ₁ σ₂ σ₃ σ₄ Z)
    (h : ∀ p' ≤ 2, ∀ q' ≤ 2, ∀ n' ≤ 2, ∀ u' ≤ 2, ∀ v' ≤ 2, ∀ k' ≤ 2, FanAboveRungsTop p' q' n' u' v' k' σ₁ σ₂ σ₃ σ₄ Z →
      FanAboveRungsAt l (C - 199 / 100 * (p' * P + q' * Q + n' * N + u' * U + v' * V + k' * R)) (p' + d) Z) :
    FanAboveRungsAt l (C - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + d) Z := by
  obtain ⟨p', p1, p2, p3, p4⟩ := fanAboveRungs_small p
  obtain ⟨q', q1, q2, q3, q4⟩ := fanAboveRungs_small q
  obtain ⟨n', n1, n2, n3, n4⟩ := fanAboveRungs_small n
  obtain ⟨u', u1, u2, u3, u4⟩ := fanAboveRungs_small u
  obtain ⟨v', v1, v2, v3, v4⟩ := fanAboveRungs_small v
  obtain ⟨k', k1, k2, k3, k4⟩ := fanAboveRungs_small k
  have t' : FanAboveRungsTop p' q' n' u' v' k' σ₁ σ₂ σ₃ σ₄ Z := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
    have b5 : ¬ (p' = 0 ∧ q' = 0) := by rw [p4, q4]; exact a5
    have b6 : ¬ (u' = 0 ∧ v' = 0) := by rw [u4, v4]; exact a6
    have b7 : u' = 0 ∨ v' = 0 → k' ≠ 0 := by rw [u4, v4, Ne, k4]; exact a7
    have b8 : p' = 0 ∨ q' = 0 → n' ≠ 0 ∨ (u' ≠ 0 ∧ v' ≠ 0 ∧ k' ≠ 0) := by simp only [ne_eq, p4, q4, n4, u4, v4, k4]; exact a8
    have b9 : Z → p' ≠ 0 ∧ q' ≠ 0 ∧ (n' ≠ 0 ∨ (u' ≠ 0 ∧ v' ≠ 0 ∧ k' ≠ 0)) := by simp only [ne_eq, p4, q4, n4, u4, v4, k4]; exact a9
    clear a5 a6 a7 a8 a9 p4 q4 n4 u4 v4 k4
    exact ⟨by omega, by omega, by omega, by omega, b5, b6, b7, b8, b9⟩
  clear p4 q4 n4 u4 v4 k4
  have H := h p' p1 q' q1 n' n1 u' u1 v' v1 k' k1 t'
  have mul : ∀ {i j : ℕ} {w : ℝ}, i ≤ j → 0 ≤ w → (i : ℝ) * w ≤ j * w := fun h hw => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hw
  have l0 := s.pos
  have m1 := mul p2 s.P0
  have m2 := mul q2 s.Q0
  have m3 := mul n2 (show 0 ≤ N by linarith [s.N0])
  have m4 := mul u2 s.U0
  have m5 := mul v2 s.V0
  have m6 := mul k2 (show 0 ≤ R by linarith [s.R0])
  exact ⟨fun e => by linarith [H.even (by omega)], fun e z => by linarith [H.even_joined (by omega) z], fun e => by linarith [H.odd (by omega)], fun e z => by linarith [H.odd_joined (by omega) z]⟩

set_option maxHeartbeats 1000000 in
/-- `s` and `t` before the last two columns, the fixed walk. -/
theorem fanAboveRungs_top_low (s : FanAboveRungsSizes l P Q N U V R) (t : FanAboveRungsTop p q n u v k 0 0 0 0 Z) :
    FanAboveRungsAt l (2 * P + 2 * Q + 2 * U + 2 * V - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 2) Z := by
  refine fanAboveRungs_top s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith), fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- One end between the last two gaps, on the side `e`, the fixed walk. -/
theorem fanAboveRungs_top_one (s : FanAboveRungsSizes l P Q N U V R) (t : FanAboveRungsTop p q n u v k 1 0 0 0 Z) :
    FanAboveRungsAt l (P + 2 * Q + 2 * U + 2 * V - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveRungs_top s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith), fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- Both ends between the last two gaps, the fixed walk. -/
theorem fanAboveRungs_top_both (s : FanAboveRungsSizes l P Q N U V R) (t : FanAboveRungsTop p q n u v k 1 1 0 0 Z) :
    FanAboveRungsAt l (P + Q + 2 * U + 2 * V - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveRungs_top s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith), fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- One end between the last two gaps and one in the last column, on different sides, the fixed walk. -/
theorem fanAboveRungs_top_opposite (s : FanAboveRungsSizes l P Q N U V R) (t : FanAboveRungsTop p q n u v k 0 1 1 0 Z) :
    FanAboveRungsAt l (P + Q + U + 2 * V - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveRungs_top s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith), fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- Both ends in the last column, the fixed walk. -/
theorem fanAboveRungs_top_last (s : FanAboveRungsSizes l P Q N U V R) (t : FanAboveRungsTop p q n u v k 0 0 1 1 Z) :
    FanAboveRungsAt l (P + Q + U + V - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveRungs_top s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith), fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- One end in the last column, on the side `e`, the other one before the last two columns, the fixed walk. -/
theorem fanAboveRungs_top_far (s : FanAboveRungsSizes l P Q N U V R) (h : U ≤ 9 / 2 * l ∨ 11 / 2 * l ≤ R ∨ Q ≤ 27 / 10 * l) (t : FanAboveRungsTop p q n u v k 0 0 1 0 Z) :
    FanAboveRungsAt l (P + 2 * Q + U + 2 * V - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveRungs_top s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  rcases h with h | h | h <;> interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith), fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- `s` and `t` on the side `e`, in the last two columns, the fixed walk. -/
theorem fanAboveRungs_top_near (s : FanAboveRungsSizes l P Q N U V R) (h : U ≤ 9 / 2 * l ∨ 11 / 2 * l ≤ R) (t : FanAboveRungsTop p q n u v k 1 0 1 0 Z) :
    FanAboveRungsAt l (2 * P + 2 * Q + U + 2 * V - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 2) Z := by
  refine fanAboveRungs_top s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  rcases h with h | h <;> interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith), fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- One end in the last column, on the side `e`, the other one before the last two columns, the walk over the last rung and round. -/
theorem fanAboveRungs_top_far_round (s : FanAboveRungsSizes l P Q N U V R) (h1 : 9 / 2 * l ≤ U) (h2 : R ≤ 11 / 2 * l) (t : FanAboveRungsTop p q n u v k 0 0 1 0 Z) :
    FanAboveRungsAt l (2 * P + Q + V + R - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 2) Z := by
  refine fanAboveRungs_top s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith), fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- `s` and `t` on the side `e`, in the last two columns, the walk over the last rung and round. -/
theorem fanAboveRungs_top_near_round (s : FanAboveRungsSizes l P Q N U V R) (h1 : 9 / 2 * l ≤ U) (h2 : R ≤ 11 / 2 * l) (t : FanAboveRungsTop p q n u v k 1 0 1 0 Z) :
    FanAboveRungsAt l (P + Q + V + R - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveRungs_top s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith), fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- The walk that turns before the last two gaps and comes home over the last rung. -/
theorem fanAboveRungs_top_turn_over (s : FanAboveRungsSizes l P Q N U V R) (h1 : 27 / 10 * l ≤ Q) (h2 : R ≤ V + N + U) (t : FanAboveRungsTop p q n u v k 0 0 1 0 Z) :
    FanAboveRungsAt l (P + N + V + R - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveRungs_top s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith), fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- The walk that turns before the last two gaps and comes home the way back. -/
theorem fanAboveRungs_top_turn_back (s : FanAboveRungsSizes l P Q N U V R) (h1 : 27 / 10 * l ≤ Q) (h2 : V + N + U ≤ R) (t : FanAboveRungsTop p q n u v k 0 0 1 0 Z) :
    FanAboveRungsAt l (P + 2 * N + U + 2 * V - 199 / 100 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveRungs_top s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith), fun e => by first | omega | (push_cast; linarith), fun e z => by have := a9 z; first | omega | (push_cast; linarith)⟩

end Top

/-! ## The passages of a tour, and the gaps before the last two -/

section Tour

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K h x y x' y' : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ : ℝ} {b b' d d' : Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- **The weights**: the side links of gap `j` weigh at most `25/8 · 2 ^ j`, both together at least `2 ^ j`, and rung `j` weighs between `2 ^ j` and `25/8 · 2 ^ j`. -/
structure FanAboveRungsWeights (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (K : ℕ) : Prop where
  side0 : ∀ a, ∀ j < K, 0 ≤ rungsSide c w a j
  side1 : ∀ a, ∀ j < K, rungsSide c w a j ≤ 25 / 8 * 2 ^ j
  both : ∀ j < K, 2 ^ j ≤ rungsSide c w false j + rungsSide c w true j
  rung0 : ∀ j ≤ K, 2 ^ j ≤ rungsRung c w j
  rung1 : ∀ j ≤ K, rungsRung c w j ≤ 25 / 8 * 2 ^ j

/-- How many of `s = (b, x)` and `t = (b', y)` are the node `(a, i)`. -/
def fanAboveRungsEnds (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (a : Bool) (i : ℕ) : ℕ := (if (a, i) = (b, x) then 1 else 0) + if (a, i) = (b', y) then 1 else 0

omit [DecidableEq V] in
/-- Only the parity of the passages matters. -/
theorem FanAboveRungsAt.congr {l X : ℝ} {p q : ℕ} {Z : Prop} (h : FanAboveRungsAt l X p Z) (e : p % 2 = q % 2) : FanAboveRungsAt l X q Z :=
  ⟨fun a => h.even (e.trans a), fun a => h.even_joined (e.trans a), fun a => h.odd (e.trans a), fun a => h.odd_joined (e.trans a)⟩

omit [DecidableEq V] in
/-- **The gaps before column `h`.**  The robot passes them like the fixed walk between `(d, x')` and `(d', y')`, which are the ends of the tour as far as they lie in the columns up to `h`.
If the bound holds at column `h`, the robot pays at most `199/100` of what the tour pays, in total. -/
theorem fanAboveRungs_below (W : FanAboveRungsWeights c w K) (u : FanAboveLastUse K x y b b' m n) (hh : h ≤ K) (ends : ∀ a, ∀ i ≤ h, fanAboveRungsEnds d x' d' y' a i % 2 = fanAboveRungsEnds b x b' y a i % 2)
    {X : ℝ} {k : ℕ} (e : Bool) (hk : k % 2 = fanAboveLastPass d x' d' y' e h % 2) (hX : FanAboveRungsAt (2 ^ h) X (m e h + k) (fanAboveLastJoined m n h)) :
    X + fanAboveLastPrice h c w d x' d' y' ≤ 199 / 100 * (n 0 * rungsRung c w 0 + ∑ j ∈ Finset.range h, (m false j * rungsSide c w false j + m true j * rungsSide c w true j + n (j + 1) * rungsRung c w (j + 1))) := by
  -- both sides agree in parity, in every gap
  have par : ∀ j ≤ h, (m false j + fanAboveLastPass d x' d' y' false j) % 2 = (m true j + fanAboveLastPass d x' d' y' true j) % 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e1 := u.first_even false
      have e2 := u.first_even true
      have f1 := fanAboveLast_pass_first d x' d' y' false
      have f2 := fanAboveLast_pass_first d x' d' y' true
      have g1 := ends false 0 (Nat.zero_le _)
      have g2 := ends true 0 (Nat.zero_le _)
      unfold fanAboveRungsEnds at g1 g2
      omega
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have e1 := u.even false j (by omega)
      have e2 := u.even true j (by omega)
      have f1 := fanAboveLast_pass_even d x' d' y' false j
      have f2 := fanAboveLast_pass_even d x' d' y' true j
      have g1 := ends false (j + 1) hj
      have g2 := ends true (j + 1) hj
      unfold fanAboveRungsEnds at g1 g2
      omega
  have side : ∀ a, ∀ j < h, _ := fun a j (hj : j < h) => fanAboveLast_side (p := m a j) (α := fanAboveLastPass d x' d' y' a j) (a := rungsSide c w a j) (A := 25 / 8 * 2 ^ j) (a' := 199 / 100 * rungsSide c w a j) (E := 1 / 32 * 2 ^ j)
    (fanAboveLast_pass d x' d' y' a j) (W.side0 a j (by omega)) (W.side1 a j (by omega)) (by linarith [W.side0 a j (by omega)]) (by linarith [W.side1 a j (by omega)])
  have go : ∀ k j, j + k = h → FanAboveRungsAt (2 ^ j)
      (∑ i ∈ Finset.Ico j h, (fanAboveLastPass d x' d' y' false i * rungsSide c w false i + fanAboveLastPass d x' d' y' true i * rungsSide c w true i - 199 / 100 * (m false i * rungsSide c w false i + m true i * rungsSide c w true i + n (i + 1) * rungsRung c w (i + 1))) + X)
      (m false j + fanAboveLastPass d x' d' y' false j) (fanAboveLastJoined m n j) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = h := by omega
      rw [Finset.Ico_self, Finset.sum_empty, zero_add]
      refine hX.congr ?_
      have := par j le_rfl
      cases e <;> omega
    | succ k ih =>
      intro j hj
      have jh : j < h := by omega
      have i2 := ih (j + 1) (by omega)
      have p : (0 : ℝ) < 2 ^ j := by positivity
      rw [pow_succ, mul_comm] at i2
      have hS := side false j jh
      have hT := side true j jh
      rw [← par j jh.le] at hT
      have r := W.rung0 (j + 1) (by omega)
      rw [pow_succ, mul_comm] at r
      have key := fanAboveRungs_step p i2 r (n := n (j + 1)) (d' := m false j + fanAboveLastPass d x' d' y' false j) (by
        have e1 := u.even false j (by omega)
        have f1 := fanAboveLast_pass_even d x' d' y' false j
        have g1 := ends false (j + 1) (by omega)
        unfold fanAboveRungsEnds at g1
        omega) hS hT (u.used j (by omega)) (u.joined j (by omega)) (Z' := fanAboveLastJoined m n j) fun z => ⟨z.1, z.2.1, u.behind j z⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot jh]
      convert key using 1
      ring
  have g0 := go h 0 (Nat.zero_add h)
  have r0 := W.rung0 0 (Nat.zero_le _)
  have r1 := W.rung1 0 (Nat.zero_le _)
  have p0 : (0 : ℝ) < 2 ^ 0 := by positivity
  have hS := fanAboveLast_side (p := n 0) (α := fanAboveLastOver d d') (a := rungsRung c w 0) (A := 25 / 8 * 2 ^ 0) (a' := 199 / 100 * rungsRung c w 0) (E := 1 / 32 * 2 ^ 0) (by unfold fanAboveLastOver; split_ifs <;> simp) (by linarith) r1 (by linarith) (by linarith)
  have q : (n 0 + fanAboveLastOver d d') % 2 = (m false 0 + fanAboveLastPass d x' d' y' false 0) % 2 := by
    have e1 := u.first_even false
    have f1 := fanAboveLast_pass_first d x' d' y' false
    have g1 := ends false 0 (Nat.zero_le _)
    unfold fanAboveRungsEnds at g1
    omega
  rw [q] at hS
  have key := fanAboveRungs_end p0 g0 hS u.first
  rw [← Finset.range_eq_Ico, Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  rw [fanAboveLastPrice]
  linarith

omit [DecidableEq V] in
/-- The last two gaps of a tour. -/
theorem fanAboveRungs_use (u : FanAboveLastUse (h + 2) x y b b' m n) (e : Bool) :
    FanAboveRungsTop (m e h) (m (!e) h) (n (h + 1)) (m e (h + 1)) (m (!e) (h + 1)) (n (h + 2)) (fanAboveRungsEnds b x b' y e (h + 1)) (fanAboveRungsEnds b x b' y (!e) (h + 1)) (fanAboveRungsEnds b x b' y e (h + 2)) (fanAboveRungsEnds b x b' y (!e) (h + 2)) (fanAboveLastJoined m n h) := by
  have last : ¬ fanAboveLastJoined m n (h + 2) := fun z => z.1 (u.last false)
  have k0 : fanAboveLastJoined m n (h + 1) → n (h + 2) ≠ 0 := fun z => (u.behind (h + 1) z).resolve_right last
  have ev : ∀ a, (n (h + 1) + m a h + m a (h + 1) + fanAboveRungsEnds b x b' y a (h + 1)) % 2 = 0 := fun a => by
    have := u.even a h (by omega)
    unfold fanAboveRungsEnds; omega
  have ev' : ∀ a, (n (h + 2) + m a (h + 1) + fanAboveRungsEnds b x b' y a (h + 2)) % 2 = 0 := fun a => by
    have : (n (h + 2) + m a (h + 1) + m a (h + 2) + (if (a, h + 2) = (b, x) then 1 else 0) + if (a, h + 2) = (b', y) then 1 else 0) % 2 = 0 := u.even a (h + 1) (by omega)
    have := u.last a
    unfold fanAboveRungsEnds; omega
  have u1 := u.used h (by omega)
  have u2 := u.used (h + 1) (by omega)
  have j1 := u.joined h (by omega)
  have j2 := u.joined (h + 1) (by omega)
  have beh : fanAboveLastJoined m n (h + 1) → m e (h + 1) ≠ 0 ∧ m (!e) (h + 1) ≠ 0 ∧ n (h + 2) ≠ 0 := fun z => by
    cases e
    exacts [⟨z.1, z.2.1, k0 z⟩, ⟨z.2.1, z.1, k0 z⟩]
  refine ⟨ev e, ev (!e), ev' e, ev' (!e), ?_, ?_, fun hz => ?_, fun hz => ?_, fun z => ⟨?_, ?_, (u.behind h z).imp_right beh⟩⟩
  · cases e
    exacts [u1, fun z => u1 z.symm]
  · cases e
    exacts [u2, fun z => u2 z.symm]
  · refine (j2 ?_).resolve_right last
    cases e
    exacts [hz, hz.symm]
  · refine (j1 ?_).imp_right beh
    cases e
    exacts [hz, hz.symm]
  · cases e
    exacts [z.1, z.2.1]
  · cases e
    exacts [z.2.1, z.1]

omit [DecidableEq V] in
/-- The weights of the last two gaps. -/
theorem fanAboveRungs_sizes (W : FanAboveRungsWeights c w (h + 2)) (e : Bool) :
    FanAboveRungsSizes (2 ^ h) (rungsSide c w e h) (rungsSide c w (!e) h) (rungsRung c w (h + 1)) (rungsSide c w e (h + 1)) (rungsSide c w (!e) (h + 1)) (rungsRung c w (h + 2)) := by
  have both : ∀ j < h + 2, 2 ^ j ≤ rungsSide c w e j + rungsSide c w (!e) j := fun j hj => by
    have := W.both j hj
    cases e
    · exact this
    · rw [add_comm]; exact this
  have e1 : (2 : ℝ) ^ (h + 1) = 2 * 2 ^ h := by ring
  have e2 : (2 : ℝ) ^ (h + 2) = 4 * 2 ^ h := by ring
  have a1 := W.side1 e (h + 1) (by omega)
  have a2 := W.side1 (!e) (h + 1) (by omega)
  have a3 := both (h + 1) (by omega)
  have a4 := W.rung0 (h + 1) (by omega)
  have a5 := W.rung1 (h + 1) (by omega)
  have a6 := W.rung0 (h + 2) le_rfl
  rw [e1] at a1 a2 a3 a4 a5
  rw [e2] at a6
  exact ⟨by positivity, W.side0 _ _ (by omega), W.side0 _ _ (by omega), W.side0 _ _ (by omega), W.side0 _ _ (by omega), W.side1 _ _ (by omega), W.side1 _ _ (by omega), by linarith, by linarith, both h (by omega), a3, a4, by linarith, a6⟩

/-- **The price of a robot against a tour**: the bound for the last two gaps is enough. -/
theorem fanAboveRungs_compare (H : RungsLadder G B (h + 2) c) (W : FanAboveRungsWeights c w (h + 2)) (hx : x ≤ h + 2) (hy : y ≤ h + 2) (e : Bool) (ends : ∀ a, ∀ i ≤ h, fanAboveRungsEnds d x' d' y' a i % 2 = fanAboveRungsEnds b x b' y a i % 2) {C : ℝ} {k : ℕ}
    (hk : k % 2 = fanAboveLastPass d x' d' y' e h % 2)
    (top : ∀ {p q n u v k' : ℕ} {Z : Prop}, FanAboveRungsTop p q n u v k' (fanAboveRungsEnds b x b' y e (h + 1)) (fanAboveRungsEnds b x b' y (!e) (h + 1)) (fanAboveRungsEnds b x b' y e (h + 2)) (fanAboveRungsEnds b x b' y (!e) (h + 2)) Z →
      FanAboveRungsAt (2 ^ h) (C - 199 / 100 * (p * rungsSide c w e h + q * rungsSide c w (!e) h + n * rungsRung c w (h + 1) + u * rungsSide c w e (h + 1) + v * rungsSide c w (!e) (h + 1) + k' * rungsRung c w (h + 2))) (p + k) Z)
    {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) : C + fanAboveLastPrice h c w d x' d' y' ≤ 199 / 100 * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  have := fanAboveRungs_below W u (by omega) ends e hk (top (fanAboveRungs_use u e))
  rw [hu, Finset.sum_range_succ, Finset.sum_range_succ]
  cases e <;> simp only [Bool.not_false, Bool.not_true] at this <;> linarith

omit [DecidableEq V] in
/-- The price of the fixed walk, one gap more. -/
theorem fanAboveRungs_price (e : Bool) : fanAboveLastPrice (K + 1) c w b x b' y = fanAboveLastPass b x b' y e K * rungsSide c w e K + fanAboveLastPass b x b' y (!e) K * rungsSide c w (!e) K + fanAboveLastPrice K c w b x b' y := by
  unfold fanAboveLastPrice
  rw [Finset.sum_range_succ]
  cases e <;> simp only [Bool.not_false, Bool.not_true] <;> ring

omit [DecidableEq V] in
/-- It does not change if `s` and `t` are exchanged. -/
theorem fanAboveRungs_price_comm : fanAboveLastPrice K c w b x b' y = fanAboveLastPrice K c w b' y b x := by
  unfold fanAboveLastPrice
  have : fanAboveLastOver b b' = fanAboveLastOver b' b := by unfold fanAboveLastOver; simp only [eq_comm]
  simp only [fanAboveLast_pass_comm b x b' y, this]

end Tour

/-! ## The walks -/

section Walks

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K h x y : ℕ} {c : Bool → ℕ → V} {b b' e : Bool}

/-- The columns `0, …, j` of a ladder are a ladder. -/
theorem fanAboveRungs_cut (H : RungsLadder G B K c) {j : ℕ} (hj : j ≤ K) : ∃ B' : Finset V, RungsLadder G B' j c ∧ ∀ v ∈ B', v ∈ B := by
  classical
  have mem : ∀ v, v ∈ B.filter (fun v => ∃ a, ∃ i ≤ j, c a i = v) ↔ ∃ a, ∃ i ≤ j, c a i = v := fun v => by
    rw [Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨a, i, hi, rfl⟩ := h
    exact (H.mem _).2 ⟨a, i, hi.trans hj, rfl⟩
  have col : ∀ a i, i ≤ K → c a i ∈ B.filter (fun v => ∃ a, ∃ i ≤ j, c a i = v) → i ≤ j := fun a i hi h => by
    obtain ⟨a', i', hi', e⟩ := (mem _).1 h
    obtain ⟨-, rfl⟩ := H.inj _ _ _ _ (hi'.trans hj) hi e
    exact hi'
  have sub : ∀ v ∈ B.filter (fun v => ∃ a, ∃ i ≤ j, c a i = v), v ∈ B := fun v hv => (Finset.mem_filter.1 hv).1
  refine ⟨_, ⟨fun a b i i' hi hi' => H.inj a b i i' (hi.trans hj) (hi'.trans hj), mem, fun p q => ⟨fun hl => ?_, fun hl => ?_⟩⟩, sub⟩
  · rcases (H.link p q).1 ⟨hl.1, sub _ hl.2.1, sub _ hl.2.2⟩ with ⟨a, i, hi, rfl, rfl⟩ | ⟨a, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨a, i, col _ _ hi hl.2.1, rfl, rfl⟩
    · exact Or.inr ⟨a, i, col _ _ hi hl.2.2, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨a, i, col _ _ hi hl.2.1, Or.inr ⟨rfl, rfl⟩⟩
  · rcases hl with ⟨a, i, hi, rfl, rfl⟩ | ⟨a, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(H.rung a (hi.trans hj)).1, (mem _).2 ⟨_, _, hi, rfl⟩, (mem _).2 ⟨_, _, hi, rfl⟩⟩
    · exact ⟨(H.side a (lt_of_lt_of_le hi hj)).1, (mem _).2 ⟨_, _, hi.le, rfl⟩, (mem _).2 ⟨_, _, hi, rfl⟩⟩
    · exact ⟨(H.side a (lt_of_lt_of_le hi hj)).1.symm, (mem _).2 ⟨_, _, hi, rfl⟩, (mem _).2 ⟨_, _, hi.le, rfl⟩⟩

/-- A way in a part of the nodes. -/
theorem fanAboveRungs_way {B' : Finset V} (h : ∀ v ∈ B', v ∈ B) {p q : V} {l : List V} (hl : LooksWay G B' p q l) : LooksWay G B p q l :=
  ⟨hl.head, hl.last, hl.chain.imp fun _ _ a => ⟨a.1, h _ a.2.1, h _ a.2.2⟩, fun v hv => h _ (hl.sub v hv)⟩

/-- **Over the last rung and round**, from the last column to any node before it: over the rung, one gap back, and then the fixed walk in the columns up to `h + 1`. -/
theorem fanAboveRungs_round (H : RungsLadder G B (h + 2) c) (hy : y ≤ h + 1) (e b' : Bool) :
    ∃ L, LooksWay G B (c e (h + 2)) (c b' y) L ∧ (∀ v ∈ B, v ∈ L) ∧ ∀ w, walkWeight w L = rungsRung c w (h + 2) + rungsSide c w (!e) (h + 1) + fanAboveLastPrice (h + 1) c w (!e) (h + 1) b' y := by
  obtain ⟨B', H', sub⟩ := fanAboveRungs_cut H (show h + 1 ≤ h + 2 by omega)
  obtain ⟨L, l1, l2⟩ := fanAboveLast_walk H' (x := h + 1) le_rfl hy (!e) b'
  have l3 := fanAboveRungs_way sub (looks_way l1)
  obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue (rungs_pair (H.rung e le_rfl)) (rungs_pair (looks_symm (H.side (!e) (show h + 1 < h + 2 by omega))))
  obtain ⟨M2, n1, n2, n3⟩ := longRungs_glue m1 l3
  refine ⟨M2, n1, fun v hv => ?_, fun w => ?_⟩
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rcases Nat.lt_or_ge j (h + 2) with hj' | hj'
    · exact (n3 _).2 (Or.inr ((l1.mem _).2 ((H'.mem _).2 ⟨a, j, by omega, rfl⟩)))
    · obtain rfl : j = h + 2 := by omega
      refine (n3 _).2 (Or.inl ((m3 _).2 (Or.inl ?_)))
      rcases Bool.eq_or_eq_not a e with rfl | rfl <;> simp
  · rw [n2, m2, l2, rungs_pair_weight, rungs_pair_weight, rungs_rung w e (h + 2)]
    have : w s(c (!e) (h + 1 + 1), c (!e) (h + 1)) = rungsSide c w (!e) (h + 1) := congrArg w Sym2.eq_swap
    rw [this]

/-- From column `h` of one side to column `0` and out to column `j` of the other side. -/
theorem fanAboveRungs_turn (H : RungsLadder G B K c) {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K) (e : Bool) :
    ∃ L, LooksWay G B (c e i) (c (!e) j) L ∧ (∀ v, (∃ k ≤ i, v = c e k) ∨ (∃ k ≤ j, v = c (!e) k) → v ∈ L) ∧ ∀ w, walkWeight w L = ∑ k ∈ Finset.Ico 0 i, rungsSide c w e k + rungsRung c w 0 + ∑ k ∈ Finset.Ico 0 j, rungsSide c w (!e) k := by
  obtain ⟨l1, a1, a2, a3⟩ := fanAbove_up H e (Nat.zero_le i) hi
  obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H (!e) (Nat.zero_le j) hj
  obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue (ladders_reverse a1) (rungs_pair (H.rung e (Nat.zero_le K)))
  obtain ⟨M2, n1, n2, n3⟩ := longRungs_glue m1 b1
  refine ⟨M2, n1, fun v hv => ?_, fun w => ?_⟩
  · rcases hv with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact (n3 _).2 (Or.inl ((m3 _).2 (Or.inl (List.mem_reverse.2 (a3 k (Nat.zero_le _) hk)))))
    · exact (n3 _).2 (Or.inr (b3 k (Nat.zero_le _) hk))
  · rw [n2, m2, looks_reverse, a2, b2, rungs_pair_weight, rungs_rung w e 0]

/-- **The way to column `h` on the side that is not the side of `t`**, from any `s` in the columns up to `h`.  With the way back to column `0` and out on the other side it is the fixed walk in the gaps before column `h`. -/
theorem fanAboveRungs_climb (H : RungsLadder G B K c) (hx : x ≤ h) (hh : h < K) (b e : Bool) :
    ∃ L, LooksWay G B (c b x) (c (!e) h) L ∧ c (!e) h ∈ L ∧ ∀ w, walkWeight w L + (∑ k ∈ Finset.Ico 0 h, rungsSide c w (!e) k + rungsRung c w 0 + ∑ k ∈ Finset.Ico 0 h, rungsSide c w e k) = fanAboveLastPrice h c w b x e K := by
  rcases Bool.eq_or_eq_not b e with rfl | rfl
  · obtain ⟨L, l1, l2, l3⟩ := fanAboveRungs_turn H (hx.trans hh.le) hh.le b
    refine ⟨L, l1, l2 _ (Or.inr ⟨h, le_rfl, rfl⟩), fun w => ?_⟩
    have e0 : ∑ j ∈ Finset.range h, (fanAboveLastPass b x b K b j : ℝ) * rungsSide c w b j = ∑ j ∈ Finset.range h, (fanAboveLastPass b x b h b j : ℝ) * rungsSide c w b j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      simp only [fanAboveLastPass, hj, hj.trans hh]
    have e1 := fanAboveLast_sum (K := h) hx le_rfl (g := fanAboveLastPass b x b h b) (rungsSide c w b) fun j => by
      unfold fanAboveLastPass
      simp only [true_and]
      split_ifs <;> omega
    have e2 := fanAboveLast_sum (K := h) le_rfl (Nat.zero_le h) (g := fanAboveLastPass b x b K (!b)) (rungsSide c w (!b)) fun j => by
      unfold fanAboveLastPass
      simp
    have e3 := Finset.sum_Ico_consecutive (rungsSide c w b) (Nat.zero_le x) hx
    rw [l3, fanAboveLast_price, e0, e1, e2, ← e3]
    simp only [Finset.Ico_self, Finset.sum_empty, fanAboveLastOver, ite_true]
    push_cast
    ring
  · obtain ⟨L, l1, l2, l3⟩ := fanAbove_up H (!e) hx hh.le
    refine ⟨L, l1, l3 h hx le_rfl, fun w => ?_⟩
    have e1 := fanAboveLast_sum (K := h) (Nat.zero_le x) hx (g := fanAboveLastPass (!e) x e K (!e)) (rungsSide c w (!e)) fun j => by
      unfold fanAboveLastPass
      by_cases h : j < x <;> simp [h]
    have e2 : ∑ j ∈ Finset.range h, (fanAboveLastPass (!e) x e K (!!e) j : ℝ) * rungsSide c w (!!e) j = ∑ j ∈ Finset.Ico 0 h, rungsSide c w e j := by
      rw [Finset.range_eq_Ico, Bool.not_not]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := (Finset.mem_Ico.1 hj).2
      have : fanAboveLastPass (!e) x e K e j = 1 := by
        unfold fanAboveLastPass
        simp [show j < K by omega]
      rw [this]; simp
    have e3 := Finset.sum_Ico_consecutive (rungsSide c w (!e)) (Nat.zero_le x) hx
    have e4 : fanAboveLastOver (!e) e = 1 := by unfold fanAboveLastOver; simp
    rw [l2, fanAboveLast_price, e1, e2, e4, ← e3]
    simp only [Finset.Ico_self, Finset.sum_empty]
    push_cast
    ring

end Walks

/-! ## The prices against a tour -/

section Compare

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {h x y : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {b b' e : Bool} {Q : List V}

/-- **The fixed walk** has ratio at most `199/100`, but for one end in the last column and the other one not opposite in the column before it.  Then it needs a light link, a dear last rung, or (if the other end lies before the last two columns) a light link on the other side. -/
theorem fanAboveRungs_fixed (H : RungsLadder G B (h + 2) c) (W : FanAboveRungsWeights c w (h + 2)) (hxy : x ≤ y) (hy : y ≤ h + 2) (hne : (b, x) ≠ (b', y))
    (far : y = h + 2 → x ≤ h → rungsSide c w b' (h + 1) ≤ 9 / 2 * 2 ^ h ∨ 11 / 2 * 2 ^ h ≤ rungsRung c w (h + 2) ∨ rungsSide c w (!b') h ≤ 27 / 10 * 2 ^ h)
    (near : y = h + 2 → x = h + 1 → b = b' → rungsSide c w b' (h + 1) ≤ 9 / 2 * 2 ^ h ∨ 11 / 2 * 2 ^ h ≤ rungsRung c w (h + 2))
    (hQ : ModesTour G B (c b x) (c b' y) Q) : fanAboveLastPrice (h + 2) c w b x b' y ≤ 199 / 100 * walkWeight w Q := by
  have s := fanAboveRungs_sizes W b'
  have go := fun {C : ℝ} {k : ℕ} => fanAboveRungs_compare H W (hxy.trans hy) hy b' (d := b) (x' := x) (d' := b') (y' := y) (fun _ _ _ => rfl) (C := C) (k := k) (Q := Q)
  rw [fanAboveRungs_price b', fanAboveRungs_price b', ← add_assoc]
  refine go (k := fanAboveLastPass b x b' y b' h) rfl (fun {p q n u v k' Z} t => ?_) hQ
  rcases Nat.lt_or_ge y (h + 1) with y1 | y1
  · have t' : FanAboveRungsTop p q n u v k' 0 0 0 0 Z := by simpa [fanAboveRungsEnds, show h + 1 ≠ x by omega, show h + 1 ≠ y by omega, show h + 2 ≠ x by omega, show h + 2 ≠ y by omega] using t
    have := fanAboveRungs_top_low s t'
    simp only [fanAboveLastPass, show ¬ h < x by omega, show ¬ h < y by omega, show ¬ h + 1 < x by omega, show ¬ h + 1 < y by omega, and_false, iff_self, ite_true]
    convert this using 1
    push_cast; ring
  · rcases Nat.lt_or_ge y (h + 2) with y2 | y2
    · obtain rfl : y = h + 1 := by omega
      rcases Nat.lt_or_ge x (h + 1) with x1 | x1
      · have t' : FanAboveRungsTop p q n u v k' 1 0 0 0 Z := by simpa [fanAboveRungsEnds, show h + 1 ≠ x by omega, show h + 2 ≠ x by omega] using t
        have := fanAboveRungs_top_one s t'
        simp [fanAboveLastPass, show ¬ h < x by omega, show ¬ h + 1 < x by omega]
        convert this using 1
        ring
      · obtain rfl : x = h + 1 := by omega
        obtain rfl : b = !b' := by
          rcases Bool.eq_or_eq_not b b' with rfl | h
          exacts [absurd rfl hne, h]
        have t' : FanAboveRungsTop p q n u v k' 1 1 0 0 Z := by simpa [fanAboveRungsEnds] using t
        have := fanAboveRungs_top_both s t'
        simp [fanAboveLastPass]
        convert this using 1
        ring
    · obtain rfl : y = h + 2 := by omega
      rcases Nat.lt_or_ge x (h + 1) with x1 | x1
      · have t' : FanAboveRungsTop p q n u v k' 0 0 1 0 Z := by simpa [fanAboveRungsEnds, show h + 1 ≠ x by omega, show h + 2 ≠ x by omega] using t
        have := fanAboveRungs_top_far s (far rfl (by omega)) t'
        simp [fanAboveLastPass, show ¬ h < x by omega, show ¬ h + 1 < x by omega]
        convert this using 1
        ring
      · rcases Nat.lt_or_ge x (h + 2) with x2 | x2
        · obtain rfl : x = h + 1 := by omega
          rcases Bool.eq_or_eq_not b b' with rfl | rfl
          · have t' : FanAboveRungsTop p q n u v k' 1 0 1 0 Z := by simpa [fanAboveRungsEnds] using t
            have := fanAboveRungs_top_near s (near rfl rfl rfl) t'
            simp [fanAboveLastPass]
            convert this using 1
            ring
          · have t' : FanAboveRungsTop p q n u v k' 0 1 1 0 Z := by simpa [fanAboveRungsEnds] using t
            have := fanAboveRungs_top_opposite s t'
            simp [fanAboveLastPass]
            convert this using 1
            ring
        · obtain rfl : x = h + 2 := by omega
          obtain rfl : b = !b' := by
            rcases Bool.eq_or_eq_not b b' with rfl | h
            exacts [absurd rfl hne, h]
          have t' : FanAboveRungsTop p q n u v k' 0 0 1 1 Z := by simpa [fanAboveRungsEnds] using t
          have := fanAboveRungs_top_last s t'
          simp [fanAboveLastPass]
          convert this using 1
          ring

/-- **The walk over the last rung and round** has ratio at most `199/100` if the last rung is light and the last link on the side of `s` is dear; `s = (e, h + 2)`, and `t` lies before the last column, not opposite in column `h + 1`. -/
theorem fanAboveRungs_rounded (H : RungsLadder G B (h + 2) c) (W : FanAboveRungsWeights c w (h + 2)) (hy : y ≤ h + 1) (hb : y = h + 1 → b' = e)
    (h1 : 9 / 2 * 2 ^ h ≤ rungsSide c w e (h + 1)) (h2 : rungsRung c w (h + 2) ≤ 11 / 2 * 2 ^ h)
    (hQ : ModesTour G B (c e (h + 2)) (c b' y) Q) : rungsRung c w (h + 2) + rungsSide c w (!e) (h + 1) + fanAboveLastPrice (h + 1) c w (!e) (h + 1) b' y ≤ 199 / 100 * walkWeight w Q := by
  have s := fanAboveRungs_sizes W e
  have low : fanAboveLastPrice h c w (!e) (h + 1) b' y = fanAboveLastPrice h c w (!e) (h + 2) b' y := by
    unfold fanAboveLastPrice
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have : ∀ a, fanAboveLastPass (!e) (h + 1) b' y a j = fanAboveLastPass (!e) (h + 2) b' y a j := fun a => by
      simp only [fanAboveLastPass, show j < h + 1 by omega, show j < h + 2 by omega]
    rw [this, this]
  rw [fanAboveRungs_price e, low, ← add_assoc]
  refine fanAboveRungs_compare H W le_rfl (show y ≤ h + 2 by omega) e (d := !e) (x' := h + 2) (d' := b') (y' := y) (k := fanAboveLastPass (!e) (h + 1) b' y e h) (fun a i hi => ?_) ?_ (fun {p q n u v k' Z} t => ?_) hQ
  · simp [fanAboveRungsEnds, show i ≠ h + 2 by omega]
  · simp [fanAboveLastPass]
  · rcases Nat.lt_or_ge y (h + 1) with y1 | y1
    · have t' : FanAboveRungsTop p q n u v k' 0 0 1 0 Z := by simpa [fanAboveRungsEnds, show h + 1 ≠ y by omega, show h + 2 ≠ y by omega] using t
      have := fanAboveRungs_top_far_round s h1 h2 t'
      simp [fanAboveLastPass, show ¬ h < y by omega]
      convert this using 1
      ring
    · obtain rfl : y = h + 1 := by omega
      obtain rfl := hb rfl
      have t' : FanAboveRungsTop p q n u v k' 1 0 1 0 Z := by simpa [fanAboveRungsEnds] using t
      have := fanAboveRungs_top_near_round s h1 h2 t'
      simp [fanAboveLastPass]
      convert this using 1
      ring

/-- **The walk that turns** at column `h`, because the next link is dear, has ratio at most `199/100`; `s` lies in the columns up to `h`, `t = (e, h + 2)`. -/
theorem fanAboveRungs_turned (H : RungsLadder G B (h + 2) c) (W : FanAboveRungsWeights c w (h + 2)) (hx : x ≤ h) (h1 : 27 / 10 * 2 ^ h ≤ rungsSide c w (!e) h)
    (hQ : ModesTour G B (c b x) (c e (h + 2)) Q) :
    rungsSide c w e h + rungsRung c w (h + 1) + rungsSide c w (!e) (h + 1) + min (rungsRung c w (h + 2)) (rungsSide c w (!e) (h + 1) + rungsRung c w (h + 1) + rungsSide c w e (h + 1)) + fanAboveLastPrice h c w b x e (h + 2) ≤ 199 / 100 * walkWeight w Q := by
  have s := fanAboveRungs_sizes W e
  refine fanAboveRungs_compare H W (show x ≤ h + 2 by omega) le_rfl e (d := b) (x' := x) (d' := e) (y' := h + 2) (k := 1) (fun _ _ _ => rfl) ?_ (fun {p q n u v k' Z} t => ?_) hQ
  · simp [fanAboveLastPass, show ¬ h < x by omega]
  · have t' : FanAboveRungsTop p q n u v k' 0 0 1 0 Z := by simpa [fanAboveRungsEnds, show h + 1 ≠ x by omega, show h + 2 ≠ x by omega] using t
    rcases le_total (rungsRung c w (h + 2)) (rungsSide c w (!e) (h + 1) + rungsRung c w (h + 1) + rungsSide c w e (h + 1)) with le | le
    · rw [min_eq_left le]
      convert fanAboveRungs_top_turn_over s h1 le t' using 1
    · rw [min_eq_right le]
      convert fanAboveRungs_top_turn_back s h1 le t' using 1
      ring

end Compare

/-! ## The online plan -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K h x y : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ : ℝ} {b b' e : Bool} {Kn : (Sym2 V → ℝ) → Prop}

omit [DecidableEq V] in
/-- What a robot in a node of column `i` sees: the rung, and the side link on its side before and behind the column. -/
theorem fanAboveRungs_seen {L : List V} {w ν : Sym2 V → ℝ} (hν : ∀ E, (∃ x ∈ L, x ∈ E) → w E = ν E) {a : Bool} {i : ℕ} (hi : c a i ∈ L) :
    rungsRung c w i = rungsRung c ν i ∧ rungsSide c w a i = rungsSide c ν a i ∧ ∀ j, i = j + 1 → rungsSide c w a j = rungsSide c ν a j := by
  refine ⟨hν _ ⟨_, hi, ?_⟩, hν _ ⟨_, hi, Sym2.mem_mk_left _ _⟩, fun j hj => hν _ ⟨_, hi, ?_⟩⟩
  · cases a
    exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
  · subst hj; exact Sym2.mem_mk_right _ _

omit [DecidableEq V] in
/-- **The end of the walk that turns**: from `(!e, h)` to column `0`, out on the side `e` to column `h + 1`, over the rung, to the last column, and to `t = (e, h + 2)` over the last rung or the way back, whichever is cheaper. -/
theorem fanAboveRungs_turn_plan (H : RungsLadder G B (h + 2) c) (e : Bool) :
    FanAboveEndPlan G B Kn (c (!e) h) (c e (h + 2)) (· ∈ B) fun w => ∑ k ∈ Finset.Ico 0 h, rungsSide c w (!e) k + rungsRung c w 0 + ∑ k ∈ Finset.Ico 0 h, rungsSide c w e k +
      (rungsSide c w e h + rungsRung c w (h + 1) + rungsSide c w (!e) (h + 1) + min (rungsRung c w (h + 2)) (rungsSide c w (!e) (h + 1) + rungsRung c w (h + 1) + rungsSide c w e (h + 1))) := by
  obtain ⟨L1, a1, a2, a3⟩ := fanAboveRungs_turn H (show h ≤ h + 2 by omega) (show h + 1 ≤ h + 2 by omega) (!e)
  rw [Bool.not_not] at a1 a2 a3
  have sE := rungs_pair (H.side (!e) (show h + 1 < h + 2 by omega))
  have rE := H.rung e (show h + 1 ≤ h + 2 by omega)
  obtain ⟨L2, b1, b2, b3⟩ := longRungs_glue a1 (rungs_pair rE)
  obtain ⟨L3, d1, d2, d3⟩ := longRungs_glue b1 sE
  have weight : ∀ w, walkWeight w L3 = ∑ k ∈ Finset.Ico 0 h, rungsSide c w (!e) k + rungsRung c w 0 + ∑ k ∈ Finset.Ico 0 h, rungsSide c w e k + (rungsSide c w e h + rungsRung c w (h + 1) + rungsSide c w (!e) (h + 1)) := fun w => by
    rw [d2, b2, a3, rungs_pair_weight, rungs_pair_weight, rungs_rung w e (h + 1), Finset.sum_Ico_succ_top (Nat.zero_le h) (rungsSide c w e), rungsSide, rungsSide]
    ring
  have n1 : c e (h + 1) ∈ L3 := (d3 _).2 (Or.inl ((b3 _).2 (Or.inr (by simp))))
  have n2 : c (!e) (h + 1) ∈ L3 := (d3 _).2 (Or.inl ((b3 _).2 (Or.inr (by simp))))
  have n3 : c (!e) (h + 2) ∈ L3 := (d3 _).2 (Or.inr (by simp))
  have rest : ∀ v ∈ B, v ∈ L3 ∨ v = c e (h + 2) := fun v hv => by
    obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rcases Bool.eq_or_eq_not a e with rfl | rfl
    · rcases Nat.lt_or_ge j (h + 2) with hj' | hj'
      · exact Or.inl ((d3 _).2 (Or.inl ((b3 _).2 (Or.inl (a2 _ (Or.inr ⟨j, by omega, rfl⟩))))))
      · exact Or.inr (by rw [show j = h + 2 by omega])
    · rcases Nat.lt_or_ge j (h + 1) with hj' | hj'
      · exact Or.inl ((d3 _).2 (Or.inl ((b3 _).2 (Or.inl (a2 _ (Or.inl ⟨j, by omega, rfl⟩))))))
      · obtain rfl | rfl : j = h + 1 ∨ j = h + 2 := by omega
        exacts [Or.inl n2, Or.inl n3]
  refine fanAboveEnd_after (U₁ := (· = c e (h + 2))) d1 (fun ν => ?_) rest
  have know : ∀ w : Sym2 V → ℝ, (∀ E, (∃ x ∈ L3, x ∈ E) → w E = ν E) → rungsRung c w (h + 2) = rungsRung c ν (h + 2) ∧ rungsSide c w (!e) (h + 1) = rungsSide c ν (!e) (h + 1) ∧ rungsRung c w (h + 1) = rungsRung c ν (h + 1) ∧ rungsSide c w e (h + 1) = rungsSide c ν e (h + 1) := fun w hw =>
    ⟨(fanAboveRungs_seen hw n3).1, (fanAboveRungs_seen hw n2).2.1, (fanAboveRungs_seen hw n1).1, (fanAboveRungs_seen hw n1).2.1⟩
  rcases le_total (rungsRung c ν (h + 2)) (rungsSide c ν (!e) (h + 1) + rungsRung c ν (h + 1) + rungsSide c ν e (h + 1)) with le | le
  · have r := H.rung (!e) (le_refl (h + 2))
    rw [Bool.not_not] at r
    refine fanAboveEnd_fixed (rungs_pair r) (fun v hv => by subst hv; simp) fun w hw => ?_
    obtain ⟨k1, k2, k3, k4⟩ := know w hw.2
    have := rungs_rung (c := c) w (!e) (h + 2)
    rw [Bool.not_not] at this
    rw [weight, rungs_pair_weight, this, k1, k2, k3, k4, min_eq_left le]
    linarith
  · have r := H.rung (!e) (show h + 1 ≤ h + 2 by omega)
    rw [Bool.not_not] at r
    obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue (ladders_reverse sE) (rungs_pair r)
    obtain ⟨M2, p1, p2, p3⟩ := longRungs_glue m1 (rungs_pair (H.side e (show h + 1 < h + 2 by omega)))
    refine fanAboveEnd_fixed p1 (fun v hv => by subst hv; exact (p3 _).2 (Or.inr (by simp))) fun w hw => ?_
    obtain ⟨k1, k2, k3, k4⟩ := know w hw.2
    have := rungs_rung (c := c) w (!e) (h + 1)
    rw [Bool.not_not] at this
    have e1 : w s(c (!e) (h + 1), c (!e) (h + 1 + 1)) = rungsSide c w (!e) (h + 1) := rfl
    have e2 : w s(c e (h + 1), c e (h + 1 + 1)) = rungsSide c w e (h + 1) := rfl
    rw [weight, p2, m2, looks_reverse, rungs_pair_weight, rungs_pair_weight, rungs_pair_weight, this, e1, e2, k1, k2, k3, k4, min_eq_right le]
    linarith

omit [DecidableEq V] in
/-- **`t` in the last column, `s` before the last two gaps**: climb the other side to column `h`; turn there if the next link is dear, otherwise the fixed walk. -/
theorem fanAboveRungs_plan_far (H : RungsLadder G B (h + 2) c) (hx : x ≤ h) (b e : Bool) :
    FanAboveEndPlan G B Kn (c b x) (c e (h + 2)) (· ∈ B) fun w => if 27 / 10 * 2 ^ h ≤ rungsSide c w (!e) h then
        rungsSide c w e h + rungsRung c w (h + 1) + rungsSide c w (!e) (h + 1) + min (rungsRung c w (h + 2)) (rungsSide c w (!e) (h + 1) + rungsRung c w (h + 1) + rungsSide c w e (h + 1)) + fanAboveLastPrice h c w b x e (h + 2)
      else fanAboveLastPrice (h + 2) c w b x e (h + 2) := by
  obtain ⟨L, l1, l2, l3⟩ := fanAboveRungs_climb H hx (show h < h + 2 by omega) b e
  refine fanAboveEnd_after (U₁ := (· ∈ B)) l1 (fun ν => ?_) fun v hv => Or.inr hv
  have know : ∀ w : Sym2 V → ℝ, (∀ E, (∃ x ∈ L, x ∈ E) → w E = ν E) → rungsSide c w (!e) h = rungsSide c ν (!e) h := fun w hw => (fanAboveRungs_seen hw l2).2.1
  by_cases d : 27 / 10 * 2 ^ h ≤ rungsSide c ν (!e) h
  · refine (fanAboveRungs_turn_plan (Kn := fun w => Kn w ∧ ∀ E, (∃ x ∈ L, x ∈ E) → w E = ν E) H e).mono (fun _ => id) (fun _ => id) fun w hw => ?_
    rw [ite_eq_left (by rw [know w hw.2]; exact d), ← l3 w]
    linarith
  · obtain ⟨M1, a1, a2, a3⟩ := fanAbove_up H (!e) (show h ≤ h + 2 by omega) le_rfl
    obtain ⟨M2, b1, b2, b3⟩ := fanAboveRungs_turn H (le_refl (h + 2)) (le_refl (h + 2)) (!e)
    rw [Bool.not_not] at b1 b2 b3
    obtain ⟨M3, d1, d2, d3⟩ := longRungs_glue a1 b1
    refine fanAboveEnd_fixed d1 (fun v hv => ?_) fun w hw => ?_
    · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
      refine (d3 _).2 (Or.inr (b2 _ ?_))
      rcases Bool.eq_or_eq_not a e with rfl | rfl
      exacts [Or.inr ⟨j, hj, rfl⟩, Or.inl ⟨j, hj, rfl⟩]
    · rw [ite_eq_right (by rw [know w hw.2]; exact d), fanAboveRungs_price e, fanAboveRungs_price e, ← l3 w, d2, a2, b3]
      have s1 := fun a => Finset.sum_Ico_succ_top (Nat.zero_le h) (rungsSide c w a)
      have s2 := fun a => Finset.sum_Ico_succ_top (Nat.zero_le (h + 1)) (rungsSide c w a)
      have s3 := Finset.sum_Ico_consecutive (rungsSide c w (!e)) (Nat.zero_le h) (show h ≤ h + 2 by omega)
      have t1 := s1 e
      have t2 := s1 (!e)
      have t3 := s2 e
      have t4 := s2 (!e)
      rw [show h + 1 + 1 = h + 2 by omega] at t3 t4
      have p1 : fanAboveLastPass b x e (h + 2) e h = 1 := by simp [fanAboveLastPass, show ¬ h < x by omega]
      have p2 : fanAboveLastPass b x e (h + 2) (!e) h = 2 := by simp [fanAboveLastPass, show ¬ h < x by omega]
      have p3 : fanAboveLastPass b x e (h + 2) e (h + 1) = 1 := by simp [fanAboveLastPass, show ¬ h + 1 < x by omega]
      have p4 : fanAboveLastPass b x e (h + 2) (!e) (h + 1) = 2 := by simp [fanAboveLastPass, show ¬ h + 1 < x by omega]
      rw [p1, p2, p3, p4]
      push_cast
      linarith

omit [DecidableEq V] in
/-- **`s` in the last column, `t` before it**: look at the last rung and the last link, then go over the rung and round, or take the fixed walk. -/
theorem fanAboveRungs_plan_out (H : RungsLadder G B (h + 2) c) (hy : y ≤ h + 1) (e b' : Bool) :
    FanAboveEndPlan G B Kn (c e (h + 2)) (c b' y) (· ∈ B) fun w => if 9 / 2 * 2 ^ h ≤ rungsSide c w e (h + 1) ∧ rungsRung c w (h + 2) ≤ 11 / 2 * 2 ^ h then
        rungsRung c w (h + 2) + rungsSide c w (!e) (h + 1) + fanAboveLastPrice (h + 1) c w (!e) (h + 1) b' y
      else fanAboveLastPrice (h + 2) c w e (h + 2) b' y := by
  have l1 : LooksWay G B (c e (h + 2)) (c e (h + 2)) [c e (h + 2)] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node e le_rfl⟩
  refine fanAboveEnd_after (U₁ := (· ∈ B)) l1 (fun ν => ?_) fun v hv => Or.inr hv
  have know : ∀ w : Sym2 V → ℝ, (∀ E, (∃ x ∈ [c e (h + 2)], x ∈ E) → w E = ν E) → rungsSide c w e (h + 1) = rungsSide c ν e (h + 1) ∧ rungsRung c w (h + 2) = rungsRung c ν (h + 2) := fun w hw => by
    have := fanAboveRungs_seen hw (List.mem_singleton_self (c e (h + 2)))
    exact ⟨this.2.2 _ rfl, this.1⟩
  by_cases d : 9 / 2 * 2 ^ h ≤ rungsSide c ν e (h + 1) ∧ rungsRung c ν (h + 2) ≤ 11 / 2 * 2 ^ h
  · obtain ⟨L, a1, a2, a3⟩ := fanAboveRungs_round H hy e b'
    refine fanAboveEnd_fixed a1 a2 fun w hw => ?_
    obtain ⟨k1, k2⟩ := know w hw.2
    rw [ite_eq_left (by rw [k1, k2]; exact d), a3]
    simp [walkWeight]
  · obtain ⟨L, a1, a2⟩ := fanAboveLast_walk H (le_refl (h + 2)) (show y ≤ h + 2 by omega) e b'
    refine fanAboveEnd_fixed (looks_way a1) (fun v hv => (a1.mem v).2 hv) fun w hw => ?_
    obtain ⟨k1, k2⟩ := know w hw.2
    rw [ite_eq_right (by rw [k1, k2]; exact d), a2]
    simp [walkWeight]

omit [DecidableEq V] in
/-- **`s` and `t` on one side in the last two columns**, `s` first: go round to the last column, then over the last rung, or back the whole way. -/
theorem fanAboveRungs_plan_near (H : RungsLadder G B (h + 2) c) (e : Bool) :
    FanAboveEndPlan G B Kn (c e (h + 1)) (c e (h + 2)) (· ∈ B) fun w => if 9 / 2 * 2 ^ h ≤ rungsSide c w e (h + 1) ∧ rungsRung c w (h + 2) ≤ 11 / 2 * 2 ^ h then
        rungsRung c w (h + 2) + rungsSide c w (!e) (h + 1) + fanAboveLastPrice (h + 1) c w (!e) (h + 1) e (h + 1)
      else fanAboveLastPrice (h + 2) c w e (h + 1) e (h + 2) := by
  obtain ⟨L, l1, l2, l3⟩ := fanAboveRungs_turn H (show h + 1 ≤ h + 2 by omega) (le_refl (h + 2)) e
  have rest : ∀ v ∈ B, v ∈ L ∨ v = c e (h + 2) := fun v hv => by
    obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rcases Bool.eq_or_eq_not a e with rfl | rfl
    · rcases Nat.lt_or_ge j (h + 2) with hj' | hj'
      · exact Or.inl (l2 _ (Or.inl ⟨j, by omega, rfl⟩))
      · exact Or.inr (by rw [show j = h + 2 by omega])
    · exact Or.inl (l2 _ (Or.inr ⟨j, hj, rfl⟩))
  refine fanAboveEnd_after (U₁ := (· = c e (h + 2))) l1 (fun ν => ?_) rest
  have know : ∀ w : Sym2 V → ℝ, (∀ E, (∃ x ∈ L, x ∈ E) → w E = ν E) → rungsSide c w e (h + 1) = rungsSide c ν e (h + 1) ∧ rungsRung c w (h + 2) = rungsRung c ν (h + 2) := fun w hw =>
    ⟨(fanAboveRungs_seen hw (l2 _ (Or.inl ⟨h + 1, le_rfl, rfl⟩))).2.1, (fanAboveRungs_seen hw (l2 _ (Or.inr ⟨h + 2, le_rfl, rfl⟩))).1⟩
  have top := fun (w : Sym2 V → ℝ) a => Finset.sum_Ico_succ_top (Nat.zero_le (h + 1)) (rungsSide c w a)
  simp only [show h + 1 + 1 = h + 2 by omega] at top
  by_cases d : 9 / 2 * 2 ^ h ≤ rungsSide c ν e (h + 1) ∧ rungsRung c ν (h + 2) ≤ 11 / 2 * 2 ^ h
  · have r := H.rung (!e) (le_refl (h + 2))
    rw [Bool.not_not] at r
    refine fanAboveEnd_fixed (rungs_pair r) (fun v hv => by subst hv; simp) fun w hw => ?_
    obtain ⟨k1, k2⟩ := know w hw.2
    have q := rungs_rung (c := c) w (!e) (h + 2)
    rw [Bool.not_not] at q
    have one : ∀ a, ∑ j ∈ Finset.range (h + 1), (fanAboveLastPass (!e) (h + 1) e (h + 1) a j : ℝ) * rungsSide c w a j = ∑ j ∈ Finset.Ico 0 (h + 1), rungsSide c w a j := fun a => by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := (Finset.mem_Ico.1 hj).2
      have : fanAboveLastPass (!e) (h + 1) e (h + 1) a j = 1 := by
        unfold fanAboveLastPass
        cases a <;> cases e <;> simp [hj]
      rw [this]; simp
    have o : fanAboveLastOver (!e) e = 1 := by unfold fanAboveLastOver; simp
    rw [ite_eq_left (by rw [k1, k2]; exact d), rungs_pair_weight, q, l3, fanAboveLast_price, one, one, o, Bool.not_not, top w (!e)]
    push_cast
    linarith
  · obtain ⟨M, b1, b2, b3⟩ := fanAboveRungs_turn H (le_refl (h + 2)) (le_refl (h + 2)) (!e)
    rw [Bool.not_not] at b1 b2 b3
    refine fanAboveEnd_fixed b1 (fun v hv => by subst hv; exact b2 _ (Or.inr ⟨_, le_rfl, rfl⟩)) fun w hw => ?_
    obtain ⟨k1, k2⟩ := know w hw.2
    have e1 := fanAboveLast_sum (K := h + 2) (show h + 1 ≤ h + 2 by omega) le_rfl (g := fanAboveLastPass e (h + 1) e (h + 2) e) (rungsSide c w e) fun j => by
      unfold fanAboveLastPass
      simp only [true_and]
      split_ifs <;> omega
    have e2 := fanAboveLast_sum (K := h + 2) le_rfl (Nat.zero_le (h + 2)) (g := fanAboveLastPass e (h + 1) e (h + 2) (!e)) (rungsSide c w (!e)) fun j => by
      unfold fanAboveLastPass
      simp
    have e3 := Finset.sum_Ico_consecutive (rungsSide c w e) (Nat.zero_le (h + 1)) (show h + 1 ≤ h + 2 by omega)
    rw [ite_eq_right (by rw [k1, k2]; exact d), b3, l3, fanAboveLast_price, e1, e2, ← e3]
    simp only [Finset.Ico_self, Finset.sum_empty, fanAboveLastOver, ite_true]
    push_cast
    linarith

omit [DecidableEq V] in
/-- An online plan whose price is at most `199/100` times that of every tour is a plan with this ratio. -/
theorem fanAboveRungs_finish {C : (Sym2 V → ℝ) → ℝ} {p q : V} (h : FanAboveEndPlan G B (ChordsOk G B lo θ) p q (· ∈ B) C) (hC : ∀ w, ChordsOk G B lo θ w → ∀ Q, ModesTour G B p q Q → C w ≤ 199 / 100 * walkWeight w Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B p q (199 / 100) W := by
  obtain ⟨W, h1, h2⟩ := h
  exact ⟨W, h1, fun w => (h2 w).1.tour (h2 w).2.1, fun w hw Q hQ => ((h2 w).2.2 hw).trans (hC w hw Q hQ)⟩

omit [DecidableEq V] in
/-- A tour, backwards. -/
theorem fanAboveRungs_back {p q : V} {Q : List V} (h : ModesTour G B p q Q) : ModesTour G B q p Q.reverse :=
  (ladders_reverse (looks_way h)).tour fun v hv => List.mem_reverse.2 ((h.mem v).2 hv)

/-- **The plan for at least two gaps**, for `s` and `t` any two nodes. -/
theorem fanAboveRungs_plan (H : RungsLadder G B (h + 2) c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveRungsWeights c w (h + 2)) (hx : x ≤ h + 2) (hy : y ≤ h + 2) (hne : (b, x) ≠ (b', y)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (199 / 100) W := by
  -- the fixed walk
  have fixed : (∀ w, ChordsOk G B lo θ w → ∀ Q, ModesTour G B (c b x) (c b' y) Q → fanAboveLastPrice (h + 2) c w b x b' y ≤ 199 / 100 * walkWeight w Q) → ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (199 / 100) W := fun hC => by
    obtain ⟨L, l1, l2⟩ := fanAboveLast_walk H hx hy b b'
    exact fanAboveRungs_finish (fanAboveEnd_fixed (looks_way l1) (fun v hv => (l1.mem v).2 hv) fun w _ => (l2 w).le) hC
  rcases Nat.lt_or_ge x (h + 2) with x1 | x1
  · rcases Nat.lt_or_ge y (h + 2) with y1 | y1
    · -- both before the last column
      refine fixed fun w hw Q hQ => ?_
      rcases Nat.le_total x y with xy | xy
      · exact fanAboveRungs_fixed H (W w hw) xy hy hne (fun e => by omega) (fun e => by omega) hQ
      · rw [fanAboveRungs_price_comm, ← looks_reverse w Q]
        exact fanAboveRungs_fixed H (W w hw) xy hx hne.symm (fun e => by omega) (fun e => by omega) (fanAboveRungs_back hQ)
    · obtain rfl : y = h + 2 := by omega
      rcases Nat.lt_or_ge x (h + 1) with x2 | x2
      · refine fanAboveRungs_finish (fanAboveRungs_plan_far H (by omega) b b') fun w hw Q hQ => ?_
        split_ifs with d
        · exact fanAboveRungs_turned H (W w hw) (by omega) d hQ
        · exact fanAboveRungs_fixed H (W w hw) hx le_rfl hne (fun _ _ => Or.inr (Or.inr (not_le.1 d).le)) (fun _ e => by omega) hQ
      · obtain rfl : x = h + 1 := by omega
        rcases Bool.eq_or_eq_not b b' with rfl | rfl
        · refine fanAboveRungs_finish (fanAboveRungs_plan_near H b) fun w hw Q hQ => ?_
          split_ifs with d
          · rw [← looks_reverse w Q]
            exact fanAboveRungs_rounded H (W w hw) le_rfl (fun _ => rfl) d.1 d.2 (fanAboveRungs_back hQ)
          · refine fanAboveRungs_fixed H (W w hw) hx le_rfl hne (fun _ e => by omega) (fun _ _ _ => ?_) hQ
            rcases not_and_or.1 d with d | d
            exacts [Or.inl (not_le.1 d).le, Or.inr (not_le.1 d).le]
        · exact fixed fun w hw Q hQ => fanAboveRungs_fixed H (W w hw) hx le_rfl hne (fun _ e => by omega) (fun _ _ e => by simp at e) hQ
  · obtain rfl : x = h + 2 := by omega
    by_cases y1 : y ≤ h + 1 ∧ (y = h + 1 → b' = b)
    · refine fanAboveRungs_finish (fanAboveRungs_plan_out H y1.1 b b') fun w hw Q hQ => ?_
      split_ifs with d
      · exact fanAboveRungs_rounded H (W w hw) y1.1 y1.2 d.1 d.2 hQ
      · have d' : rungsSide c w b (h + 1) ≤ 9 / 2 * 2 ^ h ∨ 11 / 2 * 2 ^ h ≤ rungsRung c w (h + 2) := by
          rcases not_and_or.1 d with d | d
          exacts [Or.inl (not_le.1 d).le, Or.inr (not_le.1 d).le]
        rw [fanAboveRungs_price_comm, ← looks_reverse w Q]
        exact fanAboveRungs_fixed H (W w hw) hy le_rfl hne.symm (fun _ _ => d'.imp_right Or.inl) (fun _ _ _ => d') (fanAboveRungs_back hQ)
    · refine fixed fun w hw Q hQ => ?_
      rw [fanAboveRungs_price_comm, ← looks_reverse w Q]
      exact fanAboveRungs_fixed H (W w hw) hy le_rfl hne.symm (fun _ e => absurd ⟨by omega, fun e => by omega⟩ y1) (fun _ e e' => absurd ⟨by omega, fun _ => e'⟩ y1) (fanAboveRungs_back hQ)

/-- **One gap**: the fixed walk. -/
theorem fanAboveRungs_plan_one (H : RungsLadder G B 1 c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveRungsWeights c w 1) (hx : x ≤ 1) (hy : y ≤ 1) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (199 / 100) W := by
  obtain ⟨L, l1, l2⟩ := fanAboveLast_walk H hx hy b b'
  refine fanAboveRungs_finish (fanAboveEnd_fixed (looks_way l1) (fun v hv => (l1.mem v).2 hv) fun w _ => (l2 w).le) fun w hw Q hQ => ?_
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  have ok := W w hw
  have last : ¬ fanAboveLastJoined m n 1 := fun z => z.1 (u.last false)
  have two : ∀ a, fanAboveLastPass b x b' y a 1 = 2 := fun a => by simp [fanAboveLastPass, show ¬ 1 < x by omega, show ¬ 1 < y by omega]
  have ev : ∀ a, (n 1 + (m a 0 + fanAboveLastPass b x b' y a 0)) % 2 = 0 := fun a => by
    have e1 : (n 1 + m a 0 + m a 1 + (if (a, 1) = (b, x) then 1 else 0) + if (a, 1) = (b', y) then 1 else 0) % 2 = 0 := u.even a 0 (by omega)
    have f1 : (fanAboveLastPass b x b' y a 0 + fanAboveLastPass b x b' y a 1 + (if (a, 1) = (b, x) then 1 else 0) + if (a, 1) = (b', y) then 1 else 0) % 2 = 0 := fanAboveLast_pass_even b x b' y a 0
    have := u.last a
    have := two a
    omega
  have ev0 : (n 0 + fanAboveLastOver b b') % 2 = (m false 0 + fanAboveLastPass b x b' y false 0) % 2 := by
    have e1 := u.first_even false
    have f1 := fanAboveLast_pass_first b x b' y false
    omega
  have used := u.used 0 (by omega)
  have j1 : m false 0 = 0 ∨ m true 0 = 0 → n 1 ≠ 0 := fun h => (u.joined 0 (by omega) h).resolve_right last
  have j2 : n 0 ≠ 0 ∨ (m false 0 ≠ 0 ∧ m true 0 ≠ 0 ∧ n 1 ≠ 0) := u.first.imp_right fun z => ⟨z.1, z.2.1, (u.behind 0 z).resolve_right last⟩
  have side := fun a => fanAboveLast_side (p := m a 0) (α := fanAboveLastPass b x b' y a 0) (a := rungsSide c w a 0) (A := 25 / 8) (a' := 199 / 100 * rungsSide c w a 0) (E := 1 / 32)
    (fanAboveLast_pass b x b' y a 0) (ok.side0 a 0 (by omega)) (by simpa using ok.side1 a 0 (by omega)) (by linarith [ok.side0 a 0 (by omega)]) (by have := ok.side1 a 0 (by omega); norm_num at this; linarith)
  have r0 := ok.rung0 0 (by omega)
  have r1 := ok.rung1 0 (by omega)
  have r2 := ok.rung0 1 le_rfl
  norm_num at r0 r1 r2
  have hR := fanAboveLast_side (p := n 0) (α := fanAboveLastOver b b') (a := rungsRung c w 0) (A := 25 / 8) (a' := 199 / 100 * rungsRung c w 0) (E := 1 / 32) (by unfold fanAboveLastOver; split_ifs <;> simp) (by linarith) r1 (by linarith) (by linarith)
  have hS := side false
  have hT := side true
  have e1 := ev false
  have e2 := ev true
  rw [hu, fanAboveLastPrice, Finset.sum_range_one, Finset.sum_range_one]
  have mul : ∀ i : ℕ, i ≤ n 1 → (i : ℝ) * rungsRung c w 1 ≤ n 1 * rungsRung c w 1 := fun i h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  rw [zero_add]
  have m0 := mul 0 (Nat.zero_le _)
  push_cast at m0
  rcases Nat.mod_two_eq_zero_or_one (n 1) with k | k
  · obtain ⟨s1, s2⟩ := hS.1 (by omega)
    obtain ⟨t1, t2⟩ := hT.1 (by omega)
    obtain ⟨o1, o2⟩ := hR.1 (by omega)
    by_cases k0 : n 1 = 0
    · have p1 : m false 0 ≠ 0 := fun h => j1 (Or.inl h) k0
      have p2 : m true 0 ≠ 0 := fun h => j1 (Or.inr h) k0
      have p3 : n 0 ≠ 0 := j2.resolve_right fun h => h.2.2 k0
      linarith [s1 p1, t1 p2, o1 p3]
    · have m2 := mul 2 (by omega)
      push_cast at m2
      by_cases p3 : n 0 = 0
      · have := j2.resolve_left fun h => h p3
        linarith [s1 this.1, t1 this.2.1]
      · by_cases p1 : m false 0 = 0
        · linarith [o1 p3, t1 fun h => used ⟨p1, h⟩]
        · by_cases p2 : m true 0 = 0
          · linarith [o1 p3, s1 p1]
          · linarith [o1 p3, s1 p1, t1 p2]
  · obtain ⟨s1, s2⟩ := hS.2 (by omega)
    obtain ⟨t1, t2⟩ := hT.2 (by omega)
    obtain ⟨o1, o2⟩ := hR.2 (by omega)
    have m1 := mul 1 (by omega)
    push_cast at m1
    by_cases p3 : n 0 = 0
    · have := j2.resolve_left fun h => h p3
      linarith [s1 this.1, t1 this.2.1]
    · by_cases p1 : m false 0 = 0
      · linarith [o1 p3, t1 fun h => used ⟨p1, h⟩]
      · by_cases p2 : m true 0 = 0
        · linarith [o1 p3, s1 p1]
        · linarith [o1 p3, s1 p1, t1 p2]

end Plan

/-! ## The instances -/

section Instances

/-- **Links and rungs `2 ^ i`, `1 ≤ ϑ ≤ 25/8`, `s` and `t` any two different nodes, any length**: ratio at most `199/100`, by one rule.  The other link of a gap may have any lower end in `(0, 2 ^ j]`, on either side. -/
theorem fanAboveRungs_ratio {n : ℕ} {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ 25 / 8) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ 199 / 100 := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n + 1) (r := fun i => 2 ^ i) (α := fun j => if f j then 2 ^ j else σ j) (β := fun j => if f j then σ j else 2 ^ j) p
    (fun j => by split_ifs; exacts [p j, (hσ j).1]) (fun j => by split_ifs; exacts [(hσ j).1, p j]) h1 hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  have W : ∀ w, ChordsOk I'.G Finset.univ I'.lo I'.vartheta w → FanAboveRungsWeights c w (n + 1) := fun w hw => by
    obtain ⟨k1, k2⟩ := H.ok pos hw
    rw [hv] at k1 k2
    have up : ∀ (z : ℝ) (j : ℕ), 0 < z → z ≤ 2 ^ j → θ * z ≤ 25 / 8 * 2 ^ j := fun z j z0 hz => mul_le_mul h2 hz z0.le (by norm_num)
    refine ⟨fun a j hj => ?_, fun a j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · linarith [(k1 a j hj).1, (k1 a j hj).2.1]
    · obtain ⟨q1, -, q3⟩ := k1 a j hj
      refine q3.trans (up _ j q1 ?_)
      cases a
      · rw [e3 j hj]; split_ifs; exacts [le_rfl, (hσ j).2]
      · rw [e2 j hj]; split_ifs; exacts [(hσ j).2, le_rfl]
    · have q1 := (k1 false j hj).2.1
      have q2 := (k1 true j hj).2.1
      rw [e3 j hj] at q1
      rw [e2 j hj] at q2
      have := (hσ j).1
      split_ifs at q1 q2 <;> linarith [p j]
    · have := (k2 j hj).2.1
      rwa [e1 j hj] at this
    · have := (k2 j hj).2.2
      rw [e1 j hj] at this
      exact this.trans (up _ j (p j) le_rfl)
  have plan : ∃ W, ModesPlan I'.G (ChordsOk I'.G Finset.univ I'.lo I'.vartheta) Finset.univ (c b x) (c b' y) (199 / 100) W := by
    cases n with
    | zero => exact fanAboveRungs_plan_one H W hx hy b b'
    | succ h => exact fanAboveRungs_plan H W hx hy hne
  obtain ⟨W, hW⟩ := plan
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **Item (2) of the task, for `3 ≤ ϑ ≤ 25/8`** (and for `2 < ϑ`): the ratio is at most `min(ϑ, 2) - 1/100`, for `t` in any column, so also in the last `13`, for `s` anywhere, and for every length. -/
theorem fanAboveRungs_two {n : ℕ} {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 2 < θ) (h2 : θ ≤ 25 / 8) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ min θ 2 - 1 / 100 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 100 = 199 / 100 by norm_num]
  exact fanAboveRungs_ratio hσ (by linarith) h2 f b b' hx hy hne

end Instances

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveRungs
