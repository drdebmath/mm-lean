module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveInsideRest
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `q ^ i`, `q > 1`: the fixed walk fails only at a long link or a long pair of links

Hub task #8128 (continues `EstimatesFanAboveForce`, #8113, and `EstimatesFanAboveInsideRest`, #8071), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 1827/500` (`EstimatesFanAboveForce`).
**Item (2) of the task, factors `1 < q < 49/20` with `2 q (q + 1) / (q + 2) ≤ ϑ`, is proved in part**: what is left is smaller, and is a condition on two side links (`FanAboveForceRowRest`).
**Item (1), a growing family of games that forces the ratio `2`, is not proved**, and neither is a proof that such games stop.

## Results

A ladder (`RungsLadder`) has the columns `0, …, N`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  Rung `i` is `q ^ i`, each side link `L a j` of gap `j` is anything in `(0, q ^ j]`; `s = (b, x)` and `t = (b', y)` are any two different nodes, and `N` is arbitrary.
The walk is the fixed walk of `EstimatesFanAboveLast`: along the sides and over rung `0`; it passes each side link once or twice (`fanAboveLastPass`).

A **long pair** at the level `γ` (`FanAboveForceRowPair`) is a link `(a, j)` that the walk passes twice and a link `(c, i)` of a later gap, `j < i`, that it passes once, with `ϑ (2 L a j + L c i) > γ (q ^ (j + 1) + q ^ (i + 1))`; if `s` and `t` are on the same side, rung `0` (size `1`, `j = 0 < i`) may take the place of `(a, j)`.

1. `fanAboveForceRow_ratio`: for every `q > 1`, `1 ≤ γ < 2` and `1 ≤ ϑ ≤ γ q`, without a long pair the ratio is at most `2 - (2 - γ)(q - 1)/(q - 1 + (q + 1) ϑ)`, for every length.
2. `fanAboveForceRow_column`: **if `s` and `t` are in one column, there is no exception for `ϑ < 2 q`**: one ratio below `2` for given `q` and `ϑ`.  (Before: `ϑ < 2 q (q + 1) / (q + 2)`.)
3. `fanAboveForceRow_two_ratio`: for all `q ≥ 19/10` and `2 < ϑ ≤ 15/4`, without a long pair at the level `199/100`, the ratio is at most `min(ϑ, 2) - 1/2000`, one constant.  `fanAboveForceRow_near`: so it is without exception if `s` and `t` are on different sides, in one column or in neighbouring ones.
4. `fanAboveForceRow_rest`: **what is left lies in the case left out before, and all that it takes out is settled**, with one ratio below `2` for given `q`, `ϑ` and level.  `fanAboveForceRow_rest_pair`: for `q ≥ 19/10` and `ϑ ≤ 15/4` what is left always has a long pair, `s` and `t` are in different columns, and one of them is in column `2` or behind it.  `fanAboveForceRow_rest_smaller`: it is strictly smaller.

## Proof

Let `β` be the ratio.  As both walks lead from `s` to `t`, the numbers of passages of a gap by the robot and the tour together are both even or both odd (`d`), and this changes only at a rung that the tour passes an odd number of times.
With `β` near `2` a tour gains only by leaving out side links: `2 ϑ L` if the robot passes the link twice (then `d` is even), `ϑ L` if once (then `d` is odd).  After a link left out in gap `j` it must pass rung `j + 1`, or join the sides later by a dearer one.
* It passes the rung twice: a gain only if `ϑ L a j > 2 q ^ (j + 1)`, a single long link, which `ϑ ≤ γ q` excludes.
* It passes the rung once: then `d` is odd until some gap `i > j`, where the tour pays rung `i + 1`, and there it can gain once more, `ϑ L c i`.  This is the long pair.

`EstimatesFanAboveInsideRest` has one number for each reserve.  Here the bound behind a gap (`FanAboveForceRowAt`) keeps the list of the gains made before (`fanAboveForceRowGain`) and of the possible reserves for odd `d` (`fanAboveForceRowReserve`), so that only pairs that a tour can really use together are compared.
For `β < 2` the robot loses `(2 - β) ϑ q ^ k` on each link of the gaps with odd `d`; the geometric sum is paid by `β - γ` (`fanAboveForceRow_reserve`).  This needs `q > 1`, and the gain tends to `0` as `q` tends to `1`.
With links of the largest size the pair `j`, `j + 1` gives back the old condition (`fanAboveForceRow_pair_old`).

## By computation (no theorem rests on this)

Local Python and C++, about `6` CPU-minutes in total.
* *The criterion seems to be exact for this walk.*  A dynamic program over the gaps for the excess over twice the tour, on `26082` random ladders (up to `6` gaps, `1.05 ≤ q ≤ 2.5`, `3/2 ≤ ϑ ≤ 15/4`): it is positive in the `5348` ladders with a long link or a long pair at the level `2`, and in no other.  So a rule for what is left has to look at the weights.
* *Ladders do not look like a forcing family.*  Values of the game with equal side links, rungs `0.6` to `2.5` times as long, `s` and `t` in the first and the last column, weights at the two ends of the intervals only (so these are lower estimates of the game): at most about `1.55` for `ϑ = 2`, `3`, `3.6` and up to four gaps, and five gaps for equal links and rungs at `ϑ = 3`; no growth towards `2`.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "sizes" means `FanAboveInsideRestSizes`, "condition" means `FanAboveForceRowRatio`, "short" means `FanAboveForceRowShort`, "links" means side links of gap `j` in `(0, q ^ j]`, "ends" means `x, y ≤ N` and two different nodes.  No source has any of these; they are our own.

| source | Lean | status |
|---|---|---|
| (none) the bound behind a gap; one side link; gains and reserves | `FanAboveForceRowAt`, `FanAboveForceRowLink`, `fanAboveForceRowGain`, `fanAboveForceRowReserve` | DEFINED |
| (none) **one gap and its rung** | `fanAboveForceRow_step` | PROVED (hypotheses: about numbers only, as stated there) |
| (none) the condition on `β`; the ratio; no long link and no long pair; a long pair; what is left; the claim about a ladder | `FanAboveForceRowRatio`, `fanAboveForceRowWorth`, `FanAboveForceRowShort`, `FanAboveForceRowPair`, `FanAboveForceRowRest`, `FanAboveForceRowDone` | DEFINED |
| (none) the ratio is below `2` and satisfies the condition | `fanAboveForceRow_worth` | PROVED (hypotheses: `q > 1`, `θ ≥ 0`, `1 ≤ γ < 2`) |
| (none) `3999/2000` satisfies it for `γ = 199/100` | `fanAboveForceRow_uniform` | PROVED (hypotheses: `q ≥ 19/10`, `0 ≤ θ ≤ 15/4`) |
| (none) the geometric sum; the reserves; `γ ≤ β` | `fanAboveForceRow_sum`, `fanAboveForceRow_reserve`, `FanAboveForceRowRatio.le` | PROVED (hypotheses: `q > 1`; condition and a reserve; condition) |
| (none) **the walk against a tour** | `fanAboveForceRow_behind`, `fanAboveForceRow_compare` | PROVED (hypotheses: ladder, positive, sizes, condition, short, weights in the intervals, `x, y ≤ K`; the passages of a tour for the first, a tour for the second) |
| (none) **the plan** | `fanAboveForceRow_plan` | PROVED (hypotheses: ladder, positive, sizes, condition, short, `x, y ≤ K`) |
| (none) no long pair implies short | `fanAboveForceRow_short` | PROVED (hypotheses: `q > 1`, `0 ≤ θ ≤ γ q`, rung `0` at most `1`, links, no long pair) |
| (none) **a long pair implies `γ q (q + 1) < θ (q + 2)`** | `fanAboveForceRow_pair_old` | PROVED (hypotheses: `q > 1`, `0 ≤ θ ≤ γ q`, links) |
| (none) no long pair in one column; where a pair can be; neighbouring columns; shorter links | `fanAboveForceRow_pair_column`; `_pair_place`; `_pair_next`; `_pair_shorter` | PROVED (hypotheses: none; a long pair; different sides and columns that differ by at most `1`; `q > 1`, `θ ≥ 0`, different sides, side links at most `ρ q ^ j`, `θ ρ ≤ γ q`, `θ ρ (q + 2) ≤ γ q (q + 1)`) |
| (none) **no long pair: ratio at most `β`** | `fanAboveForceRow_done` | PROVED (hypotheses: condition, `1 ≤ θ ≤ γ q`, links, ends, no long pair) |
| (none) **every `q > 1`** | `fanAboveForceRow_ratio` | PROVED (hypotheses: `q > 1`, `1 ≤ γ < 2`, `1 ≤ θ ≤ γ q`, links, ends, no long pair) |
| (none) **`s`, `t` in one column** | `fanAboveForceRow_column` | PROVED (hypotheses: `q > 1`, `1 ≤ θ < 2 q`, links, `x ≤ N`) |
| (none) **`q ≥ 19/10`, one constant** | `fanAboveForceRow_two_ratio`; `fanAboveForceRow_near` | PROVED (hypotheses: `q ≥ 19/10`, `2 < θ ≤ 15/4`, links, and: ends and no long pair at the level `199/100`; `x, y ≤ N`, different sides, columns that differ by at most `1`) |
| (none) **the rest** | `fanAboveForceRow_rest`; `_rest_pair`; `_rest_smaller` | PROVED (hypotheses: `q > 1`, `1 ≤ γ < 2`, `θ ≥ 1`, links, ends; `q ≥ 19/10`, `θ ≤ 15/4`, the rest at the level `199/100`; none) |
| (none) item (2) in the rest | none | NOT STATED: open |
| (none) item (1): a growing family that forces the ratio `2`, or a proof that such games stop at some `ϑ > 5/3` | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 1827/500` |

## What is not covered

1. Row E2 for `5/3 < ϑ < 1827/500`: neither a proof nor an algorithm with a ratio below `min(ϑ, 2)` on all instances.
2. **Item (1)**: no family of growing size, and no proof that such games stop.
3. **Item (2), a long pair**: `1 < q < 49/20`, `2 q (q + 1) / (q + 2) ≤ ϑ ≤ γ q`, and a long pair at the level `γ` (`199/100` for the one constant).  Only `q = 2` is known there, for `ϑ ≤ 15/4` (`fanAboveInsideWeights_ratio`).
4. **Item (2), `ϑ` from about `2 q` on**, so `q < 1827/1000` for the largest `ϑ` of the open range: with rungs exactly `q ^ i` nothing is taken out there (`γ q < ϑ`), not even for `s`, `t` in one column, as rung `0` itself may be a long link.
5. One constant for all `q > 1`: for `q < 19/10` the ratio depends on `q` and `ϑ`, and it tends to `2` as `q` tends to `1` or `ϑ` to `2 q`.
6. That the walk really fails at every long link or pair (only the computation above), and any lower bound for a rule.
7. The bound `ϑ` of row E2 for `ϑ ≤ 2`: the ratio here is compared with `2` only.
8. Factors `q ≤ 1`; side links of gap `j` above `q ^ j`; `ϑ > 15/4` for the one constant; the case `s = t`; ladders with rungs `q ^ min(j, n - j)`; graphs that are not ladders; randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveForceRow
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanHubs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInsideRest

/-! ## One gap: the fixed walk against a tour, with the gains of the tour kept apart -/

section Numbers

/-- **The bound behind a gap.**  `X` is what the robot pays on the gaps and rungs behind column `j`, less `β` times what the tour pays there.
`d` is the number of passages of one side of the gap by the robot and by the tour together; `Z` says that the tour uses both sides of the gap and joins them behind it.
`J P` says that `P` is a gain that a tour may have made before this gap by leaving out a link, and `O Q` that `Q` is one of the possible reserves for odd parity. -/
structure FanAboveForceRowAt (J O : ℝ → Prop) (R X : ℝ) (d : ℕ) (Z : Prop) : Prop where
  even : d % 2 = 0 → X ≤ 0
  even_joined : d % 2 = 0 → Z → ∀ P, J P → X ≤ -P
  odd : d % 2 = 1 → ∃ Q, O Q ∧ X ≤ -Q
  odd_joined : d % 2 = 1 → Z → X ≤ -R

variable {J J' O O' : ℝ → Prop} {D E R R' X r S T : ℝ} {p q n d d' : ℕ} {Z Z' : Prop}

/-- What one side link gives: `S` is the robot less `β` times the tour on it, `p` the number of passages of the tour, `d'` the parity.  A link that the tour leaves out costs at most a gain `P` with `J' P` if the parity is even, and at most `U`, with a reserve that is left, if it is odd. -/
structure FanAboveForceRowLink (J' O : ℝ → Prop) (D E S : ℝ) (p d' : ℕ) : Prop where
  even : d' % 2 = 0 → p ≠ 0 → S ≤ 0
  even_out : d' % 2 = 0 → p = 0 → ∃ P, J' P ∧ S ≤ P
  odd : d' % 2 = 1 → p ≠ 0 → S ≤ E
  odd_out : d' % 2 = 1 → p = 0 → ∃ U, O (D - U - 2 * E) ∧ S ≤ U

/-- **One gap and the rung behind it.**  `r` is `β` times the rung, at least `D`; the primed predicates belong to the next gap. -/
theorem fanAboveForceRow_step (E0 : 0 ≤ E) (D0 : 0 ≤ D) (g1 : ∀ P, J P → J' P) (g2 : ∀ P, J' P → P ≤ 2 * D) (g3 : ∀ P Q, J' P → O' Q → P ≤ Q + D) (g4 : ∀ Q, O' Q → 0 ≤ Q)
    (g5 : ∀ Q, O' Q → ∃ Q0, O Q0 ∧ Q0 + 2 * E ≤ Q) (g6 : O (D - 2 * E)) (g7 : D ≤ R') (g8 : R + 2 * E ≤ D)
    (h : FanAboveForceRowAt J' O' R' X d Z) (hr : D ≤ r) (hd : (d + n + d') % 2 = 0) (hS : FanAboveForceRowLink J' O D E S p d') (hT : FanAboveForceRowLink J' O D E T q d')
    (used : ¬ (p = 0 ∧ q = 0)) (j1 : p = 0 ∨ q = 0 → n ≠ 0 ∨ Z) (j2 : Z' → p ≠ 0 ∧ q ≠ 0 ∧ (n ≠ 0 ∨ Z)) : FanAboveForceRowAt J O R (S + T - n * r + X) d' Z' := by
  have mul : ∀ i : ℕ, i ≤ n → (i : ℝ) * r ≤ n * r := fun i h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have neg : X ≤ 0 := by
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd
    · exact h.even hd
    · obtain ⟨Q, h1, h2⟩ := h.odd hd
      linarith [g4 Q h1]
  have m0 := mul 0 (Nat.zero_le _)
  push_cast at m0
  have any : X - n * r ≤ 0 := by linarith
  have even : d' % 2 = 0 → (n ≠ 0 ∨ Z) → ∀ P, J' P → X - n * r ≤ -P := fun e z P hP => by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · have := h.even_joined (by omega) (z.resolve_left fun h => h rfl) P hP
        push_cast; linarith
      · obtain ⟨Q, h3, h4⟩ := h.odd (by omega)
        have := g3 P Q hP h3
        push_cast; linarith
    · have m2 := mul 2 h2
      push_cast at m2
      linarith [g2 P hP]
  have odd : d' % 2 = 1 → (n ≠ 0 ∨ Z) → X - n * r ≤ -D := fun e z => by
    rcases Nat.eq_zero_or_pos n with rfl | h2
    · have := h.odd_joined (by omega) (z.resolve_left fun h => h rfl)
      push_cast; linarith
    · have m1 := mul 1 h2
      push_cast at m1
      linarith
  refine ⟨fun e => ?_, fun e z P hP => ?_, fun e => ?_, fun e z => ?_⟩
  · by_cases hp : p = 0
    · obtain ⟨P, h1, h2⟩ := hS.even_out e hp
      linarith [hT.even e fun hq => used ⟨hp, hq⟩, even e (j1 (Or.inl hp)) P h1]
    · by_cases hq : q = 0
      · obtain ⟨P, h1, h2⟩ := hT.even_out e hq
        linarith [hS.even e hp, even e (j1 (Or.inr hq)) P h1]
      · linarith [hS.even e hp, hT.even e hq]
  · obtain ⟨hp, hq, z⟩ := j2 z
    linarith [hS.even e hp, hT.even e hq, even e z P (g1 P hP)]
  · by_cases hp : p = 0
    · obtain ⟨U, h1, h2⟩ := hS.odd_out e hp
      exact ⟨_, h1, by linarith [hT.odd e fun hq => used ⟨hp, hq⟩, odd e (j1 (Or.inl hp))]⟩
    · by_cases hq : q = 0
      · obtain ⟨U, h1, h2⟩ := hT.odd_out e hq
        exact ⟨_, h1, by linarith [hS.odd e hp, odd e (j1 (Or.inr hq))]⟩
      · by_cases z : n ≠ 0 ∨ Z
        · exact ⟨_, g6, by linarith [hS.odd e hp, hT.odd e hq, odd e z]⟩
        · obtain rfl : n = 0 := by_contra fun h => z (Or.inl h)
          obtain ⟨Q, h1, h2⟩ := h.odd (by omega)
          obtain ⟨Q0, h3, h4⟩ := g5 Q h1
          exact ⟨Q0, h3, by push_cast; linarith [hS.odd e hp, hT.odd e hq]⟩
  · obtain ⟨hp, hq, z⟩ := j2 z
    linarith [hS.odd e hp, hT.odd e hq, odd e z]

end Numbers

/-! ## Long links -/

/-- **What `β` has to satisfy**, for the growth factor `q`, the uncertainty `θ` and the level `γ`. -/
structure FanAboveForceRowRatio (γ q θ β : ℝ) : Prop where
  grow : 1 < q
  low : 0 ≤ θ
  one : 1 ≤ β
  two : β ≤ 2
  level : γ * (q - 1) + (q + 1) * ((2 - β) * θ) ≤ β * (q - 1)

/-- **The ratio of the walk** for the level `γ`. -/
noncomputable def fanAboveForceRowWorth (γ q θ : ℝ) : ℝ := 2 - (2 - γ) * (q - 1) / (q - 1 + (q + 1) * θ)

/-- It is below `2`, and it satisfies the condition. -/
theorem fanAboveForceRow_worth {γ q θ : ℝ} (hq : 1 < q) (h0 : 0 ≤ θ) (g1 : 1 ≤ γ) (g2 : γ < 2) : fanAboveForceRowWorth γ q θ < 2 ∧ FanAboveForceRowRatio γ q θ (fanAboveForceRowWorth γ q θ) := by
  have p1 : 0 < q - 1 := by linarith
  have p2 : 0 ≤ (q + 1) * θ := mul_nonneg (by linarith) h0
  have p3 : 0 < q - 1 + (q + 1) * θ := by linarith
  have p4 : 0 < (2 - γ) * (q - 1) / (q - 1 + (q + 1) * θ) := div_pos (mul_pos (by linarith) p1) p3
  have p5 : (2 - γ) * (q - 1) / (q - 1 + (q + 1) * θ) ≤ 1 := by
    rw [div_le_one p3]
    have := mul_nonneg (show 0 ≤ γ - 1 by linarith) p1.le
    linarith
  have p6 := div_mul_cancel₀ ((2 - γ) * (q - 1)) p3.ne'
  unfold fanAboveForceRowWorth
  generalize (2 - γ) * (q - 1) / (q - 1 + (q + 1) * θ) = e at *
  exact ⟨by linarith, hq, h0, by linarith, by linarith, by linarith⟩

/-- **No long link and no long pair of links**, at the level `γ`.  `L a j` is the lower end of the side link `a` of gap `j`, `r` that of rung `0`; `s = (b, x)`, `t = (b', y)`.
`pair`: a link that the walk passes twice, and one of a later gap that it passes once.  `first_pair`: rung `0` in the place of the former. -/
structure FanAboveForceRowShort (γ q θ r : ℝ) (L : Bool → ℕ → ℝ) (K : ℕ) (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) : Prop where
  single : ∀ a, ∀ j < K, θ * L a j ≤ γ * q ^ (j + 1)
  first : θ * r ≤ γ * q
  pair : ∀ a c j i, j < i → i < K → fanAboveLastPass b x b' y a j = 2 → fanAboveLastPass b x b' y c i = 1 → θ * (2 * L a j + L c i) ≤ γ * (q ^ (j + 1) + q ^ (i + 1))
  first_pair : b = b' → ∀ c i, 0 < i → i < K → fanAboveLastPass b x b' y c i = 1 → θ * (2 * r + L c i) ≤ γ * (q + q ^ (i + 1))

/-- The gains that a tour may have made before gap `j`. -/
def fanAboveForceRowGain (θ r : ℝ) (L : Bool → ℕ → ℝ) (b : Bool) (x : ℕ) (b' : Bool) (y j : ℕ) (P : ℝ) : Prop :=
  (∃ a i, i < j ∧ fanAboveLastPass b x b' y a i = 2 ∧ P = 2 * (θ * L a i)) ∨ (b = b' ∧ P = 2 * (θ * r))

/-- The reserves for odd parity at gap `j`: the tour changes the parity at rung `i + 1`, and `u` is what it gains in gap `i`. -/
def fanAboveForceRowReserve (β q θ : ℝ) (L : Bool → ℕ → ℝ) (K : ℕ) (b : Bool) (x : ℕ) (b' : Bool) (y j : ℕ) (Q : ℝ) : Prop :=
  ∃ i u, j ≤ i ∧ i < K ∧ (u = 0 ∨ ∃ c, fanAboveLastPass b x b' y c i = 1 ∧ u = θ * L c i) ∧ Q = β * q ^ (i + 1) - u - 2 * ((2 - β) * θ) * ∑ k ∈ Finset.Ico j (i + 1), q ^ k

theorem fanAboveForceRow_sum {q : ℝ} (hq : 1 < q) (j : ℕ) : ∀ n, (q - 1) * ∑ k ∈ Finset.Ico j n, q ^ k ≤ q ^ n
  | 0 => by simp
  | n + 1 => by
    have p : 0 < q ^ n := pow_pos (by linarith) n
    have p' := mul_pos (show 0 < q - 1 by linarith) p
    rcases Nat.lt_or_ge n j with h | h
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]; positivity
    · have := fanAboveForceRow_sum hq j n
      rw [Finset.sum_Ico_succ_top h, pow_succ]; linarith

section Bounds

variable {γ q θ β r : ℝ} {L : Bool → ℕ → ℝ} {K j x y : ℕ} {b b' : Bool}

/-- Every reserve is at least `γ` times the rung, less the gain in that gap, and `(2 - β) θ` is left. -/
theorem fanAboveForceRow_reserve (R : FanAboveForceRowRatio γ q θ β) {Q : ℝ} (h : fanAboveForceRowReserve β q θ L K b x b' y j Q) :
    ∃ i u, j ≤ i ∧ i < K ∧ (u = 0 ∨ ∃ c, fanAboveLastPass b x b' y c i = 1 ∧ u = θ * L c i) ∧ γ * q ^ (i + 1) - u + (2 - β) * θ ≤ Q := by
  obtain ⟨i, u, h1, h2, h3, rfl⟩ := h
  refine ⟨i, u, h1, h2, h3, ?_⟩
  have p1 : 0 < q - 1 := by linarith [R.grow]
  have s := fanAboveForceRow_sum R.grow j (i + 1)
  have one : 1 ≤ q ^ (i + 1) := one_le_pow₀ R.grow.le
  have η : 0 ≤ (2 - β) * θ := mul_nonneg (by linarith [R.two]) R.low
  have l := R.level
  generalize (2 - β) * θ = e at *
  generalize ∑ k ∈ Finset.Ico j (i + 1), q ^ k = s' at *
  generalize q ^ (i + 1) = t at *
  have a1 := mul_le_mul_of_nonneg_left s (show 0 ≤ 2 * e by linarith)
  have a2 := mul_le_mul_of_nonneg_right l (show 0 ≤ t by linarith)
  have a3 := mul_nonneg (mul_nonneg p1.le η) (show 0 ≤ t - 1 by linarith)
  have : 0 ≤ (q - 1) * (β * t - 2 * e * s' - (γ * t + e)) := by linarith
  have := nonneg_of_mul_nonneg_right this p1
  linarith

/-- The level is at most the ratio. -/
theorem FanAboveForceRowRatio.le (R : FanAboveForceRowRatio γ q θ β) : γ ≤ β := by
  have η : 0 ≤ (q + 1) * ((2 - β) * θ) := mul_nonneg (by linarith [R.grow]) (mul_nonneg (by linarith [R.two]) R.low)
  exact le_of_mul_le_mul_right (by linarith [R.level]) (show 0 < q - 1 by linarith [R.grow])

end Bounds

/-! ## The walk against a tour -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {γ q θ β : ℝ} {x y : ℕ} {b b' : Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

omit [DecidableEq V] in
/-- **The walk against a tour**, for all gaps behind column `j`. -/
theorem fanAboveForceRow_behind (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (hw : ChordsOk G B lo θ w) (r : FanAboveForceRowRatio γ q θ β)
    (sh : FanAboveForceRowShort γ q θ (rungsRung c lo 0) (rungsSide c lo) K b x b' y) (u : FanAboveLastUse K x y b b' m n) (hx : x ≤ K) (hy : y ≤ K) : ∀ k j, j + k = K →
    (m false j + fanAboveLastPass b x b' y false j) % 2 = (m true j + fanAboveLastPass b x b' y true j) % 2 ∧
    FanAboveForceRowAt (fanAboveForceRowGain θ (rungsRung c lo 0) (rungsSide c lo) b x b' y j) (fanAboveForceRowReserve β q θ (rungsSide c lo) K b x b' y j) ((β * q - 2 * ((2 - β) * θ)) * q ^ j)
      (∑ i ∈ Finset.Ico j K, (fanAboveLastPass b x b' y false i * rungsSide c w false i + fanAboveLastPass b x b' y true i * rungsSide c w true i - β * (m false i * rungsSide c w false i + m true i * rungsSide c w true i + n (i + 1) * rungsRung c w (i + 1))))
      (m false j + fanAboveLastPass b x b' y false j) (fanAboveLastJoined m n j)
  | 0, j, hj => by
    obtain rfl : j = K := by omega
    have p : ∀ a, fanAboveLastPass b x b' y a j = 2 := fun a => by
      unfold fanAboveLastPass
      rw [ite_eq_left]
      constructor <;> (rintro ⟨-, h⟩; omega)
    rw [p, p, u.last, u.last, Finset.Ico_self, Finset.sum_empty]
    exact ⟨rfl, fun _ => le_rfl, fun _ z => absurd (u.last false) z.1, fun h => by omega, fun h => by omega⟩
  | k + 1, j, hj => by
    have jK : j < K := by omega
    obtain ⟨i1, i2⟩ := fanAboveForceRow_behind H hlo g hw r sh u hx hy k (j + 1) (by omega)
    have ok := H.ok hlo hw
    have gr := g.rung j jK
    have e1 := u.even false j jK
    have e2 := u.even true j jK
    have f1 := fanAboveLast_pass_even b x b' y false j
    have f2 := fanAboveLast_pass_even b x b' y true j
    have q0 : 0 < q := by linarith [r.grow]
    have l0 : 0 < q ^ j := pow_pos q0 j
    have β0 : 0 ≤ β := by linarith [r.one]
    have γβ := r.le
    have η0 : 0 ≤ (2 - β) * θ := mul_nonneg (by linarith [r.two]) r.low
    have powle : ∀ i i' : ℕ, i ≤ i' → q ^ i ≤ q ^ i' := fun i i' h => pow_le_pow_right₀ r.grow.le h
    have single0 : ∀ i c', i < K → 0 ≤ γ * q ^ (i + 1) - θ * rungsSide c lo c' i := fun i c' hi => by linarith [sh.single c' i hi]
    -- `γ` is not negative
    have γ0 : 0 ≤ γ := by
      have a1 := (H.ok hlo hw).1 false j jK
      have a2 := mul_nonneg r.low a1.1.le
      have a3 := sh.single false j jK
      by_contra hn
      have := mul_neg_of_neg_of_pos (not_le.1 hn) (pow_pos q0 (j + 1))
      linarith
    have side : ∀ a, 0 ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ θ * rungsSide c lo a j ∧ rungsSide c w a j ≤ β * rungsSide c w a j ∧ 2 * rungsSide c w a j - β * rungsSide c w a j ≤ (2 - β) * θ * q ^ j := fun a => by
      obtain ⟨a1, a2, a3⟩ := ok.1 a j jK
      have a4 := a3.trans (mul_le_mul_of_nonneg_left (g.side a j jK) r.low)
      have a5 : 0 ≤ rungsSide c w a j := by linarith
      refine ⟨a5, a3, le_mul_of_one_le_left a5 r.one, ?_⟩
      have := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 2 - β by linarith [r.two])
      linarith
    have par : (m false j + fanAboveLastPass b x b' y false j) % 2 = (m true j + fanAboveLastPass b x b' y true j) % 2 := by omega
    refine ⟨par, ?_⟩
    have sum1 : ∑ k ∈ Finset.Ico j (j + 1), q ^ k = q ^ j := by simp
    -- one side link
    have link : ∀ a, FanAboveForceRowLink (fanAboveForceRowGain θ (rungsRung c lo 0) (rungsSide c lo) b x b' y (j + 1)) (fanAboveForceRowReserve β q θ (rungsSide c lo) K b x b' y j) (β * q ^ (j + 1)) ((2 - β) * θ * q ^ j)
        (fanAboveLastPass b x b' y a j * rungsSide c w a j - m a j * (β * rungsSide c w a j)) (m a j) (m a j + fanAboveLastPass b x b' y a j) := fun a => by
      obtain ⟨s1, s2, s3, s4⟩ := side a
      have hS := fanAboveLast_side (p := m a j) (fanAboveLast_pass b x b' y a j) s1 s2 s3 s4
      have two := fanAboveLast_pass b x b' y a j
      refine ⟨fun e => (hS.1 e).1, fun e h => ⟨_, Or.inl ⟨a, j, Nat.lt_succ_self j, by omega, rfl⟩, (hS.1 e).2⟩, fun e => (hS.2 e).1, fun e h => ⟨_, ⟨j, _, le_rfl, jK, Or.inr ⟨a, by omega, rfl⟩, ?_⟩, (hS.2 e).2⟩⟩
      rw [sum1]; ring
    have hT := link true
    rw [show (m true j + fanAboveLastPass b x b' y true j) = m true j + fanAboveLastPass b x b' y true j from rfl] at hT
    have hT' : FanAboveForceRowLink (fanAboveForceRowGain θ (rungsRung c lo 0) (rungsSide c lo) b x b' y (j + 1)) (fanAboveForceRowReserve β q θ (rungsSide c lo) K b x b' y j) (β * q ^ (j + 1)) ((2 - β) * θ * q ^ j)
        (fanAboveLastPass b x b' y true j * rungsSide c w true j - m true j * (β * rungsSide c w true j)) (m true j) (m false j + fanAboveLastPass b x b' y false j) :=
      ⟨fun e => hT.even (par ▸ e), fun e => hT.even_out (par ▸ e), fun e => hT.odd (par ▸ e), fun e => hT.odd_out (par ▸ e)⟩
    have hR : β * q ^ (j + 1) ≤ β * rungsRung c w (j + 1) := mul_le_mul_of_nonneg_left (gr.trans (ok.2 (j + 1) jK).2.1) β0
    -- what is needed of the gains and the reserves
    have g1 : ∀ P, fanAboveForceRowGain θ (rungsRung c lo 0) (rungsSide c lo) b x b' y j P → fanAboveForceRowGain θ (rungsRung c lo 0) (rungsSide c lo) b x b' y (j + 1) P := fun P h =>
      h.imp (fun ⟨a, i, h1, h2⟩ => ⟨a, i, h1.trans (Nat.lt_succ_self j), h2⟩) id
    have up : ∀ i ≤ j, γ * q ^ (i + 1) ≤ β * q ^ (j + 1) := fun i hi =>
      (mul_le_mul_of_nonneg_left (powle _ _ (Nat.succ_le_succ hi)) γ0).trans (mul_le_mul_of_nonneg_right γβ (pow_pos q0 _).le)
    have up1 : γ * q ≤ β * q ^ (j + 1) := by have := up 0 (Nat.zero_le j); simpa using this
    have g2 : ∀ P, fanAboveForceRowGain θ (rungsRung c lo 0) (rungsSide c lo) b x b' y (j + 1) P → P ≤ 2 * (β * q ^ (j + 1)) := by
      rintro P (⟨a, i, h1, -, rfl⟩ | ⟨-, rfl⟩)
      · linarith [sh.single a i (by omega), up i (by omega)]
      · linarith [sh.first]
    have g4 : ∀ Q, fanAboveForceRowReserve β q θ (rungsSide c lo) K b x b' y (j + 1) Q → 0 ≤ Q := fun Q h => by
      obtain ⟨i, u', -, h2, h3, h4⟩ := fanAboveForceRow_reserve r h
      rcases h3 with rfl | ⟨c', -, rfl⟩
      · linarith [mul_nonneg γ0 (pow_pos q0 (i + 1)).le]
      · linarith [single0 i c' h2]
    have g3 : ∀ P Q, fanAboveForceRowGain θ (rungsRung c lo 0) (rungsSide c lo) b x b' y (j + 1) P → fanAboveForceRowReserve β q θ (rungsSide c lo) K b x b' y (j + 1) Q → P ≤ Q + β * q ^ (j + 1) := fun P Q hP h => by
      obtain ⟨i, u', h1, h2, h3, h4⟩ := fanAboveForceRow_reserve r h
      rcases hP with ⟨a, i', h5, h6, rfl⟩ | ⟨h6, rfl⟩
      · have a1 := up i' (by omega)
        rcases h3 with rfl | ⟨c', h7, rfl⟩
        · have a2 := mul_le_mul_of_nonneg_left (powle (i' + 1) (i + 1) (by omega)) γ0
          linarith [sh.single a i' (by omega)]
        · linarith [sh.pair a c' i' i (by omega) h2 h6 h7]
      · rcases h3 with rfl | ⟨c', h7, rfl⟩
        · have a2 := mul_le_mul_of_nonneg_left (powle 1 (i + 1) (by omega)) γ0
          rw [pow_one] at a2
          linarith [sh.first]
        · linarith [sh.first_pair h6 c' i (by omega) h2 h7]
    have g5 : ∀ Q, fanAboveForceRowReserve β q θ (rungsSide c lo) K b x b' y (j + 1) Q → ∃ Q0, fanAboveForceRowReserve β q θ (rungsSide c lo) K b x b' y j Q0 ∧ Q0 + 2 * ((2 - β) * θ * q ^ j) ≤ Q := by
      rintro Q ⟨i, u', h1, h2, h3, rfl⟩
      refine ⟨_, ⟨i, u', by omega, h2, h3, rfl⟩, ?_⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot (show j < i + 1 by omega)]
      linarith
    have g6 : fanAboveForceRowReserve β q θ (rungsSide c lo) K b x b' y j (β * q ^ (j + 1) - 2 * ((2 - β) * θ * q ^ j)) := ⟨j, 0, le_rfl, jK, Or.inl rfl, by rw [sum1]; ring⟩
    have lev := r.level
    have g7 : β * q ^ (j + 1) ≤ (β * q - 2 * ((2 - β) * θ)) * q ^ (j + 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_pos q0 _).le
      have a1 := mul_nonneg γ0 (show 0 ≤ q - 1 by linarith [r.grow])
      have a2 := mul_nonneg (show 0 ≤ q - 1 by linarith [r.grow]) η0
      linarith
    have g8 : (β * q - 2 * ((2 - β) * θ)) * q ^ j + 2 * ((2 - β) * θ * q ^ j) ≤ β * q ^ (j + 1) := by rw [pow_succ]; linarith
    have key := fanAboveForceRow_step (mul_nonneg η0 l0.le) (mul_nonneg β0 (pow_pos q0 _).le) g1 g2 g3 g4 g5 g6 g7 g8 i2 hR (n := n (j + 1)) (by omega) (link false) hT' (u.used j jK) (u.joined j jK) (Z' := fanAboveLastJoined m n j) fun z => ⟨z.1, z.2.1, u.behind j z⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot jK]
    convert key using 1
    ring

/-- **The price of the walk** is at most `β` times that of every tour, for all weights in the intervals. -/
theorem fanAboveForceRow_compare (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (hw : ChordsOk G B lo θ w) (r : FanAboveForceRowRatio γ q θ β)
    (sh : FanAboveForceRowShort γ q θ (rungsRung c lo 0) (rungsSide c lo) K b x b' y) (hx : x ≤ K) (hy : y ≤ K)
    {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) : fanAboveLastPrice K c w b x b' y ≤ β * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  obtain ⟨-, i2⟩ := fanAboveForceRow_behind H hlo g hw r sh u hx hy K 0 (Nat.zero_add K)
  obtain ⟨a1, a2, a3⟩ := (H.ok hlo hw).2 0 (Nat.zero_le K)
  have a4 : rungsRung c w 0 ≤ θ := by have := mul_le_mul_of_nonneg_left g.first r.low; linarith
  have a5 : 0 ≤ rungsRung c w 0 := by linarith
  have a6 := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 2 - β by linarith [r.two])
  have e1 := u.first_even false
  have f1 := fanAboveLast_pass_first b x b' y false
  have ov : fanAboveLastOver b b' = 1 ∨ b = b' ∧ fanAboveLastOver b b' = 2 := by unfold fanAboveLastOver; split_ifs with h <;> simp [h]
  have hS := fanAboveLast_side (p := n 0) (α := fanAboveLastOver b b') (ov.imp id And.right) a5 a3 (le_mul_of_one_le_left a5 r.one) (show 2 * rungsRung c w 0 - β * rungsRung c w 0 ≤ (2 - β) * θ by linarith)
  rw [pow_zero, mul_one] at i2
  have key : (fanAboveLastOver b b' : ℝ) * rungsRung c w 0 - n 0 * (β * rungsRung c w 0) + ∑ i ∈ Finset.Ico 0 K, (fanAboveLastPass b x b' y false i * rungsSide c w false i + fanAboveLastPass b x b' y true i * rungsSide c w true i - β * (m false i * rungsSide c w false i + m true i * rungsSide c w true i + n (i + 1) * rungsRung c w (i + 1))) ≤ 0 := by
    rcases Nat.mod_two_eq_zero_or_one (n 0 + fanAboveLastOver b b') with hd | hd
    · by_cases h0 : n 0 = 0
      · have bb : b = b' := by
          rcases ov with h | h
          · omega
          · exact h.1
        linarith [(hS.1 hd).2, i2.even_joined (by omega) (u.first.resolve_left fun h => h h0) _ (Or.inr ⟨bb, rfl⟩)]
      · linarith [(hS.1 hd).1 h0, i2.even (by omega)]
    · by_cases h0 : n 0 = 0
      · have z := i2.odd_joined (by omega) (u.first.resolve_left fun h => h h0)
        have η0 : 0 ≤ (2 - β) * θ := mul_nonneg (by linarith [r.two]) r.low
        have l := r.level
        have lt := r.grow
        have a7 : 0 ≤ (q - 1) * ((β - γ) * q - 2 * ((2 - β) * θ)) := by
          have b1 := mul_le_mul_of_nonneg_right l (show 0 ≤ q by linarith)
          have b2 := mul_nonneg η0 (show 0 ≤ q * q - q + 2 by nlinarith)
          linarith
        have a8 := nonneg_of_mul_nonneg_right a7 (by linarith)
        linarith [(hS.2 hd).2, sh.first]
      · obtain ⟨Q', h1, h2⟩ := i2.odd (by omega)
        obtain ⟨i, u', -, h3, h4, h5⟩ := fanAboveForceRow_reserve r h1
        have a7 : u' ≤ γ * q ^ (i + 1) := by
          rcases h4 with rfl | ⟨c', -, rfl⟩
          · have b1 := (H.ok hlo hw).1 false i h3
            linarith [sh.single false i h3, mul_nonneg r.low b1.1.le]
          · exact sh.single c' i h3
        linarith [(hS.2 hd).1 h0]
  rw [← Finset.range_eq_Ico, Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  rw [hu, fanAboveLastPrice]
  linarith

/-- **The plan**: the fixed walk, for `s` and `t` any two nodes. -/
theorem fanAboveForceRow_plan (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (r : FanAboveForceRowRatio γ q θ β) (hx : x ≤ K) (hy : y ≤ K)
    (sh : FanAboveForceRowShort γ q θ (rungsRung c lo 0) (rungsSide c lo) K b x b' y) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) β W := by
  obtain ⟨L, h1, h2⟩ := fanAboveLast_walk H hx hy b b'
  exact ⟨fun _ => L, fun _ _ => Or.inl rfl, fun _ => h1, fun w hw Q hQ => by rw [h2]; exact fanAboveForceRow_compare H hlo g hw r sh hx hy hQ⟩

end Plan

/-! ## The long pair -/

section Pair

variable {γ q θ : ℝ} {L : Bool → ℕ → ℝ} {N x y : ℕ} {b b' : Bool}

/-- **A long pair**, for rungs `q ^ i`: the walk passes the side link `a` of gap `j` twice and the side link `c` of a later gap `i` once, and both together are long.  If `s` and `t` are on the same side, rung `0` (size `1`) may take the place of the former. -/
def FanAboveForceRowPair (γ q θ : ℝ) (L : Bool → ℕ → ℝ) (N : ℕ) (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) : Prop :=
  ∃ c i, i < N ∧ fanAboveLastPass b x b' y c i = 1 ∧
    ((∃ a j, j < i ∧ fanAboveLastPass b x b' y a j = 2 ∧ γ * (q ^ (j + 1) + q ^ (i + 1)) < θ * (2 * L a j + L c i)) ∨ (b = b' ∧ 0 < i ∧ γ * (q + q ^ (i + 1)) < θ * (2 * 1 + L c i)))

/-- Without a long pair, and with `θ ≤ γ q`, no link is long. -/
theorem fanAboveForceRow_short (hq : 1 < q) (h0 : 0 ≤ θ) (h : θ ≤ γ * q) {r : ℝ} (r1 : r ≤ 1) (size : ∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) {L' : Bool → ℕ → ℝ} (e : ∀ a, ∀ j < N, L' a j = L a j)
    (no : ¬ FanAboveForceRowPair γ q θ L N b x b' y) : FanAboveForceRowShort γ q θ r L' N b x b' y := by
  have q0 : 0 < q := by linarith
  refine ⟨fun a j hj => ?_, ?_, fun a c j i ji hi h1 h2 => ?_, fun hb c i i0 hi h2 => ?_⟩
  · rw [e a j hj, pow_succ]
    have a1 := mul_le_mul_of_nonneg_left (size a j).2 h0
    have a2 := mul_le_mul_of_nonneg_right h (pow_pos q0 j).le
    linarith
  · have := mul_le_mul_of_nonneg_left r1 h0
    linarith
  · rw [e a j (ji.trans hi), e c i hi]
    exact not_lt.1 fun h3 => no ⟨c, i, hi, h2, Or.inl ⟨a, j, ji, h1, h3⟩⟩
  · rw [e c i hi]
    have a1 : γ * (q + q ^ (i + 1)) ≥ θ * (2 * 1 + L c i) := not_lt.1 fun h3 => no ⟨c, i, hi, h2, Or.inr ⟨hb, i0, h3⟩⟩
    have a2 := mul_le_mul_of_nonneg_left r1 h0
    linarith

/-- **The residual lies inside the old one**: if there is a long pair, then `γ q (q + 1) < θ (q + 2)`. -/
theorem fanAboveForceRow_pair_old (hq : 1 < q) (h0 : 0 ≤ θ) (h : θ ≤ γ * q) (size : ∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) (P : FanAboveForceRowPair γ q θ L N b x b' y) : γ * (q * (q + 1)) < θ * (q + 2) := by
  have q0 : 0 < q := by linarith
  -- two links of the largest size, `t + 1` gaps apart, in units of the first gap
  have far : ∀ t : ℕ, γ * (q + q ^ (t + 2)) < θ * (2 + q ^ (t + 1)) → γ * (q * (q + 1)) < θ * (q + 2) := fun t ht => by
    have one : 1 ≤ q ^ t := one_le_pow₀ hq.le
    have a1 := mul_nonneg (mul_nonneg (show 0 ≤ q ^ t - 1 by linarith) q0.le) (show 0 ≤ γ * q - θ by linarith)
    rw [pow_succ, pow_succ] at ht
    linarith
  obtain ⟨c, i, -, -, ⟨a, j, ji, -, h3⟩ | ⟨-, i0, h3⟩⟩ := P
  · obtain ⟨t, rfl⟩ : ∃ t, i = j + (t + 1) := ⟨i - j - 1, by omega⟩
    refine far t (lt_of_mul_lt_mul_right ?_ (pow_pos q0 j).le)
    have a1 := mul_le_mul_of_nonneg_left (size a j).2 h0
    have a2 := mul_le_mul_of_nonneg_left (size c (j + (t + 1))).2 h0
    rw [show j + (t + 1) + 1 = j + (t + 2) by omega, pow_add q j (t + 2), pow_add q j 1, pow_one] at h3
    rw [pow_add q j (t + 1)] at a2
    linarith
  · obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    have a2 := mul_le_mul_of_nonneg_left (size c (t + 1)).2 h0
    exact far t (by linarith)

/-- **`s` and `t` in the same column: no long pair**, whatever the sizes are. -/
theorem fanAboveForceRow_pair_column : ¬ FanAboveForceRowPair γ q θ L N b x b' x := by
  rintro ⟨c, i, -, h1, ⟨a, j, ji, h2, -⟩ | ⟨rfl, -, -⟩⟩
  · unfold fanAboveLastPass at h1 h2
    cases a <;> cases b <;> cases b' <;> cases c <;> simp at h1 h2 <;> omega
  · unfold fanAboveLastPass at h1
    simp at h1

/-- **Where a long pair can be**: the later link lies before the farther one of `s` and `t`, so gap `i ≥ 1` and one of them is in column `2` or behind it; and `s`, `t` are in different columns. -/
theorem fanAboveForceRow_pair_place (P : FanAboveForceRowPair γ q θ L N b x b' y) : x ≠ y ∧ (2 ≤ x ∨ 2 ≤ y) := by
  refine ⟨fun h => fanAboveForceRow_pair_column (h ▸ P), ?_⟩
  obtain ⟨c, i, -, h1, h⟩ := P
  have i1 : 1 ≤ i := by
    rcases h with ⟨a, j, ji, -⟩ | ⟨-, h, -⟩
    · omega
    · exact h
  by_contra hn
  unfold fanAboveLastPass at h1
  rw [ite_eq_left (by constructor <;> (rintro ⟨-, h⟩; omega))] at h1
  omega

/-- **`s` and `t` on different sides, in neighbouring columns: no long pair**, whatever the sizes are. -/
theorem fanAboveForceRow_pair_next (hb : b ≠ b') (h1 : x ≤ y + 1) (h2 : y ≤ x + 1) : ¬ FanAboveForceRowPair γ q θ L N b x b' y := by
  rintro ⟨c, i, -, h3, ⟨a, j, ji, h4, -⟩ | ⟨h, -, -⟩⟩
  · unfold fanAboveLastPass at h3 h4
    cases a <;> cases b <;> cases b' <;> cases c <;> simp at hb h3 h4 <;> omega
  · exact hb h

/-- **Shorter side links: no long pair**, if every side link of gap `j` is at most `ρ q ^ j` with `θ ρ (q + 2) ≤ γ q (q + 1)`, and `s`, `t` are on different sides. -/
theorem fanAboveForceRow_pair_shorter {ρ : ℝ} (hq : 1 < q) (h0 : 0 ≤ θ) (hb : b ≠ b') (short : ∀ a j, L a j ≤ ρ * q ^ j) (h : θ * ρ ≤ γ * q) (h' : θ * ρ * (q + 2) ≤ γ * (q * (q + 1))) : ¬ FanAboveForceRowPair γ q θ L N b x b' y := by
  have q0 : 0 < q := by linarith
  rintro ⟨c, i, -, -, ⟨a, j, ji, -, h3⟩ | ⟨h, -, -⟩⟩
  · obtain ⟨t, rfl⟩ : ∃ t, i = j + (t + 1) := ⟨i - j - 1, by omega⟩
    have a1 := mul_le_mul_of_nonneg_left (short a j) h0
    have a2 := mul_le_mul_of_nonneg_left (short c (j + (t + 1))) h0
    have one : 1 ≤ q ^ t := one_le_pow₀ hq.le
    have b1 := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ q ^ t - 1 by linarith) q0.le) (show 0 ≤ γ * q - θ * ρ by linarith)) (pow_pos q0 j).le
    have b2 := mul_le_mul_of_nonneg_right h' (pow_pos q0 j).le
    rw [show j + (t + 1) + 1 = j + t + 1 + 1 by omega, pow_succ q (j + t + 1), pow_succ q (j + t), pow_succ q j, pow_add q j t] at h3
    rw [show j + (t + 1) = j + t + 1 by omega, pow_succ q (j + t), pow_add q j t] at a2
    rw [show j + (t + 1) = j + t + 1 by omega] at h3
    linarith
  · exact hb h

end Pair

/-! ## The instances -/

section Instances

/-- What is claimed of a ladder with rungs `q ^ i` and side links `L`, `s = (b, x)`, `t = (b', y)`, last column `N`: a rule with ratio at most `β` on every completion. -/
def FanAboveForceRowDone (N : ℕ) (q θ β : ℝ) (L : Bool → ℕ → ℝ) (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) : Prop :=
  ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ N c ∧ I.vartheta = θ ∧ (∀ i ≤ N, rungsRung c I.lo i = q ^ i) ∧ (∀ a, ∀ j < N, rungsSide c I.lo a j = L a j) ∧
    I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule β) J ∧ ratio (fanAboveLastRule β) J ≤ β

variable {N x y : ℕ} {γ q θ β : ℝ} {L : Bool → ℕ → ℝ} {b b' : Bool}

/-- **No long pair, `1 ≤ θ ≤ γ q`**: the ratio is at most `β`, for every `β` with the condition; rungs `q ^ i`, side links of gap `j` in `(0, q ^ j]`, any length. -/
theorem fanAboveForceRow_done (R : FanAboveForceRowRatio γ q θ β) (h1 : 1 ≤ θ) (h2 : θ ≤ γ * q) (size : ∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) (hx : x ≤ N) (hy : y ≤ N) (hne : (b, x) ≠ (b', y)) (no : ¬ FanAboveForceRowPair γ q θ L N b x b' y) :
    FanAboveForceRowDone N q θ β L b x b' y := by
  have rp : ∀ i, 0 < q ^ i := fun i => pow_pos (by linarith [R.grow]) i
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := N) (α := L false) (β := L true) rp (fun j => (size false j).1) (fun j => (size true j).1) h1 hx hy hne
  have ends : ∀ a, ∀ j < N, rungsSide c I.lo a j = L a j := fun a j hj => by cases a; exacts [e3 j hj, e2 j hj]
  refine ⟨I, c, H, hv, e1, ends, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have e0 : rungsRung c I'.lo 0 ≤ 1 := by rw [e1 0 (Nat.zero_le _), pow_zero]
  have g : FanAboveInsideRestSizes c I'.lo N q := ⟨fun a j hj => by rw [ends a j hj]; exact (size a j).2, fun j hj => (e1 (j + 1) hj).ge, e0⟩
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  have sh := fanAboveForceRow_short (r := rungsRung c I'.lo 0) R.grow R.low h2 e0 size ends no
  rw [← hv] at R sh
  obtain ⟨W, hW⟩ := fanAboveForceRow_plan H pos g R hx hy sh
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by linarith [R.one]) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **Every `q > 1`, `1 ≤ θ ≤ γ q`, `1 ≤ γ < 2`, no long pair**: the ratio is at most `fanAboveForceRowWorth γ q θ`, which is below `2` and depends neither on the length, nor on `s`, `t`, nor on the side links. -/
theorem fanAboveForceRow_ratio (hq : 1 < q) (g1 : 1 ≤ γ) (g2 : γ < 2) (h1 : 1 ≤ θ) (h2 : θ ≤ γ * q) (size : ∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) (hx : x ≤ N) (hy : y ≤ N) (hne : (b, x) ≠ (b', y)) (no : ¬ FanAboveForceRowPair γ q θ L N b x b' y) :
    fanAboveForceRowWorth γ q θ < 2 ∧ FanAboveForceRowDone N q θ (fanAboveForceRowWorth γ q θ) L b x b' y :=
  have R := fanAboveForceRow_worth hq (by linarith) g1 g2
  ⟨R.1, fanAboveForceRow_done R.2 h1 h2 size hx hy hne no⟩

/-- **`s` and `t` in one column, every `q > 1`, `1 ≤ θ < 2 q`**, no other condition: one ratio below `2` for all lengths, all columns and all side links. -/
theorem fanAboveForceRow_column (hq : 1 < q) (h1 : 1 ≤ θ) (h2 : θ < 2 * q) :
    ∃ β < 2, ∀ (N x : ℕ) (L : Bool → ℕ → ℝ) (b : Bool), (∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) → x ≤ N → FanAboveForceRowDone N q θ β L b x (!b) x := by
  have q0 : 0 < q := by linarith
  have a1 : max 1 (θ / q) < 2 := max_lt one_lt_two (by rw [div_lt_iff₀ q0]; exact h2)
  have a2 : θ ≤ max 1 (θ / q) * q := by
    have := mul_le_mul_of_nonneg_right (le_max_right 1 (θ / q)) q0.le
    rwa [div_mul_cancel₀ _ q0.ne'] at this
  have R := fanAboveForceRow_worth hq (by linarith : 0 ≤ θ) (le_max_left 1 (θ / q)) a1
  exact ⟨_, R.1, fun N x L b size hx => fanAboveForceRow_done R.2 h1 a2 size hx hx (by cases b <;> simp) fanAboveForceRow_pair_column⟩

/-- `3999/2000` satisfies the condition for the level `199/100`, all `q ≥ 19/10` and `θ ≤ 15/4`. -/
theorem fanAboveForceRow_uniform (hq : 19 / 10 ≤ q) (h0 : 0 ≤ θ) (h : θ ≤ 15 / 4) : FanAboveForceRowRatio (199 / 100) q θ (3999 / 2000) := by
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ q + 1 by linarith)
  exact ⟨by linarith, h0, by norm_num, by norm_num, by linarith⟩

/-- **All `q ≥ 19/10` and `2 < θ ≤ 15/4`, one constant**: without a long pair at the level `199/100` the ratio is at most `min(θ, 2) - 1/2000`. -/
theorem fanAboveForceRow_two_ratio (hq : 19 / 10 ≤ q) (h1 : 2 < θ) (h2 : θ ≤ 15 / 4) (size : ∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) (hx : x ≤ N) (hy : y ≤ N) (hne : (b, x) ≠ (b', y)) (no : ¬ FanAboveForceRowPair (199 / 100) q θ L N b x b' y) :
    FanAboveForceRowDone N q θ (min θ 2 - 1 / 2000) L b x b' y := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 2000 = 3999 / 2000 by norm_num]
  exact fanAboveForceRow_done (fanAboveForceRow_uniform hq (by linarith) h2) (by linarith) (by linarith) size hx hy hne no

/-- **One column, or different sides and neighbouring columns; `q ≥ 19/10`, `2 < θ ≤ 15/4`: one constant, no exception.** -/
theorem fanAboveForceRow_near (hq : 19 / 10 ≤ q) (h1 : 2 < θ) (h2 : θ ≤ 15 / 4) (size : ∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) (hx : x ≤ N) (hy : y ≤ N) (h3 : x ≤ y + 1) (h4 : y ≤ x + 1) :
    FanAboveForceRowDone N q θ (min θ 2 - 1 / 2000) L b x (!b) y :=
  fanAboveForceRow_two_ratio hq h1 h2 size hx hy (by cases b <;> simp) (fanAboveForceRow_pair_next (by cases b <;> simp) h3 h4)

/-- **What is left** of the factors `q > 1` with `2 q (q + 1) / (q + 2) ≤ θ`, the case that `EstimatesFanAboveInsideRest` leaves out: `θ` near `2 q` or above, or a long pair. -/
def FanAboveForceRowRest (γ q θ : ℝ) (L : Bool → ℕ → ℝ) (N : ℕ) (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) : Prop :=
  2 * q * (q + 1) ≤ θ * (q + 2) ∧ (γ * q < θ ∨ FanAboveForceRowPair γ q θ L N b x b' y)

/-- **The rest is contained in the case left out before, and all that it takes out is settled**: for all `q > 1`, `θ ≥ 1` and every level `γ` there is one `β < 2` for all lengths, all `s`, `t` and all side links outside the rest. -/
theorem fanAboveForceRow_rest (hq : 1 < q) (g1 : 1 ≤ γ) (g2 : γ < 2) (h1 : 1 ≤ θ) : ∃ β < 2, ∀ (N x y : ℕ) (L : Bool → ℕ → ℝ) (b b' : Bool), (∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) → x ≤ N → y ≤ N → (b, x) ≠ (b', y) →
    (FanAboveForceRowRest γ q θ L N b x b' y → 2 * q * (q + 1) ≤ θ * (q + 2)) ∧ (¬ FanAboveForceRowRest γ q θ L N b x b' y → FanAboveForceRowDone N q θ β L b x b' y) := by
  rcases lt_or_ge (θ * (q + 2)) (2 * q * (q + 1)) with h | h
  · refine ⟨_, fanAboveInsideRest_worth_lt hq (by linarith) h, fun N x y L b b' size hx hy hne => ⟨fun r => r.1, fun _ => ?_⟩⟩
    exact (fanAboveInsideRest_ratio hq h1 h size b b' hx hy hne).2
  · have R := fanAboveForceRow_worth hq (by linarith : 0 ≤ θ) g1 g2
    refine ⟨_, R.1, fun N x y L b b' size hx hy hne => ⟨fun r => r.1, fun no => ?_⟩⟩
    have a1 : θ ≤ γ * q := not_lt.1 fun h' => no ⟨h, Or.inl h'⟩
    exact fanAboveForceRow_done R.2 h1 a1 size hx hy hne fun P => no ⟨h, Or.inr P⟩

/-- **For `q ≥ 19/10` and `θ ≤ 15/4` only a long pair is left**, and it needs `s`, `t` in different columns, one of them in column `2` or behind it. -/
theorem fanAboveForceRow_rest_pair (hq : 19 / 10 ≤ q) (h2 : θ ≤ 15 / 4) (P : FanAboveForceRowRest (199 / 100) q θ L N b x b' y) : FanAboveForceRowPair (199 / 100) q θ L N b x b' y ∧ x ≠ y ∧ (2 ≤ x ∨ 2 ≤ y) := by
  have := P.2.resolve_left (by linarith)
  exact ⟨this, fanAboveForceRow_pair_place this⟩

/-- **The rest is strictly smaller**: at `q = 2`, `θ = 15/4` the old condition holds, and for `s`, `t` in one column the rest is empty. -/
theorem fanAboveForceRow_rest_smaller : (2 : ℝ) * 2 * (2 + 1) ≤ 15 / 4 * (2 + 2) ∧ ∀ (L : Bool → ℕ → ℝ) (N x : ℕ) (b b' : Bool), ¬ FanAboveForceRowRest (199 / 100) 2 (15 / 4) L N b x b' x :=
  ⟨by norm_num, fun L N x b b' P => (fanAboveForceRow_rest_pair (by norm_num) le_rfl P).2.1 rfl⟩

end Instances

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveForceRow
