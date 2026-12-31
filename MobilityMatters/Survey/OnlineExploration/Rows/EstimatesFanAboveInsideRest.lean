module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveLast
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `q ^ i` and side links up to `q ^ j`, for every real `q > 1`

Hub task #8071 (continues `EstimatesFanAboveInsideLeft`, #8052), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (3) of the task, rungs that grow by a factor `q` other than `2`, is proved for `ϑ < 2 q (q + 1) / (q + 2)`**, and so for all `ϑ ≤ 15/4` if `q ≥ 49/20`.  It is open for `q < 49/20` and larger `ϑ`.
**Item (1), the case `FanAboveInsideLeftRest` (`q = 2`), and item (2), a family that forces the ratio `2`, are not treated.**

## Results

A ladder (`RungsLadder`) has the columns `0, …, N`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  Rung `i` is `q ^ i`, and each side link of gap `j` is anything in `(0, q ^ j]`; `s` and `t` are any two different nodes, and `N` is arbitrary.

1. `fanAboveInsideRest_ratio`: for every real `q > 1` and `1 ≤ ϑ < 2 q (q + 1) / (q + 2)` the ratio is at most `fanAboveInsideRestWorth q ϑ`, which is below `2` and does not depend on `N`, `s`, `t` or the side links.  The range has some `ϑ > 2` as soon as `q ^ 2 > 2`.
2. `fanAboveInsideRest_two_ratio`: for all `q ≥ 49/20` and `2 < ϑ ≤ 15/4`, which goes beyond `941/251`, the ratio is at most `min(ϑ, 2) - 1/100`, by one rule.
3. `fanAboveInsideRest_shapes`: the same bounds if the rungs `i ≥ 1` are only at least `q ^ i`, and rung `0` is at most `1`.

*What was known.*  `fanAboveLast_ratio` (#7814) gives for these ladders a bound below `2` if `q ≥ 2` and `ϑ < 3 q / 2`; so for `ϑ ≤ 15/4` and `q > 5/2` such a bound follows from it.  The range here is the same at `q = 2` and larger for every `q > 2`; for `1 < q < 2` we know of no earlier bound for these ladders with `ϑ > 2`.

## Proof

The walk is the fixed walk `fanAboveLast_walk`: along the sides and over rung `0`.  The passages of a tour (`FanAboveLastUse`) and the parity argument are those of `EstimatesFanAboveLast`.  New is the bound behind a gap: the earlier one uses only that the gaps at least double, this one uses the factor `q`.
Let `β` be the ratio and `E = (2 - β) ϑ`.  In units of the gap, the robot less `β` times the tour, behind the gap, is at most `0` if the parities of the passages agree, `-2 ϑ` if in addition the tour joins the two sides behind the gap, `-(β q - ϑ - E)` if the parities differ, and `-(β q - 2 E)` if they differ and the sides are joined (`FanAboveInsideRestAt`).
One gap passes this on (`fanAboveInsideRest_step`) under the four conditions of `FanAboveInsideRestRatio`.  At `β = 2` the condition `near` is `ϑ (q + 2) ≤ 2 q (q + 1)`.

## By computation (no theorem rests on this)

A local Python program, below 4 CPU-minutes: a dynamic program over the gaps for the worst ratio of this fixed walk, up to `5` gaps, all pairs `s ≠ t`.  In the seven pairs `(q, ϑ)` compared it agrees with `fanAboveInsideRestWorth` up to `0.0001`, among them `(1.5, 2.1)`: `1.9783`, and `(2.45, 3.75)`: `1.9877`.  So the bound seems to be exact for this walk, and for larger `ϑ` a rule has to look at the weights.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "sizes" means `FanAboveInsideRestSizes`, "conditions" means `FanAboveInsideRestRatio`.  No source has any of these; they are our own.

| source | Lean | status |
|---|---|---|
| (none) the bound behind a gap | `FanAboveInsideRestAt` | DEFINED |
| (none) **one gap and its rung**; column `0` | `fanAboveInsideRest_step`, `fanAboveInsideRest_end` | PROVED (hypotheses: about numbers only, as stated there) |
| (none) the conditions on `β`; the ratio as a function of `q` and `ϑ` | `FanAboveInsideRestRatio`, `fanAboveInsideRestWorth` | DEFINED |
| (none) the ratio is below `2`; it satisfies the conditions | `fanAboveInsideRest_worth_lt`, `fanAboveInsideRest_worth` | PROVED (hypotheses: `q > 1`, `θ > 0`, `θ (q + 2) < 2 q (q + 1)`) |
| (none) the formula is at least `2` otherwise | `fanAboveInsideRest_worth_ge` | PROVED (hypotheses: `q > 1`, `θ > 0`, `2 q (q + 1) ≤ θ (q + 2)`; about the formula only, not a lower bound for a rule) |
| (none) `199/100` satisfies the conditions | `fanAboveInsideRest_uniform` | PROVED (hypotheses: `q ≥ 49/20`, `0 ≤ θ ≤ 15/4`) |
| (none) the sizes | `FanAboveInsideRestSizes` | DEFINED |
| (none) **the walk against a tour** | `fanAboveInsideRest_behind`, `fanAboveInsideRest_compare` | PROVED (hypotheses: ladder, positive, sizes, conditions, weights in the intervals, `x, y ≤ K`; the passages of a tour for the first, a tour for the second) |
| (none) **the plan** | `fanAboveInsideRest_plan` | PROVED (hypotheses: ladder, positive, sizes, conditions, `x, y ≤ K`) |
| (none) **rungs at least `q ^ i`** | `fanAboveInsideRest_shapes` | PROVED (hypotheses: conditions, `θ ≥ 1`, `0 < r 0 ≤ 1`, `r (i + 1) ≥ q ^ (i + 1)`, side links in `(0, q ^ j]`, `x, y ≤ N`, two different nodes) |
| (none) **rungs `q ^ i`, any `q > 1`** (item (3) in part) | `fanAboveInsideRest_ratio` | PROVED (hypotheses: `q > 1`, `1 ≤ θ`, `θ (q + 2) < 2 q (q + 1)`, side links in `(0, q ^ j]`, `x, y ≤ N`, two different nodes) |
| (none) **`q ≥ 49/20`, one constant** | `fanAboveInsideRest_two_ratio` | PROVED (hypotheses: `q ≥ 49/20`, `2 < θ ≤ 15/4`, side links in `(0, q ^ j]`, `x, y ≤ N`, two different nodes) |
| (none) `FanAboveInsideLeftRest`, `71/20 < ϑ < 941/251` (item (1)) | none | NOT STATED: open |
| (none) a family that forces the ratio `2` for some `ϑ < 941/251` (item (2)) | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Item (3) for `1 < q < 49/20` and `2 q (q + 1) / (q + 2) ≤ ϑ < 941/251`**, but for `q = 2`, where the files up to `EstimatesFanAboveInsideLeft` go further.  For `q ^ 2 ≤ 2` this is every `ϑ > 2`.  Factors `q ≤ 1` are not treated.
2. **Item (1)**: the case `FanAboveInsideLeftRest` for `71/20 < ϑ < 941/251`.  Nothing is taken out of it here.
3. **Item (2)**: no family that forces the ratio `2` is given, and no lower bound for any rule.
4. The bound `ϑ` of row E2 for `ϑ ≤ 2`: the ratio here is compared with `2` only.
5. Rungs `i ≥ 1` below `q ^ i`, a rung `0` above `1`, side links of gap `j` above `q ^ j`, and the case `s = t`.
6. Ladders with rungs `q ^ min(j, n - j)`; graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInsideRest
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

/-! ## One gap: the fixed walk against a tour -/

section Numbers

/-- **The bound behind a gap.**  `X` is what the robot pays on the gaps and rungs behind column `j`, less `β` times what the tour pays there.
`d` is the number of passages of one side of the gap by the robot and by the tour together; `Z` says that the tour uses both sides of the gap and joins them behind it.  `P`, `Q`, `R` are the three reserves. -/
structure FanAboveInsideRestAt (P Q R X : ℝ) (d : ℕ) (Z : Prop) : Prop where
  even : d % 2 = 0 → X ≤ 0
  even_joined : d % 2 = 0 → Z → X ≤ -P
  odd : d % 2 = 1 → X ≤ -Q
  odd_joined : d % 2 = 1 → Z → X ≤ -R

variable {A E D P Q R P' Q' R' X r S T : ℝ} {p q n d d' : ℕ} {Z Z' : Prop}

/-- **One gap and the rung behind it.**  `S` and `T` are the robot less `β` times the tour on the two side links, `r` is `β` times the rung, at least `D`; `P'`, `Q'`, `R'` are the reserves of the next gap. -/
theorem fanAboveInsideRest_step (E0 : 0 ≤ E) (EA : E ≤ A) (Q0 : 0 ≤ Q') (a1 : 2 * A ≤ P') (a2 : 2 * A ≤ Q' + D) (a3 : A ≤ D) (p1 : P ≤ 2 * A) (q1 : Q + 2 * E ≤ Q') (q2 : Q + A + E ≤ D) (q3 : Q + A + E ≤ R') (r1 : R + 2 * E ≤ R') (r2 : R + 2 * E ≤ D)
    (h : FanAboveInsideRestAt P' Q' R' X d Z) (hr : D ≤ r) (hd : (d + n + d') % 2 = 0)
    (hS : (d' % 2 = 0 → (p ≠ 0 → S ≤ 0) ∧ S ≤ 2 * A) ∧ (d' % 2 = 1 → (p ≠ 0 → S ≤ E) ∧ S ≤ A)) (hT : (d' % 2 = 0 → (q ≠ 0 → T ≤ 0) ∧ T ≤ 2 * A) ∧ (d' % 2 = 1 → (q ≠ 0 → T ≤ E) ∧ T ≤ A))
    (used : ¬ (p = 0 ∧ q = 0)) (j1 : p = 0 ∨ q = 0 → n ≠ 0 ∨ Z) (j2 : Z' → p ≠ 0 ∧ q ≠ 0 ∧ (n ≠ 0 ∨ Z)) : FanAboveInsideRestAt P Q R (S + T - n * r + X) d' Z' := by
  have mul : ∀ i : ℕ, i ≤ n → (i : ℝ) * r ≤ n * r := fun i h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have neg : X ≤ 0 := by
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd
    · exact h.even hd
    · linarith [h.odd hd]
  -- the rung, and what is behind it
  have even : d' % 2 = 0 → X - n * r ≤ 0 ∧ (n ≠ 0 ∨ Z → X - n * r ≤ -(2 * A)) := fun e => by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · refine ⟨by push_cast; linarith, fun z => ?_⟩
        have := h.even_joined (by omega) (z.resolve_left fun h => h rfl)
        push_cast; linarith
      · have := h.odd (by omega)
        exact ⟨by push_cast; linarith, fun _ => by push_cast; linarith⟩
    · have m2 := mul 2 h2
      push_cast at m2
      exact ⟨by linarith, fun _ => by linarith⟩
  have odd : d' % 2 = 1 → X - n * r ≤ -(Q + 2 * E) ∧ (n ≠ 0 ∨ Z → X - n * r ≤ -(Q + A + E) ∧ X - n * r ≤ -(R + 2 * E)) := fun e => by
    rcases Nat.eq_zero_or_pos n with rfl | h2
    · have := h.odd (by omega)
      refine ⟨by push_cast; linarith, fun z => ?_⟩
      have := h.odd_joined (by omega) (z.resolve_left fun h => h rfl)
      constructor <;> push_cast <;> linarith
    · have m1 := mul 1 h2
      push_cast at m1
      exact ⟨by linarith, fun _ => ⟨by linarith, by linarith⟩⟩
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
    · linarith [t1 fun hq => used ⟨hp, hq⟩, (x2 (j1 (Or.inl hp))).1]
    · by_cases hq : q = 0
      · linarith [s1 hp, (x2 (j1 (Or.inr hq))).1]
      · linarith [s1 hp, t1 hq]
  · obtain ⟨hp, hq, z⟩ := j2 z
    linarith [(hS.2 e).1 hp, (hT.2 e).1 hq, ((odd e).2 z).2]

/-- **Column `0`**: `S` is the robot less `β` times the tour on rung `0`, which the tour passes `n` times. -/
theorem fanAboveInsideRest_end (a1 : 2 * A ≤ P) (a2 : E ≤ Q) (a3 : A ≤ R) (h : FanAboveInsideRestAt P Q R X d Z) (hS : (d % 2 = 0 → (n ≠ 0 → S ≤ 0) ∧ S ≤ 2 * A) ∧ (d % 2 = 1 → (n ≠ 0 → S ≤ E) ∧ S ≤ A)) (hn : n ≠ 0 ∨ Z) : S + X ≤ 0 := by
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · rcases hn with hn | z
    · linarith [(hS.1 hd).1 hn, h.even hd]
    · linarith [(hS.1 hd).2, h.even_joined hd z]
  · rcases hn with hn | z
    · linarith [(hS.2 hd).1 hn, h.odd hd]
    · linarith [(hS.2 hd).2, h.odd_joined hd z]

end Numbers

/-! ## The ratio -/

/-- **What `β` has to satisfy**, for the growth factor `q` and the uncertainty `θ`. -/
structure FanAboveInsideRestRatio (q θ β : ℝ) : Prop where
  grow : 1 ≤ q
  low : 0 ≤ θ
  one : 1 ≤ β
  two : β ≤ 2
  near : 2 * θ ≤ q * (β * q + β - θ - (2 - β) * θ)
  first : θ + 2 * ((2 - β) * θ) ≤ β * q
  odd : 2 * ((2 - β) * θ) ≤ (q - 1) * (β * q - θ - (2 - β) * θ)
  back : β + 2 * ((2 - β) * θ) ≤ β * q

/-- **The ratio of the walk**: `1` or the largest of four quotients. -/
noncomputable def fanAboveInsideRestWorth (q θ : ℝ) : ℝ :=
  max 1 (max (max (θ * (3 * q + 2) / (q * (q + 1 + θ))) (5 * θ / (q + 2 * θ))) (max (θ * (3 * q + 1) / ((q - 1) * q + (q + 1) * θ)) (4 * θ / (q - 1 + 2 * θ))))

/-- **It is below `2`** for `ϑ < 2 q (q + 1) / (q + 2)`. -/
theorem fanAboveInsideRest_worth_lt {q θ : ℝ} (hq : 1 < q) (h0 : 0 < θ) (h : θ * (q + 2) < 2 * q * (q + 1)) : fanAboveInsideRestWorth q θ < 2 := by
  have h2 : θ < 2 * q := by
    by_contra hn
    have := mul_le_mul_of_nonneg_right (not_lt.1 hn) (show 0 ≤ q + 2 by linarith)
    nlinarith
  have h3 := mul_lt_mul_of_pos_right h2 (show 0 < q - 1 by linarith)
  have p1 : 0 < q * (q + 1 + θ) := by positivity
  have p3 : 0 < (q - 1) * q + (q + 1) * θ := by have := mul_pos (show 0 < q - 1 by linarith) (show 0 < q by linarith); positivity
  refine max_lt one_lt_two (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_))
  · rw [div_lt_iff₀ p1]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ p3]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- From `ϑ = 2 q (q + 1) / (q + 2)` on the formula is at least `2`. -/
theorem fanAboveInsideRest_worth_ge {q θ : ℝ} (hq : 1 < q) (h0 : 0 < θ) (h : 2 * q * (q + 1) ≤ θ * (q + 2)) : 2 ≤ fanAboveInsideRestWorth q θ := by
  refine le_trans ?_ ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  rw [le_div_iff₀ (by positivity)]; linarith

/-- The ratio satisfies the conditions. -/
theorem fanAboveInsideRest_worth {q θ : ℝ} (hq : 1 < q) (h0 : 0 < θ) (h : θ * (q + 2) < 2 * q * (q + 1)) : FanAboveInsideRestRatio q θ (fanAboveInsideRestWorth q θ) := by
  have two := fanAboveInsideRest_worth_lt hq h0 h
  have m0 : 1 ≤ fanAboveInsideRestWorth q θ := le_max_left _ _
  have m1 : θ * (3 * q + 2) / (q * (q + 1 + θ)) ≤ fanAboveInsideRestWorth q θ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have m2 : 5 * θ / (q + 2 * θ) ≤ fanAboveInsideRestWorth q θ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have m3 : θ * (3 * q + 1) / ((q - 1) * q + (q + 1) * θ) ≤ fanAboveInsideRestWorth q θ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have m4 : 4 * θ / (q - 1 + 2 * θ) ≤ fanAboveInsideRestWorth q θ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  generalize fanAboveInsideRestWorth q θ = β at *
  have p3 : 0 < (q - 1) * q + (q + 1) * θ := by have := mul_pos (show 0 < q - 1 by linarith) (show 0 < q by linarith); positivity
  rw [div_le_iff₀ (by positivity)] at m1
  rw [div_le_iff₀ (by linarith)] at m2 m4
  rw [div_le_iff₀ p3] at m3
  exact ⟨hq.le, h0.le, m0, two.le, by linarith, by linarith, by linarith, by linarith⟩

/-- **One ratio for all `q ≥ 49/20` and `ϑ ≤ 15/4`.** -/
theorem fanAboveInsideRest_uniform {q θ : ℝ} (hq : 49 / 20 ≤ q) (h0 : 0 ≤ θ) (h : θ ≤ 15 / 4) : FanAboveInsideRestRatio q θ (199 / 100) := by
  have q2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ q by linarith)
  have q3 := mul_le_mul_of_nonneg_left h (show 0 ≤ q by linarith)
  have q4 := mul_le_mul_of_nonneg_left h (show 0 ≤ q - 1 by linarith)
  have q5 := mul_le_mul_of_nonneg_left hq (show 0 ≤ q - 1 by linarith)
  exact ⟨by linarith, h0, by norm_num, by norm_num, by linarith, by linarith, by linarith, by linarith⟩

/-! ## The walk against a tour -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {q θ β : ℝ} {x y : ℕ} {b b' : Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- **The sizes**: side links of gap `j` at most `q ^ j`, rung `i ≥ 1` at least `q ^ i`, rung `0` at most `1`. -/
structure FanAboveInsideRestSizes (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) (q : ℝ) : Prop where
  side : ∀ a, ∀ j < K, rungsSide c lo a j ≤ q ^ j
  rung : ∀ j < K, q ^ (j + 1) ≤ rungsRung c lo (j + 1)
  first : rungsRung c lo 0 ≤ 1

omit [DecidableEq V] in
/-- **The walk against a tour**, for all gaps behind column `j`. -/
theorem fanAboveInsideRest_behind (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (hw : ChordsOk G B lo θ w) (r : FanAboveInsideRestRatio q θ β) (u : FanAboveLastUse K x y b b' m n) (hx : x ≤ K) (hy : y ≤ K) : ∀ k j, j + k = K →
    (m false j + fanAboveLastPass b x b' y false j) % 2 = (m true j + fanAboveLastPass b x b' y true j) % 2 ∧
    FanAboveInsideRestAt (2 * θ * q ^ j) ((β * q - θ - (2 - β) * θ) * q ^ j) ((β * q - 2 * ((2 - β) * θ)) * q ^ j)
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
    obtain ⟨i1, i2⟩ := fanAboveInsideRest_behind H hlo g hw r u hx hy k (j + 1) (by omega)
    have ok := H.ok hlo hw
    have gs := g.side
    have gr := g.rung j jK
    have e1 := u.even false j jK
    have e2 := u.even true j jK
    have f1 := fanAboveLast_pass_even b x b' y false j
    have f2 := fanAboveLast_pass_even b x b' y true j
    have l0 : 0 < q ^ j := pow_pos (by linarith [r.grow]) j
    rw [pow_succ] at i2 gr
    obtain ⟨l, hl⟩ : ∃ l, l = q ^ j := ⟨_, rfl⟩
    rw [← hl] at i2 gr l0 ⊢
    have η0 : 0 ≤ (2 - β) * θ := mul_nonneg (by linarith [r.two]) r.low
    have η1 : (2 - β) * θ ≤ θ := by have := mul_nonneg (show 0 ≤ β - 1 by linarith [r.one]) r.low; linarith
    have side : ∀ a, 0 ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ θ * l ∧ rungsSide c w a j ≤ β * rungsSide c w a j ∧ 2 * rungsSide c w a j - β * rungsSide c w a j ≤ (2 - β) * θ * l := fun a => by
      obtain ⟨a1, a2, a3⟩ := ok.1 a j jK
      have a4 := a3.trans (mul_le_mul_of_nonneg_left (gs a j jK) r.low)
      rw [← hl] at a4
      have a5 : 0 ≤ rungsSide c w a j := by linarith
      refine ⟨a5, a4, le_mul_of_one_le_left a5 r.one, ?_⟩
      have := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 2 - β by linarith [r.two])
      linarith
    have par : (m false j + fanAboveLastPass b x b' y false j) % 2 = (m true j + fanAboveLastPass b x b' y true j) % 2 := by omega
    refine ⟨par, ?_⟩
    obtain ⟨s1, s2, s3, s4⟩ := side false
    obtain ⟨t1, t2, t3, t4⟩ := side true
    have hS := fanAboveLast_side (p := m false j) (fanAboveLast_pass b x b' y false j) s1 s2 s3 s4
    have hT := fanAboveLast_side (p := m true j) (fanAboveLast_pass b x b' y true j) t1 t2 t3 t4
    rw [← par] at hT
    have hR : β * (l * q) ≤ β * rungsRung c w (j + 1) := mul_le_mul_of_nonneg_left (gr.trans (ok.2 (j + 1) jK).2.1) (by linarith [r.one])
    -- the conditions, in units of this gap
    have E0 := mul_nonneg η0 l0.le
    have EA := mul_le_mul_of_nonneg_right η1 l0.le
    have c1 := mul_le_mul_of_nonneg_right r.near l0.le
    have c2 := mul_le_mul_of_nonneg_right r.first l0.le
    have c3 := mul_le_mul_of_nonneg_right r.odd l0.le
    have q0 : 0 ≤ q * l := mul_nonneg (by linarith [r.grow]) l0.le
    have c4 := mul_le_mul_of_nonneg_right r.back q0
    have c5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r.grow l0.le) r.low
    have c6 := mul_nonneg (show 0 ≤ β * q - θ - (2 - β) * θ by linarith [r.first]) q0
    have key := fanAboveInsideRest_step (P := 2 * θ * l) (Q := (β * q - θ - (2 - β) * θ) * l) (R := (β * q - 2 * ((2 - β) * θ)) * l) (D := β * (l * q)) E0 EA (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      i2 hR (n := n (j + 1)) (d' := m false j + fanAboveLastPass b x b' y false j) (by omega) hS hT (u.used j jK) (u.joined j jK) (Z' := fanAboveLastJoined m n j) fun z => ⟨z.1, z.2.1, u.behind j z⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot jK]
    convert key using 1
    ring

/-- **The price of the walk** is at most `β` times that of every tour, for all weights in the intervals. -/
theorem fanAboveInsideRest_compare (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (hw : ChordsOk G B lo θ w) (r : FanAboveInsideRestRatio q θ β) (hx : x ≤ K) (hy : y ≤ K)
    {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) : fanAboveLastPrice K c w b x b' y ≤ β * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  obtain ⟨-, i2⟩ := fanAboveInsideRest_behind H hlo g hw r u hx hy K 0 (Nat.zero_add K)
  obtain ⟨a1, a2, a3⟩ := (H.ok hlo hw).2 0 (Nat.zero_le K)
  have a4 : rungsRung c w 0 ≤ θ := by have := mul_le_mul_of_nonneg_left g.first r.low; linarith
  have a5 : 0 ≤ rungsRung c w 0 := by linarith
  have a6 := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 2 - β by linarith [r.two])
  have e1 := u.first_even false
  have f1 := fanAboveLast_pass_first b x b' y false
  have hS := fanAboveLast_side (p := n 0) (α := fanAboveLastOver b b') (by unfold fanAboveLastOver; split_ifs <;> simp) a5 a4 (le_mul_of_one_le_left a5 r.one) (show 2 * rungsRung c w 0 - β * rungsRung c w 0 ≤ (2 - β) * θ by linarith)
  rw [show (n 0 + fanAboveLastOver b b') % 2 = (m false 0 + fanAboveLastPass b x b' y false 0) % 2 by omega] at hS
  rw [pow_zero, mul_one, mul_one, mul_one] at i2
  have key := fanAboveInsideRest_end le_rfl (by linarith [r.first]) (by linarith [r.first]) i2 hS u.first
  rw [← Finset.range_eq_Ico, Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  rw [hu, fanAboveLastPrice]
  linarith

/-- **The plan**: the fixed walk, for `s` and `t` any two nodes. -/
theorem fanAboveInsideRest_plan (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (r : FanAboveInsideRestRatio q θ β) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) β W := by
  obtain ⟨L, h1, h2⟩ := fanAboveLast_walk H hx hy b b'
  exact ⟨fun _ => L, fun _ _ => Or.inl rfl, fun _ => h1, fun w hw Q hQ => by rw [h2]; exact fanAboveInsideRest_compare H hlo g hw r hx hy hQ⟩

end Plan

/-! ## The instances -/

section Instances

/-- **Rungs at least `q ^ i`, side links of gap `j` anything in `(0, q ^ j]`, any two nodes, any length**: ratio at most `β` for every `β` with the conditions.  `L a j` is the side link of gap `j` on the side `a`; rung `0` is at most `1`. -/
theorem fanAboveInsideRest_shapes {N : ℕ} {q θ β : ℝ} {r : ℕ → ℝ} {L : Bool → ℕ → ℝ} (R : FanAboveInsideRestRatio q θ β) (h1 : 1 ≤ θ) (r0 : 0 < r 0 ∧ r 0 ≤ 1) (hr : ∀ i, q ^ (i + 1) ≤ r (i + 1)) (size : ∀ a j, 0 < L a j ∧ L a j ≤ q ^ j)
    (b b' : Bool) {x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ N c ∧ I.vartheta = θ ∧ (∀ i ≤ N, rungsRung c I.lo i = r i) ∧ (∀ a, ∀ j < N, rungsSide c I.lo a j = L a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule β) J ∧ ratio (fanAboveLastRule β) J ≤ β := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith [R.grow]) j
  have rp : ∀ i, 0 < r i := fun i => by
    cases i with
    | zero => exact r0.1
    | succ i => exact (p _).trans_le (hr i)
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := N) (α := L false) (β := L true) rp (fun j => (size false j).1) (fun j => (size true j).1) h1 hx hy hne
  have ends : ∀ a, ∀ j < N, rungsSide c I.lo a j = L a j := fun a j hj => by cases a; exacts [e3 j hj, e2 j hj]
  refine ⟨I, c, H, hv, e1, ends, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have g : FanAboveInsideRestSizes c I'.lo N q :=
    ⟨fun a j hj => by rw [ends a j hj]; exact (size a j).2, fun j hj => by rw [e1 (j + 1) hj]; exact hr j, by rw [e1 0 (Nat.zero_le _)]; exact r0.2⟩
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  rw [← hv] at R
  obtain ⟨W, hW⟩ := fanAboveInsideRest_plan H pos g R hx hy b b'
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by linarith [R.one]) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **Rungs exactly `q ^ i`, any `q > 1`, `1 ≤ ϑ < 2 q (q + 1) / (q + 2)`**: the ratio is at most `fanAboveInsideRestWorth q ϑ`, which is below `2`. -/
theorem fanAboveInsideRest_ratio {N : ℕ} {q θ : ℝ} {L : Bool → ℕ → ℝ} (hq : 1 < q) (h1 : 1 ≤ θ) (h2 : θ * (q + 2) < 2 * q * (q + 1)) (size : ∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) (b b' : Bool) {x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) (hne : (b, x) ≠ (b', y)) :
    fanAboveInsideRestWorth q θ < 2 ∧ ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ N c ∧ I.vartheta = θ ∧ (∀ i ≤ N, rungsRung c I.lo i = q ^ i) ∧ (∀ a, ∀ j < N, rungsSide c I.lo a j = L a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (fanAboveInsideRestWorth q θ)) J ∧ ratio (fanAboveLastRule (fanAboveInsideRestWorth q θ)) J ≤ fanAboveInsideRestWorth q θ :=
  ⟨fanAboveInsideRest_worth_lt hq (by linarith) h2, fanAboveInsideRest_shapes (r := fun i => q ^ i) (fanAboveInsideRest_worth hq (by linarith) h2) h1 (by simp) (fun _ => le_rfl) size b b' hx hy hne⟩

/-- **All `q ≥ 49/20`, `2 < ϑ ≤ 15/4`, one constant**: rungs `q ^ i`, side links of gap `j` anything in `(0, q ^ j]`, any two nodes, any length: ratio at most `min(ϑ, 2) - 1/100`. -/
theorem fanAboveInsideRest_two_ratio {N : ℕ} {q θ : ℝ} {L : Bool → ℕ → ℝ} (hq : 49 / 20 ≤ q) (h1 : 2 < θ) (h2 : θ ≤ 15 / 4) (size : ∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) (b b' : Bool) {x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ N c ∧ I.vartheta = θ ∧ (∀ i ≤ N, rungsRung c I.lo i = q ^ i) ∧ (∀ a, ∀ j < N, rungsSide c I.lo a j = L a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ min θ 2 - 1 / 100 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 100 = 199 / 100 by norm_num]
  exact fanAboveInsideRest_shapes (r := fun i => q ^ i) (fanAboveInsideRest_uniform hq (by linarith) h2) (by linarith) (by simp) (fun _ => le_rfl) size b b' hx hy hne

end Instances

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInsideRest
