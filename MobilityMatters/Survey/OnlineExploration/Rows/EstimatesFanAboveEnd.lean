module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAbove
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links `2 ^ j`, `s` near the heavy end, `2 < ϑ ≤ 4`

Hub task #7807 (continues `EstimatesFanAbove`, #7800), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is proved in one direction only**: `q = 2`, `s` in any column, also the last one, and `t` at the light end (at least `12` columns before column `n`).  With `t` in the last columns it is open, for every `s`.
**Items (2) and (3) are not treated.**

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.

1. **The plan** (`fanAboveEnd_plan`): the longer side link of gap `j` is at most `2 ^ j`, both together are at least `2 ^ j`, and rung `j + 1` is at least `2 ^ (j + 1)`.  If `t` lies in the columns up to `h` and `2 ^ (K - 1) ≥ 2000 (2 ^ h + rung 0)`, one plan has ratio at most `99/50` for all `θ ≤ 4` and every `s` behind column `h`.
   There is no upper bound on the rungs `1, …, K`, and nothing is asked of the shorter links or of the changes of the short side.
2. **Links `2 ^ j`** (`fanAboveEnd_ratio`): the same as a statement about instances with one rule, `fanAboveEndRule`, for every `s`; if `s` also lies in the columns up to `h`, the plan is `fanAbove_plan`.
3. **Rungs `2 ^ i`, `2 < ϑ ≤ 4`** (`fanAboveEnd_two`): ratio at most `min(ϑ, 2) - 1/50`, for every length.

## Proof

*The walk* (`fanAboveEndCost`, `fanAboveEnd_walk`).  The robot goes from the start column to the light end.  At a column it knows the next link `a` on its side, the rung `R`, and the lower end `s` of the next link `b` on the other side.
If `R ≤ a + s` it crosses, sees `b`, and takes the cheaper of `b` and `R + a`.  Otherwise it takes `a` and leaves the other node of the column out.  When it later stands at the next node of the other side, it fetches the skipped node: by `b` there and back, or once around the gap (rung, `a`, `R`, `b`), whichever is cheaper.
Without the way around the gap the ratio of this rule would tend to `2` (by hand): links near `0` and `4`, rung `2` (in units of the gap) in every column, where a tour takes the rung twice.

*The outer part* (`fanAboveEnd_whole`).  If `s` is not in the last column, the robot first goes out to the heavy end and sees all rungs there, as in `EstimatesFanAbove`.  If a rung there is cheap it comes home over the last such rung on the other side; otherwise it comes back the same way, and the other side out and back is put into the walk when the robot reaches it.

*Against a tour* (`FanAboveEndPot`, `fanAboveEnd_level`).  Between `s` and `t` a tour passes a gap an odd number of times in total.  By induction from the light end, what the robot still pays is at most `49/25` of what the tour still pays, plus a multiple of the size of the gap above.
The multiple depends on the side that the tour passes an odd number of times, and on whether the two sides are both used and joined above: `0` or `161/20` on the robot's side, `37/10` or `61/10` on the other (in units of half the gap above).
One more case carries the way around the gap: if the skipped link above is dear by `d`, the robot saves `d - R` at a cheap rung, and otherwise the tour pays enough at the next column.
The gaps halve in size from column to column, and this pays for the multiples.  `fanAboveEnd_start` joins this to the outer part, where a tour has paid a reserve.

*Plans* (`FanAboveEndPlan`).  A plan with a price that depends on the weights; `EstimatesGrowth` and `EstimatesOneSidedNest` have a similar notion, but importing them would give an import closure of `72` files or more.

## By computation (no theorem rests on this)

* A game search (`ϑ = 3.75`, one to three gaps, every change of the short side, shorter links `0.001`, `0.5`, `1` times the longer ones, rungs `2 ^ i`, each weight at one end of its interval, all pairs of columns for `s` and `t`): worst value `1.57`; for `t` in the last column and `s` in column `0` also with the third weight `√ϑ` in every interval.  So there is no sign of a family that forces `2`.  These values are not upper bounds.
* **`t` in the last column, `s` at the light end: four more rules fail** in a random search on four or five gaps: (a) the walk above, run outwards, with the best of the natural ends in the last column by a rough estimate: at least `3.2` for `27` choices of the threshold; (b) the same with the end chosen by the worst ratio against the true optimum: at least `2.9`; (c) in every column the choice with the smaller worst ratio for one step: at least `4.8`; (d) as (b), but the last gap only on the side that is not the side of `t`: at least `4.5`.
  The gaps grow in this direction, so the potential above does not carry over: a late mistake is not paid by later columns.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "growing" means `FanAboveGrow` with the sizes `2 ^ j`.

| source | Lean | status |
|---|---|---|
| (none) the bound at a column | `FanAboveEndPot`, `FanAboveEndAt` | DEFINED |
| (none) what a tour can do in one column | `fanAboveEnd_options` | PROVED (hypotheses: about numbers only; the parities, and what is joined) |
| (none) the weights at a column | `FanAboveEndGap` | DEFINED |
| (none) **one column of the walk** | `fanAboveEnd_level_same`, `fanAboveEnd_level_other`, `fanAboveEnd_level` | PROVED (hypotheses: `FanAboveEndGap`, the bounds at the next column, the parities, the choice of the robot) |
| (none) the start after an outer part | `fanAboveEnd_start`, `fanAboveEnd_start_open`, `fanAboveEnd_start_other` | PROVED (hypotheses: the same) |
| (none) plans with a price | `FanAboveEndPlan` | DEFINED |
| (none) weaker, fixed, one after the other, one inside another | `FanAboveEndPlan.mono`, `fanAboveEnd_fixed`, `fanAboveEnd_after`, `fanAboveEnd_insert` | PROVED (hypotheses: walks and plans that fit) |
| (none) a walk put into a list | `fanAboveEndPut`; `fanAboveEnd_put`, `fanAboveEnd_put_prefix` | DEFINED; PROVED |
| (none) the prices of the walk | `fanAboveEndCost`, `fanAboveEndBack`, `fanAboveEndTotal` | DEFINED |
| (none) what is seen; prices of one link | `fanAboveEnd_seen_low`, `fanAboveEnd_seen_high`, `fanAboveEnd_seen_rung`; `fanAboveEnd_down`, `fanAboveEnd_out`, `fanAboveEnd_over` | PROVED |
| (none) the columns up to `i` | `FanAboveEndUpTo` | DEFINED |
| (none) **the walk as an online plan** | `fanAboveEnd_light`, `fanAboveEnd_walk`, `fanAboveEnd_turn`, `fanAboveEnd_whole` | PROVED (hypotheses: ladder, columns `≤ K`, known weights `≥ 0`) |
| (none) passages of a tour; the price of a gap | `FanAboveEndUse`, `FanAboveEndJoined`, `fanAboveEndGapPrice` | DEFINED |
| (none) every tour has them | `fanAboveEnd_use`, `FanAboveEndUse.total` | PROVED (hypotheses: ladder, weights `≥ 0`, `y ≤ h < K`, `x ≤ K`, a tour) |
| (none) the walk against a tour | `fanAboveEnd_gap`, `fanAboveEnd_column`, `fanAboveEnd_pot`, `fanAboveEnd_far`, `fanAboveEnd_compare`, `fanAboveEnd_least` | PROVED (hypotheses: ladder, positive, growing, `θ ≤ 4` where the weights have an upper end, weights in the intervals, a tour) |
| (none) **the plan** | `fanAboveEnd_plan` | PROVED (hypotheses: ladder, positive, growing, one link of the last gap at least `2 ^ (K - 1)`, `θ ≤ 4`, `y ≤ h < x ≤ K`, `2000 (2 ^ h + rung 0) ≤ 2 ^ (K - 1)`) |
| (none) the rule | `fanAboveEndRule` | DEFINED |
| (none) its ratio where a plan exists | `fanAboveEnd_rule` | PROVED (hypothesis: a plan with ratio `99/50`) |
| (none) **links `2 ^ j`, any `s`, `ϑ ≤ 4`** (item (1) in part) | `fanAboveEnd_ratio` | PROVED (hypotheses: `r 0 > 0`, `r (i + 1) ≥ 2 ^ (i + 1)`, shorter links in `(0, 2 ^ j]`, `1 ≤ θ ≤ 4`, `x ≤ n + 1`, `y ≤ h`, `2000 (2 ^ h + r 0) ≤ 2 ^ n`, two different nodes) |
| (none) **`ϑ > 2`** (item (1) in part) | `fanAboveEnd_two` | PROVED (hypotheses: shorter links in `(0, 2 ^ j]`, rungs exactly `2 ^ i`, `2 < θ ≤ 4`, `x ≤ n + 1`, `y + 12 ≤ n`, two different nodes) |
| (none) `t` in one of the last columns (rest of item (1)) | none | NOT STATED: no rule found, and no lower bound |
| (none) links `q ^ min(j, n - j)` for `ϑ > 2` (item (2)); columns without a change, `ϑ ≤ 2` (item (3)) | none | NOT STATED: not treated here |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **`t` near the heavy end** (`n - 11 ≤ y`), for every `s`, unless another file applies.  The search gives values up to `1.57` there, so a rule may exist.
2. Links `q ^ j` with `q ≠ 2` and `s` near the heavy end.  For large `q` the way around a gap can be dear although the inner part is cheap, so the walk has to be changed.  `ϑ > 4`.
3. Rungs `i + 1` below `2 ^ (i + 1)`; a rung `0` that is not light against the last link.
4. **Items (2) and (3)** of the task: links `q ^ min(j, n - j)`.
5. The constants `99/50`, `2000` and `12` are not optimised.
6. Graphs that are not ladders; randomised algorithms; lower bounds; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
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

/-! ## What the robot has paid against a tour, column by column towards the light end -/

section Level

/-- **The bound at a column** whose gap above has the size `2 l`: `C` is what the robot still pays, `Φ` what the tour pays from this column on, `R` the rung of the column, `L` the light part.
The robot stands on the side that the tour passes `p` times in the gap above; it passes the other side `q` times.  `Z` says that both sides are used above and joined there. -/
structure FanAboveEndPot (l C Φ R L : ℝ) (p q : ℕ) (Z : Prop) : Prop where
  same : p % 2 = 1 → C ≤ 49 / 25 * Φ + 161 / 20 * l + L
  same_open : p % 2 = 1 → ¬ Z → C ≤ 49 / 25 * Φ + L
  same_alone : p % 2 = 1 → q = 0 → ∀ d, 2 * l ≤ d → d ≤ 4 * l → C ≤ 49 / 25 * Φ + max 0 (d - R) - 9 / 20 * (d - 2 * l) + L
  other : q % 2 = 1 → C ≤ 49 / 25 * Φ + 61 / 10 * l + L
  other_open : q % 2 = 1 → ¬ Z → C ≤ 49 / 25 * Φ + 37 / 10 * l + L

variable {l a b s R r L Φ X Y : ℝ} {p q n P Q : ℕ} {Z J : Prop}

/-- **What a tour can do in one column and the gap after it**, if it arrives with an odd number of passages on the robot's side.  `X` and `Y` are the later costs of the robot on this side and on the other. -/
theorem fanAboveEnd_options (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R) (hX : FanAboveEndPot l X Φ r L P Q (P ≠ 0 ∧ Q ≠ 0 ∧ J)) (hY : FanAboveEndPot l Y Φ r L Q P (P ≠ 0 ∧ Q ≠ 0 ∧ J))
    (hp : p % 2 = 1) (e1 : (n + p + P) % 2 = 0) (e2 : (n + q + Q) % 2 = 0) (hpq : q % 2 = 0) (h1 : J → n ≠ 0 ∨ Z) (h2 : P = 0 ∨ Q = 0 → J) :
    (a + 2 * b ≤ n * R + P * a + Q * b ∧ X ≤ 49 / 25 * Φ + L ∧ Y ≤ 49 / 25 * Φ + L + 37 / 10 * l) ∨ (Z ∧ a + 2 * b ≤ n * R + P * a + Q * b ∧ X ≤ 49 / 25 * Φ + L + 161 / 20 * l ∧ Y ≤ 49 / 25 * Φ + L + 61 / 10 * l) ∨ (Z ∧ a ≤ n * R + P * a + Q * b ∧ (X ≤ 49 / 25 * Φ + L ∧ ∀ d, 2 * l ≤ d → d ≤ 4 * l → X ≤ 49 / 25 * Φ + L + max 0 (d - r) - 9 / 20 * (d - 2 * l)) ∧ Y ≤ 49 / 25 * Φ + L + 37 / 10 * l) ∨
      (2 * R + a ≤ n * R + P * a + Q * b ∧ (X ≤ 49 / 25 * Φ + L ∧ ∀ d, 2 * l ≤ d → d ≤ 4 * l → X ≤ 49 / 25 * Φ + L + max 0 (d - r) - 9 / 20 * (d - 2 * l)) ∧ Y ≤ 49 / 25 * Φ + L + 37 / 10 * l) ∨ (2 * R + a + 2 * b ≤ n * R + P * a + Q * b ∧ X ≤ 49 / 25 * Φ + L + 161 / 20 * l ∧ Y ≤ 49 / 25 * Φ + L + 61 / 10 * l) ∨
      (R + b ≤ n * R + P * a + Q * b ∧ X ≤ 49 / 25 * Φ + L + 37 / 10 * l ∧ (Y ≤ 49 / 25 * Φ + L ∧ ∀ d, 2 * l ≤ d → d ≤ 4 * l → Y ≤ 49 / 25 * Φ + L + max 0 (d - r) - 9 / 20 * (d - 2 * l))) ∨ (R + b + 2 * a ≤ n * R + P * a + Q * b ∧ X ≤ 49 / 25 * Φ + L + 61 / 10 * l ∧ Y ≤ 49 / 25 * Φ + L + 161 / 20 * l) := by
  have mul : ∀ (i m : ℕ) (x : ℝ), i ≤ m → 0 ≤ x → (i : ℝ) * x ≤ m * x := fun i m x h hx => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hx
  have n0 := mul 0 n R (Nat.zero_le _) hR
  have p0 := mul 0 P a (Nat.zero_le _) ha
  have q0 := mul 0 Q b (Nat.zero_le _) hb
  push_cast at n0 p0 q0
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · -- the tour stays on this side
    have hP : P % 2 = 1 := by omega
    have hQ : Q % 2 = 0 := by omega
    have a1 := mul 1 P a (by omega) ha
    push_cast at a1
    by_cases q1 : Q = 0
    · have nZ : ¬ (P ≠ 0 ∧ Q ≠ 0 ∧ J) := fun h => h.2.1 q1
      have k1 := hX.same_open hP nZ
      have k2 := hY.other_open hP nZ
      have k := And.intro k1 fun d d1 d2 => show X ≤ 49 / 25 * Φ + L + max 0 (d - r) - 9 / 20 * (d - 2 * l) by linarith [hX.same_alone hP q1 d d1 d2]
      by_cases h0 : n = 0
      · exact Or.inr (Or.inr (Or.inl ⟨(h1 (h2 (Or.inr q1))).resolve_left (fun h => h h0), by linarith, k, by linarith⟩))
      · have a2 := mul 2 n R (by omega) hR
        push_cast at a2
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, k, by linarith⟩)))
    · have a3 := mul 2 Q b (by omega) hb
      push_cast at a3
      have k1 := hX.same hP
      have k2 := hY.other hP
      by_cases h0 : n = 0
      · by_cases hJ : J
        · exact Or.inr (Or.inl ⟨(h1 hJ).resolve_left (fun h => h h0), by linarith, by linarith, by linarith⟩)
        · have k3 := hX.same_open hP fun h => hJ h.2.2
          have k4 := hY.other_open hP fun h => hJ h.2.2
          exact Or.inl ⟨by linarith, by linarith, by linarith⟩
      · have a2 := mul 2 n R (by omega) hR
        push_cast at a2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
  · -- the tour changes the side
    have hP : P % 2 = 0 := by omega
    have hQ : Q % 2 = 1 := by omega
    have a1 := mul 1 Q b (by omega) hb
    have a2 := mul 1 n R (by omega) hR
    push_cast at a1 a2
    by_cases p1 : P = 0
    · have nZ : ¬ (P ≠ 0 ∧ Q ≠ 0 ∧ J) := fun h => h.1 p1
      have k1 := hX.other_open hQ nZ
      have k2 := hY.same_open hQ nZ
      have k := And.intro k2 fun d d1 d2 => show Y ≤ 49 / 25 * Φ + L + max 0 (d - r) - 9 / 20 * (d - 2 * l) by linarith [hY.same_alone hQ p1 d d1 d2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, k⟩)))))
    · have a3 := mul 2 P a (by omega) ha
      push_cast at a3
      have k1 := hX.other hQ
      have k2 := hY.same hQ
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)))))

/-- The weights at one column and in the gap of size `2 l` after it: `a` on the robot's side, `b` on the other side with lower end `s`, and the rung `R`. -/
structure FanAboveEndGap (l a b s R : ℝ) : Prop where
  a0 : 0 ≤ a
  a1 : a ≤ 8 * l
  s0 : 0 ≤ s
  s1 : s ≤ 2 * l
  b0 : s ≤ b
  b1 : b ≤ 4 * s
  both : 2 * l ≤ a + s
  rung : 4 * l ≤ R

/-- One column, for a tour that passes the robot's side an odd number of times. -/
theorem fanAboveEnd_level_same (hl : 0 ≤ l) (g : FanAboveEndGap l a b s R) (hX : FanAboveEndPot l X Φ r L P Q (P ≠ 0 ∧ Q ≠ 0 ∧ J)) (hY : FanAboveEndPot l Y Φ r L Q P (P ≠ 0 ∧ Q ≠ 0 ∧ J))
    (hpq : (p + q) % 2 = 1) (e1 : (n + p + P) % 2 = 0) (e2 : (n + q + Q) % 2 = 0) (h1 : J → n ≠ 0 ∨ Z) (h2 : P = 0 ∨ Q = 0 → J) (h3 : Z → q ≠ 0) {C : ℝ}
    (hC : (R ≤ a + s ∧ b ≤ R + a ∧ C = R + b + Y) ∨ (R ≤ a + s ∧ R + a ≤ b ∧ C = 2 * R + a + X) ∨ (a + s ≤ R ∧ C = a + 2 * b - max 0 (b - a - R - r) + X)) :
    p % 2 = 1 → (C ≤ 49 / 25 * (n * R + P * a + Q * b + Φ) + 161 / 20 * (2 * l) + L) ∧ (¬ Z → C ≤ 49 / 25 * (n * R + P * a + Q * b + Φ) + L) ∧ (q = 0 → ∀ d, 2 * (2 * l) ≤ d → d ≤ 4 * (2 * l) → C ≤ 49 / 25 * (n * R + P * a + Q * b + Φ) + max 0 (d - R) - 9 / 20 * (d - 2 * (2 * l)) + L) := by
  obtain ⟨a0, a1, s0, s1, b0, b1, both, rung⟩ := g
  have m0 := le_max_left 0 (b - a - R - r)
  refine fun hp => ⟨?_, fun nZ => ?_, fun q0 d d1 d2 => ?_⟩
  · have O := fanAboveEnd_options (R := R) a0 (s0.trans b0) (by linarith) hX hY hp e1 e2 (by omega) h1 h2
    rcases hC with ⟨c1, c2, rfl⟩ | ⟨c1, c2, rfl⟩ | ⟨c1, rfl⟩ <;> rcases O with ⟨t, x, y⟩ | ⟨-, t, x, y⟩ | ⟨-, t, ⟨x, -⟩, y⟩ | ⟨t, ⟨x, -⟩, y⟩ | ⟨t, x, y⟩ | ⟨t, x, y, y'⟩ | ⟨t, x, y⟩ <;> linarith
  · have O := fanAboveEnd_options (R := R) a0 (s0.trans b0) (by linarith) hX hY hp e1 e2 (by omega) h1 h2
    rcases hC with ⟨c1, c2, rfl⟩ | ⟨c1, c2, rfl⟩ | ⟨c1, rfl⟩ <;> rcases O with ⟨t, x, y⟩ | ⟨z, -⟩ | ⟨z, -⟩ | ⟨t, ⟨x, x'⟩, y⟩ | ⟨t, x, y⟩ | ⟨t, x, y, y'⟩ | ⟨t, x, y⟩
    all_goals first | exact absurd z nZ | linarith | skip
    by_cases hd : 2 * l ≤ b - a - R
    · linarith [x' _ hd (by linarith)]
    · linarith
  · have O := fanAboveEnd_options (R := R) a0 (s0.trans b0) (by linarith) hX hY hp e1 e2 (by omega) h1 h2
    have nZ : ¬ Z := fun h => h3 h q0
    have m1 := le_max_left 0 (d - R)
    have m2 := le_max_right 0 (d - R)
    rcases hC with ⟨c1, c2, rfl⟩ | ⟨c1, c2, rfl⟩ | ⟨c1, rfl⟩ <;> rcases O with ⟨t, x, y⟩ | ⟨z, -⟩ | ⟨z, -⟩ | ⟨t, ⟨x, x'⟩, y⟩ | ⟨t, x, y⟩ | ⟨t, x, y, y'⟩ | ⟨t, x, y⟩
    all_goals first | exact absurd z nZ | linarith | skip
    by_cases hd : 2 * l ≤ b - a - R
    · linarith [x' _ hd (by linarith)]
    · linarith

/-- One column, for a tour that passes the other side an odd number of times. -/
theorem fanAboveEnd_level_other (hl : 0 ≤ l) (g : FanAboveEndGap l a b s R) (hX : FanAboveEndPot l X Φ r L P Q (P ≠ 0 ∧ Q ≠ 0 ∧ J)) (hY : FanAboveEndPot l Y Φ r L Q P (P ≠ 0 ∧ Q ≠ 0 ∧ J))
    (hpq : (p + q) % 2 = 1) (e1 : (n + p + P) % 2 = 0) (e2 : (n + q + Q) % 2 = 0) (h1 : J → n ≠ 0 ∨ Z) (h2 : P = 0 ∨ Q = 0 → J) {C : ℝ}
    (hC : (R ≤ a + s ∧ b ≤ R + a ∧ C = R + b + Y) ∨ (R ≤ a + s ∧ R + a ≤ b ∧ C = 2 * R + a + X) ∨ (a + s ≤ R ∧ C = a + 2 * b - max 0 (b - a - R - r) + X)) :
    q % 2 = 1 → (C ≤ 49 / 25 * (n * R + P * a + Q * b + Φ) + 61 / 10 * (2 * l) + L) ∧ (¬ Z → C ≤ 49 / 25 * (n * R + P * a + Q * b + Φ) + 37 / 10 * (2 * l) + L) := by
  obtain ⟨a0, a1, s0, s1, b0, b1, both, rung⟩ := g
  have m0 := le_max_left 0 (b - a - R - r)
  refine fun hq => ⟨?_, fun nZ => ?_⟩
  · have O := fanAboveEnd_options (a := b) (b := a) (R := R) (s0.trans b0) a0 (by linarith) (J := J) (by simpa only [and_left_comm] using hY) (by simpa only [and_left_comm] using hX) hq e2 e1 (by omega) h1 (fun h => h2 h.symm)
    rcases hC with ⟨c1, c2, rfl⟩ | ⟨c1, c2, rfl⟩ | ⟨c1, rfl⟩ <;> rcases O with ⟨t, x, y⟩ | ⟨-, t, x, y⟩ | ⟨-, t, ⟨x, -⟩, y⟩ | ⟨t, ⟨x, -⟩, y⟩ | ⟨t, x, y⟩ | ⟨t, x, y, y'⟩ | ⟨t, x, y⟩ <;> linarith
  · have O := fanAboveEnd_options (a := b) (b := a) (R := R) (s0.trans b0) a0 (by linarith) (J := J) (by simpa only [and_left_comm] using hY) (by simpa only [and_left_comm] using hX) hq e2 e1 (by omega) h1 (fun h => h2 h.symm)
    rcases hC with ⟨c1, c2, rfl⟩ | ⟨c1, c2, rfl⟩ | ⟨c1, rfl⟩ <;> rcases O with ⟨t, x, y⟩ | ⟨z, -⟩ | ⟨z, -⟩ | ⟨t, ⟨x, -⟩, y⟩ | ⟨t, x, y⟩ | ⟨t, x, y, y'⟩ | ⟨t, x, y⟩
    all_goals first | exact absurd z nZ | linarith | skip
    by_cases hd : 2 * l ≤ b - a - R
    · linarith [y' _ hd (by linarith)]
    · linarith

/-- **One column of the walk**: over the rung if it costs at most `a + s`, otherwise on along the side, and the skipped node later, by its own link there and back or once around the gap. -/
theorem fanAboveEnd_level (hl : 0 ≤ l) (g : FanAboveEndGap l a b s R) (hX : FanAboveEndPot l X Φ r L P Q (P ≠ 0 ∧ Q ≠ 0 ∧ J)) (hY : FanAboveEndPot l Y Φ r L Q P (P ≠ 0 ∧ Q ≠ 0 ∧ J))
    (hpq : (p + q) % 2 = 1) (e1 : (n + p + P) % 2 = 0) (e2 : (n + q + Q) % 2 = 0) (h1 : J → n ≠ 0 ∨ Z) (h2 : P = 0 ∨ Q = 0 → J) (h3 : Z → q ≠ 0) {C : ℝ}
    (hC : (R ≤ a + s ∧ b ≤ R + a ∧ C = R + b + Y) ∨ (R ≤ a + s ∧ R + a ≤ b ∧ C = 2 * R + a + X) ∨ (a + s ≤ R ∧ C = a + 2 * b - max 0 (b - a - R - r) + X)) :
    FanAboveEndPot (2 * l) C (n * R + P * a + Q * b + Φ) R L p q Z :=
  have s := fanAboveEnd_level_same hl g hX hY hpq e1 e2 h1 h2 h3 hC
  have o := fanAboveEnd_level_other hl g hX hY hpq e1 e2 h1 h2 hC
  ⟨fun h => (s h).1, fun h => (s h).2.1, fun h => (s h).2.2, fun h => (o h).1, fun h => (o h).2⟩

/-- **The start column after the outer part**, if the robot comes back on the other side than `s`: it takes the cheaper way on, its own link or the rung and the link of `s`.  A tour with an odd number of passages outside, or with both sides used and joined there, has paid a reserve. -/
theorem fanAboveEnd_start (hl : 0 ≤ l) (g : FanAboveEndGap l a b s R) (hX : FanAboveEndPot l X Φ r L P Q (P ≠ 0 ∧ Q ≠ 0 ∧ J)) (hY : FanAboveEndPot l Y Φ r L Q P (P ≠ 0 ∧ Q ≠ 0 ∧ J))
    (hpq : (p + q) % 2 = 1) (e1 : (n + p + P) % 2 = 0) (e2 : (n + q + Q) % 2 = 0) (h1 : J → n ≠ 0 ∨ Z) (h2 : P = 0 ∨ Q = 0 → J) {C : ℝ}
    (hC : (b ≤ R + a ∧ C = b + Y) ∨ (R + a ≤ b ∧ C = R + a + X)) :
    p % 2 = 1 → C ≤ 49 / 25 * (n * R + P * a + Q * b + Φ) + 104 / 5 * l + L := by
  obtain ⟨a0, a1, s0, s1, b0, b1, both, rung⟩ := g
  intro hp
  have O := fanAboveEnd_options (R := R) a0 (s0.trans b0) (by linarith) hX hY hp e1 e2 (by omega) h1 h2
  rcases hC with ⟨c2, rfl⟩ | ⟨c2, rfl⟩ <;> rcases O with ⟨t, x, y⟩ | ⟨-, t, x, y⟩ | ⟨-, t, ⟨x, -⟩, y⟩ | ⟨t, ⟨x, -⟩, y⟩ | ⟨t, x, y⟩ | ⟨t, x, y, y'⟩ | ⟨t, x, y⟩ <;> linarith

/-- The same without a reserve, if the two sides are not joined outside. -/
theorem fanAboveEnd_start_open (hl : 0 ≤ l) (g : FanAboveEndGap l a b s R) (hX : FanAboveEndPot l X Φ r L P Q (P ≠ 0 ∧ Q ≠ 0 ∧ J)) (hY : FanAboveEndPot l Y Φ r L Q P (P ≠ 0 ∧ Q ≠ 0 ∧ J))
    (hpq : (p + q) % 2 = 1) (e1 : (n + p + P) % 2 = 0) (e2 : (n + q + Q) % 2 = 0) (h1 : J → n ≠ 0 ∨ Z) (h2 : P = 0 ∨ Q = 0 → J) {C : ℝ}
    (hC : (b ≤ R + a ∧ C = b + Y) ∨ (R + a ≤ b ∧ C = R + a + X)) :
    p % 2 = 1 → ¬ Z → C ≤ 49 / 25 * (n * R + P * a + Q * b + Φ) + L := by
  obtain ⟨a0, a1, s0, s1, b0, b1, both, rung⟩ := g
  intro hp nZ
  have O := fanAboveEnd_options (R := R) a0 (s0.trans b0) (by linarith) hX hY hp e1 e2 (by omega) h1 h2
  rcases hC with ⟨c2, rfl⟩ | ⟨c2, rfl⟩ <;> rcases O with ⟨t, x, y⟩ | ⟨z, -⟩ | ⟨z, -⟩ | ⟨t, ⟨x, -⟩, y⟩ | ⟨t, x, y⟩ | ⟨t, x, y, y'⟩ | ⟨t, x, y⟩
  all_goals first | exact absurd z nZ | linarith

/-- The same for a tour with an odd number of passages on the other side. -/
theorem fanAboveEnd_start_other (hl : 0 ≤ l) (g : FanAboveEndGap l a b s R) (hX : FanAboveEndPot l X Φ r L P Q (P ≠ 0 ∧ Q ≠ 0 ∧ J)) (hY : FanAboveEndPot l Y Φ r L Q P (P ≠ 0 ∧ Q ≠ 0 ∧ J))
    (hpq : (p + q) % 2 = 1) (e1 : (n + p + P) % 2 = 0) (e2 : (n + q + Q) % 2 = 0) (h1 : J → n ≠ 0 ∨ Z) (h2 : P = 0 ∨ Q = 0 → J) {C : ℝ}
    (hC : (b ≤ R + a ∧ C = b + Y) ∨ (R + a ≤ b ∧ C = R + a + X)) :
    q % 2 = 1 → C ≤ 49 / 25 * (n * R + P * a + Q * b + Φ) + 48 / 5 * l + L := by
  obtain ⟨a0, a1, s0, s1, b0, b1, both, rung⟩ := g
  intro hq
  have O := fanAboveEnd_options (a := b) (b := a) (R := R) (s0.trans b0) a0 (by linarith) (J := J) (by simpa only [and_left_comm] using hY) (by simpa only [and_left_comm] using hX) hq e2 e1 (by omega) h1 (fun h => h2 h.symm)
  rcases hC with ⟨c2, rfl⟩ | ⟨c2, rfl⟩ <;> rcases O with ⟨t, x, y⟩ | ⟨-, t, x, y⟩ | ⟨-, t, ⟨x, -⟩, y⟩ | ⟨t, ⟨x, -⟩, y⟩ | ⟨t, x, y⟩ | ⟨t, x, y, y'⟩ | ⟨t, x, y⟩ <;> linarith

end Level

/-! ## Online plans with a price -/

section Plans

variable {V : Type} {G : SimpleGraph V} {B : Finset V}

/-- **An online plan with a price**: walks from `p` to `q` through all nodes of `U`, of price at most `C w` for the weights with the property `Kn` (what the robot knows). -/
def FanAboveEndPlan (G : SimpleGraph V) (B : Finset V) (Kn : (Sym2 V → ℝ) → Prop) (p q : V) (U : V → Prop) (C : (Sym2 V → ℝ) → ℝ) : Prop :=
  ∃ W, ModesOnline W ∧ ∀ w, LooksWay G B p q (W w) ∧ (∀ v, U v → v ∈ W w) ∧ (Kn w → walkWeight w (W w) ≤ C w)

variable {Kn Kn' : (Sym2 V → ℝ) → Prop} {p q r z : V} {U U₁ U₂ : V → Prop} {C C₁ C₂ : (Sym2 V → ℝ) → ℝ}

/-- Know more, visit less, pay more. -/
theorem FanAboveEndPlan.mono (h : FanAboveEndPlan G B Kn p q U C) (hK : ∀ w, Kn' w → Kn w) (hU : ∀ v, U₁ v → U v) (hC : ∀ w, Kn' w → C w ≤ C₁ w) : FanAboveEndPlan G B Kn' p q U₁ C₁ := by
  obtain ⟨W, h1, h2⟩ := h
  exact ⟨W, h1, fun w => ⟨(h2 w).1, fun v hv => (h2 w).2.1 v (hU v hv), fun hw => ((h2 w).2.2 (hK w hw)).trans (hC w hw)⟩⟩

/-- One fixed walk. -/
theorem fanAboveEnd_fixed {L : List V} (hL : LooksWay G B p q L) (hU : ∀ v, U v → v ∈ L) (hC : ∀ w, Kn w → walkWeight w L ≤ C w) : FanAboveEndPlan G B Kn p q U C :=
  ⟨fun _ => L, fun _ _ => Or.inl rfl, fun w => ⟨hL, hU, hC w⟩⟩

/-- **A fixed walk, then a plan** that may depend on all weights seen on the walk. -/
theorem fanAboveEnd_after {L : List V} (hL : LooksWay G B p q L) (h : ∀ ν : Sym2 V → ℝ, FanAboveEndPlan G B (fun w => Kn w ∧ ∀ e, (∃ x ∈ L, x ∈ e) → w e = ν e) q r U₁ fun w => C w - walkWeight w L) (hU : ∀ v, U v → v ∈ L ∨ U₁ v) :
    FanAboveEndPlan G B Kn p r U C := by
  classical
  choose T t1 t2 using h
  obtain ⟨N, hN⟩ : ∃ N : (Sym2 V → ℝ) → Sym2 V → ℝ, ∀ w, N w = fun e => if ∃ x ∈ L, x ∈ e then w e else 0 := ⟨_, fun _ => rfl⟩
  have pre : ∀ w, L <+: L.dropLast ++ T (N w) w := fun w => by
    obtain ⟨A, T', h1, -, h3⟩ := looks_glue hL.last (t2 (N w) w).1.head
    rw [h3]; nth_rw 1 [h1]; exact ⟨T', by simp⟩
  refine ⟨fun w => L.dropLast ++ T (N w) w, fun w w' => ?_, fun w => ⟨hL.glue (t2 _ w).1, fun v hv => (looks_glue_mem hL.last (t2 _ w).1.head v).2 ((hU v hv).imp id ((t2 _ w).2.1 v)), fun hw => ?_⟩⟩
  · by_cases all : ∀ e, (∃ x ∈ L, x ∈ e) → w e = w' e
    · have same : N w = N w' := by
        rw [hN, hN]; funext e
        split_ifs with he
        · exact all e he
        · rfl
      rcases t1 (N w) w w' with e | ⟨a, E, a1, a2, ⟨x, hx, hxE⟩, a4⟩
      · left; simp only [← same, e]
      · right
        refine ⟨L.dropLast ++ a, E, (List.prefix_append_right_inj _).2 a1, ?_, ⟨x, List.mem_append_right _ hx, hxE⟩, a4⟩
        simp only [← same]; exact (List.prefix_append_right_inj _).2 a2
    · push Not at all
      obtain ⟨E, h2, h3⟩ := all
      exact Or.inr ⟨L, E, pre w, pre w', h2, h3⟩
  · rw [looks_glue_weight w hL.last (t2 _ w).1.head]
    linarith [(t2 (N w) w).2.2 ⟨hw, fun e he => by rw [hN]; exact (ite_eq_left he).symm⟩]

/-- The list `l` with the closed walk `T` put in at the first visit of `z`. -/
def fanAboveEndPut [DecidableEq V] (z : V) (T : List V) : List V → List V
  | [] => []
  | x :: l => if x = z then T.dropLast ++ x :: l else x :: fanAboveEndPut z T l

/-- Up to the first visit nothing changes. -/
theorem fanAboveEnd_put [DecidableEq V] {T : List V} : ∀ {A : List V} (X : List V), z ∉ A → fanAboveEndPut z T (A ++ z :: X) = A ++ (T.dropLast ++ z :: X)
  | [], X, _ => by simp [fanAboveEndPut]
  | x :: A, X, hA => by
    rw [List.mem_cons, not_or] at hA
    simp only [List.cons_append, fanAboveEndPut, ite_eq_right (Ne.symm hA.1), fanAboveEnd_put X hA.2]

/-- A prefix without `z` stays a prefix. -/
theorem fanAboveEnd_put_prefix [DecidableEq V] {T : List V} : ∀ {a l : List V}, a <+: l → z ∉ a → a <+: fanAboveEndPut z T l
  | [], _, _, _ => List.nil_prefix
  | x :: a, l, ha, hz => by
    obtain ⟨X, rfl⟩ := ha
    rw [List.mem_cons, not_or] at hz
    simp only [List.cons_append, fanAboveEndPut, ite_eq_right (Ne.symm hz.1)]
    exact (List.prefix_cons_inj x).2 (fanAboveEnd_put_prefix (List.prefix_append a X) hz.2)

/-- **A closed plan inside another plan**, at the first visit of the node `z`: the prices add up, and the plan stays online. -/
theorem fanAboveEnd_insert (P : FanAboveEndPlan G B Kn p q U₁ C₁) (Q : FanAboveEndPlan G B Kn z z U₂ C₂) (hz : U₁ z) (hU : ∀ v, U v → U₁ v ∨ U₂ v) (hC : ∀ w, Kn w → C₁ w + C₂ w ≤ C w) : FanAboveEndPlan G B Kn p q U C := by
  classical
  obtain ⟨W, w1, w2⟩ := P
  obtain ⟨T, t1, t2⟩ := Q
  have cut : ∀ {a : List V}, z ∈ a → ∃ A X, a = A ++ z :: X ∧ z ∉ A := fun ha => List.eq_append_cons_of_mem ha
  have put : ∀ {A : List V} (w) (X : List V), z ∉ A → fanAboveEndPut z (T w) (A ++ z :: X) = A ++ (T w ++ X) := fun {A} w X hA => by
    obtain ⟨D, hD⟩ := List.getLast?_eq_some_iff.1 (t2 w).1.last
    rw [fanAboveEnd_put X hA, hD]; simp
  refine ⟨fun w => fanAboveEndPut z (T w) (W w), fun w w' => ?_, fun w => ?_⟩
  · by_cases ex : ∃ a E, a <+: W w ∧ a <+: W w' ∧ z ∉ a ∧ (∃ x ∈ a, x ∈ E) ∧ w E ≠ w' E
    · obtain ⟨a, E, a1, a2, a3, a4, a5⟩ := ex
      exact Or.inr ⟨a, E, fanAboveEnd_put_prefix a1 a3, fanAboveEnd_put_prefix a2 a3, a4, a5⟩
    -- both walks agree up to the first visit of `z`
    obtain ⟨A, X, X', hA, f1, f2, tail⟩ : ∃ A X X', z ∉ A ∧ W w = A ++ z :: X ∧ W w' = A ++ z :: X' ∧ (X = X' ∨ ∃ Y E, Y <+: X ∧ Y <+: X' ∧ (∃ x ∈ A ++ z :: Y, x ∈ E) ∧ w E ≠ w' E) := by
      rcases w1 w w' with e | ⟨a, E, a1, a2, a3, a4⟩
      · obtain ⟨A, X, hX, hA⟩ := cut ((w2 w).2.1 z hz)
        exact ⟨A, X, X, hA, hX, e ▸ hX, Or.inl rfl⟩
      · have ha : z ∈ a := by
          by_contra hn
          exact ex ⟨a, E, a1, a2, hn, a3, a4⟩
        obtain ⟨A, Y, rfl, hA⟩ := cut ha
        obtain ⟨r, a1⟩ := a1
        obtain ⟨r', a2⟩ := a2
        exact ⟨A, Y ++ r, Y ++ r', hA, by rw [← a1]; simp, by rw [← a2]; simp, Or.inr ⟨Y, E, List.prefix_append _ _, List.prefix_append _ _, a3, a4⟩⟩
    beta_reduce
    rw [f1, f2, put w X hA, put w' X' hA]
    rcases t1 w w' with e | ⟨a, E, a1, a2, ⟨x, hx, hxE⟩, a4⟩
    · rw [← e]
      rcases tail with rfl | ⟨Y, E, y1, y2, ⟨x, hx, hxE⟩, y4⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨A ++ (T w ++ Y), E, (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 y1), (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 y2), ⟨x, ?_, hxE⟩, y4⟩
        have ht : z ∈ T w := List.mem_of_getLast? (t2 w).1.last
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with hx | rfl | hx
        exacts [Or.inl hx, Or.inr (Or.inl ht), Or.inr (Or.inr hx)]
    · exact Or.inr ⟨A ++ a, E, (List.prefix_append_right_inj _).2 (a1.trans (List.prefix_append _ _)), (List.prefix_append_right_inj _).2 (a2.trans (List.prefix_append _ _)), ⟨x, List.mem_append_right _ hx, hxE⟩, a4⟩
  · obtain ⟨A, X, e, hA⟩ := cut ((w2 w).2.1 z hz)
    have hW := (w2 w).1
    have hWc := (w2 w).2.2
    have hWU := (w2 w).2.1
    rw [e] at hW hWc hWU
    have c := (modes_chain_mid A X z).1 hW.chain
    have l1 : LooksWay G B p z (A ++ [z]) := ⟨by rw [← hW.head]; exact modes_head_mid A [] X z, by simp, c.1, fun v hv => hW.sub v (by simp only [List.mem_append, List.mem_cons] at hv ⊢; tauto)⟩
    have l2 : LooksWay G B z q (z :: X) := ⟨rfl, by rw [← hW.last, modes_last_mid], c.2, fun v hv => hW.sub v (List.mem_append_right _ hv)⟩
    have l3 := (t2 w).1.glue l2
    have e' : fanAboveEndPut z (T w) (W w) = (A ++ [z]).dropLast ++ ((T w).dropLast ++ z :: X) := by rw [e, fanAboveEnd_put X hA]; simp
    beta_reduce
    rw [e']
    refine ⟨l1.glue l3, fun v hv => ?_, fun hw => ?_⟩
    · rw [looks_glue_mem l1.last l3.head, looks_glue_mem (t2 w).1.last l2.head]
      rcases hU v hv with hv | hv
      · have := hWU v hv
        simp only [List.mem_append, List.mem_cons] at this ⊢; tauto
      · exact Or.inr (Or.inl ((t2 w).2.1 v hv))
    · rw [looks_glue_weight w l1.last l3.head, looks_glue_weight w (t2 w).1.last l2.head]
      have := hWc hw
      rw [modes_append_weight] at this
      linarith [(t2 w).2.2 hw, hC w hw]

end Plans

/-! ## The walk of the robot -/

section Walk

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {h y : ℕ} {b' : Bool} {Kn : (Sym2 V → ℝ) → Prop}

open Classical in
/-- **What the robot pays from column `h + k` on**, if it stands on the side `e` and has done everything behind it, up to the skipped nodes.
At a column with the links `a` (its side), `b` (the other side) and the rung `R`: if `R` is at most `a` and the lower end of `b`, it crosses and takes the cheaper way to the next column; otherwise it goes on, and fetches the skipped node later by the link `b` there and back, or once around the gap. -/
noncomputable def fanAboveEndCost (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (h : ℕ) (w : Sym2 V → ℝ) : ℕ → Bool → ℝ
  | 0, _ => 4 * ∑ j ∈ Finset.Ico 0 h, rungsBoth c w j + 2 * rungsRung c w 0
  | k + 1, e =>
    if rungsRung c w (h + k + 1) ≤ rungsSide c w e (h + k) + rungsSide c lo (!e) (h + k) then
      if rungsSide c w (!e) (h + k) ≤ rungsRung c w (h + k + 1) + rungsSide c w e (h + k) then rungsRung c w (h + k + 1) + rungsSide c w (!e) (h + k) + fanAboveEndCost c lo h w k (!e)
      else 2 * rungsRung c w (h + k + 1) + rungsSide c w e (h + k) + fanAboveEndCost c lo h w k e
    else rungsSide c w e (h + k) + 2 * rungsSide c w (!e) (h + k) - max 0 (rungsSide c w (!e) (h + k) - rungsSide c w e (h + k) - rungsRung c w (h + k + 1) - rungsRung c w (h + k)) + fanAboveEndCost c lo h w k e

open Classical in
/-- What the robot pays from the start column on, if it comes back from the outer part on the side `!e`. -/
noncomputable def fanAboveEndBack (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (h : ℕ) (w : Sym2 V → ℝ) (k : ℕ) (e : Bool) : ℝ :=
  if rungsSide c w (!e) (h + k) ≤ rungsRung c w (h + k + 1) + rungsSide c w e (h + k) then rungsSide c w (!e) (h + k) + fanAboveEndCost c lo h w k (!e)
  else rungsRung c w (h + k + 1) + rungsSide c w e (h + k) + fanAboveEndCost c lo h w k e

/-- The nodes of a set of columns: all columns up to `i`. -/
def FanAboveEndUpTo (c : Bool → ℕ → V) (i : ℕ) (v : V) : Prop := ∃ a, ∃ j ≤ i, v = c a j

/-- A side link is seen from its end nearer to the light end. -/
theorem fanAboveEnd_seen_low {L : List V} {w ν : Sym2 V → ℝ} (hw : ∀ e, (∃ x ∈ L, x ∈ e) → w e = ν e) {a : Bool} {j : ℕ} (hj : c a j ∈ L) : rungsSide c w a j = rungsSide c ν a j := hw _ ⟨_, hj, by simp⟩

/-- A side link is seen from its other end. -/
theorem fanAboveEnd_seen_high {L : List V} {w ν : Sym2 V → ℝ} (hw : ∀ e, (∃ x ∈ L, x ∈ e) → w e = ν e) {a : Bool} {j : ℕ} (hj : c a (j + 1) ∈ L) : rungsSide c w a j = rungsSide c ν a j := hw _ ⟨_, hj, by simp⟩

/-- A rung is seen from both ends. -/
theorem fanAboveEnd_seen_rung {L : List V} {w ν : Sym2 V → ℝ} (hw : ∀ e, (∃ x ∈ L, x ∈ e) → w e = ν e) {a : Bool} {j : ℕ} (hj : c a j ∈ L) : rungsRung c w j = rungsRung c ν j := hw _ ⟨_, hj, by cases a <;> simp⟩

/-- The price of a side link, walked towards the light end. -/
theorem fanAboveEnd_down (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : walkWeight w [c a (j + 1), c a j] = rungsSide c w a j := by
  rw [rungs_pair_weight, Sym2.eq_swap]; rfl

/-- The price of a side link, walked away from the light end. -/
theorem fanAboveEnd_out (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : walkWeight w [c a j, c a (j + 1)] = rungsSide c w a j := rungs_pair_weight w _ _

/-- The price of a rung. -/
theorem fanAboveEnd_over (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : walkWeight w [c a j, c (!a) j] = rungsRung c w j := by
  rw [rungs_pair_weight]; exact rungs_rung w a j

/-- **The light part**: from column `h` around all columns up to `h` and to the exit in column `y`. -/
theorem fanAboveEnd_light (H : RungsLadder G B K c) (hh : h ≤ K) (hy : y ≤ h) (h0 : ∀ w, Kn w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (e : Bool) :
    FanAboveEndPlan G B Kn (c e h) (c b' y) (FanAboveEndUpTo c h) fun w => 4 * ∑ j ∈ Finset.Ico 0 h, rungsBoth c w j + 2 * rungsRung c w 0 := by
  obtain ⟨l1, a1, a2, a3⟩ := fanAbove_up H e (Nat.zero_le h) hh
  obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H (!e) (Nat.zero_le h) hh
  obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue (ladders_reverse a1) (rungs_pair (H.rung e (Nat.zero_le K)))
  obtain ⟨M2, n1, n2, n3⟩ := longRungs_glue m1 b1
  obtain ⟨M3, p1, p2, p3⟩ := longRungs_glue n1 (ladders_reverse b1)
  obtain ⟨l7, g1, g2, -⟩ := fanAbove_up H b' (Nat.zero_le y) (hy.trans hh)
  -- from column `0` to the exit
  obtain ⟨l6, f1, f2⟩ : ∃ l, LooksWay G B (c (!e) 0) (c b' y) l ∧ ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w l ≤ walkWeight w l7 + rungsRung c w 0 := by
    by_cases hb : b' = !e
    · subst hb
      exact ⟨l7, g1, fun w hw => by linarith [show 0 ≤ rungsRung c w 0 from hw _ _ (H.rung false (Nat.zero_le K))]⟩
    · obtain rfl : b' = e := by revert hb; cases e <;> cases b' <;> simp
      obtain ⟨M, k1, k2, -⟩ := longRungs_glue (rungs_pair (looks_symm (H.rung b' (Nat.zero_le K)))) g1
      refine ⟨M, k1, fun w _ => ?_⟩
      have : w s(c (!b') 0, c b' 0) = rungsRung c w 0 := by rw [Sym2.eq_swap]; exact rungs_rung w b' 0
      rw [k2, rungs_pair_weight, this]
      linarith
  obtain ⟨T, t1, t2, t3⟩ := longRungs_glue p1 f1
  refine fanAboveEnd_fixed t1 (fun v hv => ?_) fun w hw => ?_
  · obtain ⟨a, j, hj, rfl⟩ := hv
    refine (t3 _).2 (Or.inl ?_)
    by_cases ha : a = e
    · subst ha
      exact (p3 _).2 (Or.inl ((n3 _).2 (Or.inl ((m3 _).2 (Or.inl (List.mem_reverse.2 (a3 j (Nat.zero_le _) hj)))))))
    · obtain rfl : a = !e := by revert ha; cases a <;> cases e <;> simp
      exact (p3 _).2 (Or.inr (List.mem_reverse.2 (b3 j (Nat.zero_le _) hj)))
  · have nn := h0 w hw
    have side : ∀ a, ∀ z ≤ h, ∑ j ∈ Finset.Ico 0 z, rungsSide c w a j ≤ ∑ j ∈ Finset.Ico 0 h, rungsBoth c w j := fun a z hz => by
      have p : ∀ a, ∀ j < K, 0 ≤ rungsSide c w a j := fun a j hj => nn _ _ (H.side a hj)
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hz) fun j hj _ => p a j (by have := (Finset.mem_Ico.1 hj).2; omega)).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [rungs_both w a j]
      linarith [p (!a) j (by have := (Finset.mem_Ico.1 hj).2; omega)]
    rw [t2, p2, n2, m2, looks_reverse, looks_reverse, a2, b2, fanAboveEnd_over]
    have := f2 w nn
    rw [g2] at this
    linarith [side e h le_rfl, side (!e) h le_rfl, side b' y hy]

/-- **The walk towards the light end** as an online plan: from column `h + k` through all columns up to it, at the price `fanAboveEndCost`. -/
theorem fanAboveEnd_walk (H : RungsLadder G B K c) (hy : y ≤ h) : ∀ k, h + k ≤ K → ∀ (e : Bool) (Kn : (Sym2 V → ℝ) → Prop), (∀ w, Kn w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) →
    FanAboveEndPlan G B Kn (c e (h + k)) (c b' y) (FanAboveEndUpTo c (h + k)) fun w => fanAboveEndCost c lo h w k e
  | 0, hk, e, Kn, h0 => fanAboveEnd_light H hk hy h0 e
  | k + 1, hk, e, Kn, h0 => by
    have hm : h + k < K := by omega
    have ih := fanAboveEnd_walk H hy k hm.le
    have split : ∀ v, FanAboveEndUpTo c (h + (k + 1)) v → v = c e (h + k + 1) ∨ v = c (!e) (h + k + 1) ∨ FanAboveEndUpTo c (h + k) v := fun v ⟨a, j, hj, hv⟩ => by
      by_cases h1 : j ≤ h + k
      · exact Or.inr (Or.inr ⟨a, j, h1, hv⟩)
      · obtain rfl : j = h + k + 1 := by omega
        cases a <;> cases e <;> simp_all
    have sA := H.side e hm
    have sB := H.side (!e) hm
    have rT := H.rung e (show h + k + 1 ≤ K from hm)
    have rL := H.rung e hm.le
    refine fanAboveEnd_after (opposite_stay H e (h + k + 1) hm) (fun ν => ?_) fun v hv => Or.inr hv
    by_cases hX : rungsRung c ν (h + k + 1) ≤ rungsSide c ν e (h + k) + rungsSide c lo (!e) (h + k)
    · refine fanAboveEnd_after (U₁ := FanAboveEndUpTo c (h + k)) (rungs_pair rT) (fun ν' => ?_) fun v hv => by
        rcases split v hv with rfl | rfl | hv
        exacts [Or.inl (by simp), Or.inl (by simp), Or.inr hv]
      by_cases hb : rungsSide c ν' (!e) (h + k) ≤ rungsRung c ν' (h + k + 1) + rungsSide c ν' e (h + k)
      · refine fanAboveEnd_after (rungs_pair (looks_symm sB)) (fun _ => (ih (!e) _ fun w hw => h0 w hw.1.1.1).mono (fun _ hw => hw) (fun _ hv => hv) fun w hw => ?_) fun v hv => Or.inr hv
        obtain ⟨⟨⟨-, k1⟩, k2⟩, -⟩ := hw
        have x1 : rungsRung c w (h + k + 1) ≤ rungsSide c w e (h + k) + rungsSide c lo (!e) (h + k) := by
          rwa [fanAboveEnd_seen_rung k1 (a := e) (by simp), fanAboveEnd_seen_high k1 (by simp)]
        have x2 : rungsSide c w (!e) (h + k) ≤ rungsRung c w (h + k + 1) + rungsSide c w e (h + k) := by
          rwa [fanAboveEnd_seen_rung k2 (a := e) (by simp), fanAboveEnd_seen_high k2 (a := e) (by simp), fanAboveEnd_seen_high k2 (a := !e) (by simp)]
        rw [fanAboveEndCost, ite_eq_left x1, ite_eq_left x2, fanAboveEnd_over, fanAboveEnd_down]
        simp only [walkWeight]
        linarith
      · refine fanAboveEnd_after (rungs_pair (looks_symm rT)) (fun _ => fanAboveEnd_after (rungs_pair (looks_symm sA)) (fun _ => (ih e _ fun w hw => h0 w hw.1.1.1.1).mono (fun _ hw => hw) (fun _ hv => hv) fun w hw => ?_) fun v hv => Or.inr hv) fun v hv => Or.inr hv
        obtain ⟨⟨⟨⟨-, k1⟩, k2⟩, -⟩, -⟩ := hw
        have x1 : rungsRung c w (h + k + 1) ≤ rungsSide c w e (h + k) + rungsSide c lo (!e) (h + k) := by
          rwa [fanAboveEnd_seen_rung k1 (a := e) (by simp), fanAboveEnd_seen_high k1 (by simp)]
        have x2 : ¬ rungsSide c w (!e) (h + k) ≤ rungsRung c w (h + k + 1) + rungsSide c w e (h + k) := by
          rwa [fanAboveEnd_seen_rung k2 (a := e) (by simp), fanAboveEnd_seen_high k2 (a := e) (by simp), fanAboveEnd_seen_high k2 (a := !e) (by simp)]
        have x3 : walkWeight w [c (!e) (h + k + 1), c e (h + k + 1)] = rungsRung c w (h + k + 1) := by
          have := fanAboveEnd_over (c := c) w (!e) (h + k + 1)
          rwa [Bool.not_not] at this
        rw [fanAboveEndCost, ite_eq_left x1, ite_eq_right x2, fanAboveEnd_over, fanAboveEnd_down, x3]
        simp only [walkWeight]
        linarith
    · refine fanAboveEnd_after (U₁ := fun v => v = c (!e) (h + k + 1) ∨ FanAboveEndUpTo c (h + k) v) (rungs_pair (looks_symm sA)) (fun ν₁ => ?_) fun v hv => by
        rcases split v hv with rfl | hv
        exacts [Or.inl (by simp), Or.inr hv]
      refine fanAboveEnd_insert (z := c (!e) (h + k)) (U₂ := fun v => v = c (!e) (h + k + 1)) (C₂ := fun w => 2 * rungsSide c w (!e) (h + k) - max 0 (rungsSide c w (!e) (h + k) - rungsSide c w e (h + k) - rungsRung c w (h + k + 1) - rungsRung c w (h + k)))
        (ih e _ fun w hw => h0 w hw.1.1) ?_ ⟨!e, h + k, le_rfl, rfl⟩ (fun v hv => hv.symm) fun w hw => ?_
      · refine fanAboveEnd_after (U₁ := fun v => v = c (!e) (h + k + 1)) (opposite_stay H (!e) (h + k) hm.le) (fun ν' => ?_) fun v hv => Or.inr hv
        by_cases hb : rungsSide c ν' (!e) (h + k) ≤ rungsSide c ν₁ e (h + k) + rungsRung c ν (h + k + 1) + rungsRung c ν' (h + k)
        · obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (rungs_pair sB) (rungs_pair (looks_symm sB))
          refine fanAboveEnd_fixed m1 (fun v hv => (m3 v).2 (Or.inl (by simp [hv]))) fun w hw => ?_
          obtain ⟨⟨⟨-, k1⟩, k2⟩, k3⟩ := hw
          rw [← fanAboveEnd_seen_low k3 (by simp), ← fanAboveEnd_seen_rung k3 (a := !e) (by simp), ← fanAboveEnd_seen_rung k1 (a := e) (by simp), ← fanAboveEnd_seen_low k2 (by simp)] at hb
          rw [m2, fanAboveEnd_down, fanAboveEnd_out, max_eq_left (by linarith)]
          simp only [walkWeight]
          linarith
        · have rL' : BranchLink G B (c (!e) (h + k)) (c e (h + k)) := looks_symm rL
          obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue (rungs_pair rL') (rungs_pair sA)
          obtain ⟨M2, n1, n2, n3⟩ := longRungs_glue m1 (rungs_pair rT)
          obtain ⟨M, p1, p2, p3⟩ := longRungs_glue n1 (rungs_pair (looks_symm sB))
          refine fanAboveEnd_fixed p1 (fun v hv => (p3 v).2 (Or.inr (by simp [hv]))) fun w hw => ?_
          obtain ⟨⟨⟨-, k1⟩, k2⟩, k3⟩ := hw
          rw [← fanAboveEnd_seen_low k3 (by simp), ← fanAboveEnd_seen_rung k3 (a := !e) (by simp), ← fanAboveEnd_seen_rung k1 (a := e) (by simp), ← fanAboveEnd_seen_low k2 (by simp)] at hb
          have x3 : walkWeight w [c (!e) (h + k), c e (h + k)] = rungsRung c w (h + k) := by
            have := fanAboveEnd_over (c := c) w (!e) (h + k)
            rwa [Bool.not_not] at this
          rw [p2, n2, m2, x3, fanAboveEnd_down, fanAboveEnd_out, fanAboveEnd_over, max_eq_right (by linarith)]
          simp only [walkWeight]
          linarith
      · obtain ⟨⟨-, k1⟩, -⟩ := hw
        have x1 : ¬ rungsRung c w (h + k + 1) ≤ rungsSide c w e (h + k) + rungsSide c lo (!e) (h + k) := by
          rwa [fanAboveEnd_seen_rung k1 (a := e) (by simp), fanAboveEnd_seen_high k1 (by simp)]
        rw [fanAboveEndCost, ite_eq_right x1, fanAboveEnd_down]
        simp only [walkWeight]
        linarith

/-- The turn after the start column depends only on the rungs after it. -/
theorem fanAboveEnd_turn {x : ℕ} {l : ℕ → ℝ} {w w' : Sym2 V → ℝ} (e : ∀ i, x < i → i ≤ K → rungsRung c w i = rungsRung c w' i) : fanAboveTurn c K x l w = fanAboveTurn c K x l w' := by
  have le : ∀ {w w' : Sym2 V → ℝ}, (∀ i, x < i → i ≤ K → rungsRung c w i = rungsRung c w' i) → fanAboveTurn c K x l w ≤ fanAboveTurn c K x l w' := fun {w w'} e => by
    classical
    by_cases h0 : fanAboveTurn c K x l w = 0
    · rw [h0]; exact Nat.zero_le _
    · have h1 : x < fanAboveTurn c K x l w ∧ rungsRung c w (fanAboveTurn c K x l w) ≤ 5 / 2 * l (fanAboveTurn c K x l w - 1) := Nat.findGreatest_of_ne_zero rfl h0
      have h2 : fanAboveTurn c K x l w ≤ K := Nat.findGreatest_le K
      exact Nat.le_findGreatest h2 ⟨h1.1, by rw [← e _ h1.1 h2]; exact h1.2⟩
  exact le_antisymm (le e) (le fun i i1 i2 => (e i i1 i2).symm)

open Classical in
/-- **What the robot pays with an outer part**: out to the heavy end on the side of `s`, then either back to `s` and later the other side out and back, or over the last cheap rung and home on the other side. -/
noncomputable def fanAboveEndTotal (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K h k : ℕ) (l : ℕ → ℝ) (e : Bool) (w : Sym2 V → ℝ) : ℝ :=
  if fanAboveTurn c K (h + k + 1) l w = 0 then 2 * ∑ j ∈ Finset.Ico (h + k + 1) K, rungsBoth c w j + fanAboveEndCost c lo h w (k + 1) e
  else ∑ j ∈ Finset.Ico (h + k + 1) K, rungsBoth c w j + ∑ j ∈ Finset.Ico (fanAboveTurn c K (h + k + 1) l w) K, rungsBoth c w j + rungsRung c w (fanAboveTurn c K (h + k + 1) l w) + fanAboveEndBack c lo h w k e

/-- **The whole walk** from `s` in column `h + k + 1`, with an outer part, as an online plan through all nodes. -/
theorem fanAboveEnd_whole (H : RungsLadder G B K c) (hy : y ≤ h) {k : ℕ} (hx : h + k + 1 < K) (l : ℕ → ℝ) (e : Bool) (h0 : ∀ w, Kn w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) :
    FanAboveEndPlan G B Kn (c e (h + k + 1)) (c b' y) (FanAboveEndUpTo c K) (fanAboveEndTotal c lo K h k l e) := by
  obtain ⟨L, L1, L2, L3⟩ := fanAbove_up H e hx.le le_rfl
  have both : ∀ (w : Sym2 V → ℝ) i, ∑ j ∈ Finset.Ico i K, rungsBoth c w j = ∑ j ∈ Finset.Ico i K, rungsSide c w e j + ∑ j ∈ Finset.Ico i K, rungsSide c w (!e) j := fun w i => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => rungs_both w e j
  have split : ∀ v, FanAboveEndUpTo c K v → v ∈ L ∨ FanAboveEndUpTo c (h + k) v ∨ ∃ j, h + k + 1 ≤ j ∧ j ≤ K ∧ v = c (!e) j := fun v ⟨a, j, hj, hv⟩ => by
    subst hv
    by_cases h1 : j ≤ h + k
    · exact Or.inr (Or.inl ⟨a, j, h1, rfl⟩)
    · by_cases ha : a = e
      · subst ha; exact Or.inl (L3 j (by omega) hj)
      · obtain rfl : a = !e := by revert ha; cases a <;> cases e <;> simp
        exact Or.inr (Or.inr ⟨j, by omega, hj, rfl⟩)
  have turn : ∀ {w ν : Sym2 V → ℝ}, (∀ E, (∃ x ∈ L, x ∈ E) → w E = ν E) → fanAboveTurn c K (h + k + 1) l w = fanAboveTurn c K (h + k + 1) l ν := fun hw => fanAboveEnd_turn fun i i1 i2 => fanAboveEnd_seen_rung hw (L3 i i1.le i2)
  refine fanAboveEnd_after (U₁ := fun v => FanAboveEndUpTo c (h + k) v ∨ ∃ j, h + k + 1 ≤ j ∧ j ≤ K ∧ v = c (!e) j) L1 (fun ν => ?_) split
  obtain ⟨M, m1, m2, m3⟩ := fanAbove_up H (!e) hx.le le_rfl
  by_cases ht : fanAboveTurn c K (h + k + 1) l ν = 0
  · refine fanAboveEnd_after (ladders_reverse L1) (fun _ => ?_) fun v hv => Or.inr hv
    obtain ⟨M', n1, n2, n3⟩ := longRungs_glue m1 (ladders_reverse m1)
    refine fanAboveEnd_insert (fanAboveEnd_walk (lo := lo) H hy (k + 1) hx.le e _ fun w hw => h0 w hw.1.1) (fanAboveEnd_fixed (U := fun v => ∃ j, h + k + 1 ≤ j ∧ j ≤ K ∧ v = c (!e) j) (C := fun w => walkWeight w M') n1 (fun v ⟨j, j1, j2, hv⟩ => (n3 v).2 (Or.inl (hv ▸ m3 j j1 j2))) fun _ _ => le_rfl) ⟨!e, h + k + 1, le_rfl, rfl⟩ (fun v hv => hv.imp_left fun ⟨a, j, hj, e⟩ => ⟨a, j, by omega, e⟩) fun w hw => ?_
    have t : fanAboveTurn c K (h + k + 1) l w = 0 := by rw [turn hw.1.2]; exact ht
    rw [fanAboveEndTotal, ite_eq_left t, n2, looks_reverse, looks_reverse, L2, m2, both]
    linarith
  · have t1 : h + k + 1 < fanAboveTurn c K (h + k + 1) l ν := by
      classical
      exact (Nat.findGreatest_of_ne_zero (P := fun i => h + k + 1 < i ∧ rungsRung c ν i ≤ 5 / 2 * l (i - 1)) (n := K) (m := fanAboveTurn c K (h + k + 1) l ν) (by unfold fanAboveTurn; congr) ht).1
    have t2 : fanAboveTurn c K (h + k + 1) l ν ≤ K := by unfold fanAboveTurn; exact Nat.findGreatest_le K
    obtain ⟨i, hi⟩ : ∃ i, fanAboveTurn c K (h + k + 1) l ν = i := ⟨_, rfl⟩
    rw [hi] at t1 t2 ht
    obtain ⟨l3, c1, c2, -⟩ := fanAbove_up H e t2 le_rfl
    obtain ⟨l4, d1, d2, -⟩ := fanAbove_up H (!e) t2 le_rfl
    obtain ⟨M1, p1, p2, -⟩ := longRungs_glue (ladders_reverse c1) (rungs_pair (H.rung e t2))
    obtain ⟨M2, q1, q2, -⟩ := longRungs_glue p1 d1
    obtain ⟨M3, r1, r2, r3⟩ := longRungs_glue q1 (ladders_reverse m1)
    have hm : h + k < K := by omega
    have x3 : ∀ w : Sym2 V → ℝ, walkWeight w [c (!e) (h + k + 1), c e (h + k + 1)] = rungsRung c w (h + k + 1) := fun w => by
      have := fanAboveEnd_over (c := c) w (!e) (h + k + 1)
      rwa [Bool.not_not] at this
    refine fanAboveEnd_after (U₁ := FanAboveEndUpTo c (h + k)) r1 (fun ν' => ?_) fun v hv => by
      rcases hv with hv | ⟨j, j1, j2, rfl⟩
      exacts [Or.inr hv, Or.inl ((r3 _).2 (Or.inr (List.mem_reverse.2 (m3 j j1 j2))))]
    have price : ∀ w, ((Kn w ∧ ∀ E, (∃ x ∈ L, x ∈ E) → w E = ν E) ∧ ∀ E, (∃ x ∈ M3, x ∈ E) → w E = ν' E) → fanAboveEndTotal c lo K h k l e w - walkWeight w L - walkWeight w M3 = fanAboveEndBack c lo h w k e := fun w hw => by
      have t : fanAboveTurn c K (h + k + 1) l w = i := by rw [turn hw.1.2]; exact hi
      rw [fanAboveEndTotal, t, ite_eq_right ht, r2, q2, p2, looks_reverse, looks_reverse, L2, c2, d2, m2, fanAboveEnd_over, both, both]
      ring
    have end1 : c (!e) (h + k + 1) ∈ M3 := (r3 _).2 (Or.inr (List.mem_reverse.2 (m3 _ le_rfl hx.le)))
    have end2 : c e (h + k + 1) ∈ L := L3 _ le_rfl hx.le
    by_cases hb : rungsSide c ν' (!e) (h + k) ≤ rungsRung c ν' (h + k + 1) + rungsSide c ν e (h + k)
    · refine fanAboveEnd_after (rungs_pair (looks_symm (H.side (!e) hm))) (fun _ => (fanAboveEnd_walk (lo := lo) H hy k hm.le (!e) _ fun w hw => h0 w hw.1.1.1).mono (fun _ hw => hw) (fun _ hv => hv) fun w hw => ?_) fun v hv => Or.inr hv
      rw [← fanAboveEnd_seen_rung hw.1.2 end1, ← fanAboveEnd_seen_high hw.1.2 end1, ← fanAboveEnd_seen_high hw.1.1.2 end2] at hb
      rw [price w hw.1, fanAboveEndBack, ite_eq_left hb, fanAboveEnd_down]
      linarith
    · refine fanAboveEnd_after (rungs_pair (looks_symm (H.rung e hx.le))) (fun _ => fanAboveEnd_after (rungs_pair (looks_symm (H.side e hm))) (fun _ => (fanAboveEnd_walk (lo := lo) H hy k hm.le e _ fun w hw => h0 w hw.1.1.1.1).mono (fun _ hw => hw) (fun _ hv => hv) fun w hw => ?_) fun v hv => Or.inr hv) fun v hv => Or.inr hv
      rw [← fanAboveEnd_seen_rung hw.1.1.2 end1, ← fanAboveEnd_seen_high hw.1.1.2 end1, ← fanAboveEnd_seen_high hw.1.1.1.2 end2] at hb
      rw [price w hw.1.1, fanAboveEndBack, ite_eq_right hb, x3, fanAboveEnd_down]
      linarith

end Walk

/-! ## The passages of a tour -/

section Tour

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ : ℝ} {h x y : ℕ} {b b' : Bool}

/-- **Passages of a tour from column `x` to column `y`, behind the column `h ≥ y`**: `m a j` is the number of passages of the side link `a` of gap `j`, `n i` that of rung `i`.  The node `s` is `(b, x)`, with any `x`. -/
structure FanAboveEndUse (K h x : ℕ) (b : Bool) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : Prop where
  last : ∀ a, m a K = 0
  even : ∀ a j, h ≤ j → j < K → (n (j + 1) + m a j + m a (j + 1) + if (a, j + 1) = (b, x) then 1 else 0) % 2 = 0
  used : ∀ j, h ≤ j → j < K → ¬ (m false j = 0 ∧ m true j = 0)
  joined : ∀ j, h ≤ j → j < K → m false j = 0 ∨ m true j = 0 → ¬ fanAboveOpen K (m false) (m true) n j

/-- The price of the passages of gap `j` and of rung `j + 1`. -/
def fanAboveEndGapPrice (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (j : ℕ) : ℝ :=
  m false j * rungsSide c w false j + m true j * rungsSide c w true j + n (j + 1) * rungsRung c w (j + 1)

/-- Every tour has such passages, and they cost at most as much as the tour. -/
theorem fanAboveEnd_use (H : RungsLadder G B K c) (h0 : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (hx : x ≤ K) (hh : h < K) (hy : y ≤ h) {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) :
    ∃ m n, FanAboveEndUse K h x b m n ∧ ∑ j ∈ Finset.Ico h K, fanAboveEndGapPrice c w m n j ≤ walkWeight w Q := by
  obtain ⟨m, n, h1, h2, h3, h5, -, -⟩ := fanBell_count H hx (by omega) hQ
  have sP : ∀ a, ∀ j < K, 0 ≤ rungsSide c w a j := fun a j hj => h0 _ _ (H.side a hj)
  have nP : ∀ j ≤ K, 0 ≤ rungsRung c w j := fun j hj => h0 _ _ (H.rung false hj)
  -- a set of nodes with no link out of it is empty or everything
  have all : ∀ U : Bool → ℕ → Prop, FanStatesClosed m n U → (∀ a j, j ≤ K → U a j) ∨ ∀ a j, j ≤ K → ¬ U a j := fun U hU => by
    by_cases hs : U b x
    · exact Or.inl (h5 U hU hs)
    · exact Or.inr (h5 (fun a i => ¬ U a i) ⟨fun a j hj => not_congr (hU.1 a j hj), fun i hi => not_congr (hU.2 i hi)⟩ hs)
  refine ⟨m, n, ⟨fun a => ?_, fun a j j1 j2 => ?_, fun j j1 j2 hc => ?_, fun j j1 j2 hc ho => ?_⟩, ?_⟩
  · by_contra hc
    exact absurd (h1.1 a K hc) (lt_irrefl _)
  · have := h3 (a, j + 1)
    have z : ¬ ((a, j + 1) = (b', y)) := by simp only [Prod.mk.injEq, not_and]; omega
    rw [ite_eq_right z, Nat.even_iff] at this
    simpa [fanStatesDeg] using this
  · have cl : FanStatesClosed m n (fun _ i => i ≤ j) := by
      refine ⟨fun a i hi => ?_, fun i _ => Iff.rfl⟩
      have : i ≠ j := fun e => hi (by subst e; cases a; exacts [hc.1, hc.2])
      show i ≤ j ↔ i + 1 ≤ j
      omega
    rcases all _ cl with a1 | a1
    · exact absurd (a1 false K le_rfl) (by omega)
    · exact a1 false 0 (Nat.zero_le _) (Nat.zero_le _)
  · -- the side `e` is not used in gap `j`
    obtain ⟨e, he⟩ : ∃ e, m e j = 0 := hc.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨k, k1, k2, k3, k4⟩ := ho
    by_cases hk : m e k = 0
    · have cl : FanStatesClosed m n (fun a i => a = e ∧ j < i ∧ i ≤ k) := by
        refine ⟨fun a i hi => ?_, fun i hi => ?_⟩
        · show (a = e ∧ j < i ∧ i ≤ k) ↔ (a = e ∧ j < i + 1 ∧ i + 1 ≤ k)
          by_cases ha : a = e
          · subst ha
            have n1 : i ≠ j := fun e => hi (e ▸ he)
            have n2 : i ≠ k := fun e => hi (e ▸ hk)
            simp only [true_and]
            omega
          · simp [ha]
        · have : ¬ (j < i ∧ i ≤ k) := fun hc => hi (k4 i hc.1 hc.2)
          simp [this]
      rcases all _ cl with a1 | a1
      · have := (a1 e 0 (Nat.zero_le _)).2.1
        omega
      · exact a1 e (j + 1) (by omega) ⟨rfl, by omega, by omega⟩
    · have hk' : m (!e) k = 0 := by
        cases e
        · exact k3.resolve_left hk
        · exact k3.resolve_right hk
      have cl : FanStatesClosed m n (fun a i => j < i ∧ (a = e ∨ k < i)) := by
        refine ⟨fun a i hi => ?_, fun i hi => ?_⟩
        · show (j < i ∧ (a = e ∨ k < i)) ↔ (j < i + 1 ∧ (a = e ∨ k < i + 1))
          by_cases ha : a = e
          · subst ha
            have n1 : i ≠ j := fun e => hi (e ▸ he)
            simp only [true_or, and_true]
            omega
          · obtain rfl : a = !e := by revert ha; cases a <;> cases e <;> simp
            have n2 : i ≠ k := fun e => hi (e ▸ hk')
            simp only [ha, false_or]
            omega
        · have : ¬ (j < i ∧ i ≤ k) := fun hc => hi (k4 i hc.1 hc.2)
          show (j < i ∧ (false = e ∨ k < i)) ↔ (j < i ∧ (true = e ∨ k < i))
          by_cases h1 : j < i
          · have : k < i := by omega
            simp [this]
          · simp [h1]
      rcases all _ cl with a1 | a1
      · have := (a1 e 0 (Nat.zero_le _)).1
        omega
      · exact a1 e (j + 1) (by omega) ⟨by omega, Or.inl rfl⟩
  · rw [← h2 w]
    unfold fanStatesCost fanAboveEndGapPrice
    rw [Finset.sum_add_distrib, Finset.sum_Ico_add' (fun i => (n i : ℝ) * rungsRung c w i) h K 1]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) fun i hi _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) fun i hi _ => ?_)
    · have hi := Finset.mem_range.1 hi
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sP _ i hi)) (mul_nonneg (Nat.cast_nonneg _) (sP _ i hi))
    · exact mul_nonneg (Nat.cast_nonneg _) (nP i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-- Before the start column a tour passes a gap an odd number of times in total, behind it an even number of times. -/
theorem FanAboveEndUse.total {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} (u : FanAboveEndUse K h x b m n) (hx : x ≤ K) : ∀ d j, j + d = K → h ≤ j → (m false j + m true j + if j < x then 1 else 0) % 2 = 0
  | 0, j, hj, _ => by
    obtain rfl : j = K := by omega
    rw [u.last, u.last, ite_eq_right (by omega)]
  | d + 1, j, hj, hh => by
    have ih := FanAboveEndUse.total u hx d (j + 1) (by omega) (by omega)
    have e1 := u.even false j hh (by omega)
    have e2 := u.even true j hh (by omega)
    simp only [Prod.mk.injEq] at e1 e2
    cases b <;> split_ifs at ih e1 e2 ⊢ <;> simp_all <;> omega

end Tour

/-! ## The robot against a tour -/

section Compare

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ : ℝ} {h x y : ℕ} {b b' : Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- The two sides are used in gap `j`, and joined behind it. -/
def FanAboveEndJoined (K : ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (e : Bool) (j : ℕ) : Prop := m e j ≠ 0 ∧ m (!e) j ≠ 0 ∧ ¬ fanAboveOpen K (m false) (m true) n j

omit [DecidableEq V] in
/-- The weights around a column of a ladder with links `2 ^ j`. -/
theorem fanAboveEnd_gap (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h4 : θ ≤ 4) (g : FanAboveGrow c lo K fun j => 2 ^ j) (hw : ChordsOk G B lo θ w) (e : Bool) {j : ℕ} (hj : j < K) :
    FanAboveEndGap (2 ^ j / 2) (rungsSide c w e j) (rungsSide c w (!e) j) (rungsSide c lo (!e) j) (rungsRung c w (j + 1)) := by
  have ok := H.ok hlo hw
  obtain ⟨a1, a2, a3⟩ := ok.1 e j hj
  obtain ⟨b1, b2, b3⟩ := ok.1 (!e) j hj
  obtain ⟨r1, r2, -⟩ := ok.2 (j + 1) hj
  have s := g.size j hj
  rw [rungs_both lo e j] at s
  have u1 := g.up e j hj
  have u2 := g.up (!e) j hj
  have r := g.rung j hj
  have m1 := mul_le_mul_of_nonneg_right h4 a1.le
  have m2 := mul_le_mul_of_nonneg_right h4 b1.le
  exact ⟨by linarith, by linarith, b1.le, by linarith, b2, by linarith, by linarith, by linarith⟩

/-- The bound `FanAboveEndPot` at column `h + k` of the ladder, with the light part and `2 ^ h` as `L`. -/
def FanAboveEndAt (c : Bool → ℕ → V) (lo w : Sym2 V → ℝ) (h : ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (k : ℕ) (e : Bool) (p q : ℕ) (Z : Prop) : Prop :=
  FanAboveEndPot (2 ^ (h + k) / 2) (fanAboveEndCost c lo h w k e) (∑ j ∈ Finset.Ico h (h + k), fanAboveEndGapPrice c w m n j) (rungsRung c w (h + k)) (fanAboveEndCost c lo h w 0 false + 2 ^ h) p q Z

omit [DecidableEq V] in
/-- One column of the ladder, for a tour that arrives with `p` passages on the robot's side and `q` on the other: the walk, and the start after an outer part. -/
theorem fanAboveEnd_column (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h4 : θ ≤ 4) (g : FanAboveGrow c lo K fun j => 2 ^ j) (hw : ChordsOk G B lo θ w) (u : FanAboveEndUse K h x b m n) {k : ℕ} (hk : h + k < K) (e : Bool)
    (ih : ∀ e, FanAboveEndAt c lo w h m n k e (m e (h + k)) (m (!e) (h + k)) (FanAboveEndJoined K m n e (h + k))) {p q : ℕ} (hpq : (p + q) % 2 = 1) (e1 : (n (h + k + 1) + p + m e (h + k)) % 2 = 0) (e2 : (n (h + k + 1) + q + m (!e) (h + k)) % 2 = 0)
    (hq : FanAboveEndJoined K m n e (h + k + 1) → q ≠ 0) :
    FanAboveEndAt c lo w h m n (k + 1) e p q (FanAboveEndJoined K m n e (h + k + 1)) ∧
      ((p % 2 = 1 → fanAboveEndBack c lo h w k e ≤ 49 / 25 * ∑ j ∈ Finset.Ico h (h + k + 1), fanAboveEndGapPrice c w m n j + 26 / 5 * 2 ^ (h + k + 1) + (fanAboveEndCost c lo h w 0 false + 2 ^ h)) ∧
        (p % 2 = 1 → ¬ FanAboveEndJoined K m n e (h + k + 1) → fanAboveEndBack c lo h w k e ≤ 49 / 25 * ∑ j ∈ Finset.Ico h (h + k + 1), fanAboveEndGapPrice c w m n j + (fanAboveEndCost c lo h w 0 false + 2 ^ h)) ∧
        (q % 2 = 1 → fanAboveEndBack c lo h w k e ≤ 49 / 25 * ∑ j ∈ Finset.Ico h (h + k + 1), fanAboveEndGapPrice c w m n j + 12 / 5 * 2 ^ (h + k + 1) + (fanAboveEndCost c lo h w 0 false + 2 ^ h))) := by
  have l0 : (0 : ℝ) ≤ 2 ^ (h + k) / 2 := by positivity
  have gap := fanAboveEnd_gap H hlo h4 g hw e hk
  have hX := ih e
  have hY : FanAboveEndPot (2 ^ (h + k) / 2) (fanAboveEndCost c lo h w k (!e)) (∑ j ∈ Finset.Ico h (h + k), fanAboveEndGapPrice c w m n j) (rungsRung c w (h + k)) (fanAboveEndCost c lo h w 0 false + 2 ^ h) (m (!e) (h + k)) (m e (h + k)) (FanAboveEndJoined K m n e (h + k)) := by
    have := ih (!e)
    unfold FanAboveEndAt FanAboveEndJoined at this
    rw [Bool.not_not, and_left_comm] at this
    exact this
  have h1 : ¬ fanAboveOpen K (m false) (m true) n (h + k) → n (h + k + 1) ≠ 0 ∨ FanAboveEndJoined K m n e (h + k + 1) := fun hJ => by
    by_cases hn : n (h + k + 1) = 0
    · obtain ⟨j1, j2, j3⟩ := fanAbove_open hk hJ hn
      right
      cases e
      exacts [⟨j1, j2, j3⟩, ⟨j2, j1, j3⟩]
    · exact Or.inl hn
  have h2 : m e (h + k) = 0 ∨ m (!e) (h + k) = 0 → ¬ fanAboveOpen K (m false) (m true) n (h + k) := fun hc => u.joined _ (by omega) hk (by
    cases e
    exacts [hc, hc.symm])
  have sum : ∑ j ∈ Finset.Ico h (h + k + 1), fanAboveEndGapPrice c w m n j = n (h + k + 1) * rungsRung c w (h + k + 1) + m e (h + k) * rungsSide c w e (h + k) + m (!e) (h + k) * rungsSide c w (!e) (h + k) + ∑ j ∈ Finset.Ico h (h + k), fanAboveEndGapPrice c w m n j := by
    rw [Finset.sum_Ico_succ_top (by omega)]
    unfold fanAboveEndGapPrice
    cases e <;> simp only [Bool.not_false, Bool.not_true] <;> ring
  have size : (2 : ℝ) ^ (h + k + 1) = 4 * (2 ^ (h + k) / 2) := by rw [pow_succ]; ring
  have r0 : (h + (k + 1)) = h + k + 1 := rfl
  refine ⟨?_, ?_⟩
  · unfold FanAboveEndAt
    rw [r0, sum, size, show 4 * ((2 : ℝ) ^ (h + k) / 2) / 2 = 2 * (2 ^ (h + k) / 2) by ring]
    refine fanAboveEnd_level l0 gap hX hY hpq e1 e2 h1 h2 hq ?_
    rw [fanAboveEndCost]
    split_ifs with c1 c2
    · exact Or.inl ⟨c1, c2, rfl⟩
    · exact Or.inr (Or.inl ⟨c1, (not_le.1 c2).le, rfl⟩)
    · exact Or.inr (Or.inr ⟨(not_le.1 c1).le, rfl⟩)
  · have hC : (rungsSide c w (!e) (h + k) ≤ rungsRung c w (h + k + 1) + rungsSide c w e (h + k) ∧ fanAboveEndBack c lo h w k e = rungsSide c w (!e) (h + k) + fanAboveEndCost c lo h w k (!e)) ∨
        (rungsRung c w (h + k + 1) + rungsSide c w e (h + k) ≤ rungsSide c w (!e) (h + k) ∧ fanAboveEndBack c lo h w k e = rungsRung c w (h + k + 1) + rungsSide c w e (h + k) + fanAboveEndCost c lo h w k e) := by
      rw [fanAboveEndBack]
      split_ifs with c2
      · exact Or.inl ⟨c2, rfl⟩
      · exact Or.inr ⟨(not_le.1 c2).le, rfl⟩
    rw [sum, size]
    refine ⟨fun hp => ?_, fun hp hZ => ?_, fun hp => ?_⟩
    · linarith [fanAboveEnd_start l0 gap hX hY hpq e1 e2 h1 h2 hC hp]
    · linarith [fanAboveEnd_start_open l0 gap hX hY hpq e1 e2 h1 h2 hC hp hZ]
    · linarith [fanAboveEnd_start_other l0 gap hX hY hpq e1 e2 h1 h2 hC hp]

omit [DecidableEq V] in
/-- **Before the start column** the robot pays what `FanAboveEndPot` allows, against every tour. -/
theorem fanAboveEnd_pot (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h4 : θ ≤ 4) (g : FanAboveGrow c lo K fun j => 2 ^ j) (hw : ChordsOk G B lo θ w) (hx : x ≤ K) (u : FanAboveEndUse K h x b m n) :
    ∀ k, h + k < x → ∀ e, FanAboveEndAt c lo w h m n k e (m e (h + k)) (m (!e) (h + k)) (FanAboveEndJoined K m n e (h + k))
  | 0, hk, e => by
    have p : (0 : ℝ) < 2 ^ h := by positivity
    have e0 : fanAboveEndCost c lo h w 0 e = fanAboveEndCost c lo h w 0 false := rfl
    unfold FanAboveEndAt
    rw [e0]
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
    exact ⟨fun _ => by linarith, fun _ _ => by linarith, fun _ _ d d1 d2 => by linarith [le_max_left 0 (d - rungsRung c w h)], fun _ => by linarith, fun _ _ => by linarith⟩
  | k + 1, hk, e => by
    show FanAboveEndAt c lo w h m n (k + 1) e (m e (h + k + 1)) (m (!e) (h + k + 1)) (FanAboveEndJoined K m n e (h + k + 1))
    have ne : ∀ a, ¬ ((a, h + k + 1) = (b, x)) := fun a => by simp only [Prod.mk.injEq, not_and]; omega
    have e1 := u.even e (h + k) (by omega) (by omega)
    have e2 := u.even (!e) (h + k) (by omega) (by omega)
    rw [ite_eq_right (ne _)] at e1 e2
    have t := u.total hx (K - (h + k + 1)) (h + k + 1) (by omega) (by omega)
    rw [ite_eq_left (show h + k + 1 < x from hk)] at t
    refine (fanAboveEnd_column H hlo h4 g hw u (by omega) e (fanAboveEnd_pot H hlo h4 g hw hx u k (by omega)) ?_ ?_ ?_ fun hZ => hZ.2.1).1 <;>
    cases e <;> simp only [Bool.not_false, Bool.not_true] at e1 e2 ⊢ <;> omega

/-- **The part behind the start column if no rung there is cheap**: with an odd number of passages on each side a tour has paid a reserve. -/
theorem fanAboveEnd_far {α β R l S Φ : ℕ → ℝ} {p q : ℕ → ℕ} (D : FanAbovePaid K x α β R l S Φ p q n) (hx : x < K) (hS : 0 ≤ S x) (dear : ∀ j, x ≤ j → j < K → 5 / 2 * l j ≤ R (j + 1)) :
    p x % 2 = q x % 2 ∧ 2 * S x ≤ 49 / 25 * Φ x ∧ (p x % 2 = 1 → 2 * S x + 61 / 20 * l x ≤ 49 / 25 * Φ x) ∧ (p x % 2 = 0 → p x ≠ 0 → q x ≠ 0 → ¬ fanAboveOpen K p q n x → 2 * S x + 9 * l x ≤ 49 / 25 * Φ x) := by
  obtain ⟨i1, i2, -, i4⟩ := fanAbove_far D le_rfl dear (K - x) x (by omega) le_rfl
  obtain ⟨j1, j2, j3, -⟩ := fanAbove_far D le_rfl dear (K - (x + 1)) (x + 1) (by omega) (by omega)
  have pos : 0 ≤ Φ x := by linarith
  refine ⟨i1, by linarith, fun hp => ?_, fun a1 a2 a3 a4 => by linarith [i4 a1 a2 a3 a4]⟩
  obtain ⟨a1, a2, b1, b2, wt, l0, -⟩ := D.link x hx
  obtain ⟨e1, e2⟩ := D.even x le_rfl hx
  have r := dear x le_rfl hx
  have mul : ∀ (m : ℕ) (z : ℝ), 1 ≤ m → 0 ≤ z → z ≤ m * z := fun m z h hz => le_mul_of_one_le_left hz (by exact_mod_cast h)
  have pa := mul (p x) _ (by omega) a1
  have qa := mul (q x) _ (by omega) b1
  have s1 := D.sum x hx
  have f1 := D.paid x hx
  rcases Nat.mod_two_eq_zero_or_one (p (x + 1)) with hq | hq
  · have na := mul (n (x + 1)) (R (x + 1)) (by omega) (by linarith)
    linarith
  · have n0 : 0 ≤ (n (x + 1) : ℝ) * R (x + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have big := D.grow x (by
      by_contra hc
      have : p (x + 1) = 0 := by rw [show x + 1 = K by omega]; exact D.last.1
      omega)
    linarith [j3 hq]

omit [DecidableEq V] in
/-- **The whole walk against a tour**, from `s = (b, x)` with `x = h + k + 1`. -/
theorem fanAboveEnd_compare (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h4 : θ ≤ 4) (g : FanAboveGrow c lo K fun j => 2 ^ j) (hw : ChordsOk G B lo θ w) {k : ℕ} (hx : h + k + 1 ≤ K) (u : FanAboveEndUse K h (h + k + 1) b m n) :
    (if h + k + 1 = K then fanAboveEndCost c lo h w (k + 1) b else fanAboveEndTotal c lo K h k (fun j => 2 ^ j) b w) ≤ 49 / 25 * ∑ j ∈ Finset.Ico h K, fanAboveEndGapPrice c w m n j + (fanAboveEndCost c lo h w 0 false + 2 ^ h) := by
  have e1 := u.even b (h + k) (by omega) hx
  have e2 := u.even (!b) (h + k) (by omega) hx
  rw [ite_eq_left rfl] at e1
  rw [ite_eq_right (by simp)] at e2
  have t := u.total hx (K - (h + k + 1)) (h + k + 1) (by omega) (by omega)
  rw [ite_eq_right (lt_irrefl _)] at t
  have t' : (m b (h + k + 1) + m (!b) (h + k + 1)) % 2 = 0 := by cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  obtain ⟨P, Q1, Q2, Q3⟩ := fanAboveEnd_column (p := m b (h + k + 1) + 1) (q := m (!b) (h + k + 1)) H hlo h4 g hw u hx b (fanAboveEnd_pot H hlo h4 g hw hx u k (by omega)) (by omega) (by omega) (by omega) fun hZ => hZ.2.1
  unfold FanAboveEndAt at P
  rw [show h + (k + 1) = h + k + 1 from rfl] at P
  by_cases hK : h + k + 1 = K
  · rw [ite_eq_left hK]
    have m0 := u.last
    have := P.same_open (by rw [hK, m0]) fun hZ => hZ.1 (by rw [hK, m0])
    rwa [hK] at this
  · rw [ite_eq_right hK]
    have hx' : h + k + 1 < K := by omega
    have ok := H.ok hlo hw
    have sP : ∀ a, ∀ j < K, 0 ≤ rungsSide c w a j := fun a j hj => by
      obtain ⟨a1, a2, -⟩ := ok.1 a j hj
      linarith
    have rP : ∀ j ≤ K, 0 ≤ rungsRung c w j := fun j hj => by
      obtain ⟨a1, a2, -⟩ := ok.2 j hj
      linarith
    have D : FanAbovePaid K (h + k + 1) (rungsSide c w false) (rungsSide c w true) (rungsRung c w) (fun j => 2 ^ j) (fun i => ∑ j ∈ Finset.Ico i K, rungsBoth c w j) (fun i => ∑ j ∈ Finset.Ico i K, fanAboveEndGapPrice c w m n j) (m false) (m true) n := by
      refine ⟨fun j hj => ?_, g.grow, fun j hj => ?_, by simp, fun j hj => ?_, by simp, ⟨u.last _, u.last _⟩, fun j j1 j2 => ?_, fun j j1 j2 => u.used j (by omega) j2, fun j j1 j2 => u.joined j (by omega) j2⟩
      · obtain ⟨a0, a1, s0, s1, b0, b1, both, rung⟩ := fanAboveEnd_gap H hlo h4 g hw false hj
        have : (0 : ℝ) < 2 ^ j := by positivity
        simp only [Bool.not_false] at *
        exact ⟨a0, by linarith, by linarith, by linarith, by linarith, this, by linarith⟩
      · rw [Finset.sum_eq_sum_Ico_succ_bot hj]; rfl
      · rw [Finset.sum_eq_sum_Ico_succ_bot hj]; rfl
      · have ne : ∀ a, ¬ ((a, j + 1) = (b, h + k + 1)) := fun a => by simp only [Prod.mk.injEq, not_and]; omega
        have a1 := u.even false j (by omega) j2
        have a2 := u.even true j (by omega) j2
        rw [ite_eq_right (ne _)] at a1 a2
        exact ⟨a1, a2⟩
    have sS : ∀ i, 0 ≤ ∑ j ∈ Finset.Ico i K, rungsBoth c w j := fun i => Finset.sum_nonneg fun j hj => add_nonneg (sP _ j (Finset.mem_Ico.1 hj).2) (sP _ j (Finset.mem_Ico.1 hj).2)
    have total : ∑ j ∈ Finset.Ico h K, fanAboveEndGapPrice c w m n j = ∑ j ∈ Finset.Ico h (h + k + 1), fanAboveEndGapPrice c w m n j + ∑ j ∈ Finset.Ico (h + k + 1) K, fanAboveEndGapPrice c w m n j := (Finset.sum_Ico_consecutive _ (by omega) hx).symm
    have join : FanAboveEndJoined K m n b (h + k + 1) → m false (h + k + 1) ≠ 0 ∧ m true (h + k + 1) ≠ 0 ∧ ¬ fanAboveOpen K (m false) (m true) n (h + k + 1) := fun ⟨j1, j2, j3⟩ => by
      cases b
      exacts [⟨j1, j2, j3⟩, ⟨j2, j1, j3⟩]
    have par : m false (h + k + 1) % 2 = m b (h + k + 1) % 2 := by cases b <;> simp only [Bool.not_false, Bool.not_true] at t' <;> omega
    rw [total, fanAboveEndTotal]
    by_cases ht : fanAboveTurn c K (h + k + 1) (fun j => 2 ^ j) w = 0
    · rw [ite_eq_left ht]
      obtain ⟨-, f1, f2, f3⟩ := fanAboveEnd_far D hx' (sS _) fun j j1 j2 => by
        by_contra hc
        push Not at hc
        classical
        exact Nat.findGreatest_is_greatest (P := fun i => h + k + 1 < i ∧ rungsRung c w i ≤ 5 / 2 * (fun j => (2 : ℝ) ^ j) (i - 1)) (n := K) (k := j + 1) (lt_of_le_of_lt (le_of_eq ht) (Nat.succ_pos j)) j2 ⟨by omega, hc.le⟩
      rcases Nat.mod_two_eq_zero_or_one (m b (h + k + 1)) with hp | hp
      · by_cases hZ : FanAboveEndJoined K m n b (h + k + 1)
        · obtain ⟨j1, j2, j3⟩ := join hZ
          have : (0 : ℝ) < 2 ^ (h + k + 1) := by positivity
          linarith [f3 (by omega) j1 j2 j3, P.same (by omega)]
        · linarith [P.same_open (by omega) hZ]
      · linarith [f2 (by omega), P.other (by omega)]
    · rw [ite_eq_right ht]
      have t1 : h + k + 1 < fanAboveTurn c K (h + k + 1) (fun j => 2 ^ j) w ∧ rungsRung c w (fanAboveTurn c K (h + k + 1) (fun j => 2 ^ j) w) ≤ 5 / 2 * 2 ^ (fanAboveTurn c K (h + k + 1) (fun j => 2 ^ j) w - 1) := by
        classical
        exact Nat.findGreatest_of_ne_zero (P := fun i => h + k + 1 < i ∧ rungsRung c w i ≤ 5 / 2 * (fun j => (2 : ℝ) ^ j) (i - 1)) (n := K) rfl ht
      have t2 : fanAboveTurn c K (h + k + 1) (fun j => 2 ^ j) w ≤ K := Nat.findGreatest_le K
      have dear : ∀ j, fanAboveTurn c K (h + k + 1) (fun j => 2 ^ j) w ≤ j → j < K → 5 / 2 * (2 : ℝ) ^ j ≤ rungsRung c w (j + 1) := fun j j1 j2 => by
        by_contra hc
        push Not at hc
        classical
        exact Nat.findGreatest_is_greatest (P := fun i => h + k + 1 < i ∧ rungsRung c w i ≤ 5 / 2 * (fun j => (2 : ℝ) ^ j) (i - 1)) (n := K) (k := j + 1) (Nat.lt_succ_of_le j1) j2 ⟨by omega, hc.le⟩
      generalize fanAboveTurn c K (h + k + 1) (fun j => 2 ^ j) w = i at *
      obtain ⟨i, rfl⟩ : ∃ z, i = z + 1 := ⟨i - 1, by omega⟩
      obtain ⟨t1, t3⟩ := t1
      obtain ⟨-, f1, f2, f3⟩ := fanAbove_near D (show i < K by omega) (fun j j1 j2 => dear j j1 j2) (by simpa using t3) (i - (h + k + 1)) (h + k + 1) (by omega) le_rfl
      have p1 := sS (h + k + 1)
      have p2 := sS (i + 1)
      have p3 := rP (i + 1) t2
      rcases Nat.mod_two_eq_zero_or_one (m b (h + k + 1)) with hp | hp
      · by_cases hZ : FanAboveEndJoined K m n b (h + k + 1)
        · obtain ⟨j1, j2, j3⟩ := join hZ
          linarith [f3 (by omega) j1 j2 j3, Q1 (by omega)]
        · linarith [Q2 (by omega) hZ]
      · linarith [f2 (by omega), Q3 (by omega)]

omit [DecidableEq V] in
/-- Every tour pays at least the size of the last gap. -/
theorem fanAboveEnd_least (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveGrow c lo K fun j => 2 ^ j) (hw : ChordsOk G B lo θ w) (hh : h < K) (u : FanAboveEndUse K h x b m n) (long : ∃ a, 2 ^ (K - 1) ≤ rungsSide c lo a (K - 1)) :
    2 ^ (K - 1) ≤ ∑ j ∈ Finset.Ico h K, fanAboveEndGapPrice c w m n j := by
  have ok := H.ok hlo hw
  have sP : ∀ a, ∀ j < K, 0 ≤ (m a j : ℝ) * rungsSide c w a j := fun a j hj => by
    obtain ⟨a1, a2, -⟩ := ok.1 a j hj
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have rP : ∀ j ≤ K, 0 ≤ (n j : ℝ) * rungsRung c w j := fun j hj => by
    obtain ⟨a1, a2, -⟩ := ok.2 j hj
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have one := Finset.single_le_sum (f := fun j => fanAboveEndGapPrice c w m n j) (s := Finset.Ico h K) (fun j hj => by
    have hj := (Finset.mem_Ico.1 hj).2
    exact add_nonneg (add_nonneg (sP _ j hj) (sP _ j hj)) (rP _ hj)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩ : K - 1 ∈ Finset.Ico h K)
  refine le_trans ?_ one
  have k1 : K - 1 < K := by omega
  have k2 : K - 1 + 1 = K := by omega
  obtain ⟨a, long⟩ := long
  have up : ∀ (i : ℕ) (z : ℝ), i ≠ 0 → 0 ≤ z → z ≤ i * z := fun i z hi hz => le_mul_of_one_le_left hz (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi)
  have p1 := sP false _ k1
  have p2 := sP true _ k1
  have p3 := rP _ (show K - 1 + 1 ≤ K by omega)
  unfold fanAboveEndGapPrice
  have pw : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  by_cases h0 : m a (K - 1) = 0
  · have J := u.joined (K - 1) (by omega) k1 (by cases a; exacts [Or.inl h0, Or.inr h0])
    have hn : n (K - 1 + 1) ≠ 0 := fun hn => (fanAbove_open k1 J hn).1 (by rw [k2]; exact u.last _)
    have r := g.rung (K - 1) k1
    have r2 := (ok.2 (K - 1 + 1) (by omega)).2.1
    linarith [up _ _ hn (show 0 ≤ rungsRung c w (K - 1 + 1) by linarith)]
  · have s2 := (ok.1 a (K - 1) k1).2.1
    have := up _ _ h0 (show 0 ≤ rungsSide c w a (K - 1) by linarith)
    cases a <;> linarith

/-- **The plan**: `s` in any column behind `h`, `t` in the columns up to `h`, which are light against the last gap.  The ratio is at most `99/50`. -/
theorem fanAboveEnd_plan (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h4 : θ ≤ 4) (g : FanAboveGrow c lo K fun j => 2 ^ j) (long : ∃ a, 2 ^ (K - 1) ≤ rungsSide c lo a (K - 1)) (hx : h < x) (hxK : x ≤ K) (hy : y ≤ h)
    (light : 2000 * (2 ^ h + rungsRung c lo 0) ≤ 2 ^ (K - 1)) (b b' : Bool) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (99 / 50) W := by
  obtain ⟨k, rfl⟩ : ∃ k, x = h + k + 1 := ⟨x - h - 1, by omega⟩
  have h0 : ∀ w, ChordsOk G B lo θ w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v) := fun w hw u v huv => (hlo u v huv).le.trans (hw u v huv).1
  obtain ⟨W, w1, w2⟩ : FanAboveEndPlan G B (ChordsOk G B lo θ) (c b (h + k + 1)) (c b' y) (FanAboveEndUpTo c K) fun w => if h + k + 1 = K then fanAboveEndCost c lo h w (k + 1) b else fanAboveEndTotal c lo K h k (fun j => 2 ^ j) b w := by
    by_cases hK : h + k + 1 = K
    · refine (fanAboveEnd_walk (lo := lo) H hy (k + 1) hxK b _ h0).mono (fun _ hw => hw) (fun v ⟨a, j, hj, e⟩ => ⟨a, j, by omega, e⟩) fun w _ => ?_
      rw [ite_eq_left hK]
    · refine (fanAboveEnd_whole (lo := lo) H hy (by omega) (fun j => 2 ^ j) b h0).mono (fun _ hw => hw) (fun _ hv => hv) fun w _ => ?_
      rw [ite_eq_right hK]
  refine ⟨W, w1, fun w => (w2 w).1.tour fun v hv => (w2 w).2.1 v ?_, fun w hw P hP => ?_⟩
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    exact ⟨a, j, hj, rfl⟩
  · obtain ⟨m, n, u, hu⟩ := fanAboveEnd_use H (h0 w hw) hxK (show h < K by omega) hy hP
    have a1 := (w2 w).2.2 hw
    have a2 := fanAboveEnd_compare H hlo h4 g hw hxK u
    have a3 := fanAboveEnd_least H hlo g hw (show h < K by omega) u long
    -- the light part
    have a4 : fanAboveEndCost c lo h w 0 false ≤ 32 * 2 ^ h + 8 * rungsRung c lo 0 := by
      have b1 : ∑ j ∈ Finset.Ico 0 h, rungsBoth c w j ≤ ∑ j ∈ Finset.range h, 8 * (2 : ℝ) ^ j := by
        rw [Finset.range_eq_Ico]
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨a0, a1, s0, s1, b0, b1, -⟩ := fanAboveEnd_gap H hlo h4 g hw false (show j < K by have := (Finset.mem_Ico.1 hj).2; omega)
        simp only [Bool.not_false] at *
        unfold rungsBoth
        linarith
      rw [← Finset.mul_sum] at b1
      have b2 := g.before H hlo h (by omega)
      obtain ⟨r1, -, r3⟩ := (H.ok hlo hw).2 0 (Nat.zero_le _)
      have r4 := mul_le_mul_of_nonneg_right h4 r1.le
      rw [fanAboveEndCost]
      linarith
    have r1 := ((H.ok hlo hw).2 0 (Nat.zero_le _)).1
    have : (0 : ℝ) < 2 ^ h := by positivity
    linarith

end Compare

/-! ## One rule, and the instances -/

section Rule

open Classical in
/-- **The rule**: follow a plan with ratio `99/50` if there is one, otherwise `oppositeRule`. -/
noncomputable def fanAboveEndRule : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K (99 / 50) W then modesFollow K (Classical.choose h) v else oppositeRule.next K v

/-- With such a plan the rule explores the graph and has ratio at most `99/50`. -/
theorem fanAboveEnd_rule {I : Instance} (h : ∃ W, ModesGlobal I.known (99 / 50) W) : Solves fanAboveEndRule I ∧ ratio fanAboveEndRule I ≤ 99 / 50 := by
  have hW := Classical.choose_spec h
  obtain ⟨h1, h2⟩ := modes_follow (A := fanAboveEndRule) hW.online (hW.tour I.w) fun v => by
    simp only [fanAboveEndRule]; exact dite_eq_left h
  exact ⟨h1, lowTheta_ratio_of_tours (by norm_num) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **Links `2 ^ j`, `s` in any column, `t` at the light end** (item (1) in part): ratio at most `99/50` for `1 ≤ ϑ ≤ 4`, for all lengths, all changes of the short side, all shorter links up to the longer one, and all rungs `i + 1` of at least `2 ^ (i + 1)`.
The node `t` lies in the columns up to `h`, and `2 ^ n` is at least `2000` times `2 ^ h` and the rung `0` together. -/
theorem fanAboveEnd_ratio {n h : ℕ} {θ : ℝ} {r σ : ℕ → ℝ} (hr0 : 0 < r 0) (hr : ∀ i, 2 ^ (i + 1) ≤ r (i + 1)) (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ 4) (f : ℕ → Bool) (b b' : Bool)
    {x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ h) (light : 2000 * (2 ^ h + r 0) ≤ 2 ^ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = r i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves fanAboveEndRule J ∧ ratio fanAboveEndRule J ≤ 99 / 50 := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  have rp : ∀ i, 0 < r i := fun i => by
    cases i with
    | zero => exact hr0
    | succ i => linarith [hr i, p (i + 1)]
  have hn : h < n + 1 := by
    by_contra hc
    have : (2 : ℝ) ^ n ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [p h]
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n + 1) rp (α := fun j => if f j then 2 ^ j else σ j) (β := fun j => if f j then σ j else 2 ^ j) (fun j => by
    split_ifs
    exacts [p _, (hσ j).1]) (fun j => by
    split_ifs
    exacts [(hσ j).1, p _]) h1 hx (show y ≤ n + 1 by omega) hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have g : FanAboveGrow c I'.lo (n + 1) fun j => 2 ^ j := by
    refine ⟨fun a j hj => ?_, fun j hj => ?_, fun j _ => ?_, fun j hj => ?_⟩
    · have := (hσ j).2
      cases a
      · rw [e3 j hj]; split_ifs <;> linarith
      · rw [e2 j hj]; split_ifs <;> linarith
    · have := (hσ j).1
      unfold rungsBoth
      rw [e2 j hj, e3 j hj]
      split_ifs <;> linarith
    · rw [pow_succ]; linarith
    · rw [e1 (j + 1) hj]
      have := hr j
      rw [pow_succ] at this
      linarith
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  have r0 : rungsRung c I'.lo 0 = r 0 := e1 0 (Nat.zero_le _)
  have inside : ∀ w, (∀ e ∈ I'.G.edgeSet, I'.lo e ≤ w e ∧ w e ≤ I'.hi e) → ChordsOk I'.G Finset.univ I'.lo I'.vartheta w := fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩
  refine fanAboveEnd_rule (I := ⟨I', w, h'⟩) ?_
  show ∃ W, ModesGlobal I' (99 / 50) W
  by_cases hxh : x ≤ h
  · obtain ⟨W, hW⟩ := fanAbove_plan (h := h) H (hv.le.trans h2) pos g hn hxh hy (by rw [r0]; simp only [Nat.add_sub_cancel]; linarith [p h]) b b'
    rw [← g1, ← g2] at hW
    exact ⟨W, opposite_global (by norm_num) hW inside⟩
  · obtain ⟨W, hW⟩ := fanAboveEnd_plan (h := h) H pos (hv.le.trans h2) g (by
      by_cases hf : f n
      · exact ⟨false, by simp only [Nat.add_sub_cancel]; rw [e3 n (by omega), ite_eq_left hf]⟩
      · exact ⟨true, by simp only [Nat.add_sub_cancel]; rw [e2 n (by omega), ite_eq_right hf]⟩) (by omega) hx hy (by rw [r0]; simpa using light) b b'
    rw [← g1, ← g2] at hW
    exact ⟨W, opposite_global le_rfl hW inside⟩

/-- **The case `2 < ϑ ≤ 4`** (item (1) in part): links and rungs `2 ^ j`, any changes, for example in every column, `s` in any column, also the last one, and `t` at least `12` columns before column `n`.  The ratio is at most `min(ϑ, 2) - 1/50`, for every length. -/
theorem fanAboveEnd_two {n : ℕ} {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 2 < θ) (h2 : θ ≤ 4) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n + 1) (hy : y + 12 ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves fanAboveEndRule J ∧ ratio fanAboveEndRule J ≤ min θ 2 - 1 / 50 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
  have := fanAboveEnd_ratio (n := k + 12) (h := k) (r := fun i => 2 ^ i) (by norm_num) (fun i => le_rfl) hσ (by linarith) h2 f b b' hx (by omega) (by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_add]
    norm_num
    linarith) hne
  rw [min_eq_right h1.le]
  norm_num at this ⊢
  exact this

end Rule

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
