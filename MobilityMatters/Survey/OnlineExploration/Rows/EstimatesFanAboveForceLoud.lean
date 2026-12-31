module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveForceLong
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `q ^ i`: long pairs settled for all completions if `ϑ < 2 q - 1`, `s` and `t` on different sides, `t` at most one column behind `s`

Hub task #8159 (continues `EstimatesFanAboveForceLong`, #8143, and `EstimatesFanAboveForceRow`, #8128), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 1827/500` (`EstimatesFanAboveForce`).
**Item (2) of the task, one class of instances with long pairs settled as a whole: proved** (`fanAboveForceLoud_ratio`, `fanAboveForceLoud_all`).
**Item (1), the state at the first loud link: not proved in general.**  In the class above it is no longer needed, by a rule that may leave the fixed walk before the first loud link; for the other places of `s` and `t` it is open.
**Item (3), a family of games of growing size that forces the ratio `2`: not proved.**

## Results

The instances are those of `EstimatesFanAboveForceLong` (`FanAboveForceLongLadder`): columns `0, …, N`; lower ends at most `q ^ j` for the two side links of gap `j`, at least `q ^ i` for rung `i ≥ 1`, at most `1` for rung `0`; `ϑ ≤ θ`; `s = (b, x)`, `t = (b', y)`.  `N` is arbitrary.
**The class** here: `b ≠ b'` and `y ≤ x + 1`.

1. `fanAboveForceLoud_all`: for every `q > 1` and `1 ≤ θ < 2 q - 1`, every length and **all completions**, the ratio is at most `2 - (2 q - 1 - θ)(q - 1)/(10 q ^ 3) < 2`.
2. `fanAboveForceLoud_open_ratio`: for `q ≥ 233/100` and `2 < θ ≤ 1827/500`, all of the open range of row E2 above `2`, it is at most `min(θ, 2) - 1/1000`.  `fanAboveForceLoud_two_ratio`: for `q ≥ 12/5` and `2 < θ ≤ 15/4` at most `min(θ, 2) - 1/200`.
3. `fanAboveForceLoud_pair`, `fanAboveForceLoud_range`: **the class contains long pairs**, for every length: if the side links have the largest size and `y + 2 ≤ x`, there is one as soon as `2 q (q + 1) < θ (q + 2)`, and for `q > 2` this bound on `θ` is below `2 q - 1`.  Example: `q = 12/5`, `θ = 15/4`.
4. `fanAboveForceLoud_rest`, `fanAboveForceLoud_smaller`: what is left lies in `FanAboveForceLongLeft`, all that is taken out is settled with one `β < 2` for given `q`, `θ`, `γ`, and it is strictly smaller **by a whole instance**: an instance with a completion that was left before, and none of whose completions is left now.

For `1 < q ≤ 2` result 1 gives no `θ` that is new, because there `2 q - 1 ≤ 2 q (q + 1) / (q + 2)`, the bound of `EstimatesFanAboveInsideRest`.

## The rule

The robot starts like the fixed walk: on its own side out to the last column, back to column `0`, over rung `0`.  Now it knows all links of its side **and all rungs**.
On the side of `t` it goes from column `j` to column `j + 1` over the link `v` of gap `j`, or over the known way `X + u + r`, whichever is cheaper (`fanAboveForceLoudGo`): `X` is the distance of the two nodes of column `j` in the columns `0, …, j`, `u` the other link of the gap, `r` rung `j + 1`.  From the last column it goes back to `t` over the same ways.
It never pays more than the fixed walk.  It may leave that walk at a link that is not loud, so it is not a continuation in the sense of `FanAboveForceLongAfter`.

## Proof

Let `L` be `β` times the tour less the robot, on the gaps and rungs up to column `j`, and `S = q ^ j`.  By induction on `j` (`FanAboveForceLoudAt`), for the parity of the passages of robot and tour together:
* even: `L ≥ 0` and `L ≥ (β - 1)(X - S)`;
* odd: `L ≥ -A S` with `A` near `2 q - θ`; behind `s` and `t`, where nothing more can be gained, `L ≥ -B S` with `B` near `2 q`;
* while the tour has left out a link and not yet joined the two sides again: `L ≥ -B S`.

The critical step: the tour leaves out `v` and passes rung `j + 1` once.  The robot pays `2 min(v, X + u + r) ≤ v + X + u + r`, so, for `β` near `2`, `L` falls at most to `r - v - S ≥ (q - θ - 1) S`.  This is at least `-(2 q - θ) q S` exactly if `θ ≤ 2 q - 1`.
The state after a long pair may be `L` near `0` with `X` as large as `S`, so chains of long pairs are included.

*Why `y ≤ x + 1`.*  If `t` is two or more columns behind `s`, the first link of a long pair can lie on the side of `s`.  When the robot first sees it, it has not seen the rung behind it, and a look costs about `2 X`.  This is by hand, and no lower bound is proved.

No search and no computation outside Lean was made for this file, and it has no large kernel computation.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "sizes" means `FanAboveInsideRestSizes`, "in the intervals" means `ChordsOk`, "condition" means `FanAboveForceLoudRatio q θ β`, "instance" means `FanAboveForceLongLadder`, "class" means `b ≠ b'` and `y ≤ x + 1`.  No source has any of these; they are our own.

| source | Lean | status |
|---|---|---|
| (none) the condition on `β`; the bound at a column | `FanAboveForceLoudRatio`, `FanAboveForceLoudAt` | DEFINED |
| (none) the reserve for odd parity | `FanAboveForceLoudRatio.nonneg` | PROVED (hypothesis: condition) |
| (none) one link; the rung; **one gap and its rung** | `fanAboveForceLoud_link`; `fanAboveForceLoud_rung`; `fanAboveForceLoud_step_even`, `_step_odd`, `_step` | PROVED (hypotheses: about numbers only, as stated there) |
| (none) the ways of the rule, their price | `fanAboveForceLoudAcross`, `fanAboveForceLoudCost`, `fanAboveForceLoudGo`, `fanAboveForceLoudOut`, `fanAboveForceLoudBack`, `fanAboveForceLoudPrice` | DEFINED |
| (none) they are ways with these prices | `fanAboveForceLoud_across`, `_go`, `_out`, `_back` | PROVED (hypotheses: ladder, columns inside it; for `_out` a way before it) |
| (none) they read only weights already seen | `fanAboveForceLoud_across_congr`, `_go_congr`, `_back_congr` | PROVED (hypotheses: equal weights at the nodes named there) |
| (none) **the rule is an online tour**, any `x`, `y` | `fanAboveForceLoud_walk` | PROVED (hypotheses: ladder, `x, y ≤ K`, different sides) |
| (none) **the rule against a tour** | `fanAboveForceLoud_before`; `fanAboveForceLoud_compare` | PROVED (hypotheses: ladder, positive, sizes, in the intervals, condition, `y ≤ x + 1`, different sides; the passages of a tour for the first, `x, y ≤ K` and a tour for the second) |
| (none) **the plan** | `fanAboveForceLoud_plan` | PROVED (hypotheses: ladder, positive, sizes, condition, `y ≤ x + 1`, `x, y ≤ K`, different sides) |
| (none) the ratio; it is below `2` and satisfies the condition | `fanAboveForceLoudWorth`; `fanAboveForceLoud_worth` | DEFINED; PROVED (hypotheses: `q > 1`, `1 ≤ θ < 2 q - 1`) |
| (none) `1999/1000` and `399/200` satisfy it | `fanAboveForceLoud_open`; `fanAboveForceLoud_uniform` | PROVED (hypotheses: `q ≥ 233/100`, `0 ≤ θ ≤ 1827/500`; `q ≥ 12/5`, `0 ≤ θ ≤ 15/4`) |
| (none) **whole instances, all completions** | `fanAboveForceLoud_ratio`; `fanAboveForceLoud_all` | PROVED (hypotheses: instance, class, and: condition; `q > 1`, `1 ≤ θ < 2 q - 1`) |
| (none) **one constant** | `fanAboveForceLoud_open_ratio`; `fanAboveForceLoud_two_ratio` | PROVED (hypotheses: instance, class, and: `q ≥ 233/100`, `2 < θ ≤ 1827/500`; `q ≥ 12/5`, `2 < θ ≤ 15/4`) |
| (none) **long pairs in the class** | `fanAboveForceLoud_pair`; `fanAboveForceLoud_range` | PROVED (hypotheses: `q > 0`, different sides, `y + 2 ≤ x ≤ N`, side links `q ^ j`, `γ q (q + 1) < θ (q + 2)`; `q > 2`) |
| (none) instances with all upper ends `θ` times the lower ends | `fanAboveForceLoud_exists` | PROVED (hypotheses: `q > 0`, `θ ≥ 1`, side links in `(0, q ^ j]`, `0 < r 0 ≤ 1`, `r (i + 1) ≥ q ^ (i + 1)`, `x, y ≤ N`, two different nodes) |
| (none) what is left | `FanAboveForceLoudLeft` | DEFINED |
| (none) **it lies in what was left before; the others are settled** | `fanAboveForceLoud_rest` | PROVED (hypotheses: `q > 1`, `1 ≤ γ < 2`, `θ ≥ 1`, instance) |
| (none) strictly smaller, by a whole instance | `fanAboveForceLoud_smaller` | PROVED (no hypotheses; `q = 12/5`, `θ = 15/4`, `N = 2`) |
| (none) a continuation from the first loud link, outside the class (rest of item (1)) | none | NOT STATED: open |
| (none) item (3) | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 1827/500` |

## What is not covered

1. Row E2 for `5/3 < ϑ < 1827/500`: neither a proof nor an algorithm with a ratio below `min(ϑ, 2)` on all instances.
2. **Item (1) outside the class**: a long pair (or a loud link) with `s` and `t` on the same side, or with `y ≥ x + 2`.  There only the completions without a loud link are settled, and the instances of `fanAboveForceLong_shorter`.  So for no factor `q` with long pairs, other than `2`, are all places of `s` and `t` settled.  For `q = 2`, rungs exactly `2 ^ i` and `ϑ ≤ 15/4` see `fanAboveInsideWeights_ratio`.
3. **`θ ≥ 2 q - 1` in the class**, among it all long pairs for `1 < q ≤ 2`: no rule, and no proof that there is none.  For the largest `ϑ` of the open range this is `q ≤ 2327/1000`.
4. That no continuation in the sense of `FanAboveForceLongAfter` exists, or that one does, in any case; and any lower bound for a rule.
5. **Item (3)**: no family of growing size that forces the ratio `2`, and no proof that games of unbounded size stop.
6. One constant for all `q > 1` and `θ < 2 q - 1`: the ratio tends to `2` as `θ` tends to `2 q - 1`, as `q` tends to `1`, and in the formula of result 1 also as `q` grows.
7. The bound `ϑ` of row E2 for `ϑ ≤ 2`: the ratio here is compared with `2` only.
8. Factors `q ≤ 1`; side links of gap `j` above `q ^ j`; rungs `i ≥ 1` below `q ^ i`; rung `0` above `1`; the case `s = t`; ladders with rungs `q ^ min(j, n - j)`; graphs that are not ladders; randomised algorithms.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveForceLoud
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveForceRow
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveForceLong


/-! ## One gap: the rule against a tour, about numbers only -/

section Numbers

/-- **What `β` has to satisfy**, for the growth factor `q` and the uncertainty `θ`.  At `β = 2` and `q > 1` all of it follows from `1 ≤ θ ≤ 2 q - 1`; `pair` is the condition that needs `θ ≤ 2 q - 1`. -/
structure FanAboveForceLoudRatio (q θ β : ℝ) : Prop where
  grow : 1 ≤ q
  low : 0 ≤ θ
  one : 1 ≤ β
  two : β ≤ 2
  wide : θ ≤ β * q
  out : 2 * θ ≤ (β * q - 2 * ((2 - β) * θ)) * q
  rung : β ≤ β * q - 2 * ((2 - β) * θ)
  keep : (2 - β) * θ ≤ (β * q - θ - (2 - β) * θ) * (q - 1)
  first : θ ≤ β * q - 2 * ((2 - β) * θ)
  pair : (3 - β) * θ + (β - 1) ≤ q + (β * q - θ - (2 - β) * θ) * q

/-- **The bound at column `j`.**  `L` is `β` times what the tour pays on the gaps and rungs up to column `j`, less what the robot pays there; `S = q ^ j`; `X` is the distance of the two nodes of column `j` in the columns `0, …, j`.
`d` is the number of passages of one side of gap `j` by the robot and by the tour together.  `Z` says that the tour joins the two nodes of the next column only behind it, `far` that column `j` is behind `s` and `t`. -/
structure FanAboveForceLoudAt (κ A B S X L : ℝ) (d : ℕ) (Z far : Prop) : Prop where
  even : d % 2 = 0 → (0 ≤ L ∧ κ * (X - S) ≤ L) ∨ (Z ∧ -(B * S) ≤ L)
  odd : d % 2 = 1 → -(A * S) ≤ L ∨ ((Z ∨ far) ∧ -(B * S) ≤ L)

variable {q θ β A B S X X' L G r u v e : ℝ} {p p' m m' n d d' : ℕ} {Z Z' far far' : Prop}

/-- The reserve for odd parity is not negative. -/
theorem FanAboveForceLoudRatio.nonneg (R : FanAboveForceLoudRatio q θ β) : 0 ≤ β * q - θ - (2 - β) * θ := by
  have η0 : 0 ≤ (2 - β) * θ := mul_nonneg (by linarith [R.two]) R.low
  rcases eq_or_lt_of_le R.grow with h | h
  · have := R.rung; have := R.wide; have := R.first; subst h; linarith [R.pair]
  · exact nonneg_of_mul_nonneg_left (η0.trans R.keep) (by linarith)

/-- **The rung behind a gap**: from the bound before rung `j + 1` to the bound at column `j + 1`. -/
theorem fanAboveForceLoud_rung (R : FanAboveForceLoudRatio q θ β) (hA : A = β * q - θ - (2 - β) * θ) (hB : B = β * q - 2 * ((2 - β) * θ)) (S0 : 0 < S) (hr : q * S ≤ r) (hX : X' ≤ r) (hd : (d + n + d') % 2 = 0)
    (even : d % 2 = 0 → (0 ≤ L ∧ (β - 1) * (X' - q * S) ≤ L) ∨ ((n ≠ 0 ∨ Z') ∧ (-(2 * θ * S) ≤ L ∨ -(B * S) ≤ L) ∧ (-(A * (q * S)) ≤ L + β * r ∨ far')))
    (odd : d % 2 = 1 → -(β * q * S) ≤ L ∧ (-((A + (2 - β) * θ) * S) ≤ L ∨ n ≠ 0 ∨ Z' ∨ far')) : FanAboveForceLoudAt (β - 1) A B (q * S) X' (L + n * (β * r)) d' Z' far' := by
  have q0 : 0 < q := by linarith [R.grow]
  have T0 : 0 < q * S := mul_pos q0 S0
  have r0 : 0 < r := by linarith
  have β0 : 0 < β := by linarith [R.one]
  have br : 0 < β * r := mul_pos β0 r0
  have a1 : β * (q * S) ≤ β * r := mul_le_mul_of_nonneg_left hr β0.le
  have a2 : (β - 1) * (X' - q * S) ≤ (β - 1) * (r - q * S) := mul_le_mul_of_nonneg_left (by linarith) (by linarith [R.one])
  have a3 : 2 * θ * S ≤ B * (q * S) := by
    have := mul_le_mul_of_nonneg_right R.out S0.le
    rw [hB]; linarith
  have a4 : β * (q * S) ≤ B * (q * S) := by rw [hB]; exact mul_le_mul_of_nonneg_right R.rung T0.le
  have a5 : θ * S ≤ β * (q * S) := by linarith [mul_le_mul_of_nonneg_right R.wide S0.le]
  have η0 : 0 ≤ (2 - β) * θ := mul_nonneg (by linarith [R.two]) R.low
  have a6 : B * S ≤ β * (q * S) := by rw [hB]; linarith [mul_nonneg η0 S0.le]
  have a7 : (A + (2 - β) * θ) * S ≤ A * (q * S) := by
    have := mul_le_mul_of_nonneg_right R.keep S0.le
    rw [hA]; linarith
  have A0 : 0 ≤ A := hA ▸ R.nonneg
  have a8 : 0 ≤ A * (q * S) := mul_nonneg A0 T0.le
  have n2 : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  have big : 2 ≤ n → 2 * (β * r) ≤ n * (β * r) := fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) br.le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases n2 with rfl | rfl | h2
    · push_cast
      rcases even (by omega) with ⟨h3, h4⟩ | ⟨h3, h4, -⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · refine Or.inr ⟨h3.resolve_left fun h => h rfl, ?_⟩
        rcases h4 with h4 | h4 <;> linarith
    · push_cast
      obtain ⟨h3, -⟩ := odd (by omega)
      exact Or.inl ⟨by linarith, by linarith⟩
    · have := big h2
      rcases Nat.mod_two_eq_zero_or_one d with e | e
      · rcases even e with ⟨h3, h4⟩ | ⟨-, h4, -⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · refine Or.inl ⟨?_, ?_⟩ <;> rcases h4 with h4 | h4 <;> linarith
      · obtain ⟨h3, -⟩ := odd e
        exact Or.inl ⟨by linarith, by linarith⟩
  · rcases n2 with rfl | rfl | h2
    · push_cast
      obtain ⟨h3, h4⟩ := odd (by omega)
      rcases h4 with h4 | h4 | h4 | h4
      · exact Or.inl (by linarith)
      · exact absurd rfl h4
      · exact Or.inr ⟨Or.inl h4, by linarith⟩
      · exact Or.inr ⟨Or.inr h4, by linarith⟩
    · push_cast
      rcases even (by omega) with ⟨h3, h4⟩ | ⟨-, h4, h5 | h5⟩
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · refine Or.inr ⟨Or.inr h5, ?_⟩
        rcases h4 with h4 | h4 <;> linarith
    · have := big h2
      rcases Nat.mod_two_eq_zero_or_one d with e | e
      · refine Or.inl ?_
        rcases even e with ⟨h3, h4⟩ | ⟨-, h4 | h4, -⟩ <;> linarith
      · obtain ⟨h3, -⟩ := odd e
        exact Or.inl (by linarith)

/-- **One side link**: `m` passages of the tour, `p` of the robot, which pays `e ≤ u` for each. -/
theorem fanAboveForceLoud_link (h1 : 1 ≤ β) (h2 : β ≤ 2) (hp : p = 1 ∨ p = 2) (u0 : 0 ≤ u) (hu : u ≤ θ * S) (he : e ≤ u) :
    ((m + p) % 2 = 0 → m ≠ 0 → (β - 1) * u ≤ m * (β * u) - p * e) ∧ ((m + p) % 2 = 0 → m = 0 → p = 2 ∧ m * (β * u) - p * e = -(2 * e)) ∧
    ((m + p) % 2 = 1 → m ≠ 0 → -((2 - β) * θ * S) ≤ m * (β * u) - p * e ∧ (p = 1 → 0 ≤ m * (β * u) - p * e)) ∧ ((m + p) % 2 = 1 → m = 0 → p = 1 ∧ -(θ * S) ≤ m * (β * u) - p * e) := by
  have b0 : 0 ≤ β * u := mul_nonneg (by linarith) u0
  have mul : ∀ i : ℕ, i ≤ m → (i : ℝ) * (β * u) ≤ m * (β * u) := fun i h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) b0
  have b1 : 0 ≤ (β - 1) * u := mul_nonneg (by linarith) u0
  have b2 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 - β by linarith)
  have b3 : 0 ≤ (2 - β) * u := mul_nonneg (by linarith) u0
  refine ⟨fun h hm => ?_, fun h hm => ?_, fun h hm => ?_, fun h hm => ?_⟩
  · rcases hp with rfl | rfl
    · have := mul 1 (by omega)
      push_cast at this ⊢; linarith
    · have := mul 2 (by omega)
      push_cast at this ⊢; linarith
  · obtain rfl : p = 2 := by omega
    subst hm
    exact ⟨rfl, by push_cast; ring⟩
  · rcases hp with rfl | rfl
    · have := mul 2 (by omega)
      push_cast at this ⊢
      exact ⟨by linarith, fun _ => by linarith⟩
    · have := mul 1 (by omega)
      push_cast at this ⊢
      exact ⟨by linarith, fun h => absurd h (by norm_num)⟩
  · obtain rfl : p = 1 := by omega
    subst hm
    exact ⟨rfl, by push_cast; linarith⟩

/-- One gap, even parity.  The critical case is here: the tour leaves out the link on the side of `t`. -/
theorem fanAboveForceLoud_step_even (R : FanAboveForceLoudRatio q θ β) (hA : A = β * q - θ - (2 - β) * θ) (hB : B = β * q - 2 * ((2 - β) * θ)) (S0 : 0 < S) (hr : q * S ≤ r) (hX' : X' ≤ X + u + v)
    (u0 : 0 ≤ u) (hu : u ≤ θ * S) (v0 : 0 ≤ v) (hv : v ≤ θ * S) (e1 : e ≤ v) (e2 : e ≤ X + u + r) (h : FanAboveForceLoudAt (β - 1) A B S X L d Z far)
    (hp : p = 1 ∨ p = 2) (hp' : p' = 1 ∨ p' = 2) (d1 : (m + p) % 2 = d % 2) (d2 : (m' + p') % 2 = d % 2)
    (f1 : p = 2 → far')
    (used : ¬ (m = 0 ∧ m' = 0)) (j1 : m = 0 ∨ m' = 0 → n ≠ 0 ∨ Z') (j2 : Z → m ≠ 0 ∧ m' ≠ 0 ∧ (n ≠ 0 ∨ Z')) (ev : d % 2 = 0) :
    (0 ≤ L + (m * (β * u) - p * u + (m' * (β * v) - p' * e)) ∧ (β - 1) * (X' - q * S) ≤ L + (m * (β * u) - p * u + (m' * (β * v) - p' * e))) ∨ ((n ≠ 0 ∨ Z') ∧ (-(2 * θ * S) ≤ L + (m * (β * u) - p * u + (m' * (β * v) - p' * e)) ∨ -(B * S) ≤ L + (m * (β * u) - p * u + (m' * (β * v) - p' * e))) ∧ (-(A * (q * S)) ≤ L + (m * (β * u) - p * u + (m' * (β * v) - p' * e)) + β * r ∨ far')) := by
  have κ0 : 0 ≤ β - 1 := by linarith [R.one]
  have q1 := R.grow
  have q0 : 0 < q := by linarith
  have η0 : 0 ≤ (2 - β) * θ * S := mul_nonneg (mul_nonneg (by linarith [R.two]) R.low) S0.le
  have ku := mul_nonneg κ0 u0
  have kv := mul_nonneg κ0 v0
  have θS := mul_nonneg R.low S0.le
  have T1 : S ≤ q * S := by linarith [mul_nonneg (show 0 ≤ q - 1 by linarith) S0.le]
  have a1 : β * (q * S) ≤ β * r := mul_le_mul_of_nonneg_left hr (by linarith [R.one])
  have AB : A * S ≤ B * S := by
    refine mul_le_mul_of_nonneg_right ?_ S0.le
    rw [hA, hB]; linarith [mul_nonneg κ0 R.low]
  have eA : A * S = β * (q * S) - θ * S - (2 - β) * θ * S := by rw [hA]; ring
  have eB : B * S = β * (q * S) - 2 * ((2 - β) * θ * S) := by rw [hB]; ring
  obtain ⟨l1, l2, l3, l4⟩ := fanAboveForceLoud_link (m := m) (θ := θ) (S := S) R.one R.two hp u0 hu le_rfl
  obtain ⟨k1, k2, k3, k4⟩ := fanAboveForceLoud_link (m := m') (θ := θ) (S := S) R.one R.two hp' v0 hv e1
  generalize (m : ℝ) * (β * u) - p * u = g1 at *
  generalize (m' : ℝ) * (β * v) - p' * e = g2 at *
  rw [ev] at d1 d2
  by_cases hm : m = 0
  · -- the link of the side of `s` is left out
    obtain ⟨p2, e3⟩ := l2 d1 hm
    have := k1 d2 fun h => used ⟨hm, h⟩
    rcases h.even ev with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inr ⟨j1 (Or.inl hm), Or.inl (by linarith), Or.inr (f1 p2)⟩
    · exact absurd hm (j2 h1).1
  · by_cases hm' : m' = 0
    · obtain ⟨p2, e3⟩ := k2 d2 hm'
      have := l1 d1 hm
      rcases h.even ev with ⟨h1, h2⟩ | ⟨h1, -⟩
      · refine Or.inr ⟨j1 (Or.inr hm'), Or.inl (by linarith), Or.inl ?_⟩
        -- the critical step
        have c1 := mul_le_mul_of_nonneg_left (e1.trans hv) (show 0 ≤ 3 - β by linarith [R.two])
        have c2 := mul_le_mul_of_nonneg_left e2 κ0
        have c3 := mul_le_mul_of_nonneg_right R.pair S0.le
        have c4 : A * (q * S) = (β * q - θ - (2 - β) * θ) * q * S := by rw [hA]; ring
        rw [c4]
        linarith
      · exact absurd hm' (j2 h1).2.1
    · have h3 := l1 d1 hm
      have h4 := k1 d2 hm'
      rcases h.even ev with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨by linarith, ?_⟩
        have := mul_le_mul_of_nonneg_left (show X' - q * S ≤ X - S + (u + v) by linarith) κ0
        linarith
      · refine Or.inr ⟨(j2 h1).2.2, Or.inr (by linarith), Or.inl ?_⟩
        have : 0 ≤ A * (q * S) := mul_nonneg (hA ▸ R.nonneg) (mul_nonneg q0.le S0.le)
        linarith

/-- One gap, odd parity: the tour leaves out a link that the robot passes once. -/
theorem fanAboveForceLoud_step_odd (R : FanAboveForceLoudRatio q θ β) (hA : A = β * q - θ - (2 - β) * θ) (hB : B = β * q - 2 * ((2 - β) * θ)) (S0 : 0 < S) (hr : q * S ≤ r)
    (u0 : 0 ≤ u) (hu : u ≤ θ * S) (v0 : 0 ≤ v) (hv : v ≤ θ * S) (e1 : e ≤ v) (h : FanAboveForceLoudAt (β - 1) A B S X L d Z far)
    (hp : p = 1 ∨ p = 2) (hp' : p' = 1 ∨ p' = 2) (d1 : (m + p) % 2 = d % 2) (d2 : (m' + p') % 2 = d % 2)
    (f1 : p = 2 → far') (f3 : far → p = 2 ∧ p' = 2)
    (used : ¬ (m = 0 ∧ m' = 0)) (j1 : m = 0 ∨ m' = 0 → n ≠ 0 ∨ Z') (j2 : Z → m ≠ 0 ∧ m' ≠ 0 ∧ (n ≠ 0 ∨ Z')) (od : d % 2 = 1) :
    -(β * q * S) ≤ L + (m * (β * u) - p * u + (m' * (β * v) - p' * e)) ∧ (-((A + (2 - β) * θ) * S) ≤ L + (m * (β * u) - p * u + (m' * (β * v) - p' * e)) ∨ n ≠ 0 ∨ Z' ∨ far') := by
  have κ0 : 0 ≤ β - 1 := by linarith [R.one]
  have q1 := R.grow
  have q0 : 0 < q := by linarith
  have η0 : 0 ≤ (2 - β) * θ * S := mul_nonneg (mul_nonneg (by linarith [R.two]) R.low) S0.le
  have ku := mul_nonneg κ0 u0
  have kv := mul_nonneg κ0 v0
  have θS := mul_nonneg R.low S0.le
  have T1 : S ≤ q * S := by linarith [mul_nonneg (show 0 ≤ q - 1 by linarith) S0.le]
  have a1 : β * (q * S) ≤ β * r := mul_le_mul_of_nonneg_left hr (by linarith [R.one])
  have AB : A * S ≤ B * S := by
    refine mul_le_mul_of_nonneg_right ?_ S0.le
    rw [hA, hB]; linarith [mul_nonneg κ0 R.low]
  have eA : A * S = β * (q * S) - θ * S - (2 - β) * θ * S := by rw [hA]; ring
  have eB : B * S = β * (q * S) - 2 * ((2 - β) * θ * S) := by rw [hB]; ring
  obtain ⟨l1, l2, l3, l4⟩ := fanAboveForceLoud_link (m := m) (θ := θ) (S := S) R.one R.two hp u0 hu le_rfl
  obtain ⟨k1, k2, k3, k4⟩ := fanAboveForceLoud_link (m := m') (θ := θ) (S := S) R.one R.two hp' v0 hv e1
  generalize (m : ℝ) * (β * u) - p * u = g1 at *
  generalize (m' : ℝ) * (β * v) - p' * e = g2 at *
  rw [show β * q * S = β * (q * S) by ring, show (A + (2 - β) * θ) * S = A * S + (2 - β) * θ * S by ring]
  have ho := h.odd od
  clear h
  generalize β * (q * S) = T at *
  generalize (2 - β) * θ * S = η at *
  generalize θ * S = t at *
  generalize A * S = a at *
  generalize B * S = b at *
  clear hr ku kv a1 hA hB T1 κ0 hu hv e1 R
  rw [od] at d1 d2
  have inn : -b ≤ L := by
    rcases ho with h1 | ⟨-, h1⟩ <;> linarith
  by_cases hm : m = 0 ∨ m' = 0
  · have h1 : -a ≤ L := by
      rcases ho with h1 | ⟨h1 | h1, -⟩
      · exact h1
      · obtain ⟨h2, h3, -⟩ := j2 h1
        exact absurd hm (not_or.2 ⟨h2, h3⟩)
      · obtain ⟨h2, h3⟩ := f3 h1
        exfalso
        rcases hm with hm | hm
        · have := (l4 d1 hm).1; omega
        · have := (k4 d2 hm).1; omega
    refine ⟨?_, Or.inr ((j1 hm).imp id Or.inl)⟩
    rcases hm with hm | hm
    · have := (l4 d1 hm).2
      have := (k3 d2 fun h => used ⟨hm, h⟩).1
      linarith
    · have := (k4 d2 hm).2
      have := (l3 d1 fun h => used ⟨h, hm⟩).1
      linarith
  · rw [not_or] at hm
    obtain ⟨h3, h4⟩ := l3 d1 hm.1
    obtain ⟨h5, h6⟩ := k3 d2 hm.2
    refine ⟨by linarith, ?_⟩
    by_cases hf : p = 2 ∧ p' = 2
    · exact Or.inr (Or.inr (Or.inr (f1 hf.1)))
    · rcases ho with h1 | ⟨h1 | h1, -⟩
      · refine Or.inl ?_
        rcases hp with rfl | rfl
        · linarith [h4 rfl]
        · linarith [h6 (hp'.resolve_right fun h => hf ⟨rfl, h⟩)]
      · exact Or.inr ((j2 h1).2.2.imp id Or.inl)
      · exact absurd (f3 h1) hf

/-- **One gap and the rung behind it.** -/
theorem fanAboveForceLoud_step (R : FanAboveForceLoudRatio q θ β) (hA : A = β * q - θ - (2 - β) * θ) (hB : B = β * q - 2 * ((2 - β) * θ)) (S0 : 0 < S) (hr : q * S ≤ r) (hX : X' ≤ r) (hX' : X' ≤ X + u + v)
    (u0 : 0 ≤ u) (hu : u ≤ θ * S) (v0 : 0 ≤ v) (hv : v ≤ θ * S) (e1 : e ≤ v) (e2 : e ≤ X + u + r) (h : FanAboveForceLoudAt (β - 1) A B S X L d Z far)
    (hp : p = 1 ∨ p = 2) (hp' : p' = 1 ∨ p' = 2) (d1 : (m + p) % 2 = d % 2) (d2 : (m' + p') % 2 = d % 2) (hd : (d + n + d') % 2 = 0)
    (f1 : p = 2 → far') (f3 : far → p = 2 ∧ p' = 2)
    (used : ¬ (m = 0 ∧ m' = 0)) (j1 : m = 0 ∨ m' = 0 → n ≠ 0 ∨ Z') (j2 : Z → m ≠ 0 ∧ m' ≠ 0 ∧ (n ≠ 0 ∨ Z')) :
    FanAboveForceLoudAt (β - 1) A B (q * S) X' (L + (m * (β * u) - p * u + (m' * (β * v) - p' * e)) + n * (β * r)) d' Z' far' :=
  fanAboveForceLoud_rung R hA hB S0 hr hX hd (fanAboveForceLoud_step_even R hA hB S0 hr hX' u0 hu v0 hv e1 e2 h hp hp' d1 d2 f1 used j1 j2) (fanAboveForceLoud_step_odd R hA hB S0 hr u0 hu v0 hv e1 h hp hp' d1 d2 f1 f3 used j1 j2)

end Numbers

/-! ## The rule: the other side is walked over the cheapest known ways -/

section Walk

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {w w' : Sym2 V → ℝ} {x y : ℕ} {b : Bool}

/-- The cheapest way from `c (!a) j` to `c a j` in the columns `0, …, j`. -/
noncomputable def fanAboveForceLoudAcross (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : ℕ → Bool → List V
  | 0, a => [c (!a) 0, c a 0]
  | j + 1, a => if rungsRung c w (j + 1) ≤ rungsBoth c w j + rungsLeft c w j then [c (!a) (j + 1), c a (j + 1)] else
      [c (!a) (j + 1), c (!a) j].dropLast ++ ((fanAboveForceLoudAcross c w j a).dropLast ++ [c a j, c a (j + 1)])

/-- It is a way with the right weight. -/
theorem fanAboveForceLoud_across (H : RungsLadder G B K c) (w : Sym2 V → ℝ) (a : Bool) : ∀ j ≤ K, LooksWay G B (c (!a) j) (c a j) (fanAboveForceLoudAcross c w j a) ∧ walkWeight w (fanAboveForceLoudAcross c w j a) = rungsLeft c w j
  | 0, h => ⟨rungs_pair (looks_symm (H.rung a h)), by rw [fanAboveForceLoudAcross, rungs_pair_weight, Sym2.eq_swap, rungs_rung w a]; rfl⟩
  | j + 1, h => by
    rw [fanAboveForceLoudAcross, rungsLeft]
    split_ifs with h1
    · exact ⟨rungs_pair (looks_symm (H.rung a h)), by rw [rungs_pair_weight, Sym2.eq_swap, rungs_rung w a, min_eq_left h1]⟩
    · obtain ⟨h2, h3⟩ := fanAboveForceLoud_across H w a j (by omega)
      have k1 := rungs_pair (looks_symm (H.side (!a) (show j < K by omega)))
      have k2 := rungs_pair (H.side a (show j < K by omega))
      have k3 := h2.glue k2
      refine ⟨k1.glue k3, ?_⟩
      rw [looks_glue_weight w k1.last k3.head, looks_glue_weight w h2.last k2.head, h3, rungs_pair_weight, rungs_pair_weight, min_eq_right (not_le.1 h1).le, rungs_both w a, Sym2.eq_swap (a := c (!a) (j + 1))]
      unfold rungsSide; ring

/-- The way depends only on the links that touch these columns. -/
theorem fanAboveForceLoud_across_congr : ∀ j, (∀ a i, i ≤ j → ∀ E, c a i ∈ E → w E = w' E) → rungsLeft c w j = rungsLeft c w' j ∧ ∀ a, fanAboveForceLoudAcross c w j a = fanAboveForceLoudAcross c w' j a
  | 0, h => ⟨h false 0 le_rfl _ (by simp), fun _ => rfl⟩
  | j + 1, h => by
    obtain ⟨h1, h2⟩ := fanAboveForceLoud_across_congr j fun a i hi => h a i (by omega)
    have h3 : rungsRung c w (j + 1) = rungsRung c w' (j + 1) := h false (j + 1) le_rfl _ (by simp)
    have h4 : rungsBoth c w j = rungsBoth c w' j := congrArg₂ (· + ·) (h false j (by omega) _ (by simp)) (h true j (by omega) _ (by simp))
    refine ⟨by rw [rungsLeft, rungsLeft, h1, h3, h4], fun a => ?_⟩
    rw [fanAboveForceLoudAcross, fanAboveForceLoudAcross, h1, h2, h3, h4]

/-- **What the robot pays for gap `j` on the side of `t`**: the link, or the known way back over the columns `0, …, j` and forth over rung `j + 1`, whichever is cheaper.  `b` is the side of `s`. -/
noncomputable def fanAboveForceLoudCost (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (b : Bool) (j : ℕ) : ℝ := min (rungsSide c w (!b) j) (rungsLeft c w j + rungsSide c w b j + rungsRung c w (j + 1))

/-- **The step of the rule** from column `j` to column `j + 1` on the side of `t`. -/
noncomputable def fanAboveForceLoudGo (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (b : Bool) (j : ℕ) : List V :=
  if rungsSide c w (!b) j ≤ rungsLeft c w j + rungsSide c w b j + rungsRung c w (j + 1) then [c (!b) j, c (!b) (j + 1)] else
    (fanAboveForceLoudAcross c w j b).dropLast ++ ([c b j, c b (j + 1)].dropLast ++ [c b (j + 1), c (!b) (j + 1)])

/-- The step is a way, and its weight is the price `fanAboveForceLoudCost`. -/
theorem fanAboveForceLoud_go (H : RungsLadder G B K c) (w : Sym2 V → ℝ) (b : Bool) {j : ℕ} (hj : j < K) : LooksWay G B (c (!b) j) (c (!b) (j + 1)) (fanAboveForceLoudGo c w b j) ∧ walkWeight w (fanAboveForceLoudGo c w b j) = fanAboveForceLoudCost c w b j := by
  unfold fanAboveForceLoudGo fanAboveForceLoudCost
  split_ifs with h
  · exact ⟨rungs_pair (H.side (!b) hj), by rw [rungs_pair_weight, min_eq_left h]; rfl⟩
  · obtain ⟨h2, h3⟩ := fanAboveForceLoud_across H w b j hj.le
    have k1 := rungs_pair (H.side b hj)
    have k2 := rungs_pair (H.rung b (show j + 1 ≤ K from hj))
    have k3 := k1.glue k2
    refine ⟨h2.glue k3, ?_⟩
    rw [looks_glue_weight w h2.last k3.head, looks_glue_weight w k1.last k2.head, h3, rungs_pair_weight, rungs_pair_weight, min_eq_right (not_le.1 h).le, rungs_rung w b]
    unfold rungsSide; ring

/-- **The step reads only links at nodes visited before it.** -/
theorem fanAboveForceLoud_go_congr {j : ℕ} (h1 : ∀ i ≤ j + 1, ∀ E, c b i ∈ E → w E = w' E) (h2 : ∀ i ≤ j, ∀ E, c (!b) i ∈ E → w E = w' E) : fanAboveForceLoudGo c w b j = fanAboveForceLoudGo c w' b j := by
  obtain ⟨e1, e2⟩ := fanAboveForceLoud_across_congr (c := c) (w := w) (w' := w') j fun a i hi => by
    rcases Bool.eq_or_eq_not a b with rfl | rfl
    · exact h1 i (by omega)
    · exact h2 i hi
  have e3 : rungsSide c w (!b) j = rungsSide c w' (!b) j := h2 j le_rfl _ (by simp)
  have e4 : rungsSide c w b j = rungsSide c w' b j := h1 j (by omega) _ (by simp)
  have e5 : rungsRung c w (j + 1) = rungsRung c w' (j + 1) := by
    rw [← rungs_rung w b, ← rungs_rung w' b]; exact h1 (j + 1) le_rfl _ (by simp)
  unfold fanAboveForceLoudGo
  rw [e1, e2, e3, e4, e5]

/-- **Outwards**: the walk `L`, then the steps of the rule. -/
noncomputable def fanAboveForceLoudOut (c : Bool → ℕ → V) (L : List V) (b : Bool) (w : Sym2 V → ℝ) : ℕ → List V
  | 0 => L
  | k + 1 => (fanAboveForceLoudOut c L b w k).dropLast ++ fanAboveForceLoudGo c w b k

/-- **Back** from column `y + d` to column `y`, over the same ways. -/
noncomputable def fanAboveForceLoudBack (c : Bool → ℕ → V) (b : Bool) (w : Sym2 V → ℝ) (y : ℕ) : ℕ → List V
  | 0 => [c (!b) y]
  | d + 1 => (fanAboveForceLoudGo c w b (y + d)).reverse.dropLast ++ fanAboveForceLoudBack c b w y d

/-- The walk outwards: a way, its price, and the nodes it visits. -/
theorem fanAboveForceLoud_out (H : RungsLadder G B K c) {s : V} {L : List V} (hL : LooksWay G B s (c (!b) 0) L) (w : Sym2 V → ℝ) : ∀ k ≤ K, LooksWay G B s (c (!b) k) (fanAboveForceLoudOut c L b w k) ∧
    walkWeight w (fanAboveForceLoudOut c L b w k) = walkWeight w L + ∑ j ∈ Finset.range k, fanAboveForceLoudCost c w b j ∧ (∀ v ∈ L, v ∈ fanAboveForceLoudOut c L b w k) ∧ ∀ i ≤ k, c (!b) i ∈ fanAboveForceLoudOut c L b w k
  | 0, _ => ⟨hL, by simp [fanAboveForceLoudOut], fun _ h => h, fun i hi => by rw [Nat.le_zero.1 hi]; exact List.mem_of_getLast? hL.last⟩
  | k + 1, h => by
    obtain ⟨h1, h2, h3, h4⟩ := fanAboveForceLoud_out H hL w k (by omega)
    obtain ⟨g1, g2⟩ := fanAboveForceLoud_go H w b (show k < K by omega)
    have mem := looks_glue_mem h1.last g1.head
    refine ⟨h1.glue g1, ?_, fun v hv => (mem v).2 (Or.inl (h3 v hv)), fun i hi => ?_⟩
    · rw [fanAboveForceLoudOut, looks_glue_weight w h1.last g1.head, h2, g2, Finset.sum_range_succ, add_assoc]
    · rcases Nat.lt_or_ge k i with hk | hk
      · obtain rfl : i = k + 1 := by omega
        exact (mem _).2 (Or.inr (List.mem_of_getLast? g1.last))
      · exact (mem _).2 (Or.inl (h4 i hk))

/-- The walk back: a way, and its price. -/
theorem fanAboveForceLoud_back (H : RungsLadder G B K c) (w : Sym2 V → ℝ) (b : Bool) (y : ℕ) : ∀ d, y + d ≤ K → LooksWay G B (c (!b) (y + d)) (c (!b) y) (fanAboveForceLoudBack c b w y d) ∧
    walkWeight w (fanAboveForceLoudBack c b w y d) = ∑ j ∈ Finset.Ico y (y + d), fanAboveForceLoudCost c w b j
  | 0, h => ⟨⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node (!b) h⟩, by simp [fanAboveForceLoudBack, walkWeight]⟩
  | d + 1, h => by
    obtain ⟨h1, h2⟩ := fanAboveForceLoud_back H w b y d (by omega)
    obtain ⟨g1, g2⟩ := fanAboveForceLoud_go H w b (show y + d < K by omega)
    have g3 := ladders_reverse g1
    refine ⟨g3.glue h1, ?_⟩
    rw [fanAboveForceLoudBack, looks_glue_weight w g3.last h1.head, looks_reverse, h2, g2, ← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right y d), add_comm]

/-- The walk back reads only links at the columns `0, …, y + d`. -/
theorem fanAboveForceLoud_back_congr {y : ℕ} : ∀ d, (∀ a, ∀ i ≤ y + d, ∀ E, c a i ∈ E → w E = w' E) → fanAboveForceLoudBack c b w y d = fanAboveForceLoudBack c b w' y d
  | 0, _ => rfl
  | d + 1, h => by
    rw [fanAboveForceLoudBack, fanAboveForceLoudBack, fanAboveForceLoud_back_congr d fun a i hi => h a i (by omega), fanAboveForceLoud_go_congr (fun i hi => h b i (by omega)) fun i hi => h (!b) i (by omega)]

/-- **The price of the rule**: that of the fixed walk, with `fanAboveForceLoudCost` in the place of the links on the side of `t`. -/
noncomputable def fanAboveForceLoudPrice (K : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (b : Bool) (x y : ℕ) : ℝ :=
  rungsRung c w 0 + ∑ j ∈ Finset.range K, ((fanAboveLastPass b x (!b) y b j : ℝ) * rungsSide c w b j + (fanAboveLastPass b x (!b) y (!b) j : ℝ) * fanAboveForceLoudCost c w b j)

/-- **The rule is an online tour**, for `s = (b, x)` and `t = (!b, y)`, any `x` and `y`. -/
theorem fanAboveForceLoud_walk [DecidableEq V] (H : RungsLadder G B K c) (hx : x ≤ K) (hy : y ≤ K) (b : Bool) : ∃ W : (Sym2 V → ℝ) → List V, ModesOnline W ∧ (∀ w, ModesTour G B (c b x) (c (!b) y) (W w)) ∧ ∀ w, walkWeight w (W w) = fanAboveForceLoudPrice K c w b x y := by
  obtain ⟨l1, a1, a2, -⟩ := fanAbove_up H b hx le_rfl
  obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H b (Nat.zero_le K) le_rfl
  obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue a1 (ladders_reverse b1)
  obtain ⟨L, n1, n2, n3⟩ := longRungs_glue m1 (rungs_pair (H.rung b (Nat.zero_le K)))
  have side : ∀ i ≤ K, c b i ∈ L := fun i hi => (n3 _).2 (Or.inl ((m3 _).2 (Or.inr (List.mem_reverse.2 (b3 i (Nat.zero_le _) hi)))))
  have out := fun w => fanAboveForceLoud_out H n1 w
  have back := fun w => fanAboveForceLoud_back H w b y (K - y) (by omega)
  have yK : y + (K - y) = K := by omega
  simp only [yK] at back
  have onl : ∀ k ≤ K, ModesOnline fun w => fanAboveForceLoudOut c L b w k := fun k => by
    induction k with
    | zero => exact fun _ _ _ => Or.inl rfl
    | succ k ih =>
      intro hk
      refine rungs_after (ih (by omega)) (fun w => (out w k (by omega)).1.last) (fun w => (fanAboveForceLoud_go H w b (show k < K by omega)).1.head) fun w w' _ h => ?_
      exact fanAboveForceLoud_go_congr (fun i hi E hE => h E ⟨_, (out w k (by omega)).2.2.1 _ (side i (by omega)), hE⟩) fun i hi E hE => h E ⟨_, (out w k (by omega)).2.2.2 i hi, hE⟩
  refine ⟨fun w => (fanAboveForceLoudOut c L b w K).dropLast ++ fanAboveForceLoudBack c b w y (K - y), ?_, fun w => ?_, fun w => ?_⟩
  · refine rungs_after (onl K le_rfl) (fun w => (out w K le_rfl).1.last) (fun w => (back w).1.head) fun w w' _ h => fanAboveForceLoud_back_congr _ fun a i hi E hE => ?_
    rcases Bool.eq_or_eq_not a b with rfl | rfl
    · exact h E ⟨_, (out w K le_rfl).2.2.1 _ (side i (by omega)), hE⟩
    · exact h E ⟨_, (out w K le_rfl).2.2.2 i (by omega), hE⟩
  · obtain ⟨o1, -, o3, o4⟩ := out w K le_rfl
    refine (o1.glue (back w).1).tour fun v hv => (looks_glue_mem o1.last (back w).1.head v).2 (Or.inl ?_)
    obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rcases Bool.eq_or_eq_not a b with rfl | rfl
    · exact o3 _ (side j hj)
    · exact o4 j hj
  · obtain ⟨o1, o2, -, -⟩ := out w K le_rfl
    have e1 := fanAboveLast_sum (K := K) (Nat.zero_le x) hx (g := fanAboveLastPass b x (!b) y b) (rungsSide c w b) fun j => by
      unfold fanAboveLastPass
      by_cases h : j < x <;> simp [h]
    have e2 := fanAboveLast_sum (K := K) (Nat.zero_le y) hy (g := fanAboveLastPass b x (!b) y (!b)) (fanAboveForceLoudCost c w b) fun j => by
      unfold fanAboveLastPass
      by_cases h : j < y <;> simp [h]
    have e3 := Finset.sum_Ico_consecutive (rungsSide c w b) (Nat.zero_le x) hx
    have e4 := Finset.sum_Ico_consecutive (fanAboveForceLoudCost c w b) (Nat.zero_le y) hy
    rw [looks_glue_weight w o1.last (back w).1.head, o2, (back w).2, n2, m2, looks_reverse, a2, b2, rungs_pair_weight, rungs_rung w b 0, fanAboveForceLoudPrice, Finset.sum_add_distrib, e1, e2, ← e3, Finset.range_eq_Ico, ← e4]
    simp only [Finset.Ico_self, Finset.sum_empty]
    ring

end Walk

/-! ## The rule against a tour -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {q θ β : ℝ} {x y : ℕ} {b : Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

omit [DecidableEq V] in
/-- **The rule against a tour**, for all gaps before column `j`. -/
theorem fanAboveForceLoud_before (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (hw : ChordsOk G B lo θ w) (R : FanAboveForceLoudRatio q θ β) (u : FanAboveLastUse K x y b (!b) m n) (hxy : y ≤ x + 1) : ∀ j ≤ K,
    (m b j + fanAboveLastPass b x (!b) y b j) % 2 = (m (!b) j + fanAboveLastPass b x (!b) y (!b) j) % 2 ∧
    FanAboveForceLoudAt (β - 1) (β * q - θ - (2 - β) * θ) (β * q - 2 * ((2 - β) * θ)) (q ^ j) (rungsLeft c w j)
      (n 0 * (β * rungsRung c w 0) - rungsRung c w 0 + ∑ i ∈ Finset.range j, ((m b i * (β * rungsSide c w b i) - fanAboveLastPass b x (!b) y b i * rungsSide c w b i + (m (!b) i * (β * rungsSide c w (!b) i) - fanAboveLastPass b x (!b) y (!b) i * fanAboveForceLoudCost c w b i)) + n (i + 1) * (β * rungsRung c w (i + 1))))
      (m b j + fanAboveLastPass b x (!b) y b j) (fanAboveLastJoined m n j) (x ≤ j ∧ y ≤ j)
  | 0, _ => by
    have ov : fanAboveLastOver b (!b) = 1 := by unfold fanAboveLastOver; simp
    have e1 := u.first_even b
    have e2 := u.first_even (!b)
    have f1 := fanAboveLast_pass_first b x (!b) y b
    have f2 := fanAboveLast_pass_first b x (!b) y (!b)
    rw [ov] at f1 f2
    obtain ⟨a1, a2, a3⟩ := (H.ok hlo hw).2 0 (Nat.zero_le K)
    have a4 : rungsRung c w 0 ≤ θ := by have := mul_le_mul_of_nonneg_left g.first R.low; linarith
    have a5 : 0 ≤ rungsRung c w 0 := by linarith
    have a6 : 0 ≤ β * rungsRung c w 0 := mul_nonneg (by linarith [R.one]) a5
    have a7 := mul_nonneg (show 0 ≤ β - 1 by linarith [R.one]) a5
    have mul : ∀ i : ℕ, i ≤ n 0 → (i : ℝ) * (β * rungsRung c w 0) ≤ n 0 * (β * rungsRung c w 0) := fun i h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) a6
    have a8 := R.nonneg
    have a9 := R.first
    refine ⟨by omega, ?_⟩
    rw [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, rungsLeft]
    refine ⟨fun h => Or.inl ?_, fun h => ?_⟩
    · have := mul 1 (by omega)
      push_cast at this
      exact ⟨by linarith, by linarith [R.one]⟩
    · by_cases h0 : n 0 = 0
      · refine Or.inr ⟨Or.inl (u.first.resolve_left fun h => h h0), ?_⟩
        rw [h0]; push_cast; linarith
      · have := mul 1 (by omega)
        push_cast at this
        exact Or.inl (by linarith)
  | j + 1, hj => by
    have jK : j < K := by omega
    obtain ⟨i1, i2⟩ := fanAboveForceLoud_before H hlo g hw R u hxy j jK.le
    have ok := H.ok hlo hw
    have q0 : 0 < q := by linarith [R.grow]
    have side : ∀ a, 0 ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ θ * q ^ j := fun a => by
      obtain ⟨a1, a2, a3⟩ := ok.1 a j jK
      exact ⟨by linarith, a3.trans (mul_le_mul_of_nonneg_left (g.side a j jK) R.low)⟩
    have e1 := u.even b j jK
    have e2 := u.even (!b) j jK
    have f1 := fanAboveLast_pass_even b x (!b) y b j
    have f2 := fanAboveLast_pass_even b x (!b) y (!b) j
    have pb : fanAboveLastPass b x (!b) y b j = if j < x then 1 else 2 := by
      unfold fanAboveLastPass
      by_cases h : j < x <;> simp [h]
    have pt : fanAboveLastPass b x (!b) y (!b) j = if j < y then 1 else 2 := by
      unfold fanAboveLastPass
      by_cases h : j < y <;> simp [h]
    have used : ¬ (m b j = 0 ∧ m (!b) j = 0) := by
      have := u.used j jK
      cases b
      · exact this
      · exact fun h => this h.symm
    have joined : m b j = 0 ∨ m (!b) j = 0 → n (j + 1) ≠ 0 ∨ fanAboveLastJoined m n (j + 1) := by
      have := u.joined j jK
      cases b
      · exact this
      · exact fun h => this h.symm
    have both : fanAboveLastJoined m n j → m b j ≠ 0 ∧ m (!b) j ≠ 0 ∧ (n (j + 1) ≠ 0 ∨ fanAboveLastJoined m n (j + 1)) := fun z => by
      have := u.behind j z
      cases b
      · exact ⟨z.1, z.2.1, this⟩
      · exact ⟨z.2.1, z.1, this⟩
    have rg := g.rung j jK
    have key := fanAboveForceLoud_step (X' := rungsLeft c w (j + 1)) (r := rungsRung c w (j + 1)) (e := fanAboveForceLoudCost c w b j) (n := n (j + 1)) (d' := m b (j + 1) + fanAboveLastPass b x (!b) y b (j + 1)) (Z' := fanAboveLastJoined m n (j + 1)) (far' := x ≤ j + 1 ∧ y ≤ j + 1)
      R rfl rfl (pow_pos q0 j) (by rw [← pow_succ']; exact rg.trans (ok.2 (j + 1) jK).2.1) (min_le_left _ _) ((min_le_right _ _).trans_eq (by rw [rungs_both w b]; ring)) (side b).1 (side b).2 (side (!b)).1 (side (!b)).2 (min_le_left _ _) (min_le_right _ _) i2
      (fanAboveLast_pass b x (!b) y b j) (fanAboveLast_pass b x (!b) y (!b) j) rfl i1.symm (by omega) (fun h => ?_) (fun h => ?_) used joined both
    · refine ⟨by omega, ?_⟩
      rw [← pow_succ'] at key
      rw [Finset.sum_range_succ, ← add_assoc, ← add_assoc]
      exact key
    · rw [pb] at h
      split_ifs at h <;> omega
    · rw [pb, pt, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨rfl, rfl⟩

/-- **The price of the rule** is at most `β` times that of every tour, for all weights in the intervals. -/
theorem fanAboveForceLoud_compare (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (hw : ChordsOk G B lo θ w) (R : FanAboveForceLoudRatio q θ β) (hxy : y ≤ x + 1) (hx : x ≤ K) (hy : y ≤ K)
    {Q : List V} (hQ : ModesTour G B (c b x) (c (!b) y) Q) : fanAboveForceLoudPrice K c w b x y ≤ β * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  obtain ⟨-, i2⟩ := fanAboveForceLoud_before H hlo g hw R u hxy K le_rfl
  have pb : fanAboveLastPass b x (!b) y b K = 2 := by
    unfold fanAboveLastPass
    simp [show ¬ K < x by omega]
  rw [pb, u.last] at i2
  have key := ((i2.even rfl).resolve_right fun z => absurd (u.last false) z.1.1).1
  have e : walkWeight w Q = n 0 * rungsRung c w 0 + ∑ i ∈ Finset.range K, (m b i * rungsSide c w b i + m (!b) i * rungsSide c w (!b) i + n (i + 1) * rungsRung c w (i + 1)) := by
    rw [hu]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    cases b
    · rfl
    · exact congrArg (· + _) (add_comm _ _)
  have e' : ∑ i ∈ Finset.range K, ((m b i * (β * rungsSide c w b i) - fanAboveLastPass b x (!b) y b i * rungsSide c w b i + (m (!b) i * (β * rungsSide c w (!b) i) - fanAboveLastPass b x (!b) y (!b) i * fanAboveForceLoudCost c w b i)) + n (i + 1) * (β * rungsRung c w (i + 1))) =
      β * ∑ i ∈ Finset.range K, (m b i * rungsSide c w b i + m (!b) i * rungsSide c w (!b) i + n (i + 1) * rungsRung c w (i + 1)) - ∑ j ∈ Finset.range K, ((fanAboveLastPass b x (!b) y b j : ℝ) * rungsSide c w b j + (fanAboveLastPass b x (!b) y (!b) j : ℝ) * fanAboveForceLoudCost c w b j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e'] at key
  rw [e, fanAboveForceLoudPrice]
  linarith

/-- **The plan, for all completions**: `s = (b, x)`, `t = (!b, y)`, `y ≤ x + 1`. -/
theorem fanAboveForceLoud_plan (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (R : FanAboveForceLoudRatio q θ β) (hxy : y ≤ x + 1) (hx : x ≤ K) (hy : y ≤ K) (b : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c (!b) y) β W := by
  obtain ⟨W, h1, h2, h3⟩ := fanAboveForceLoud_walk H hx hy b
  exact ⟨W, h1, h2, fun w hw Q hQ => by rw [h3]; exact fanAboveForceLoud_compare H hlo g hw R hxy hx hy hQ⟩

end Plan

/-! ## The ratio -/

section Worth

variable {q θ : ℝ}

/-- **The ratio of the rule**; it is below `2` for `q > 1` and `θ < 2 q - 1`. -/
noncomputable def fanAboveForceLoudWorth (q θ : ℝ) : ℝ := 2 - (2 * q - 1 - θ) * (q - 1) / (10 * q ^ 3)

/-- **This ratio is below `2` and satisfies the condition**, for every `q > 1` and `1 ≤ θ < 2 q - 1`. -/
theorem fanAboveForceLoud_worth (hq : 1 < q) (h1 : 1 ≤ θ) (h : θ < 2 * q - 1) : fanAboveForceLoudWorth q θ < 2 ∧ FanAboveForceLoudRatio q θ (fanAboveForceLoudWorth q θ) := by
  have q0 : 0 < q := by linarith
  have p : 0 < (2 * q - 1 - θ) * (q - 1) := mul_pos (by linarith) (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (2 * q - 1 - θ) * (q - 1) / (10 * q ^ 3) := ⟨_, rfl⟩
  have e0 : 0 < ε := hε ▸ div_pos p (by positivity)
  have e1 : 10 * (ε * q ^ 2) * q = (2 * q - 1 - θ) * (q - 1) := by rw [hε]; field_simp
  unfold fanAboveForceLoudWorth
  rw [← hε]
  -- everything is measured by `F = ε q ^ 2`
  have g0 : 0 < 2 * q - 1 - θ := by linarith
  have F1 : 10 * (ε * q ^ 2) ≤ 2 * q - 1 - θ := by
    refine le_of_mul_le_mul_right ?_ q0
    rw [e1]; exact mul_le_mul_of_nonneg_left (by linarith) g0.le
  have F2 : 10 * (ε * q ^ 2) ≤ 2 * (q - 1) := by linarith
  have F3 : ε * q ≤ ε * q ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) e0.le
  have F4 : ε ≤ ε * q := le_mul_of_one_le_right e0.le hq.le
  have F5 : ε * θ ≤ 2 * (ε * q) := by have := mul_le_mul_of_nonneg_left (show θ ≤ 2 * q by linarith) e0.le; linarith
  have F6 : ε * θ * q ≤ 2 * (ε * q ^ 2) := by have := mul_le_mul_of_nonneg_right F5 q0.le; linarith
  have F7 : 0 ≤ ε * θ := by positivity
  have F8 : 0 ≤ ε * q ^ 2 := by positivity
  have G1 : 0 ≤ (2 * q - 1 - θ) * (q - 1) := p.le
  have G2 : 0 ≤ (q - 1) ^ 2 := sq_nonneg _
  have F9 : ε ≤ 1 := by
    have : 10 * ε * q ≤ 2 * (q - 1) := by linarith
    by_contra hn
    have := mul_le_mul_of_nonneg_right (not_le.1 hn).le q0.le
    linarith
  refine ⟨by linarith, hq.le, by linarith, by linarith, by linarith, by linarith, ?_, by linarith, ?_, by linarith, ?_⟩
  · linarith
  · linarith
  · linarith

/-- **One constant for `q ≥ 233/100` and `θ ≤ 1827/500`**, the whole open range of row E2. -/
theorem fanAboveForceLoud_open (hq : 233 / 100 ≤ q) (h0 : 0 ≤ θ) (h : θ ≤ 1827 / 500) : FanAboveForceLoudRatio q θ (1999 / 1000) := by
  have a1 := mul_le_mul_of_nonneg_right h (show 0 ≤ q by linarith)
  have a2 := mul_nonneg (show 0 ≤ q - 233 / 100 by linarith) (show 0 ≤ q by linarith)
  have a3 := mul_nonneg (show 0 ≤ 1827 / 500 - θ by linarith) (show 0 ≤ q - 1 by linarith)
  have a4 := sq_nonneg (q - 233 / 100)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **One constant for `q ≥ 12/5` and `θ ≤ 15/4`.** -/
theorem fanAboveForceLoud_uniform (hq : 12 / 5 ≤ q) (h0 : 0 ≤ θ) (h : θ ≤ 15 / 4) : FanAboveForceLoudRatio q θ (399 / 200) := by
  have a1 := mul_le_mul_of_nonneg_right h (show 0 ≤ q by linarith)
  have a2 := mul_nonneg (show 0 ≤ q - 12 / 5 by linarith) (show 0 ≤ q by linarith)
  have a3 := mul_nonneg (show 0 ≤ 15 / 4 - θ by linarith) (show 0 ≤ q - 1 by linarith)
  have a4 := sq_nonneg (q - 12 / 5)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Worth

/-! ## The instances -/

section Instances

variable {I : Known} {N x y : ℕ} {c : Bool → ℕ → Fin I.n} {γ q θ β : ℝ} {b b' : Bool}

/-- **Whole instances, all completions**: `s` and `t` on different sides, `y ≤ x + 1`. -/
theorem fanAboveForceLoud_ratio (h : FanAboveForceLongLadder I N c q θ b x b' y) (hb : b ≠ b') (hxy : y ≤ x + 1) (R : FanAboveForceLoudRatio q θ β) :
    ∀ J : Instance, J.known = I → Solves (fanAboveLastRule β) J ∧ ratio (fanAboveLastRule β) J ≤ β := by
  intro J hJ
  obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  obtain ⟨W, hW⟩ := fanAboveForceLoud_plan h.ladder h.pos h.sizes R hxy h.hx h.hy b
  rw [← h.hs, ← h.ht] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by linarith [R.one]) ⟨W, opposite_global le_rfl hW fun w hw => h.ok hw⟩

/-- **Every `q > 1` and `1 ≤ θ < 2 q - 1`**: one ratio below `2`, for every length. -/
theorem fanAboveForceLoud_all (h : FanAboveForceLongLadder I N c q θ b x b' y) (hb : b ≠ b') (hxy : y ≤ x + 1) (hq : 1 < q) (h1 : 1 ≤ θ) (h2 : θ < 2 * q - 1) :
    fanAboveForceLoudWorth q θ < 2 ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (fanAboveForceLoudWorth q θ)) J ∧ ratio (fanAboveLastRule (fanAboveForceLoudWorth q θ)) J ≤ fanAboveForceLoudWorth q θ :=
  ⟨(fanAboveForceLoud_worth hq h1 h2).1, fanAboveForceLoud_ratio h hb hxy (fanAboveForceLoud_worth hq h1 h2).2⟩

/-- **`q ≥ 233/100`, `2 < θ ≤ 1827/500`**: ratio at most `min(θ, 2) - 1/1000`. -/
theorem fanAboveForceLoud_open_ratio (h : FanAboveForceLongLadder I N c q θ b x b' y) (hb : b ≠ b') (hxy : y ≤ x + 1) (hq : 233 / 100 ≤ q) (h1 : 2 < θ) (h2 : θ ≤ 1827 / 500) :
    ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (min θ 2 - 1 / 1000)) J ∧ ratio (fanAboveLastRule (min θ 2 - 1 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 1000 = 1999 / 1000 by norm_num]
  exact fanAboveForceLoud_ratio h hb hxy (fanAboveForceLoud_open hq (by linarith) h2)

/-- **`q ≥ 12/5`, `2 < θ ≤ 15/4`**: ratio at most `min(θ, 2) - 1/200`. -/
theorem fanAboveForceLoud_two_ratio (h : FanAboveForceLongLadder I N c q θ b x b' y) (hb : b ≠ b') (hxy : y ≤ x + 1) (hq : 12 / 5 ≤ q) (h1 : 2 < θ) (h2 : θ ≤ 15 / 4) :
    ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (min θ 2 - 1 / 200)) J ∧ ratio (fanAboveLastRule (min θ 2 - 1 / 200)) J ≤ min θ 2 - 1 / 200 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 200 = 399 / 200 by norm_num]
  exact fanAboveForceLoud_ratio h hb hxy (fanAboveForceLoud_uniform hq (by linarith) h2)

/-- **The class contains long pairs**, for every length: links of the largest size, `y + 2 ≤ x`, and `θ` above the old bound.  For `q > 2` there are such `θ` below `2 q - 1`. -/
theorem fanAboveForceLoud_pair (hq : 0 < q) (hb : b ≠ b') (hxy : y + 2 ≤ x) (hx : x ≤ N) (h : γ * (q * (q + 1)) < θ * (q + 2)) : FanAboveForceRowPair γ q θ (fun _ j => q ^ j) N b x b' y := by
  refine ⟨b, y + 1, by omega, ?_, Or.inl ⟨b', y, by omega, ?_, ?_⟩⟩
  · unfold fanAboveLastPass
    simp [hb, show y + 1 < x by omega]
  · unfold fanAboveLastPass
    simp [hb.symm]
  · have := mul_lt_mul_of_pos_right h (pow_pos hq y)
    simp only [pow_succ]
    linarith

/-- The range of `θ` that is new is not empty for `q > 2`. -/
theorem fanAboveForceLoud_range (hq : 2 < q) : 2 * (q * (q + 1)) < (2 * q - 1) * (q + 2) := by linarith

/-- **There are such instances whose upper ends are all `θ` times the lower ends.** -/
theorem fanAboveForceLoud_exists {L : Bool → ℕ → ℝ} {r : ℕ → ℝ} (hq : 0 < q) (h1 : 1 ≤ θ) (size : ∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) (r0 : 0 < r 0 ∧ r 0 ≤ 1) (r1 : ∀ i, q ^ (i + 1) ≤ r (i + 1)) (hx : x ≤ N) (hy : y ≤ N) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, FanAboveForceLongLadder I N c q θ b x b' y ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ N, rungsRung c I.lo i = r i) ∧ ∀ a, ∀ j < N, rungsSide c I.lo a j = L a j := by
  obtain ⟨I, c, h, -, e1, e2⟩ := fanAboveForceLong_exists hq h1 size r0 r1 hx hy hne
  let I' : Known := { I with hi := fun e => θ * I.lo e, lo_le_hi := fun e he => le_mul_of_one_le_left (I.lo_pos e he).le h1 }
  have hv : I'.vartheta ≤ θ := by
    have ne : Nonempty I'.G.edgeSet := ⟨⟨s(_, _), (h.ladder.rung false (Nat.zero_le _)).1⟩⟩
    exact ciSup_le fun e => (mul_div_cancel_right₀ θ (I.lo_pos _ e.2).ne').le
  exact ⟨I', c, ⟨h.ladder, hv, h.sizes, h.hs, h.ht, h.hx, h.hy⟩, fun _ => rfl, e1, e2⟩

/-- **What is left now**, for a completion `w`: what `EstimatesFanAboveForceLong` leaves, and `s`, `t` on the same side, or `t` two or more columns behind `s`, or `θ ≥ 2 q - 1`. -/
def FanAboveForceLoudLeft (I : Known) (N : ℕ) (c : Bool → ℕ → Fin I.n) (γ q θ : ℝ) (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (w : Sym2 (Fin I.n) → ℝ) : Prop :=
  FanAboveForceLongLeft I N c γ q θ b x b' y w ∧ (b = b' ∨ x + 2 ≤ y ∨ 2 * q - 1 ≤ θ)

/-- **What is left lies in what was left before, and all that is taken out is settled**, with one `β < 2` for given `q`, `θ` and `γ`. -/
theorem fanAboveForceLoud_rest (hq : 1 < q) (g1 : 1 ≤ γ) (g2 : γ < 2) (h1 : 1 ≤ θ) : ∃ β < 2, ∀ (I : Known) (N x y : ℕ) (c : Bool → ℕ → Fin I.n) (b b' : Bool), FanAboveForceLongLadder I N c q θ b x b' y →
    ∃ A : Algorithm, ∀ w (hw : ∀ e ∈ I.G.edgeSet, I.lo e ≤ w e ∧ w e ≤ I.hi e), Solves A ⟨I, w, hw⟩ ∧
      (FanAboveForceLoudLeft I N c γ q θ b x b' y w → FanAboveForceLongLeft I N c γ q θ b x b' y w) ∧ (¬ FanAboveForceLoudLeft I N c γ q θ b x b' y w → ratio A ⟨I, w, hw⟩ ≤ β) := by
  obtain ⟨β, hβ, old⟩ := fanAboveForceLong_rest hq g1 g2 h1
  by_cases h : θ < 2 * q - 1
  · obtain ⟨a1, R⟩ := fanAboveForceLoud_worth hq h1 h
    refine ⟨max β (fanAboveForceLoudWorth q θ), max_lt hβ a1, fun I N x y c b b' hI => ?_⟩
    by_cases hc : b ≠ b' ∧ y ≤ x + 1
    · refine ⟨fanAboveLastRule (fanAboveForceLoudWorth q θ), fun w hw => ?_⟩
      have := fanAboveForceLoud_ratio hI hc.1 hc.2 R ⟨I, w, hw⟩ rfl
      exact ⟨this.1, fun l => l.1, fun _ => this.2.trans (le_max_right _ _)⟩
    · obtain ⟨A, hA⟩ := old I N x y c b b' hI
      refine ⟨A, fun w hw => ⟨(hA w hw).1, fun l => l.1, fun no => ((hA w hw).2.2 fun l => no ⟨l, ?_⟩).trans (le_max_left _ _)⟩⟩
      by_cases hb : b = b'
      · exact Or.inl hb
      · exact Or.inr (Or.inl (by have : ¬ y ≤ x + 1 := fun h => hc ⟨hb, h⟩
                                 omega))
  · refine ⟨β, hβ, fun I N x y c b b' hI => ?_⟩
    obtain ⟨A, hA⟩ := old I N x y c b b' hI
    exact ⟨A, fun w hw => ⟨(hA w hw).1, fun l => l.1, fun no => (hA w hw).2.2 fun l => no ⟨l, Or.inr (Or.inr (not_lt.1 h))⟩⟩⟩

/-- **What is left is strictly smaller, by whole instances**: at `q = 12/5`, `θ = 15/4` there is a ladder with a completion that was left before, and now none of its completions is left. -/
theorem fanAboveForceLoud_smaller : ∃ (I : Known) (c : Bool → ℕ → Fin I.n), FanAboveForceLongLadder I 2 c (12 / 5) (15 / 4) false 2 true 0 ∧
    (∃ w, (∀ e ∈ I.G.edgeSet, I.lo e ≤ w e ∧ w e ≤ I.hi e) ∧ FanAboveForceLongLeft I 2 c (199 / 100) (12 / 5) (15 / 4) false 2 true 0 w) ∧ ∀ w, ¬ FanAboveForceLoudLeft I 2 c (199 / 100) (12 / 5) (15 / 4) false 2 true 0 w := by
  obtain ⟨I, c, h, hv, -, e2⟩ := fanAboveForceLoud_exists (N := 2) (x := 2) (y := 0) (b := false) (b' := true) (q := 12 / 5) (θ := 15 / 4) (L := fun _ j => (12 / 5) ^ j) (r := fun i => (12 / 5) ^ i) (by norm_num) (by norm_num)
    (fun _ j => ⟨by positivity, le_rfl⟩) (by norm_num) (fun _ => le_rfl) le_rfl (by norm_num) (by simp)
  refine ⟨I, c, h, ⟨I.hi, fun e he => ⟨I.lo_le_hi e he, le_rfl⟩, by norm_num, fun no => ?_⟩, fun w l => ?_⟩
  · refine no s(c true 0, c true 1) (Or.inl ⟨true, 0, by norm_num, rfl, Or.inr ⟨false, 1, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩)
    have e3 : I.lo s(c true 0, c true 1) = (12 / 5) ^ 0 := e2 true 0 (by norm_num)
    rw [hv, e3, e2 false 1 (by norm_num)]
    norm_num
  · rcases l.2 with h | h | h
    · cases h
    · omega
    · norm_num at h

end Instances

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveForceLoud
