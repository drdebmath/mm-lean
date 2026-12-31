module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpEqual
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)` and `n = 2` or `n = 3`, rules as checked decision trees, for all `ϑ ≤ 15/4`

Hub task #7949 (continues `EstimatesFanAboveHumpEqual`, #7930), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is proved**: `n = 2`, full-size links, not only for one `ϑ` above `3.0135` but for all `1 ≤ ϑ ≤ 15/4`, so for all `ϑ < 941/251`; ratio at most `39/20` (Result 1).
**Item (2)** (full-size links, any `n`) **is not proved**.  Only `n = 3` is added, for all pairs `s`, `t` but one kind (Result 2).
**Item (3)** (shorter second links, `n ≥ 2`) is proved **for `n = 2`** and links of any size, for all `s`, `t` and sides but one kind of configuration (Result 3); nothing for `n ≥ 3`.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  Upper ends are `ϑ` times the lower ends.

1. `fanAboveHumpLong_two`: `n = 2` (rungs `1, 2, 1`, side links `1` and `2`), all lower ends equal to the sizes, `1 ≤ ϑ ≤ 15/4`, `s ≠ t`: ratio at most `39/20`.  For `2 < ϑ < 941/251` this is `min(ϑ, 2) - 1/20` (`fanAboveHumpLong_two_below`).  For `ϑ ≤ 39/20` it says nothing against row E2.
2. `fanAboveHumpLong_three`: `n = 3` (rungs `1, 2, 2, 1`, side links `1, 2, 2`), all lower ends equal to the sizes, `1 ≤ ϑ ≤ 15/4`, `s ≠ t`, **except** `s` in column `0` and `t` in column `3` on the other side: ratio at most `199/100`.
3. `fanAboveHumpLong_two_second`: `n = 2`, `1 ≤ ϑ ≤ 15/4`; in gap `j` the side link on the side `h j` has **any** lower end in `(0, size]`, the other one and the rungs have the full size; `s ≠ t`: ratio at most `199/100`, **except** if `s` is in column `0`, `t` in column `2`, the link of any size of gap `0` is on the side opposite `s`, and that of gap `1` is on the side of `t`.
4. `fanAboveHumpLong_table`: the general tool.  A table of rules that passes two finite checks gives a plan with ratio `bn / bd` on a ladder of any length, for all weights in a box.

**Fixed walks.**  A rule without a test whose leaf has one walk is a fixed walk.  In the tables for full-size links this is so for `11` of the `15` pairs with `n = 2` and for `24` of the `27` pairs with `n = 3`.  For these pairs a fixed walk is enough up to `ϑ = 15/4`.  This is read off the tables; it is not stated as a theorem.

## The rules

All weights are known as soon as each link has a visited end.  So a rule is a tree (`FanAboveHumpLongTree`):

* `go`: follow a walk, then go on;
* `ask`: compare a linear form in weights that are **already seen** with a number;
* `stop`: take the cheapest of some walks to `t` through all nodes that are left; their weights are all seen.

Example: `n = 2`, `s = (b, 0)`, `t = (b, 1)`: the robot walks `(!b, 0)`, `(!b, 1)`, `(!b, 2)`, `(b, 2)`, `(b, 1)`.
Example with a test: `n = 2`, `s = (b, 0)`, `t = (!b, 2)`: the robot walks `(!b, 0)`, `(!b, 1)`, and back over column `0` to `(b, 1)`.
Let `u` and `v` be the links of the gaps `0` and `1` on the side `b`, and `r` the rung `1`.  If `u + r - v ≤ -7/4` it goes over the rung `1` to `(!b, 2)`, then to `(b, 2)` and back to `t`; if not, it goes to `(b, 2)` and over the last rung to `t`.

## Proof

*The check of a rule* (`fanAboveHumpLongCheck`, `fanAboveHumpLong_sound`).  All weights are taken four times, so that the box for `ϑ = 15/4` has integer ends.  At a leaf, what is paid must be at most `bn / bd` times each tour.
The cheapest walk is at most each mean of the walks, so this follows from one linear inequality for each tour; the table gives multipliers for the walks and for the tests on the way to the leaf, and the least value over the box is compared with a number.
*The tours* (`fanAboveHumpLongScan`, `fanAboveHumpLong_scan`).  `fanAboveHump_use` gives the passages of each tour, at most two of each link, with the right parities and connected.  The scan lists all passages with these parities, column after column.
Each of them must miss a cut (`fanAboveHumpLongCut`), which a tour cannot do, or have at least the passages of one of the tours in the table.
*The plan* is put together with `fanAboveEnd_after` and `fanAboveEnd_fixed`, by induction over the tree.
*The tables* are data.  They were found by the search below; the proof uses only that they pass the checks, which the kernel evaluates (`decide +kernel`, theorems `…_ok`, `fanAboveHumpLong_cuts_two`, `fanAboveHumpLong_cuts_three`).

## By computation (no theorem rests on this)

Local Python with a linear program solver: a search for trees over a grid of weights at `ϑ = 15/4`, and one linear program for each leaf and tour.  About 35 CPU-minutes in total by an upper estimate, which is more than the 30 that the task allows; not all runs were timed.

* The cases that are left out in Results 2 and 3 are those where no tree was found in this time.  At `n = 2` the values on the grid of five weights for each link were below `19/10` for both, so this is no hint of a lower bound; but the grid gives lower estimates only.
* For `n = 3` and the pair left out the value on a grid of three weights for each link was below `1.93`, again a lower estimate.  Ladders with `n ≥ 4` were not tried.

## Status

"Ladder" means `RungsLadder`; "tour" means `ModesTour`; "plan" means `ModesPlan` or `FanAboveEndPlan`; "box" means `FanAboveHumpLongBox`.

| source | Lean | status |
|---|---|---|
| (none) forms, boxes, multipliers | `fanAboveHumpLongEv`, `…Add`, `…Mul`, `…Unit`, `…Low`, `FanAboveHumpLongBox`, `…Mix`, `…Tot`, `…Right`, `…Fits` | DEFINED |
| (none) their values | `fanAboveHumpLong_add`, `fanAboveHumpLong_mul`, `fanAboveHumpLong_unit` | PROVED (no hypotheses) |
| (none) least value over a box; a mean of forms; sums of conditions; one leaf against one tour | `fanAboveHumpLong_low`, `fanAboveHumpLong_mean`, `fanAboveHumpLong_right`, `fanAboveHumpLong_fits`, `fanAboveHumpLong_fits_all` | PROVED (hypotheses: weights in the box and form not longer than it; `z` at most each form; the conditions hold; for the fourth all of these and the check; for the last one only the check) |
| (none) walks as lists, prices, seen links | `fanAboveHumpLongLink`, `…Near`, `…Walk`, `…Pay`, `…Touch`, `…Seen`, `…Weight`, `…Map` | DEFINED |
| (none) weights by number | `fanAboveHumpLong_rung`, `fanAboveHumpLong_side` | PROVED (no hypotheses) |
| (none) neighbours, walks and prices | `fanAboveHumpLong_near`, `fanAboveHumpLong_walk`, `fanAboveHumpLong_pay` | PROVED (hypotheses: ladder; the list passes the check of a walk; for the second one its two ends) |
| (none) seen forms | `fanAboveHumpLong_seen` | PROVED (hypotheses: two weight functions that agree on the links at `S`, a form in these links) |
| (none) rules, their check, the cheapest tour | `FanAboveHumpLongTree`, `fanAboveHumpLongFitsAll`, `…Nodes`, `…Check`, `…Least` | DEFINED |
| (none) nodes in the list; cheapest tour | `fanAboveHumpLong_nodes`, `fanAboveHumpLong_least`, `fanAboveHumpLong_least_ge` | PROVED (hypotheses: column at most `n`; tour in the list; list not empty and `z` at most each) |
| (none) **a checked rule is a plan against the listed tours** | `fanAboveHumpLong_sound` | PROVED (hypotheses: ladder, `bn, bd > 0`, tours not empty, the check, weights at `S` known, weights in the box, the tests hold) |
| (none) passages, cuts, scan | `fanAboveHumpLongBelow`, `…Ends`, `…Cut`, `…Final`, `…Ind`, `…Scan`, `…List` | DEFINED |
| (none) the list of passages | `fanAboveHumpLong_length`, `fanAboveHumpLong_get_rung`, `fanAboveHumpLong_get_side`, `fanAboveHumpLong_cost` | PROVED (hypotheses: for the second and third one the column or gap is in range) |
| (none) the scan contains each tour; a tour passes each cut; more passages cost more | `fanAboveHumpLong_scan`, `fanAboveHumpLong_cut`, `fanAboveHumpLong_below` | PROVED (hypotheses: passages of a tour, for the first one at most two of each link and the scan; a checked cut; weights `≥ 0`) |
| (none) **from the checks to the plan** | `fanAboveHumpLong_run`, `fanAboveHumpLong_table` | PROVED (hypotheses: ladder, `bn, bd > 0`, `x, y ≤ n`, checked cuts, checks of the rule and of the scan, weights in the box and `≥ 0`; for the second one the pair is in the table) |
| (none) exchange of the sides | `fanAboveHumpLong_flip`, `fanAboveHumpLong_ne`, `fanAboveHumpLong_other`, `fanAboveHumpLong_same` | PROVED (hypotheses: ladder; different nodes; sides different from, or equal to, a third one) |
| (none) the data | `fanAboveHumpLongDigits`, `FanAboveHumpLongNode`, `FanAboveHumpLongRow`, `fanAboveHumpLongRowOk`, `fanAboveHumpLongFull`, `…ShortFF`, `…ShortFT`, `…ShortTF`, `…ShortTT`, `…Three`, `…CutsTwo`, `…CutsThree`, `…BoxTwo`, `…BoxThree` | DEFINED |
| (none) the data pass the checks and contain the pairs | `fanAboveHumpLong_cuts_two`, `fanAboveHumpLong_cuts_three`, `fanAboveHumpLong_full_ok`, `…_ff_ok`, `…_ft_ok`, `…_tf_ok`, `…_tt_ok`, `…_three_ok`, `fanAboveHumpLong_full_any`, `…_short_any`, `…_three_any` | PROVED (finite checks by the kernel) |
| (none) the boxes | `fanAboveHumpLong_box_two`, `fanAboveHumpLong_box_three` | PROVED (hypotheses: bounds of the weights) |
| (none) from a table to instances | `fanAboveHumpLong_ratio` | PROVED (hypotheses: checked cuts and table, `1 ≤ θ ≤ 15/4`, lower ends of side links in `(0, size]`, `x, y ≤ n`, two different nodes, the pair is in the table, the box contains the weights) |
| (none) **`n = 2`, full-size links** (item (1)) | `fanAboveHumpLong_two` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, `x, y ≤ 2`, two different nodes) |
| (none) the same as `min θ 2 - 1/20` | `fanAboveHumpLong_two_below` | PROVED (hypotheses: `2 < θ < 941/251`, `x, y ≤ 2`, two different nodes) |
| (none) **`n = 3`, full-size links** (item (2), a part) | `fanAboveHumpLong_three` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, `x, y ≤ 3`, two different nodes, not `x = 0`, `y = 3`, `b' ≠ b`) |
| (none) **`n = 2`, second links of any size** (item (3), a part) | `fanAboveHumpLong_two_second` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, `0 < l j ≤ size`, `x, y ≤ 2`, two different nodes, not `x = 0`, `y = 2`, `h 0 ≠ b`, `h 1 = b'`) |
| (none) the pair left out for `n = 3` | none | NOT STATED: no rule found, no lower bound |
| (none) the configuration left out for `n = 2` with shorter links | none | NOT STATED: no rule found, no lower bound |
| (none) full-size links, `5997/1990 < ϑ < 941/251`, `n ≥ 4` (rest of item (2)) | none | NOT STATED: no rule, no lower bound |
| (none) shorter second links, `n ≥ 3` (rest of item (3)) | none | NOT STATED beyond `fanAboveHumpEqual_second` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Full-size links, `5997/1990 < ϑ < 941/251`, `n ≥ 4`**: no rule and no lower bound.  The tool of Result 4 works for each fixed `n`, but the tables grow with `n`; it gives no bound for all lengths at once.
2. **`n = 3`, full-size links, `s` in column `0` and `t` in column `3` on the other side**, `ϑ > 5997/1990`: open.  (`s` in column `3` and `t` in column `0` is covered; the ladder is not symmetric, as gap `0` has the size `1` and gap `2` the size `2`.)
3. **`n = 2`, second links shorter than the size, `s` in column `0`, `t` in column `2`, the shorter link of gap `0` opposite `s` and that of gap `1` on the side of `t`**: open, except for links of at least `1990/5997 ϑ` times the size and `ϑ ≤ 5997/1990` (`fanAboveHumpEqual_second`), and links of full size (Result 1).
4. **Second links shorter than the size for `n ≥ 3`**, below `1990/5997 ϑ` times the size, or at all for `ϑ > 5997/1990`.
5. Two short side links in the same gap, and rungs with other lower ends than the sizes.
6. **A lower bound for every rule** at some `ϑ < 941/251`.
7. `ϑ > 15/4`.
8. **Factors other than `2`** (`q ^ min(j, n - j)`, `q ≠ 2`); the tool applies, but there are no tables.
9. The case `s = t`, and the ladder with one column (`n = 0`).
10. The constants `39/20` and `199/100` are not optimised.
11. The growing ladder; graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLong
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpTwo
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpShort
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEqual

/-! ## Linear forms with integer coefficients -/

section Forms

/-- A node of the ladder: side and column. -/
abbrev FanAboveHumpLongNode := Bool × ℕ

/-- The value of a linear form; the first coefficient belongs to the link number `i`. -/
noncomputable def fanAboveHumpLongEv (W : ℕ → ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, a :: l => a * W i + fanAboveHumpLongEv W (i + 1) l

/-- The sum of two forms. -/
def fanAboveHumpLongAdd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: fanAboveHumpLongAdd l m

/-- A multiple of a form. -/
def fanAboveHumpLongMul (k : ℤ) (l : List ℤ) : List ℤ := l.map (k * ·)

/-- The form of the link number `e`. -/
def fanAboveHumpLongUnit : ℕ → List ℤ
  | 0 => [1]
  | e + 1 => 0 :: fanAboveHumpLongUnit e

/-- The least value of a form over a box. -/
def fanAboveHumpLongLow : List ℤ → List (ℤ × ℤ) → ℤ
  | a :: l, b :: m => (if 0 ≤ a then a * b.1 else a * b.2) + fanAboveHumpLongLow l m
  | _, _ => 0

/-- The weights lie in a box. -/
def FanAboveHumpLongBox (W : ℕ → ℝ) : ℕ → List (ℤ × ℤ) → Prop
  | _, [] => True
  | i, b :: m => ((b.1 : ℝ) ≤ W i ∧ W i ≤ b.2) ∧ FanAboveHumpLongBox W (i + 1) m

/-- The sum of forms with given multipliers. -/
def fanAboveHumpLongMix : List ℕ → List (List ℤ) → List ℤ
  | k :: ks, f :: fs => fanAboveHumpLongAdd (fanAboveHumpLongMul k f) (fanAboveHumpLongMix ks fs)
  | _, _ => []

/-- The sum of the multipliers that are used. -/
def fanAboveHumpLongTot : List ℕ → List (List ℤ) → ℕ
  | k :: ks, _ :: fs => k + fanAboveHumpLongTot ks fs
  | _, _ => 0

/-- The sum of the right-hand sides of conditions `f ≤ c` with given multipliers. -/
def fanAboveHumpLongRight : List ℕ → List (List ℤ × ℤ) → ℤ
  | k :: ks, g :: gs => k * g.2 + fanAboveHumpLongRight ks gs
  | _, _ => 0

variable {W : ℕ → ℝ}

/-- The value of a sum. -/
theorem fanAboveHumpLong_add : ∀ (l m : List ℤ) (i : ℕ), fanAboveHumpLongEv W i (fanAboveHumpLongAdd l m) = fanAboveHumpLongEv W i l + fanAboveHumpLongEv W i m
  | [], m, i => by simp [fanAboveHumpLongAdd, fanAboveHumpLongEv]
  | a :: l, [], i => by simp [fanAboveHumpLongAdd, fanAboveHumpLongEv]
  | a :: l, b :: m, i => by
    simp only [fanAboveHumpLongAdd, fanAboveHumpLongEv, fanAboveHumpLong_add l m (i + 1)]
    push_cast; ring

/-- The value of a multiple. -/
theorem fanAboveHumpLong_mul (k : ℤ) : ∀ (l : List ℤ) (i : ℕ), fanAboveHumpLongEv W i (fanAboveHumpLongMul k l) = k * fanAboveHumpLongEv W i l
  | [], i => by simp [fanAboveHumpLongMul, fanAboveHumpLongEv]
  | a :: l, i => by
    have ih := fanAboveHumpLong_mul k l (i + 1)
    simp only [fanAboveHumpLongMul] at ih
    simp only [fanAboveHumpLongMul, List.map_cons, fanAboveHumpLongEv, ih]
    push_cast; ring

/-- The value of the form of one link. -/
theorem fanAboveHumpLong_unit : ∀ e i : ℕ, fanAboveHumpLongEv W i (fanAboveHumpLongUnit e) = W (i + e)
  | 0, i => by simp [fanAboveHumpLongUnit, fanAboveHumpLongEv]
  | e + 1, i => by
    simp only [fanAboveHumpLongUnit, fanAboveHumpLongEv, fanAboveHumpLong_unit e (i + 1)]
    rw [show i + 1 + e = i + (e + 1) by omega]; simp

/-- No value in the box is below the least one. -/
theorem fanAboveHumpLong_low : ∀ (l : List ℤ) (m : List (ℤ × ℤ)) (i : ℕ), l.length ≤ m.length → FanAboveHumpLongBox W i m → (fanAboveHumpLongLow l m : ℝ) ≤ fanAboveHumpLongEv W i l
  | [], m, i, _, _ => by simp [fanAboveHumpLongLow, fanAboveHumpLongEv]
  | a :: l, [], i, h, _ => by simp at h
  | a :: l, b :: m, i, h, hb => by
    have ih := fanAboveHumpLong_low l m (i + 1) (by simpa using h) hb.2
    simp only [fanAboveHumpLongLow, fanAboveHumpLongEv]
    push_cast
    refine add_le_add ?_ ih
    split_ifs with h0
    · exact mul_le_mul_of_nonneg_left hb.1.1 (by exact_mod_cast h0)
    · exact mul_le_mul_of_nonpos_left hb.1.2 (by exact_mod_cast (not_le.1 h0).le)

/-- A mean of the forms is at least the least of them. -/
theorem fanAboveHumpLong_mean {z : ℝ} : ∀ (ks : List ℕ) (fs : List (List ℤ)), (∀ f ∈ fs, z ≤ fanAboveHumpLongEv W 0 f) → (fanAboveHumpLongTot ks fs : ℝ) * z ≤ fanAboveHumpLongEv W 0 (fanAboveHumpLongMix ks fs)
  | [], fs, _ => by simp [fanAboveHumpLongTot, fanAboveHumpLongMix, fanAboveHumpLongEv]
  | k :: ks, [], _ => by simp [fanAboveHumpLongTot, fanAboveHumpLongMix, fanAboveHumpLongEv]
  | k :: ks, f :: fs, h => by
    have ih := fanAboveHumpLong_mean ks fs fun g hg => h g (List.mem_cons_of_mem _ hg)
    have a := mul_le_mul_of_nonneg_left (h f List.mem_cons_self) (Nat.cast_nonneg (α := ℝ) k)
    simp only [fanAboveHumpLongTot, fanAboveHumpLongMix, fanAboveHumpLong_add, fanAboveHumpLong_mul]
    push_cast; linarith

/-- Conditions may be added with multipliers. -/
theorem fanAboveHumpLong_right : ∀ (ks : List ℕ) (gs : List (List ℤ × ℤ)), (∀ g ∈ gs, fanAboveHumpLongEv W 0 g.1 ≤ g.2) → fanAboveHumpLongEv W 0 (fanAboveHumpLongMix ks (gs.map Prod.fst)) ≤ fanAboveHumpLongRight ks gs
  | [], gs, _ => by simp [fanAboveHumpLongRight, fanAboveHumpLongMix, fanAboveHumpLongEv]
  | k :: ks, [], _ => by simp [fanAboveHumpLongRight, fanAboveHumpLongMix, fanAboveHumpLongEv]
  | k :: ks, g :: gs, h => by
    have ih := fanAboveHumpLong_right ks gs fun g hg => h g (List.mem_cons_of_mem _ hg)
    have a := mul_le_mul_of_nonneg_left (h g List.mem_cons_self) (Nat.cast_nonneg (α := ℝ) k)
    simp only [fanAboveHumpLongRight, List.map_cons, fanAboveHumpLongMix, fanAboveHumpLong_add, fanAboveHumpLong_mul]
    push_cast; linarith

/-- **One leaf against one tour**: `P` are the walks to choose from, `acc` what is paid before, `T` the tour, `R` the conditions, `q` the multipliers. -/
def fanAboveHumpLongFits (bn bd : ℕ) (box : List (ℤ × ℤ)) (R : List (List ℤ × ℤ)) (acc : List ℤ) (P : List (List ℤ)) (T : List ℤ) (q : List ℕ × List ℕ) : Bool :=
  let L : ℤ := fanAboveHumpLongTot q.1 P
  let F := fanAboveHumpLongAdd (fanAboveHumpLongAdd (fanAboveHumpLongMul (L * bn) T) (fanAboveHumpLongMul (-(L * bd)) acc)) (fanAboveHumpLongAdd (fanAboveHumpLongMul (-bd) (fanAboveHumpLongMix q.1 P)) (fanAboveHumpLongMix q.2 (R.map Prod.fst)))
  decide (0 < L) && decide (F.length ≤ box.length) && decide (fanAboveHumpLongRight q.2 R ≤ fanAboveHumpLongLow F box)

/-- What the check of one leaf against one tour says: `z` is at most each of the walks. -/
theorem fanAboveHumpLong_fits {bn bd : ℕ} {box : List (ℤ × ℤ)} {R : List (List ℤ × ℤ)} {acc T : List ℤ} {P : List (List ℤ)} {q : List ℕ × List ℕ} {z : ℝ} (h : fanAboveHumpLongFits bn bd box R acc P T q = true) (hb : FanAboveHumpLongBox W 0 box)
    (hR : ∀ g ∈ R, fanAboveHumpLongEv W 0 g.1 ≤ g.2) (hz : ∀ f ∈ P, z ≤ fanAboveHumpLongEv W 0 f) : bd * (fanAboveHumpLongEv W 0 acc + z) ≤ bn * fanAboveHumpLongEv W 0 T := by
  simp only [fanAboveHumpLongFits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨L0, hl⟩, h⟩ := h
  have a := fanAboveHumpLong_low _ _ 0 hl hb
  simp only [fanAboveHumpLong_add, fanAboveHumpLong_mul] at a
  have b := fanAboveHumpLong_right q.2 R hR
  have d := mul_le_mul_of_nonneg_left (fanAboveHumpLong_mean q.1 P hz) (Nat.cast_nonneg (α := ℝ) bd)
  have h' : (fanAboveHumpLongRight q.2 R : ℝ) ≤ _ := Int.cast_le.2 h
  have L1 : (0 : ℝ) < fanAboveHumpLongTot q.1 P := by exact_mod_cast L0
  push_cast at a
  refine le_of_mul_le_mul_left ?_ L1
  nlinarith [h'.trans a]

end Forms

/-! ## Walks on the ladder as lists -/

section Walks

/-- The number of the link between two neighbours: rung `i` has the number `3 i`, the side links of gap `j` have `3 j + 1` (side `false`) and `3 j + 2`. -/
def fanAboveHumpLongLink (p q : FanAboveHumpLongNode) : ℕ := if p.2 = q.2 then 3 * p.2 else 3 * min p.2 q.2 + if p.1 then 2 else 1

/-- Two nodes are neighbours. -/
def fanAboveHumpLongNear (n : ℕ) (p q : FanAboveHumpLongNode) : Bool :=
  decide ((q.1 = !p.1) ∧ q.2 = p.2 ∧ p.2 ≤ n) || decide (q.1 = p.1 ∧ q.2 = p.2 + 1 ∧ q.2 ≤ n) || decide (q.1 = p.1 ∧ p.2 = q.2 + 1 ∧ p.2 ≤ n)

/-- A list of nodes is a walk. -/
def fanAboveHumpLongWalk (n : ℕ) : List FanAboveHumpLongNode → Bool
  | [] => false
  | [p] => decide (p.2 ≤ n)
  | p :: q :: l => fanAboveHumpLongNear n p q && fanAboveHumpLongWalk n (q :: l)

/-- The price of a walk as a form. -/
def fanAboveHumpLongPay : List FanAboveHumpLongNode → List ℤ
  | p :: q :: l => fanAboveHumpLongAdd (fanAboveHumpLongUnit (fanAboveHumpLongLink p q)) (fanAboveHumpLongPay (q :: l))
  | _ => []

/-- The link number `e` has an end in the list `S`. -/
def fanAboveHumpLongTouch (S : List FanAboveHumpLongNode) (e : ℕ) : Bool :=
  S.any fun x => decide (x.2 = e / 3 ∧ (e % 3 = 0 ∨ (x.1 = decide (e % 3 = 2)))) || decide (x.2 = e / 3 + 1 ∧ e % 3 ≠ 0 ∧ x.1 = decide (e % 3 = 2))

/-- Only links with an end in `S` occur in the form. -/
def fanAboveHumpLongSeen (S : List FanAboveHumpLongNode) : ℕ → List ℤ → Bool
  | _, [] => true
  | i, a :: l => (decide (a = 0) || fanAboveHumpLongTouch S i) && fanAboveHumpLongSeen S (i + 1) l

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {n : ℕ} {c : Bool → ℕ → V} {w w' : Sym2 V → ℝ}

/-- Four times the weight of the link number `e`. -/
noncomputable def fanAboveHumpLongWeight (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (e : ℕ) : ℝ :=
  4 * if e % 3 = 0 then rungsRung c w (e / 3) else rungsSide c w (decide (e % 3 = 2)) (e / 3)

/-- The weight with the number of rung `i`. -/
theorem fanAboveHumpLong_rung (i : ℕ) : fanAboveHumpLongWeight c w (3 * i) = 4 * rungsRung c w i := by
  unfold fanAboveHumpLongWeight
  rw [ite_eq_left (by omega), show 3 * i / 3 = i by omega]

/-- The weight with the number of a side link. -/
theorem fanAboveHumpLong_side (a : Bool) (j : ℕ) : fanAboveHumpLongWeight c w (3 * j + if a then 2 else 1) = 4 * rungsSide c w a j := by
  unfold fanAboveHumpLongWeight
  cases a
  · rw [ite_eq_right (by simp only [Bool.false_eq_true, ite_false]; omega)]
    simp only [Bool.false_eq_true, ite_false]
    rw [show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega]; rfl
  · rw [ite_eq_right (by simp only [ite_true]; omega)]
    simp only [ite_true]
    rw [show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]; rfl

/-- Neighbours are joined by a link, and its weight has the right number. -/
theorem fanAboveHumpLong_near (H : RungsLadder G B n c) {p q : FanAboveHumpLongNode} (h : fanAboveHumpLongNear n p q = true) :
    BranchLink G B (c p.1 p.2) (c q.1 q.2) ∧ 4 * w s(c p.1 p.2, c q.1 q.2) = fanAboveHumpLongWeight c w (fanAboveHumpLongLink p q) := by
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := q
  simp only [fanAboveHumpLongNear, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩) | ⟨rfl, rfl, h⟩
  · refine ⟨H.rung a h, ?_⟩
    simp only [fanAboveHumpLongLink, ite_true]
    rw [fanAboveHumpLong_rung]
    exact congrArg (4 * ·) (rungs_rung (c := c) w a _)
  · refine ⟨H.side b (by simpa using h), ?_⟩
    have e : fanAboveHumpLongLink (b, i) (b, i + 1) = 3 * i + if b then 2 else 1 := by simp [fanAboveHumpLongLink]
    rw [e, fanAboveHumpLong_side]; rfl
  · refine ⟨looks_symm (H.side b (by simpa using h)), ?_⟩
    have e : fanAboveHumpLongLink (b, j + 1) (b, j) = 3 * j + if b then 2 else 1 := by simp [fanAboveHumpLongLink]
    rw [e, fanAboveHumpLong_side, show s(c b (j + 1), c b j) = s(c b j, c b (j + 1)) from Sym2.eq_swap]; rfl

/-- The nodes of the graph on a list. -/
def fanAboveHumpLongMap (c : Bool → ℕ → V) (l : List FanAboveHumpLongNode) : List V := l.map fun x => c x.1 x.2

/-- A checked list is a walk of the graph. -/
theorem fanAboveHumpLong_walk (H : RungsLadder G B n c) : ∀ {l : List FanAboveHumpLongNode} {p q : FanAboveHumpLongNode}, fanAboveHumpLongWalk n l = true → l.head? = some p → l.getLast? = some q → LooksWay G B (c p.1 p.2) (c q.1 q.2) (fanAboveHumpLongMap c l)
  | [], _, _, h, _, _ => by simp [fanAboveHumpLongWalk] at h
  | [x], p, q, h, h1, h2 => by
    obtain rfl : x = p := by simpa using h1
    obtain rfl : x = q := by simpa using h2
    have k : x.2 ≤ n := by simpa [fanAboveHumpLongWalk] using h
    exact ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by
      obtain rfl : v = c x.1 x.2 := by simpa [fanAboveHumpLongMap] using hv
      exact H.node _ k⟩
  | x :: y :: l, p, q, h, h1, h2 => by
    obtain rfl : x = p := by simpa using h1
    simp only [fanAboveHumpLongWalk, Bool.and_eq_true] at h
    have ih := fanAboveHumpLong_walk H (l := y :: l) (p := y) (q := q) h.2 rfl (by simpa using h2)
    exact (rungs_pair (fanAboveHumpLong_near (w := fun _ => 0) H h.1).1).glue ih

/-- The price of a checked walk is the value of its form. -/
theorem fanAboveHumpLong_pay (H : RungsLadder G B n c) : ∀ {l : List FanAboveHumpLongNode}, fanAboveHumpLongWalk n l = true → 4 * walkWeight w (fanAboveHumpLongMap c l) = fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 (fanAboveHumpLongPay l)
  | [], h => by simp [fanAboveHumpLongWalk] at h
  | [x], _ => by simp [fanAboveHumpLongMap, fanAboveHumpLongPay, fanAboveHumpLongEv, walkWeight]
  | x :: y :: l, h => by
    simp only [fanAboveHumpLongWalk, Bool.and_eq_true] at h
    have ih := fanAboveHumpLong_pay H (l := y :: l) h.2
    rw [fanAboveHumpLongPay, fanAboveHumpLong_add, fanAboveHumpLong_unit, ← ih, Nat.zero_add, ← (fanAboveHumpLong_near H h.1).2]
    simp only [fanAboveHumpLongMap, List.map_cons, walkWeight]; ring

/-- Seen forms have the same value for weights that agree on the links at `S`. -/
theorem fanAboveHumpLong_seen {S : List FanAboveHumpLongNode} (hw : ∀ x ∈ S, ∀ e, c x.1 x.2 ∈ e → w e = w' e) : ∀ (f : List ℤ) (i : ℕ), fanAboveHumpLongSeen S i f = true →
    fanAboveHumpLongEv (fanAboveHumpLongWeight c w) i f = fanAboveHumpLongEv (fanAboveHumpLongWeight c w') i f
  | [], _, _ => rfl
  | a :: l, i, h => by
    simp only [fanAboveHumpLongSeen, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [fanAboveHumpLongEv, fanAboveHumpLong_seen hw l (i + 1) h.2]
    rcases h.1 with rfl | h
    · simp
    congr 2
    simp only [fanAboveHumpLongTouch, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨b, j⟩, hS, h⟩ := h
    have k := hw _ hS
    unfold fanAboveHumpLongWeight
    rcases h with ⟨rfl, h⟩ | ⟨h1, h0, h2⟩
    · by_cases h0 : i % 3 = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
        congr 1
        exact k _ (by cases b <;> simp)
      · rw [ite_eq_right h0, ite_eq_right h0]
        have h2 := h.resolve_left h0
        dsimp only at h2 k
        rw [← h2]
        congr 1
        exact k _ (by simp)
    · rw [ite_eq_right h0, ite_eq_right h0]
      dsimp only at h1 h2 k
      rw [← h2]
      congr 1
      exact k _ (by rw [h1]; simp)

end Walks

/-! ## Rules as trees, and the check -/

section Trees

/-- **A rule**: choose the cheapest of some walks to the end; or follow a walk and go on; or compare a form in the seen weights with a number. -/
inductive FanAboveHumpLongTree
  | stop (walks : List (List FanAboveHumpLongNode)) (cert : List (List ℕ × List ℕ))
  | go (walk : List FanAboveHumpLongNode) (next : FanAboveHumpLongTree)
  | ask (f : List ℤ) (r : ℤ) (yes no : FanAboveHumpLongTree)

/-- One leaf against all tours: for each tour one of the multipliers in the list fits. -/
def fanAboveHumpLongFitsAll (bn bd : ℕ) (box : List (ℤ × ℤ)) (R : List (List ℤ × ℤ)) (acc : List ℤ) (P : List (List ℤ)) (Ts : List (List ℤ)) (qs : List (List ℕ × List ℕ)) : Bool :=
  Ts.all fun T => qs.any fun q => fanAboveHumpLongFits bn bd box R acc P T q

/-- All nodes. -/
def fanAboveHumpLongNodes (n : ℕ) : List FanAboveHumpLongNode := (List.range (n + 1)).flatMap fun i => [(false, i), (true, i)]

/-- **The check of a rule** against the tours `Ts` to the node `t`: `S` are the visited nodes, `p` is the place of the robot, `acc` what it has paid, `R` what the tests have shown. -/
def fanAboveHumpLongCheck (n bn bd : ℕ) (box : List (ℤ × ℤ)) (Ts : List (List ℤ)) (t : FanAboveHumpLongNode) : FanAboveHumpLongTree → List FanAboveHumpLongNode → FanAboveHumpLongNode → List ℤ → List (List ℤ × ℤ) → Bool
  | .stop walks cert, S, p, acc, R =>
    !walks.isEmpty && walks.all (fun l => fanAboveHumpLongWalk n l && decide (l.head? = some p) && decide (l.getLast? = some t) && fanAboveHumpLongSeen S 0 (fanAboveHumpLongPay l) && (fanAboveHumpLongNodes n).all fun x => decide (x ∈ S) || decide (x ∈ l)) &&
      fanAboveHumpLongFitsAll bn bd box R acc (walks.map fanAboveHumpLongPay) Ts cert
  | .go l next, S, p, acc, R =>
    match l.getLast? with
    | none => false
    | some q => fanAboveHumpLongWalk n l && decide (l.head? = some p) && fanAboveHumpLongCheck n bn bd box Ts t next (l ++ S) q (fanAboveHumpLongAdd acc (fanAboveHumpLongPay l)) R
  | .ask f r yes no, S, p, acc, R =>
    fanAboveHumpLongSeen S 0 f && fanAboveHumpLongCheck n bn bd box Ts t yes S p acc ((f, r) :: R) && fanAboveHumpLongCheck n bn bd box Ts t no S p acc ((fanAboveHumpLongMul (-1) f, -r) :: R)

/-- Each tour has multipliers that fit. -/
theorem fanAboveHumpLong_fits_all {bn bd : ℕ} {box : List (ℤ × ℤ)} {R : List (List ℤ × ℤ)} {acc : List ℤ} {P : List (List ℤ)} {Ts : List (List ℤ)} {qs : List (List ℕ × List ℕ)} (h : fanAboveHumpLongFitsAll bn bd box R acc P Ts qs = true) {T : List ℤ} (hT : T ∈ Ts) :
    ∃ q, fanAboveHumpLongFits bn bd box R acc P T q = true := by
  obtain ⟨q, -, hq⟩ := List.any_eq_true.1 (List.all_eq_true.1 h T hT)
  exact ⟨q, hq⟩

/-- The list of nodes contains each node. -/
theorem fanAboveHumpLong_nodes {n : ℕ} {x : FanAboveHumpLongNode} (h : x.2 ≤ n) : x ∈ fanAboveHumpLongNodes n := by
  obtain ⟨a, i⟩ := x
  simp only [fanAboveHumpLongNodes, List.mem_flatMap, List.mem_range]
  exact ⟨i, Nat.lt_succ_of_le h, by cases a <;> simp⟩

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {n : ℕ} {c : Bool → ℕ → V}

/-- The cheapest of the tours `Ts`. -/
noncomputable def fanAboveHumpLongLeast (Ts : List (List ℤ)) (W : ℕ → ℝ) : ℝ := ⨅ j : Fin Ts.length, fanAboveHumpLongEv W 0 (Ts.get j)

/-- The cheapest tour is at most each tour. -/
theorem fanAboveHumpLong_least {Ts : List (List ℤ)} {W : ℕ → ℝ} {T : List ℤ} (hT : T ∈ Ts) : fanAboveHumpLongLeast Ts W ≤ fanAboveHumpLongEv W 0 T := by
  obtain ⟨j, rfl⟩ := List.get_of_mem hT
  exact ciInf_le (Set.finite_range _).bddBelow j

/-- A lower bound of all tours is one of the cheapest. -/
theorem fanAboveHumpLong_least_ge {Ts : List (List ℤ)} {W : ℕ → ℝ} {z : ℝ} (h0 : Ts ≠ []) (h : ∀ T ∈ Ts, z ≤ fanAboveHumpLongEv W 0 T) : z ≤ fanAboveHumpLongLeast Ts W := by
  have : Nonempty (Fin Ts.length) := ⟨⟨0, List.length_pos_iff.2 h0⟩⟩
  exact le_ciInf fun j => h _ (List.get_mem _ _)

/-- **A checked rule is a plan** with ratio `bn / bd` against the cheapest of the tours `Ts`. -/
theorem fanAboveHumpLong_sound (H : RungsLadder G B n c) {bn bd : ℕ} (bn0 : 0 < bn) (bd0 : 0 < bd) {box : List (ℤ × ℤ)} {Ts : List (List ℤ)} (h0 : Ts ≠ []) {t : FanAboveHumpLongNode} : ∀ (T : FanAboveHumpLongTree) (S : List FanAboveHumpLongNode) (p : FanAboveHumpLongNode) (acc : List ℤ) (R : List (List ℤ × ℤ)) (Kn : (Sym2 V → ℝ) → Prop),
    fanAboveHumpLongCheck n bn bd box Ts t T S p acc R = true → (∀ w w', Kn w → Kn w' → ∀ x ∈ S, ∀ e, c x.1 x.2 ∈ e → w e = w' e) → (∀ w, Kn w → FanAboveHumpLongBox (fanAboveHumpLongWeight c w) 0 box) →
    (∀ w, Kn w → ∀ g ∈ R, fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 g.1 ≤ g.2) →
    FanAboveEndPlan G B Kn (c p.1 p.2) (c t.1 t.2) (fun v => ∃ x : FanAboveHumpLongNode, x.2 ≤ n ∧ x ∉ S ∧ v = c x.1 x.2) fun w =>
      ((bn : ℝ) / bd * fanAboveHumpLongLeast Ts (fanAboveHumpLongWeight c w) - fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 acc) / 4
  | .stop walks cert, S, p, acc, R, Kn, h, hS, hb, hR => by
    simp only [fanAboveHumpLongCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, Bool.or_eq_true] at h
    obtain ⟨⟨ne, hw⟩, hf⟩ := h
    obtain ⟨l, hl, small⟩ : ∃ l ∈ walks, ∀ w, Kn w → ∀ l' ∈ walks, fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 (fanAboveHumpLongPay l) ≤ fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 (fanAboveHumpLongPay l') := by
      by_cases k : ∃ w, Kn w
      · obtain ⟨w₀, k⟩ := k
        obtain ⟨l, hl, hm⟩ := Set.exists_min_image {l | l ∈ walks} (fun l => fanAboveHumpLongEv (fanAboveHumpLongWeight c w₀) 0 (fanAboveHumpLongPay l)) (List.finite_toSet walks) (List.exists_mem_of_ne_nil _ ne)
        refine ⟨l, hl, fun w hw' l' hl' => ?_⟩
        rw [fanAboveHumpLong_seen (hS w w₀ hw' k) _ 0 (hw l hl).1.2, fanAboveHumpLong_seen (hS w w₀ hw' k) _ 0 (hw l' hl').1.2]
        exact hm l' hl'
      · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ ne
        exact ⟨l, hl, fun w hw' => absurd ⟨w, hw'⟩ k⟩
    obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, -⟩, w5⟩ := hw l hl
    refine fanAboveEnd_fixed (fanAboveHumpLong_walk H w1 w2 w3) (fun v hv => ?_) fun w hw' => ?_
    · obtain ⟨x, hx, hxS, rfl⟩ := hv
      exact List.mem_map.2 ⟨x, (w5 x (fanAboveHumpLong_nodes hx)).resolve_left hxS, rfl⟩
    · have pay := fanAboveHumpLong_pay (w := w) H w1
      have d0 : (0 : ℝ) < bd := Nat.cast_pos.2 bd0
      have n0 : (0 : ℝ) < bn := Nat.cast_pos.2 bn0
      have key : (bd : ℝ) * (fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 acc + fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 (fanAboveHumpLongPay l)) / bn ≤ fanAboveHumpLongLeast Ts (fanAboveHumpLongWeight c w) :=
        fanAboveHumpLong_least_ge h0 fun T hT => by
          obtain ⟨q, hq⟩ := fanAboveHumpLong_fits_all hf hT
          rw [div_le_iff₀ n0, mul_comm _ (bn : ℝ)]
          exact fanAboveHumpLong_fits hq (hb w hw') (hR w hw') fun f hf' => by
            obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hf'
            exact small w hw' l' hl'
      have last : fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 acc + fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 (fanAboveHumpLongPay l) ≤ (bn : ℝ) / bd * fanAboveHumpLongLeast Ts (fanAboveHumpLongWeight c w) := by
        rw [div_le_iff₀ n0] at key
        rw [div_mul_eq_mul_div, le_div_iff₀ d0]; linarith
      linarith
  | .go l next, S, p, acc, R, Kn, h, hS, hb, hR => by
    rw [fanAboveHumpLongCheck] at h
    rcases hq : l.getLast? with _ | q
    · simp [hq] at h
    simp only [hq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine fanAboveEnd_after (fanAboveHumpLong_walk H h1 h2 hq) (U₁ := fun v => ∃ x : FanAboveHumpLongNode, x.2 ≤ n ∧ x ∉ l ++ S ∧ v = c x.1 x.2) (fun ν => ?_) fun v hv => ?_
    · refine (fanAboveHumpLong_sound H bn0 bd0 h0 next (l ++ S) q _ R _ h3 (fun w w' hw hw' x hx e he => ?_) (fun w hw => hb w hw.1) fun w hw => hR w hw.1).mono (fun w hw => hw) (fun v hv => hv) fun w _ => ?_
      · rcases List.mem_append.1 hx with hx | hx
        · have m : c x.1 x.2 ∈ fanAboveHumpLongMap c l := List.mem_map.2 ⟨x, hx, rfl⟩
          rw [hw.2 e ⟨_, m, he⟩, hw'.2 e ⟨_, m, he⟩]
        · exact hS w w' hw.1 hw'.1 x hx e he
      · have pay := fanAboveHumpLong_pay (w := w) H h1
        rw [fanAboveHumpLong_add]; linarith
    · obtain ⟨x, hx, hxS, rfl⟩ := hv
      by_cases hl : x ∈ l
      · exact Or.inl (List.mem_map.2 ⟨x, hl, rfl⟩)
      · exact Or.inr ⟨x, hx, by simp [hl, hxS], rfl⟩
  | .ask f r yes no, S, p, acc, R, Kn, h, hS, hb, hR => by
    simp only [fanAboveHumpLongCheck, Bool.and_eq_true] at h
    obtain ⟨⟨hf, h1⟩, h2⟩ := h
    by_cases k : ∃ w, Kn w ∧ fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 f ≤ r
    · obtain ⟨w₀, k0, k⟩ := k
      refine fanAboveHumpLong_sound H bn0 bd0 h0 yes S p acc _ Kn h1 hS hb fun w hw g hg => ?_
      rcases List.mem_cons.1 hg with rfl | hg
      · rw [fanAboveHumpLong_seen (hS w w₀ hw k0) _ 0 hf]; exact k
      · exact hR w hw g hg
    · refine fanAboveHumpLong_sound H bn0 bd0 h0 no S p acc _ Kn h2 hS hb fun w hw g hg => ?_
      rcases List.mem_cons.1 hg with rfl | hg
      · have k' : ¬ fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 f ≤ r := fun a => k ⟨w, hw, a⟩
        rw [fanAboveHumpLong_mul]; push_cast; linarith [not_le.1 k']
      · exact hR w hw g hg

end Trees

/-! ## All tours -/

section Tours

/-- A tour has at least the passages of `T`. -/
def fanAboveHumpLongBelow : List ℕ → List ℕ → Bool
  | [], _ => true
  | a :: l, b :: m => Nat.ble a b && fanAboveHumpLongBelow l m
  | _ :: _, [] => false

/-- The two ends of the link number `e`. -/
def fanAboveHumpLongEnds (e : ℕ) : FanAboveHumpLongNode × FanAboveHumpLongNode :=
  if e % 3 = 0 then ((false, e / 3), (true, e / 3)) else ((decide (e % 3 = 2), e / 3), (decide (e % 3 = 2), e / 3 + 1))

/-- **A cut**: some nodes `U`, not none and not all, and links `D` such that each other link has both ends in `U` or none. -/
def fanAboveHumpLongCut (n : ℕ) (q : List FanAboveHumpLongNode × List ℕ) : Bool :=
  (fanAboveHumpLongNodes n).any (fun x => decide (x.2 ≤ n) && decide (x ∈ q.1)) && (fanAboveHumpLongNodes n).any (fun x => decide (x.2 ≤ n) && decide (x ∉ q.1)) &&
    (List.range (3 * n + 1)).all fun e => decide (e ∈ q.2) || decide ((fanAboveHumpLongEnds e).1 ∈ q.1 ↔ (fanAboveHumpLongEnds e).2 ∈ q.1)

/-- The check of one list of passages: it has at least the passages of one of the tours `Ts`, or it does not pass one of the cuts. -/
def fanAboveHumpLongFinal (Ts : List (List ℕ)) (cuts : List (List FanAboveHumpLongNode × List ℕ)) (v : List ℕ) : Bool :=
  (cuts.any fun q => q.2.all fun e => Nat.beq (v.getD e 0) 0) || Ts.any fun T => fanAboveHumpLongBelow T v

/-- How often the node is an end of the tour. -/
def fanAboveHumpLongInd (s t x : FanAboveHumpLongNode) : ℕ := (if x = s then 1 else 0) + if x = t then 1 else 0

/-- **All lists of passages** with at most two of each link and the right parities, column after column; `a`, `b` are the passages of the two links before column `i`. -/
def fanAboveHumpLongScan (s t : FanAboveHumpLongNode) : ℕ → (List ℕ → Bool) → ℕ → ℕ → ℕ → Bool
  | 0, chk, i, a, b => [0, 1, 2].all fun r => Nat.beq ((r + a + fanAboveHumpLongInd s t (false, i)) % 2) 1 || Nat.beq ((r + b + fanAboveHumpLongInd s t (true, i)) % 2) 1 || chk [r]
  | d + 1, chk, i, a, b => [0, 1, 2].all fun r => [0, 1, 2].all fun f => Nat.beq ((r + a + f + fanAboveHumpLongInd s t (false, i)) % 2) 1 ||
      [0, 1, 2].all fun g => Nat.beq ((r + b + g + fanAboveHumpLongInd s t (true, i)) % 2) 1 || fanAboveHumpLongScan s t d (fun l => chk (r :: f :: g :: l)) (i + 1) f g

/-- The passages from column `i` on, as a list. -/
def fanAboveHumpLongList (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, i => [n i]
  | d + 1, i => n i :: m false i :: m true i :: fanAboveHumpLongList m n d (i + 1)

variable {m : Bool → ℕ → ℕ} {k : ℕ → ℕ} {n : ℕ} {s t : FanAboveHumpLongNode}

/-- The number of links. -/
theorem fanAboveHumpLong_length : ∀ d i, (fanAboveHumpLongList m k d i).length = 3 * d + 1
  | 0, i => rfl
  | d + 1, i => by simp only [fanAboveHumpLongList, List.length_cons, fanAboveHumpLong_length d]; omega

/-- The passages of a rung in the list. -/
theorem fanAboveHumpLong_get_rung : ∀ d i j, j ≤ d → (fanAboveHumpLongList m k d i).getD (3 * j) 0 = k (i + j)
  | 0, i, 0, _ => rfl
  | d + 1, i, 0, _ => rfl
  | 0, i, j + 1, h => by omega
  | d + 1, i, j + 1, h => by
    rw [show i + (j + 1) = i + 1 + j by omega, ← fanAboveHumpLong_get_rung d (i + 1) j (by omega), show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by omega]
    simp only [fanAboveHumpLongList, List.getD_cons_succ]

/-- The passages of a side link in the list. -/
theorem fanAboveHumpLong_get_side (a : Bool) : ∀ d i j, j < d → (fanAboveHumpLongList m k d i).getD (3 * j + if a then 2 else 1) 0 = m a (i + j)
  | 0, i, j, h => by omega
  | d + 1, i, 0, _ => by cases a <;> rfl
  | d + 1, i, j + 1, h => by
    rw [show i + (j + 1) = i + 1 + j by omega, ← fanAboveHumpLong_get_side a d (i + 1) j (by omega), show 3 * (j + 1) + (if a then 2 else 1) = 3 * j + (if a then 2 else 1) + 1 + 1 + 1 by omega]
    simp only [fanAboveHumpLongList, List.getD_cons_succ]

/-- The scan contains the passages of each tour. -/
theorem fanAboveHumpLong_scan (u : FanAboveHumpUse n s t m k) (k2 : ∀ i, k i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) : ∀ d (chk : List ℕ → Bool) i, i + d = n →
    fanAboveHumpLongScan s t d chk i (if i = 0 then 0 else m false (i - 1)) (if i = 0 then 0 else m true (i - 1)) = true → chk (fanAboveHumpLongList m k d i) = true := by
  have mem : ∀ {r : ℕ}, r ≤ 2 → r ∈ [0, 1, 2] := fun {r} h => by simp; omega
  have par : ∀ a i, (k i + (if i = 0 then 0 else m a (i - 1)) + m a i + fanAboveHumpLongInd s t (a, i)) % 2 = 0 := fun a i => by
    have := Nat.even_iff.1 (u.even (a, i))
    unfold fanStatesDeg at this
    unfold fanAboveHumpLongInd
    dsimp only at this ⊢
    omega
  intro d
  induction d with
  | zero =>
    intro chk i hi h
    have h1 := List.all_eq_true.1 h (k i) (mem (k2 i))
    have z : ∀ a, m a i = 0 := fun a => by
      by_contra k'
      exact absurd (u.inside.1 a i k') (by omega)
    have p1 := par false i
    have p2 := par true i
    rw [z] at p1 p2
    simp only [Bool.or_eq_true, Nat.beq_eq] at h1
    exact (h1.resolve_left (by omega))
  | succ d ih =>
    intro chk i hi h
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 h (k i) (mem (k2 i))) (m false i) (mem (m2 _ _))
    have p1 := par false i
    have p2 := par true i
    simp only [Bool.or_eq_true, Nat.beq_eq] at h1
    have h2 := List.all_eq_true.1 (h1.resolve_left (by omega)) (m true i) (mem (m2 _ _))
    simp only [Bool.or_eq_true, Nat.beq_eq] at h2
    exact ih _ (i + 1) (by omega) (by simpa using h2.resolve_left (by omega))

/-- A tour passes each cut. -/
theorem fanAboveHumpLong_cut (u : FanAboveHumpUse n s t m k) {q : List FanAboveHumpLongNode × List ℕ} (hq : fanAboveHumpLongCut n q = true) : (q.2.all fun e => Nat.beq ((fanAboveHumpLongList m k n 0).getD e 0) 0) = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  simp only [List.all_eq_true, Nat.beq_eq] at h
  obtain ⟨U, D⟩ := q
  simp only [fanAboveHumpLongCut, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range] at hq
  obtain ⟨⟨⟨⟨a₁, i₁⟩, -, h1, h2⟩, ⟨⟨a₂, i₂⟩, -, h3, h4⟩⟩, h5⟩ := hq
  have h6 : ∀ e < 3 * n + 1, (fanAboveHumpLongList m k n 0).getD e 0 = 0 ∨ ((fanAboveHumpLongEnds e).1 ∈ U ↔ (fanAboveHumpLongEnds e).2 ∈ U) := fun e he => (h5 e he).imp (h e) id
  have cl : FanStatesClosed m k fun a i => (a, i) ∈ U := by
    refine ⟨fun a j hj => ?_, fun i hi' => ?_⟩
    · have jn := u.inside.1 a j hj
      have g := fanAboveHumpLong_get_side (m := m) (k := k) a n 0 j jn
      rw [Nat.zero_add] at g
      have e := (h6 (3 * j + if a then 2 else 1) (by split_ifs <;> omega)).resolve_left (by rw [g]; exact hj)
      have en : fanAboveHumpLongEnds (3 * j + if a then 2 else 1) = ((a, j), (a, j + 1)) := by
        unfold fanAboveHumpLongEnds
        cases a
        · simp only [Bool.false_eq_true, ite_false]
          rw [show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega]; rfl
        · simp only [ite_true]
          rw [show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]; rfl
      rw [en] at e; exact e
    · have jn := u.inside.2 i hi'
      have g := fanAboveHumpLong_get_rung (m := m) (k := k) n 0 i jn
      rw [Nat.zero_add] at g
      have e := (h6 (3 * i) (by omega)).resolve_left (by rw [g]; exact hi')
      have en : fanAboveHumpLongEnds (3 * i) = ((false, i), (true, i)) := by
        unfold fanAboveHumpLongEnds
        rw [ite_eq_left (by omega), show 3 * i / 3 = i by omega]
      rw [en] at e; exact e
  exact h4 ((u.all _ cl a₁ i₁ a₂ i₂ h1 h3).1 h2)

/-- More passages cost more. -/
theorem fanAboveHumpLong_below {W : ℕ → ℝ} : ∀ (T v : List ℕ) (i : ℕ), fanAboveHumpLongBelow T v = true → (∀ j < v.length, 0 ≤ W (i + j)) → fanAboveHumpLongEv W i (T.map (Nat.cast : ℕ → ℤ)) ≤ fanAboveHumpLongEv W i (v.map (Nat.cast : ℕ → ℤ))
  | [], [], i, _, _ => le_rfl
  | [], b :: m, i, _, h => by
    have ih := fanAboveHumpLong_below (W := W) [] m (i + 1) (by simp [fanAboveHumpLongBelow]) fun j hj => by
      rw [show i + 1 + j = i + (j + 1) by omega]; exact h _ (by simpa using hj)
    have a := h 0 (by simp)
    simp only [fanAboveHumpLongEv, List.map_cons] at ih ⊢
    push_cast
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) a) ih
  | a :: l, [], i, h, _ => by simp [fanAboveHumpLongBelow] at h
  | a :: l, b :: m, i, h', h => by
    simp only [fanAboveHumpLongBelow, Bool.and_eq_true, Nat.ble_eq] at h'
    have ih := fanAboveHumpLong_below (W := W) l m (i + 1) h'.2 fun j hj => by
      rw [show i + 1 + j = i + (j + 1) by omega]; exact h _ (by simpa using hj)
    simp only [fanAboveHumpLongEv, List.map_cons]
    exact add_le_add (mul_le_mul_of_nonneg_right (Int.cast_le.2 (Int.ofNat_le.2 h'.1)) (h 0 (by simp))) ih

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V} {w : Sym2 V → ℝ}

/-- The price of the passages is the value of their form. -/
theorem fanAboveHumpLong_cost : ∀ d i, fanAboveHumpLongEv (fanAboveHumpLongWeight c w) (3 * i) ((fanAboveHumpLongList m k d i).map (Nat.cast : ℕ → ℤ)) =
    4 * (∑ j ∈ Finset.range d, ((m false (i + j) : ℝ) * rungsSide c w false (i + j) + (m true (i + j) : ℝ) * rungsSide c w true (i + j)) + ∑ j ∈ Finset.range (d + 1), (k (i + j) : ℝ) * rungsRung c w (i + j))
  | 0, i => by
    simp only [fanAboveHumpLongList, List.map_cons, List.map_nil, fanAboveHumpLongEv, fanAboveHumpLong_rung, Finset.range_zero, Finset.sum_empty, Nat.zero_add, Finset.sum_range_one, Nat.add_zero]
    push_cast; ring
  | d + 1, i => by
    have ih := fanAboveHumpLong_cost d (i + 1)
    have s1 := fanAboveHumpLong_side (c := c) (w := w) false i
    have s2 := fanAboveHumpLong_side (c := c) (w := w) true i
    simp only [Bool.false_eq_true, ite_false, ite_true] at s1 s2
    simp only [fanAboveHumpLongList, List.map_cons, fanAboveHumpLongEv, fanAboveHumpLong_rung]
    have r : ∀ (d : ℕ) (f : ℕ → ℝ), ∑ j ∈ Finset.range d, f (i + (j + 1)) = ∑ j ∈ Finset.range d, f (i + 1 + j) := fun d f => Finset.sum_congr rfl fun j _ => by rw [show i + (j + 1) = i + 1 + j by omega]
    have r1 := r d fun j => (m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j
    have r2 := r (d + 1) fun j => (k j : ℝ) * rungsRung c w j
    beta_reduce at r1 r2
    rw [Finset.sum_range_succ' _ d, Finset.sum_range_succ' _ (d + 1), show 3 * i + 1 + 1 = 3 * i + 2 by omega, show 3 * i + 2 + 1 = 3 * (i + 1) by omega, ih, s1, s2, r1, r2]
    simp only [Nat.add_zero]
    push_cast; ring

end Tours

/-! ## From the checks to the plan -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {n : ℕ} {c : Bool → ℕ → V} {Ok : (Sym2 V → ℝ) → Prop} {s t : FanAboveHumpLongNode} {box : List (ℤ × ℤ)} {bn bd : ℕ}

/-- **A rule that passes both checks is a plan** with ratio `bn / bd` for all weights in the box. -/
theorem fanAboveHumpLong_run (H : RungsLadder G B n c) (bn0 : 0 < bn) (bd0 : 0 < bd) (hs : s.2 ≤ n) (ht : t.2 ≤ n) {Tn : List (List ℕ)} {Ts : List (List ℤ)} (hT : Ts = Tn.map (List.map (Nat.cast : ℕ → ℤ))) (h0 : Ts ≠ []) {T : FanAboveHumpLongTree} (h1 : fanAboveHumpLongCheck n bn bd box Ts t T [s] s [] [] = true)
    {cuts : List (List FanAboveHumpLongNode × List ℕ)} (hq : cuts.all (fanAboveHumpLongCut n) = true) (h2 : fanAboveHumpLongScan s t n (fanAboveHumpLongFinal Tn cuts) 0 0 0 = true) (hb : ∀ w, Ok w → FanAboveHumpLongBox (fanAboveHumpLongWeight c w) 0 box) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) :
    ∃ W, ModesPlan G Ok B (c s.1 s.2) (c t.1 t.2) (bn / bd) W := by
  have L : LooksWay G B (c s.1 s.2) (c s.1 s.2) [c s.1 s.2] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ hs⟩
  have P : FanAboveEndPlan G B Ok (c s.1 s.2) (c t.1 t.2) (fun v => v ∈ B) fun w => ((bn : ℝ) / bd * fanAboveHumpLongLeast Ts (fanAboveHumpLongWeight c w)) / 4 := by
    refine fanAboveEnd_after L (U₁ := fun v => ∃ x : FanAboveHumpLongNode, x.2 ≤ n ∧ x ∉ [s] ∧ v = c x.1 x.2) (fun ν => ?_) fun v hv => ?_
    · refine (fanAboveHumpLong_sound H bn0 bd0 h0 T [s] s [] [] _ h1 (fun w w' hw hw' x hx e he => ?_) (fun w hw => hb w hw.1) fun w _ g hg => by simp at hg).mono (fun w hw => hw) (fun v hv => hv) fun w _ => le_of_eq ?_
      · obtain rfl := List.mem_singleton.1 hx
        rw [hw.2 e ⟨_, List.mem_singleton_self _, he⟩, hw'.2 e ⟨_, List.mem_singleton_self _, he⟩]
      · simp [fanAboveHumpLongEv, walkWeight]
    · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
      by_cases k : (a, j) = s
      · subst k; exact Or.inl (List.mem_singleton_self _)
      · exact Or.inr ⟨(a, j), hj, by simpa using k, rfl⟩
  obtain ⟨W, w1, w2⟩ := P
  refine ⟨W, w1, fun w => (w2 w).1.tour fun v hv => (w2 w).2.1 v hv, fun w hw Q hQ => ((w2 w).2.2 hw).trans ?_⟩
  obtain ⟨m, k, u, k2, m2, hc⟩ := fanAboveHump_use H hs ht hQ
  have cost := hc w (nn w hw)
  have f := fanAboveHumpLong_scan u k2 m2 n _ 0 (by omega) (by simpa using h2)
  rw [fanAboveHumpLongFinal, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at f
  obtain ⟨T', hT', f⟩ := f.resolve_left fun ⟨q, q1, q2⟩ => by
    rw [fanAboveHumpLong_cut u (List.all_eq_true.1 hq q q1)] at q2
    exact Bool.false_ne_true q2
  have pos : ∀ j < (fanAboveHumpLongList m k n 0).length, 0 ≤ fanAboveHumpLongWeight c w (0 + j) := fun j hj => by
    rw [fanAboveHumpLong_length] at hj
    rw [Nat.zero_add]
    unfold fanAboveHumpLongWeight
    refine mul_nonneg (by norm_num) ?_
    split_ifs with e
    · exact nn w hw _ _ (H.rung false (by omega))
    · exact nn w hw _ _ (H.side _ (by omega))
  have a1 := fanAboveHumpLong_below _ _ 0 f pos
  have a2 := fanAboveHumpLong_cost (m := m) (k := k) (c := c) (w := w) n 0
  simp only [Nat.zero_add, Nat.mul_zero] at a2
  have a3 := (fanAboveHumpLong_least (hT ▸ List.mem_map_of_mem hT')).trans (a1.trans_eq a2)
  have a4 : fanAboveHumpLongLeast Ts (fanAboveHumpLongWeight c w) ≤ 4 * walkWeight w Q := a3.trans (mul_le_mul_of_nonneg_left cost (by norm_num))
  have a5 := mul_le_mul_of_nonneg_left a4 (by positivity : (0 : ℝ) ≤ bn / bd)
  linarith

omit [DecidableEq V] in
/-- The ladder with its sides exchanged if `b` is true. -/
theorem fanAboveHumpLong_flip (H : RungsLadder G B n c) (b : Bool) : RungsLadder G B n fun a j => c (a ^^ b) j := by
  cases b
  · simpa using H
  · refine ⟨fun a a' i j hi hj h => ?_, fun x => ?_, fun x y => ?_⟩
    · obtain ⟨h1, h2⟩ := H.inj _ _ i j hi hj h
      exact ⟨by simpa using h1, h2⟩
    · rw [H.mem]
      exact ⟨fun ⟨a, j, hj, e⟩ => ⟨!a, j, hj, by simpa using e⟩, fun ⟨a, j, hj, e⟩ => ⟨_, j, hj, e⟩⟩
    · rw [H.link]
      constructor
      · rintro (⟨a, j, hj, e1, e2⟩ | ⟨a, j, hj, e⟩)
        · exact Or.inl ⟨!a, j, hj, by simpa using e1, by simpa using e2⟩
        · exact Or.inr ⟨!a, j, hj, by simpa using e⟩
      · rintro (⟨a, j, hj, e1, e2⟩ | ⟨a, j, hj, e⟩)
        · exact Or.inl ⟨!a, j, hj, by simpa using e1, by simpa using e2⟩
        · exact Or.inr ⟨!a, j, hj, by simpa using e⟩

/-- A tour as a number, one digit for each link, link `0` last. -/
def fanAboveHumpLongDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => v % 10 :: fanAboveHumpLongDigits k (v / 10)

/-- A row of a table: the two ends, the tours, and the rule. -/
abbrev FanAboveHumpLongRow := FanAboveHumpLongNode × FanAboveHumpLongNode × List ℕ × FanAboveHumpLongTree

/-- Both checks for one row. -/
def fanAboveHumpLongRowOk (n bn bd : ℕ) (box : List (ℤ × ℤ)) (cuts : List (List FanAboveHumpLongNode × List ℕ)) (r : FanAboveHumpLongRow) : Bool :=
  let Tn := r.2.2.1.map (fanAboveHumpLongDigits (3 * n + 1))
  let Ts := Tn.map (List.map (Nat.cast : ℕ → ℤ))
  !Ts.isEmpty && fanAboveHumpLongCheck n bn bd box Ts r.2.1 r.2.2.2 [r.1] r.1 [] [] && fanAboveHumpLongScan r.1 r.2.1 n (fanAboveHumpLongFinal Tn cuts) 0 0 0

/-- **A checked table gives plans** for the pairs in it, and by the exchange of the sides for the pairs with `s` on the other side. -/
theorem fanAboveHumpLong_table (H : RungsLadder G B n c) (bn0 : 0 < bn) (bd0 : 0 < bd) {rows : List FanAboveHumpLongRow} {cuts : List (List FanAboveHumpLongNode × List ℕ)} (hq : cuts.all (fanAboveHumpLongCut n) = true) (ok : rows.all (fanAboveHumpLongRowOk n bn bd box cuts) = true) {b b' : Bool} {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n)
    (hr : (rows.any fun r => decide (r.1 = (false, x) ∧ r.2.1 = ((b' ^^ b), y))) = true) (hb : ∀ w, Ok w → FanAboveHumpLongBox (fanAboveHumpLongWeight (fun a j => c (a ^^ b) j) w) 0 box) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (bn / bd) W := by
  obtain ⟨⟨s, t, Ts, T⟩, hr, h⟩ := List.any_eq_true.1 hr
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
  have k := List.all_eq_true.1 ok _ hr
  simp only [fanAboveHumpLongRowOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at k
  have r := fanAboveHumpLong_run (fanAboveHumpLong_flip H b) bn0 bd0 (s := (false, x)) (t := ((b' ^^ b), y)) hx hy rfl k.1.1 k.1.2 hq k.2 hb nn
  simpa using r

end Plans

/-! ## The tables -/

/-- Rules for `n = 2`, all links of full size, `s` on the side `false`. -/
def fanAboveHumpLongFull : List FanAboveHumpLongRow := [
  ((false, 0), (false, 1), [1110101, 2201101, 2021101, 221101, 1111210, 1111012, 2220210, 2202210, 2022210, 222210, 2220012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .stop [[(false, 2), (false, 1)]] [([1], [])]),
  ((false, 0), (false, 2), [1101210, 2011101, 1120101, 211101, 1101012, 1102101, 2210210, 1100121, 2012210, 212210, 2210012, 2012012, 212012, 2010212, 210212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (false, 0), (false, 1)] <| .ask [3, 3, 0, -3, 0, 0, 0] (-11) (.go [(false, 1), (false, 0), (true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], [7]), ([1], []), ([1], [13])]) <| .go [(false, 1), (true, 1)] <| .ask [0, 0, 0, 3, 3, -3, 0] 2 (.go [(true, 1), (false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2), (false, 2)]] [([1], [13]), ([1], []), ([1], [7, 6])]) <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], []), ([1], [6]), ([1], [0, 6])]),
  ((false, 0), (true, 0), [1110110, 2201110, 2021110, 221110, 1111201, 1111021, 2220201, 2202201, 2022201, 222201, 2220021, 2202021, 2022021, 222021, 2200221, 2020221, 220221],
    .go [(false, 0), (false, 1)] <| .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0)]] [([1], [])]),
  ((false, 0), (true, 1), [1110210, 1111101, 1110012, 2200121, 2201210, 2021210, 221210, 2022101, 222101, 2220101, 2202101, 2020121, 220121, 2201012, 2021012, 221012],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .stop [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1)]] [([1], [])]),
  ((false, 0), (true, 2), [1011101, 1210210, 2101210, 2100121, 121012, 122101, 1210012, 121210, 1012210, 2120101, 2102101, 120121, 2101012, 1012012, 1010212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 0), (false, 0), (false, 1)] <| .ask [0, 1, 0, 1, -1, 0, 0] (-7) (.go [(false, 1), (true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2)]] [([1], [20]), ([1], []), ([1], [39])]) <| .go [(false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2)]] [([1], []), ([1], [19])]),
  ((false, 1), (false, 0), [1110101, 2201101, 2021101, 221101, 1111210, 1111012, 2220210, 2202210, 2022210, 222210, 2220012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], [])]),
  ((false, 1), (false, 2), [1100111, 1101220, 1101202, 1101022, 2011111, 211111, 2210220, 2012220, 212220, 2210202, 2012202, 212202, 2210022, 2012022, 212022, 2010222, 210222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], [])]),
  ((false, 1), (true, 0), [1110120, 1111011, 1110102, 2200211, 2201120, 2021120, 221120, 2022011, 222011, 2220011, 2202011, 2020211, 220211, 2201102, 2021102, 221102],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] [([1], [])]),
  ((false, 1), (true, 1), [1110220, 2200111, 2020111, 220111, 1110202, 1110022, 1111111, 2201220, 2021220, 221220, 2201202, 2021202, 221202, 2201022, 2021022, 221022],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (false, 1), (false, 0), (true, 0), (true, 1)]] [([1], [])]),
  ((false, 1), (true, 2), [2100111, 1011111, 120111, 1210220, 2101220, 1210202, 2101202, 1210022, 2101022, 121220, 1012220, 121202, 1012202, 121022, 1012022, 1010222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2)]] [([1], [])]),
  ((false, 2), (false, 0), [1101210, 2011101, 1120101, 211101, 1101012, 1102101, 2210210, 1100121, 2012210, 212210, 2210012, 2012012, 212012, 2010212, 210212],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .ask [0, 0, 0, 3, 0, 0, 0] 46 (.go [(true, 1), (false, 1)] <| .ask [0, 3, 0, 0, 0, 0, 0] 23 (.go [(false, 1), (false, 0)] <| .stop [[(false, 0), (true, 0), (false, 0)]] [([1], [0, 7]), ([1], [7])]) <| .go [(false, 1), (true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], [13, 13]), ([1], [])]) <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0)]] [([1], []), ([1], [13])]),
  ((false, 2), (false, 1), [1100111, 1101220, 1101202, 1101022, 2011111, 211111, 2210220, 2012220, 212220, 2210202, 2012202, 212202, 2210022, 2012022, 212022, 2010222, 210222],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1)]] [([1], [])]),
  ((false, 2), (true, 0), [1101011, 1120120, 2011120, 2010211, 211102, 212011, 1120102, 211120, 1102120, 2210011, 2012011, 210211, 2011102, 1102102, 1100122],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .ask [0, 0, 0, 3, 0, 0, 0] 46 (.go [(true, 1), (false, 1)] <| .go [(false, 1), (false, 0)] <| .stop [[(false, 0), (true, 0)]] [([1], [7])]) <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0), (true, 0)]] [([1], []), ([1], [13])]),
  ((false, 2), (true, 1), [2010111, 1101111, 210111, 1120220, 2011220, 1120202, 2011202, 1120022, 2011022, 211220, 1102220, 211202, 1102202, 211022, 1102022, 1100222],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1)]] [([1], [])]),
  ((false, 2), (true, 2), [110111, 111220, 111202, 111022, 1201111, 1021111, 1220220, 1202220, 1022220, 1220202, 1202202, 1022202, 1220022, 1202022, 1022022, 1200222, 1020222],
    .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2)]] [([1], [])])]

/-- Rules for `n = 2`; the link of any size is on the side `false` in gap `0` and on the side `false` in gap `1`; `s` on the side `false`. -/
def fanAboveHumpLongShortFF : List FanAboveHumpLongRow := [
  ((false, 0), (false, 1), [1110101, 2201101, 2021101, 221101, 1111210, 1111012, 2220210, 2202210, 2022210, 222210, 2220012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .stop [[(false, 2), (false, 1)]] [([1], [])]),
  ((false, 0), (false, 2), [1101210, 2011101, 1120101, 211101, 1101012, 1102101, 2210210, 1100121, 2012210, 212210, 2210012, 2012012, 212012, 2010212, 210212],
    .ask [0, 8, 0, 0, 0, 0, 0] 75 (.go [(false, 0), (false, 1)] <| .go [(false, 1), (false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .ask [0, 0, 8, -8, -8, 8, 0] 91 (.go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], []), ([1], [0, 25]), ([1], [12, 25])]) <| .go [(true, 1), (false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2), (false, 2)]] [([1], [12]), ([1], [12, 25]), ([1], [0, 25])]) <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .ask [0, 0, 8, -8, 0, 8, 0] (-45) (.ask [8, 8, 8, 0, 0, 8, 0] 229 (.go [(true, 1), (true, 0), (false, 0), (false, 1)] <| .go [(false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2), (false, 2)]] [([1], [0, 25, 12]), ([1], [12]), ([1], [0, 0, 37])]) <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .stop [[(false, 2), (false, 1), (false, 2)]] [([1], [12, 25, 12]), ([3], [37, 0, 112]), ([1], [0, 25, 25])]) <| .go [(true, 1), (false, 1)] <| .go [(false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2), (false, 2)]] [([1], [0, 25]), ([1], [12]), ([1], [12, 50])]),
  ((false, 0), (true, 0), [1110110, 2201110, 2021110, 221110, 1111201, 1111021, 2220201, 2202201, 2022201, 222201, 2220021, 2202021, 2022021, 222021, 2200221, 2020221, 220221],
    .go [(false, 0), (false, 1)] <| .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0)]] [([1], [])]),
  ((false, 0), (true, 1), [1110210, 1111101, 1110012, 2200121, 2201210, 2021210, 221210, 2022101, 222101, 2220101, 2202101, 2020121, 220121, 2201012, 2021012, 221012],
    .go [(false, 0), (false, 1)] <| .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 1, 0, 0] 10 (.go [(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1)]] [([1], []), ([1], [200])]) <| .go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0), (true, 1)]] [([1], []), ([1], [298]), ([1], [99])]),
  ((false, 0), (true, 2), [1011101, 1210210, 2101210, 2100121, 121012, 122101, 1210012, 121210, 1012210, 2120101, 2102101, 120121, 2101012, 1012012, 1010212],
    .ask [0, 2, 0, 0, 0, 0, 0] 15 (.go [(false, 0), (false, 1)] <| .ask [0, 4, 0, 0, 4, 0, 0] 45 (.go [(false, 1), (false, 2)] <| .go [(false, 2), (false, 1), (false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2)], [(true, 1), (false, 1), (false, 2), (true, 2)]] [([1], []), ([1], [50]), ([0, 1], [25, 50])]) <| .go [(false, 1), (false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .ask [0, 0, 0, 0, 2, -2, 0] (-1) (.go [(true, 1), (false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2)]] [([1], [0, 25, 50]), ([1], [100, 25]), ([1], [0, 74, 50]), ([1], [0, 25, 150]), ([1], [0, 74, 249])]) <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2)]] [([1], [100, 0, 1]), ([1], [])]) <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (false, 1)] <| .go [(false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2)]] [([1], []), ([1], [199]), ([1], [100])]),
  ((false, 1), (false, 0), [1110101, 2201101, 2021101, 221101, 1111210, 1111012, 2220210, 2202210, 2022210, 222210, 2220012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], [])]),
  ((false, 1), (false, 2), [1100111, 1101220, 1101202, 1101022, 2011111, 211111, 2210220, 2012220, 212220, 2210202, 2012202, 212202, 2210022, 2012022, 212022, 2010222, 210222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], [])]),
  ((false, 1), (true, 0), [1110120, 1111011, 1110102, 2200211, 2201120, 2021120, 221120, 2022011, 222011, 2220011, 2202011, 2020211, 220211, 2201102, 2021102, 221102],
    .ask [0, 0, 0, 0, 1, 0, 0] 10 (.go [(false, 1), (false, 2)] <| .ask [0, 1, 0, 0, 0, 0, 0] 5 (.go [(false, 2), (false, 1), (false, 0)] <| .go [(false, 0), (false, 1), (false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 3, -3, 0] (-68) (.go [(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (true, 0)]] [([1], [67, 101]), ([1], [1, 101])]) <| .go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0)]] [([1], []), ([1], [0, 0, 300]), ([1], [0, 0, 101]), ([1], [0, 200]), ([1], [0, 200, 101])]) <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (false, 2), (false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (true, 0)]] [([1], []), ([1], [0, 200])]) <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0)]] [([1], []), ([1], [298])]),
  ((false, 1), (true, 1), [1110220, 2200111, 2020111, 220111, 1110202, 1110022, 1111111, 2201220, 2021220, 221220, 2201202, 2021202, 221202, 2201022, 2021022, 221022],
    .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 1, 0, 0] 20 (.go [(true, 2), (false, 2), (false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1)]] [([1], []), ([1], [200])]) <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (false, 0), (true, 0), (true, 1)]] [([0, 1], [99]), ([1], []), ([0, 1], [298]), ([0, 1], [])]),
  ((false, 1), (true, 2), [2100111, 1011111, 120111, 1210220, 2101220, 1210202, 2101202, 1210022, 2101022, 121220, 1012220, 121202, 1012202, 121022, 1012022, 1010222],
    .ask [0, 0, 0, 0, 1, 0, 0] 10 (.go [(false, 1), (false, 2)] <| .go [(false, 2), (false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2)]] [([1], []), ([1], [200])]) <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2)]] [([1], [199]), ([1], [])]),
  ((false, 2), (false, 0), [1101210, 2011101, 1120101, 211101, 1101012, 1102101, 2210210, 1100121, 2012210, 212210, 2210012, 2012012, 212012, 2010212, 210212],
    .ask [0, 0, 0, 0, 1, 0, -1] 5 (.go [(false, 2), (false, 1)] <| .ask [0, 1, 0, 0, 0, 0, 0] 5 (.go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2), (false, 2), (false, 1), (false, 0)], [(true, 1), (true, 2), (true, 1), (false, 1), (false, 0)], [(true, 1), (true, 2), (true, 1), (true, 0), (false, 0)], [(true, 1), (false, 1), (false, 2), (true, 2), (false, 2), (false, 1), (false, 0)]] [([1], []), ([1, 1], [2, 299]), ([0, 0, 1], [101]), ([1, 0, 1], [0, 299]), ([0, 0, 0, 1], [200, 101])]) <| .go [(false, 1), (false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], []), ([1], [199, 200])]) <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .ask [0, 0, 0, 3, 0, 0, 0] 46 (.go [(true, 0), (true, 1), (false, 1)] <| .stop [[(false, 1), (false, 0)]] [([1], [33]), ([1], [33, 199]), ([1], []), ([1], [0, 199])]) <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0)]] [([1], []), ([1], [0, 199]), ([1], [66, 199])]),
  ((false, 2), (false, 1), [1100111, 1101220, 1101202, 1101022, 2011111, 211111, 2210220, 2012220, 212220, 2210202, 2012202, 212202, 2210022, 2012022, 212022, 2010222, 210222],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1)]] [([1], [])]),
  ((false, 2), (true, 0), [1101011, 1120120, 2011120, 2010211, 211102, 212011, 1120102, 211120, 1102120, 2210011, 2012011, 210211, 2011102, 1102102, 1100122],
    .ask [0, 0, 0, 0, 4, 0, 0] 15 (.go [(false, 2), (false, 1)] <| .ask [0, 8, 0, 0, 0, 0, 0] 45 (.go [(false, 1), (false, 0)] <| .go [(false, 0), (false, 1), (false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 0, 4, 0] 65 (.go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0)]] [([1], []), ([1], [0, 0, 50]), ([1], [25])]) <| .ask [0, 0, 0, 4, 0, 0, 0] 65 (.go [(true, 2), (false, 2), (false, 1), (true, 1)] <| .stop [[(true, 1), (true, 0)]] [([1], [25, 50, 0, 75]), ([1], [0, 0, 25, 25]), ([1], [25, 0, 0, 25]), ([1], [25, 50])]) <| .go [(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (true, 0)]] [([1], [0, 50, 0, 75]), ([1], [50, 0, 38, 25]), ([1], [0, 0, 13, 25]), ([1], [0, 50, 38]), ([1], [50, 50, 13, 75])]) <| .go [(false, 1), (false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 0, 4, 0] 65 (.go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0), (true, 0)]] [([1], [0, 0, 50]), ([1], [0, 25]), ([1], [0, 50]), ([1], [25, 50])]) <| .go [(true, 2), (false, 2), (false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (true, 0)]] [([1], [50, 0, 75]), ([1], [0, 0, 25])]) <| .go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 0, 4, 0] 87 (.go [(true, 2), (true, 1)] <| .ask [0, 0, 0, 4, 0, 0, 0] 65 (.go [(true, 1), (false, 1)] <| .go [(false, 1), (false, 0)] <| .stop [[(false, 0), (true, 0)], [(false, 0), (false, 1), (true, 1), (true, 0)]] [([1], [25]), ([1], [25, 25, 50]), ([0, 1], [0, 25, 50]), ([1], [25, 0, 100])]) <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0), (true, 0)]] [([1], []), ([1], [0, 0, 50]), ([1], [50, 25, 50]), ([1], [0, 0, 100])]) <| .go [(true, 2), (false, 2), (false, 1)] <| .ask [0, 0, 0, 4, 0, 0, 0] 43 (.go [(false, 1), (true, 1)] <| .go [(true, 1), (false, 1), (false, 0)] <| .stop [[(false, 0), (true, 0)]] [([1], [50, 50]), ([1], [0, 0, 25]), ([1], [50, 0, 25])]) <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (true, 0)]] [([1], [0, 50]), ([1], [0, 0, 25])]),
  ((false, 2), (true, 1), [2010111, 1101111, 210111, 1120220, 2011220, 1120202, 2011202, 1120022, 2011022, 211220, 1102220, 211202, 1102202, 211022, 1102022, 1100222],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1)]] [([1], [])]),
  ((false, 2), (true, 2), [110111, 111220, 111202, 111022, 1201111, 1021111, 1220220, 1202220, 1022220, 1220202, 1202202, 1022202, 1220022, 1202022, 1022022, 1200222, 1020222],
    .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2)]] [([1], [])])]

/-- Rules for `n = 2`; the link of any size is on the side `false` in gap `0` and on the side `true` in gap `1`; `s` on the side `false`. -/
def fanAboveHumpLongShortFT : List FanAboveHumpLongRow := [
  ((false, 0), (false, 1), [1110101, 2201101, 2021101, 221101, 1111210, 1111012, 2220210, 2202210, 2022210, 222210, 2220012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .stop [[(false, 2), (false, 1)]] [([1], [])]),
  ((false, 0), (false, 2), [1101210, 2011101, 1120101, 211101, 1101012, 1102101, 2210210, 1100121, 2012210, 212210, 2210012, 2012012, 212012, 2010212, 210212],
    .ask [0, 1, 0, 0, 0, 0, 0] 10 (.go [(false, 0), (false, 1)] <| .go [(false, 1), (false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .ask [0, 0, 0, 0, 3, -3, 0] (-22) (.go [(true, 1), (false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2), (false, 2)]] [([1], [66]), ([1], [0, 1]), ([1], [133, 1])]) <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], []), ([1], [0, 200])]) <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .ask [0, 0, 0, 0, 0, 1, 0] 10 (.go [(true, 1), (true, 2)] <| .ask [3, 0, 3, -3, 0, 0, 0] (-11) (.go [(true, 2), (true, 1), (true, 0), (false, 0), (false, 1)] <| .stop [[(false, 1), (false, 2)]] [([1], [66]), ([1], [0, 1, 298]), ([1], [66, 200]), ([1], [0, 200, 99])]) <| .go [(true, 2), (true, 1), (false, 1)] <| .stop [[(false, 1), (false, 2)]] [([1], [0, 0, 199]), ([1], []), ([1], [0, 200, 199]), ([1], [33, 1, 398])]) <| .go [(true, 1), (false, 1)] <| .go [(false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2), (false, 2)]] [([1], [199, 199]), ([1], []), ([1], [199, 398])]),
  ((false, 0), (true, 0), [1110110, 2201110, 2021110, 221110, 1111201, 1111021, 2220201, 2202201, 2022201, 222201, 2220021, 2202021, 2022021, 222021, 2200221, 2020221, 220221],
    .go [(false, 0), (false, 1)] <| .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0)]] [([1], [])]),
  ((false, 0), (true, 1), [1110210, 1111101, 1110012, 2200121, 2201210, 2021210, 221210, 2022101, 222101, 2220101, 2202101, 2020121, 220121, 2201012, 2021012, 221012],
    .go [(false, 0), (false, 1)] <| .go [(false, 1), (false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)], [(true, 2), (false, 2), (false, 1), (false, 0), (true, 0), (true, 1)]] [([1], []), ([0, 1], []), ([0, 0, 1], [])]),
  ((false, 0), (true, 2), [1011101, 1210210, 2101210, 2100121, 121012, 122101, 1210012, 121210, 1012210, 2120101, 2102101, 120121, 2101012, 1012012, 1010212],
    .ask [0, 4, 0, 0, 0, 0, 0] 45 (.go [(false, 0), (false, 1)] <| .go [(false, 1), (false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .ask [2, 0, 2, 0, 2, -2, 0] 13 (.go [(true, 1), (false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2)]] [([1], [100]), ([1], []), ([1], [0, 50])]) <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2)]] [([1], []), ([1], [50, 50])]) <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .ask [1, 1, 0, -1, 0, 1, 0] 4 (.go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .stop [[(false, 2), (true, 2), (true, 1), (false, 1), (true, 1), (true, 2)], [(false, 2), (false, 1), (false, 0), (true, 0), (true, 1), (true, 2)]] [([0, 1], [199, 74]), ([0, 1], [0, 25]), ([0, 1], [1, 75]), ([1], [67, 58])]) <| .go [(true, 1), (false, 1)] <| .go [(false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2)]] [([1], [0, 50]), ([1], [100, 25])]),
  ((false, 1), (false, 0), [1110101, 2201101, 2021101, 221101, 1111210, 1111012, 2220210, 2202210, 2022210, 222210, 2220012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], [])]),
  ((false, 1), (false, 2), [1100111, 1101220, 1101202, 1101022, 2011111, 211111, 2210220, 2012220, 212220, 2210202, 2012202, 212202, 2210022, 2012022, 212022, 2010222, 210222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], [])]),
  ((false, 1), (true, 0), [1110120, 1111011, 1110102, 2200211, 2201120, 2021120, 221120, 2022011, 222011, 2220011, 2202011, 2020211, 220211, 2201102, 2021102, 221102],
    .go [(false, 1), (false, 0)] <| .ask [0, 0, 0, 0, 3, 0, 0] 46 (.go [(false, 0), (false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0)]] [([1], []), ([1], [33])]) <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2), (true, 1), (true, 0)]] [([1], []), ([1], [133])]),
  ((false, 1), (true, 1), [1110220, 2200111, 2020111, 220111, 1110202, 1110022, 1111111, 2201220, 2021220, 221220, 2201202, 2021202, 221202, 2201022, 2021022, 221022],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)], [(true, 2), (false, 2), (false, 1), (false, 0), (true, 0), (true, 1)]] [([1], []), ([0, 1], []), ([0, 0, 1], [])]),
  ((false, 1), (true, 2), [2100111, 1011111, 120111, 1210220, 2101220, 1210202, 2101202, 1210022, 2101022, 121220, 1012220, 121202, 1012202, 121022, 1012022, 1010222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2)]] [([1], [])]),
  ((false, 2), (false, 0), [1101210, 2011101, 1120101, 211101, 1101012, 1102101, 2210210, 1100121, 2012210, 212210, 2210012, 2012012, 212012, 2010212, 210212],
    .go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 1, -1, 0] (-11) (.go [(true, 2), (false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (true, 0), (false, 0)]] [([1], [199]), ([1], [])]) <| .go [(true, 2), (true, 1)] <| .ask [0, 0, 2, -2, 0, -2, 2] 7 (.go [(true, 1), (true, 0)] <| .ask [4, 0, 0, 4, 0, 4, 0] 59 (.go [(true, 0), (true, 1), (false, 1)] <| .stop [[(false, 1), (false, 0)]] [([1], [25]), ([1], [0, 50])]) <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0)]] [([1], []), ([1], [0, 50]), ([1], [0, 0, 100])]) <| .go [(true, 1), (false, 1)] <| .ask [0, 2, 0, 0, 0, 0, 0] 15 (.go [(false, 1), (false, 0)] <| .stop [[(false, 0), (true, 0), (false, 0)]] [([1], [0, 50]), ([1], [])]) <| .go [(false, 1), (true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], [100, 50]), ([1], [0, 50]), ([1], [100, 100]), ([1], [199, 100])]),
  ((false, 2), (false, 1), [1100111, 1101220, 1101202, 1101022, 2011111, 211111, 2210220, 2012220, 212220, 2210202, 2012202, 212202, 2210022, 2012022, 212022, 2010222, 210222],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1)]] [([1], [])]),
  ((false, 2), (true, 0), [1101011, 1120120, 2011120, 2010211, 211102, 212011, 1120102, 211120, 1102120, 2210011, 2012011, 210211, 2011102, 1102102, 1100122],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .ask [0, 0, 0, 3, 0, 0, 0] 46 (.go [(true, 1), (false, 1)] <| .go [(false, 1), (false, 0)] <| .stop [[(false, 0), (true, 0)], [(false, 0), (false, 1), (true, 1), (true, 0)]] [([1], [33]), ([0, 1], [])]) <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0), (true, 0)]] [([1], []), ([1], [66])]),
  ((false, 2), (true, 1), [2010111, 1101111, 210111, 1120220, 2011220, 1120202, 2011202, 1120022, 2011022, 211220, 1102220, 211202, 1102202, 211022, 1102022, 1100222],
    .ask [0, 0, 0, 0, 0, 0, 3] 34 (.go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 0, 1, 0] 10 (.go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (true, 1)], [(false, 0), (false, 1), (false, 0), (true, 0), (true, 1)]] [([1], []), ([0, 1], []), ([0, 1], [100])]) <| .go [(true, 2), (false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1)]] [([1], [199]), ([1], [])]) <| .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2), (true, 1)]] [([1], [133])]),
  ((false, 2), (true, 2), [110111, 111220, 111202, 111022, 1201111, 1021111, 1220220, 1202220, 1022220, 1220202, 1202202, 1022202, 1220022, 1202022, 1022022, 1200222, 1020222],
    .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2)]] [([1], [])])]

/-- Rules for `n = 2`; the link of any size is on the side `true` in gap `0` and on the side `false` in gap `1`; `s` on the side `false`. -/
def fanAboveHumpLongShortTF : List FanAboveHumpLongRow := [
  ((false, 0), (false, 1), [1110101, 2201101, 2021101, 221101, 1111210, 1111012, 2220210, 2202210, 2022210, 222210, 2220012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .stop [[(false, 2), (false, 1)]] [([1], [])]),
  ((false, 0), (true, 0), [1110110, 2201110, 2021110, 221110, 1111201, 1111021, 2220201, 2202201, 2022201, 222201, 2220021, 2202021, 2022021, 222021, 2200221, 2020221, 220221],
    .go [(false, 0), (false, 1)] <| .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0)]] [([1], [])]),
  ((false, 0), (true, 1), [1110210, 1111101, 1110012, 2200121, 2201210, 2021210, 221210, 2022101, 222101, 2220101, 2202101, 2020121, 220121, 2201012, 2021012, 221012],
    .go [(false, 0), (false, 1)] <| .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 0, 3, 0] 46 (.go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0), (true, 1)]] [([1], []), ([1], [33])]) <| .go [(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1)]] [([1], []), ([1], [133])]),
  ((false, 0), (true, 2), [1011101, 1210210, 2101210, 2100121, 121012, 122101, 1210012, 121210, 1012210, 2120101, 2102101, 120121, 2101012, 1012012, 1010212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .ask [0, 0, 0, 3, 0, 0, 0] 46 (.go [(true, 1), (false, 1)] <| .ask [0, 0, 0, 0, 3, -3, 0] 14 (.go [(false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2)]] [([1], [0, 33]), ([1], []), ([1], [33])]) <| .go [(false, 1), (true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2)]] [([1], [66, 67]), ([1], []), ([1], [133, 67]), ([1], [0, 67])]) <| .go [(true, 1), (true, 0), (false, 0), (false, 1)] <| .go [(false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2)]] [([1], []), ([1], [66])]),
  ((false, 1), (false, 0), [1110101, 2201101, 2021101, 221101, 1111210, 1111012, 2220210, 2202210, 2022210, 222210, 2220012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], [])]),
  ((false, 1), (false, 2), [1100111, 1101220, 1101202, 1101022, 2011111, 211111, 2210220, 2012220, 212220, 2210202, 2012202, 212202, 2210022, 2012022, 212022, 2010222, 210222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], [])]),
  ((false, 1), (true, 0), [1110120, 1111011, 1110102, 2200211, 2201120, 2021120, 221120, 2022011, 222011, 2220011, 2202011, 2020211, 220211, 2201102, 2021102, 221102],
    .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 1, 0, 0] 10 (.go [(true, 2), (false, 2), (false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (true, 0)]] [([1], []), ([1], [200])]) <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0), (true, 0)]] [([1], []), ([1], [298]), ([1], [99])]),
  ((false, 1), (true, 1), [1110220, 2200111, 2020111, 220111, 1110202, 1110022, 1111111, 2201220, 2021220, 221220, 2201202, 2021202, 221202, 2201022, 2021022, 221022],
    .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 1, 0, 0] 10 (.go [(true, 2), (false, 2), (false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1)]] [([1], []), ([1], [200])]) <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0), (true, 0), (true, 1)]] [([1], []), ([1], [298]), ([1], [99])]),
  ((false, 1), (true, 2), [2100111, 1011111, 120111, 1210220, 2101220, 1210202, 2101202, 1210022, 2101022, 121220, 1012220, 121202, 1012202, 121022, 1012022, 1010222],
    .ask [0, 0, 0, 0, 1, 0, 0] 10 (.go [(false, 1), (false, 2)] <| .go [(false, 2), (false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2)]] [([1], []), ([1], [200])]) <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2)]] [([1], [199]), ([1], [])]),
  ((false, 2), (false, 0), [1101210, 2011101, 1120101, 211101, 1101012, 1102101, 2210210, 1100121, 2012210, 212210, 2210012, 2012012, 212012, 2010212, 210212],
    .ask [0, 0, 0, 0, 1, 0, 0] 10 (.go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], []), ([1], [200])]) <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .ask [0, 0, 0, 3, 0, 0, 0] 46 (.go [(true, 0), (true, 1), (false, 1)] <| .stop [[(false, 1), (false, 0)]] [([1], [33]), ([1], [33, 199]), ([1], [0, 199])]) <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0)]] [([1], []), ([1], [0, 199]), ([1], [66, 199])]),
  ((false, 2), (false, 1), [1100111, 1101220, 1101202, 1101022, 2011111, 211111, 2210220, 2012220, 212220, 2210202, 2012202, 212202, 2210022, 2012022, 212022, 2010222, 210222],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1)]] [([1], [])]),
  ((false, 2), (true, 0), [1101011, 1120120, 2011120, 2010211, 211102, 212011, 1120102, 211120, 1102120, 2210011, 2012011, 210211, 2011102, 1102102, 1100122],
    .go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 3, -3, 0] (-16) (.go [(true, 2), (false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (true, 0)]] [([1], []), ([1], [33])]) <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0), (true, 0)]] [([1], []), ([1], [66]), ([1], [133])]),
  ((false, 2), (true, 1), [2010111, 1101111, 210111, 1120220, 2011220, 1120202, 2011202, 1120022, 2011022, 211220, 1102220, 211202, 1102202, 211022, 1102022, 1100222],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1)]] [([1], [])]),
  ((false, 2), (true, 2), [110111, 111220, 111202, 111022, 1201111, 1021111, 1220220, 1202220, 1022220, 1220202, 1202202, 1022202, 1220022, 1202022, 1022022, 1200222, 1020222],
    .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2)]] [([1], [])])]

/-- Rules for `n = 2`; the link of any size is on the side `true` in gap `0` and on the side `true` in gap `1`; `s` on the side `false`. -/
def fanAboveHumpLongShortTT : List FanAboveHumpLongRow := [
  ((false, 0), (false, 1), [1110101, 2201101, 2021101, 221101, 1111210, 1111012, 2220210, 2202210, 2022210, 222210, 2220012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .stop [[(false, 2), (false, 1)]] [([1], [])]),
  ((false, 0), (false, 2), [1101210, 2011101, 1120101, 211101, 1101012, 1102101, 2210210, 1100121, 2012210, 212210, 2210012, 2012012, 212012, 2010212, 210212],
    .ask [0, 3, 0, 0, 0, 0, 0] 34 (.go [(false, 0), (false, 1)] <| .ask [0, 3, 0, -3, -3, 0, 0] (-25) (.go [(false, 1), (false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .ask [0, 0, 0, 3, 0, -3, 0] (-44) (.go [(true, 1), (false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2), (false, 2)]] [([1], [66]), ([1], [0, 33, 34])]) <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], []), ([1], [0, 66])]) <| .go [(false, 1), (true, 1)] <| .go [(true, 1), (true, 0)] <| .ask [0, 3, 0, -3, 0, 3, 0] 89 (.go [(true, 0), (true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], [0, 33]), ([1], [0, 0, 33])]) <| .go [(true, 0), (false, 0), (false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2), (false, 2)]] [([1], [66, 33, 34]), ([1], [0, 0, 67])]) <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .ask [3, -3, 0, 0, 0, 3, 0] 19 (.go [(true, 1), (true, 2)] <| .ask [0, 3, 0, -3, 0, 0, -3] (-46) (.go [(true, 2), (true, 1), (true, 0), (false, 0), (false, 1)] <| .stop [[(false, 1), (false, 2)]] [([1], [66, 0, 99]), ([1], [0, 0, 33]), ([1], [0, 67]), ([1], [0, 0, 99]), ([1], [66, 67])]) <| .go [(true, 2), (true, 1), (false, 1)] <| .stop [[(false, 1), (false, 2)], [(false, 1), (true, 1), (true, 2), (false, 2)]] [([1], [0, 0, 66]), ([1], [0, 67]), ([1], []), ([0, 1], [0, 34]), ([1], [33, 0, 99])]) <| .go [(true, 1), (false, 1)] <| .ask [3, 0, -3, 3, 0, 3, 0] 107 (.go [(false, 1), (true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], [0, 33, 99]), ([1], [33, 0, 66]), ([1], [67, 166, 232]), ([1], [33, 66, 66]), ([1], [33, 66, 199])]) <| .go [(false, 1), (false, 2)] <| .stop [[(false, 2), (true, 2), (false, 2)]] [([1], [33, 0, 66]), ([1], [0, 66, 199]), ([1], []), ([1], [0, 66, 66]), ([1], [33, 33, 99]), ([1], [0, 133, 199])]),
  ((false, 0), (true, 0), [1110110, 2201110, 2021110, 221110, 1111201, 1111021, 2220201, 2202201, 2022201, 222201, 2220021, 2202021, 2022021, 222021, 2200221, 2020221, 220221],
    .go [(false, 0), (false, 1)] <| .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0)]] [([1], [])]),
  ((false, 0), (true, 1), [1110210, 1111101, 1110012, 2200121, 2201210, 2021210, 221210, 2022101, 222101, 2220101, 2202101, 2020121, 220121, 2201012, 2021012, 221012],
    .go [(false, 0), (false, 1)] <| .ask [0, 0, 0, 0, 3, 0, 0] 46 (.go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .stop [[(true, 1), (true, 0), (true, 1)]] [([1], []), ([1], [33])]) <| .go [(false, 1), (false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2), (true, 1)]] [([1], []), ([1], [133])]),
  ((false, 1), (false, 0), [1110101, 2201101, 2021101, 221101, 1111210, 1111012, 2220210, 2202210, 2022210, 222210, 2220012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], [])]),
  ((false, 1), (false, 2), [1100111, 1101220, 1101202, 1101022, 2011111, 211111, 2210220, 2012220, 212220, 2210202, 2012202, 212202, 2210022, 2012022, 212022, 2010222, 210222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2)]] [([1], [])]),
  ((false, 1), (true, 0), [1110120, 1111011, 1110102, 2200211, 2201120, 2021120, 221120, 2022011, 222011, 2220011, 2202011, 2020211, 220211, 2201102, 2021102, 221102],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2), (true, 1), (true, 0)], [(true, 2), (false, 2), (false, 1), (true, 1), (true, 0)], [(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] [([1], []), ([0, 1], []), ([0, 0, 1], [])]),
  ((false, 1), (true, 1), [1110220, 2200111, 2020111, 220111, 1110202, 1110022, 1111111, 2201220, 2021220, 221220, 2201202, 2021202, 221202, 2201022, 2021022, 221022],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)], [(true, 2), (false, 2), (false, 1), (false, 0), (true, 0), (true, 1)]] [([1], []), ([0, 1], []), ([0, 0, 1], [])]),
  ((false, 1), (true, 2), [2100111, 1011111, 120111, 1210220, 2101220, 1210202, 2101202, 1210022, 2101022, 121220, 1012220, 121202, 1012202, 121022, 1012022, 1010222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .stop [[(true, 2), (false, 2), (true, 2)]] [([1], [])]),
  ((false, 2), (false, 0), [1101210, 2011101, 1120101, 211101, 1101012, 1102101, 2210210, 1100121, 2012210, 212210, 2210012, 2012012, 212012, 2010212, 210212],
    .go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 0, 2, 0] 45 (.go [(true, 2), (true, 1)] <| .ask [0, 0, 1, -1, 0, 0, 0] (-6) (.go [(true, 1), (true, 0)] <| .ask [4, 0, 0, -4, 0, 0, 0] (-49) (.go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0)]] [([1], []), ([1], [50])]) <| .go [(true, 0), (true, 1), (false, 1)] <| .stop [[(false, 1), (false, 0)]] [([1], [25]), ([1], []), ([1], [0, 0, 50])]) <| .go [(true, 1), (false, 1)] <| .ask [0, 0, 0, 2, 0, -2, 0] 23 (.go [(false, 1), (true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], [50, 101]), ([1], []), ([1], [0, 298])]) <| .go [(false, 1), (false, 0)] <| .stop [[(false, 0), (true, 0), (false, 0)]] [([1], [50, 199]), ([1], [149, 199])]) <| .go [(true, 2), (false, 2), (false, 1)] <| .ask [0, 0, 0, 1, 0, 0, 0] 19 (.go [(false, 1), (true, 1)] <| .go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], [100, 100])]) <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (true, 0), (false, 0)]] [([1], [0, 100])]),
  ((false, 2), (false, 1), [1100111, 1101220, 1101202, 1101022, 2011111, 211111, 2210220, 2012220, 212220, 2210202, 2012202, 212202, 2210022, 2012022, 212022, 2010222, 210222],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1)]] [([1], [])]),
  ((false, 2), (true, 0), [1101011, 1120120, 2011120, 2010211, 211102, 212011, 1120102, 211120, 1102120, 2210011, 2012011, 210211, 2011102, 1102102, 1100122],
    .ask [0, 0, 0, 0, 3, 0, -3] (-10) (.go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2), (true, 1), (true, 0)]] [([1], [133])]) <| .go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 0, 1, 0] 20 (.go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (true, 1), (true, 0)], [(false, 0), (false, 1), (false, 0), (true, 0)]] [([0, 1], []), ([1], []), ([0, 1], [100])]) <| .go [(true, 2), (false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (true, 0)]] [([1], [199])]),
  ((false, 2), (true, 1), [2010111, 1101111, 210111, 1120220, 2011220, 1120202, 2011202, 1120022, 2011022, 211220, 1102220, 211202, 1102202, 211022, 1102022, 1100222],
    .ask [0, 0, 0, 0, 0, 0, 3] 34 (.go [(false, 2), (true, 2)] <| .ask [0, 0, 0, 0, 0, 1, 0] 10 (.go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (true, 1)], [(false, 0), (false, 1), (false, 0), (true, 0), (true, 1)]] [([1], []), ([0, 1], []), ([0, 1], [100])]) <| .go [(true, 2), (false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1)]] [([1], [199]), ([1], [])]) <| .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2), (true, 1)]] [([1], [133])]),
  ((false, 2), (true, 2), [110111, 111220, 111202, 111022, 1201111, 1021111, 1220220, 1202220, 1022220, 1220202, 1202202, 1022202, 1220022, 1202022, 1022022, 1200222, 1020222],
    .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2)]] [([1], [])])]

/-- Rules for `n = 3`, all links of full size, `s` on the side `false`. -/
def fanAboveHumpLongThree : List FanAboveHumpLongRow := [
  ((false, 0), (false, 1), [1110110101, 2201110101, 2021110101, 221110101, 1110111210, 1111201101, 1111021101, 1110111012, 2202202210, 2022022210, 2022202012, 2202022012, 2220201101, 222201101, 2220021101, 222021101, 2200221101, 2020221101, 220221101, 222220210, 222220012, 2202201101, 2022201101, 2202021101, 2022021101, 1111200212, 1111020212, 1111220210, 2201111210, 2021111210, 221111210, 1111202210, 1111022210, 1111220012, 2201111012, 2021111012, 221111012, 1111202012, 1111022012, 2220220210, 2202220210, 2022220210, 2220202210, 2022202210, 222202210, 2220022210, 2202022210, 222022210, 2200222210, 2020222210, 220222210, 2220220012, 2202220012, 2022220012, 2220202012, 2202202012, 222202012, 2220022012, 2022022012, 222022012, 2200222012, 2020222012, 220222012, 2220200212, 2202200212, 2022200212, 222200212, 2220020212, 2202020212, 2022020212, 222020212, 2200220212, 2020220212, 220220212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .go [(false, 2), (false, 3)] <| .stop [[(false, 3), (true, 3), (false, 3), (false, 2), (false, 1)]] [([1], [])]),
  ((false, 0), (false, 2), [1110101210, 1110100121, 1111011101, 1110101012, 2200211101, 2021101210, 221101210, 2201120101, 2022011101, 222011101, 2021102101, 2202210210, 221120101, 2201101012, 2022210012, 2220010212, 1110120101, 2202011101, 2020211101, 220211101, 221101012, 1110102101, 1111210210, 2201101210, 1111012210, 2021120101, 2220011101, 2201102101, 221102101, 2021101012, 1111012012, 222210210, 2201100121, 2021100121, 221100121, 1111210012, 1111010212, 2220210210, 2022210210, 2220012210, 2202012210, 2022012210, 222012210, 2200212210, 2020212210, 220212210, 2220210012, 2202210012, 222210012, 2220012012, 2202012012, 2022012012, 222012012, 2200212012, 2020212012, 220212012, 2202010212, 2022010212, 222010212, 2200210212, 2020210212, 220210212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (false, 1)] <| .go [(false, 1), (false, 0), (true, 0), (true, 1), (true, 2)] <| .go [(true, 2), (true, 3)] <| .go [(true, 3), (false, 3)] <| .stop [[(false, 3), (false, 2)]] [([1], [])]),
  ((false, 0), (false, 3), [1101011101, 2011101210, 210211101, 1101210012, 1120101210, 2011100121, 1120100121, 211101012, 211120101, 1102101012, 1101210210, 2012011101, 2210012210, 2010212012, 212010212, 211101210, 1100121210, 1120120101, 2011102101, 1102102101, 1100120121, 1101012012, 2010210212, 1101012210, 2210011101, 212011101, 2010211101, 211102101, 1120101012, 2011101012, 1101010212, 1102101210, 2011120101, 1102120101, 1120102101, 1100122101, 211100121, 1102100121, 1100121012, 2210210210, 2012210210, 212210210, 2012012210, 212012210, 2010212210, 210212210, 2210210012, 2012210012, 212210012, 2210012012, 2012012012, 212012012, 210212012, 2210010212, 2012010212, 210210212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 0), (false, 0), (false, 1)] <| .ask [0, 0, 0, -1, 1, -1, 0, 0, 0, 0] 0 (.go [(false, 1), (false, 2)] <| .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 3)] <| .stop [[(true, 3), (false, 3)]] [([1], []), ([1], [100])]) <| .go [(false, 1), (true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .go [(false, 2), (false, 3)] <| .stop [[(false, 3), (true, 3), (false, 3)]] [([1], [100]), ([1], []), ([1], [199])]),
  ((false, 0), (true, 0), [1110110110, 2201110110, 2021110110, 221110110, 1111201110, 1111021110, 1110111201, 1110111021, 2202202201, 2022022201, 2022202021, 2202022021, 2220201110, 222201110, 2220021110, 222021110, 2200221110, 2020221110, 220221110, 222220201, 222220021, 2202201110, 2022201110, 2202021110, 2022021110, 1111200221, 1111020221, 1111220201, 2201111201, 2021111201, 221111201, 1111202201, 1111022201, 1111220021, 2201111021, 2021111021, 221111021, 1111202021, 1111022021, 2220220201, 2202220201, 2022220201, 2220202201, 2022202201, 222202201, 2220022201, 2202022201, 222022201, 2200222201, 2020222201, 220222201, 2220220021, 2202220021, 2022220021, 2220202021, 2202202021, 222202021, 2220022021, 2022022021, 222022021, 2200222021, 2020222021, 220222021, 2220200221, 2202200221, 2022200221, 222200221, 2220020221, 2202020221, 2022020221, 222020221, 2200220221, 2020220221, 220220221],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (true, 3)] <| .go [(true, 3), (false, 3)] <| .go [(false, 3), (false, 2)] <| .stop [[(false, 2), (false, 1), (false, 0), (true, 0)]] [([1], [])]),
  ((false, 0), (true, 1), [1110110210, 1110111101, 1110110012, 2202220101, 2021110210, 221110210, 2022202101, 222022101, 2201110210, 2202201012, 2022021012, 1111200121, 2220020121, 1111201210, 1111021210, 221110012, 222200121, 2022020121, 2201111101, 2021111101, 221111101, 1111022101, 2201110012, 2021110012, 2220201210, 2022201210, 222201210, 2220021210, 2202021210, 222021210, 2200221210, 2020221210, 220221210, 2220202101, 2202202101, 2202022101, 2200222101, 2020222101, 220222101, 1111220101, 1111202101, 1111020121, 1111201012, 1111021012, 2202201210, 2022021210, 2220220101, 2022220101, 222220101, 222202101, 2220022101, 2022022101, 2220200121, 2202200121, 2022200121, 2202020121, 222020121, 2200220121, 2020220121, 220220121, 2220201012, 2022201012, 222201012, 2220021012, 2202021012, 222021012, 2200221012, 2020221012, 220221012],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (false, 1)] <| .go [(false, 1), (false, 2)] <| .go [(false, 2), (false, 3)] <| .go [(false, 3), (true, 3)] <| .stop [[(true, 3), (true, 2), (true, 1)]] [([1], [])]),
  ((false, 0), (true, 2), [1110011101, 1110210210, 2201011101, 2021011101, 221011101, 1111101012, 1111100121, 2220101210, 1110210012, 2200120121, 2200121012, 1110012210, 1110012012, 1110010212, 2201210210, 2021210210, 221210210, 2202101210, 2022101210, 222101210, 2022120101, 2220102101, 222100121, 2020121012, 220121012, 1111101210, 2202102101, 2022102101, 2020122101, 220122101, 2201210012, 2021210012, 221210012, 1111120101, 1111102101, 2200121210, 2020121210, 220121210, 2201012210, 2021012210, 221012210, 2220120101, 2202120101, 222120101, 222102101, 2200122101, 2220100121, 2202100121, 2022100121, 2020120121, 220120121, 2220101012, 2202101012, 2022101012, 222101012, 2201012012, 2021012012, 221012012, 2201010212, 2021010212, 221010212],
    .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (false, 1)] <| .go [(false, 1), (false, 2)] <| .go [(false, 2), (false, 3)] <| .go [(false, 3), (true, 3)] <| .stop [[(true, 3), (true, 2)]] [([1], [])]),
  ((false, 1), (false, 0), [1110110101, 2201110101, 2021110101, 221110101, 1110111210, 1111201101, 1111021101, 1110111012, 2202202210, 2022022210, 2022202012, 2202022012, 2220201101, 222201101, 2220021101, 222021101, 2200221101, 2020221101, 220221101, 222220210, 222220012, 2202201101, 2022201101, 2202021101, 2022021101, 1111200212, 1111020212, 1111220210, 2201111210, 2021111210, 221111210, 1111202210, 1111022210, 1111220012, 2201111012, 2021111012, 221111012, 1111202012, 1111022012, 2220220210, 2202220210, 2022220210, 2220202210, 2022202210, 222202210, 2220022210, 2202022210, 222022210, 2200222210, 2020222210, 220222210, 2220220012, 2202220012, 2022220012, 2220202012, 2202202012, 222202012, 2220022012, 2022022012, 222022012, 2200222012, 2020222012, 220222012, 2220200212, 2202200212, 2022200212, 222200212, 2220020212, 2202020212, 2022020212, 222020212, 2200220212, 2020220212, 220220212],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (true, 3)] <| .go [(true, 3), (false, 3)] <| .stop [[(false, 3), (false, 2), (true, 2), (true, 1), (true, 0), (false, 0)], [(false, 3), (false, 2), (false, 3), (true, 3), (true, 2), (true, 1), (true, 0), (false, 0)]] [([1], []), ([1, 99], [])]),
  ((false, 1), (false, 2), [1110100111, 1110101220, 2201100111, 2021100111, 221100111, 1110101202, 1110101022, 2202012220, 2022012202, 222012022, 1111011111, 2021101220, 221101220, 2201101202, 221101202, 2201101022, 2021101022, 2220010222, 1111210220, 2201101220, 2200211111, 2020211111, 220211111, 1111210202, 2021101202, 1111210022, 221101022, 1111012220, 2220011111, 2202011111, 2022011111, 222011111, 1111012202, 1111012022, 1111010222, 2220210220, 2202210220, 2022210220, 222210220, 2220012220, 2022012220, 222012220, 2200212220, 2020212220, 220212220, 2220210202, 2202210202, 2022210202, 222210202, 2220012202, 2202012202, 222012202, 2200212202, 2020212202, 220212202, 2220210022, 2202210022, 2022210022, 222210022, 2220012022, 2202012022, 2022012022, 2200212022, 2020212022, 220212022, 2202010222, 2022010222, 222010222, 2200210222, 2020210222, 220210222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .go [(false, 2), (false, 3)] <| .stop [[(false, 3), (true, 3), (false, 3), (false, 2)]] [([1], [])]),
  ((false, 1), (false, 3), [2011100111, 1120100111, 1101011111, 211100111, 1101210220, 1100121220, 1101210202, 1101210022, 2011101202, 1102101202, 2011101022, 2210012220, 2011101220, 1120101022, 212012202, 210212022, 1102100111, 211101220, 2010211111, 1101012022, 1101010222, 2210210202, 1100120111, 1120101220, 1101012220, 2012011111, 1120101202, 211101202, 1101012202, 211101022, 1102101022, 1102101220, 2210011111, 212011111, 210211111, 1100121202, 1100121022, 2210210220, 2012210220, 212210220, 2012012220, 212012220, 2010212220, 210212220, 2012210202, 212210202, 2210012202, 2012012202, 2010212202, 210212202, 2210210022, 2012210022, 212210022, 2210012022, 2012012022, 212012022, 2010212022, 2210010222, 2012010222, 212010222, 2010210222, 210210222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .go [(false, 2), (false, 3)] <| .stop [[(false, 3), (true, 3), (false, 3)]] [([1], [])]),
  ((false, 1), (true, 0), [1110110120, 1110111011, 1110110102, 2202220011, 2021110120, 221110120, 2022202011, 222022011, 2201110120, 2202201102, 2022021102, 1111200211, 2220020211, 1111201120, 1111021120, 221110102, 222200211, 2022020211, 2201111011, 2021111011, 221111011, 1111022011, 2201110102, 2021110102, 2220201120, 2022201120, 222201120, 2220021120, 2202021120, 222021120, 2200221120, 2020221120, 220221120, 2220202011, 2202202011, 2202022011, 2200222011, 2020222011, 220222011, 1111220011, 1111202011, 1111020211, 1111201102, 1111021102, 2202201120, 2022021120, 2220220011, 2022220011, 222220011, 222202011, 2220022011, 2022022011, 2220200211, 2202200211, 2022200211, 2202020211, 222020211, 2200220211, 2020220211, 220220211, 2220201102, 2022201102, 222201102, 2220021102, 2202021102, 222021102, 2200221102, 2020221102, 220221102],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (true, 3)] <| .go [(true, 3), (false, 3)] <| .stop [[(false, 3), (false, 2), (false, 1), (false, 0), (true, 0)]] [([1], [])]),
  ((false, 1), (true, 1), [1110110220, 2202200111, 1110110202, 1110110022, 2022020111, 220220111, 1111200111, 2201110220, 2021110220, 221110220, 2022201202, 2202021202, 222201022, 1111020111, 1110111111, 2220200111, 2220020111, 222020111, 2200220111, 2020220111, 221110202, 2201110022, 2021110022, 1111201220, 1111021220, 2022200111, 222200111, 2202020111, 2201110202, 2021110202, 221110022, 1111021022, 2201111111, 2021111111, 221111111, 1111201202, 1111021202, 1111201022, 2220201220, 2202201220, 2022201220, 222201220, 2220021220, 2202021220, 2022021220, 222021220, 2200221220, 2020221220, 220221220, 2220201202, 2202201202, 222201202, 2220021202, 2022021202, 222021202, 2200221202, 2020221202, 220221202, 2220201022, 2202201022, 2022201022, 2220021022, 2202021022, 2022021022, 222021022, 2200221022, 2020221022, 220221022],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .go [(false, 2), (false, 3)] <| .stop [[(false, 3), (true, 3), (true, 2), (true, 1)]] [([1], [])]),
  ((false, 1), (true, 2), [1111100111, 1110011111, 1110210220, 2200120111, 2022100111, 222100111, 1110210202, 1110210022, 2220101220, 2201012220, 2202101202, 2021012202, 2020121022, 221012022, 220121202, 1111101022, 1110010222, 2021210220, 221210220, 2201210202, 1111101220, 1110012220, 2220100111, 2202100111, 2020120111, 220120111, 2201011111, 2021011111, 221011111, 1111101202, 1110012202, 1110012022, 2202101220, 2022101220, 222101220, 221210202, 2022101202, 2201210022, 2021210022, 2202101022, 222101022, 2201210220, 2200121220, 2020121220, 220121220, 2021012220, 221012220, 2021210202, 2220101202, 222101202, 2200121202, 2020121202, 2201012202, 221012202, 221210022, 2220101022, 2022101022, 2200121022, 220121022, 2201012022, 2021012022, 2201010222, 2021010222, 221010222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .go [(false, 2), (false, 3)] <| .stop [[(false, 3), (true, 3), (true, 2)]] [([1], [])]),
  ((false, 1), (true, 3), [1011100111, 1011101220, 2100120111, 1011101202, 1011101022, 121011111, 1210011111, 2101210220, 122100111, 1210210220, 120121220, 121210202, 2101012202, 2120100111, 2102100111, 121012220, 1012012220, 1210210202, 2100121202, 1210210022, 2101210022, 2100121022, 121012022, 120120111, 2101011111, 1010211111, 2102101220, 122101202, 1210012202, 122101022, 1210012022, 1210010222, 2101010222, 1012011111, 121210220, 1012210220, 2120101220, 122101220, 2100121220, 1210012220, 2101012220, 1010212220, 2101210202, 1012210202, 2120101202, 2102101202, 120121202, 121012202, 1012012202, 1010212202, 121210022, 1012210022, 2120101022, 2102101022, 120121022, 2101012022, 1012012022, 1010212022, 121010222, 1012010222, 1010210222],
    .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (false, 2)] <| .go [(false, 2), (false, 3)] <| .stop [[(false, 3), (true, 3)]] [([1], [])]),
  ((false, 2), (false, 0), [1110101210, 1110100121, 1111011101, 1110101012, 2200211101, 2021101210, 221101210, 2201120101, 2022011101, 222011101, 2021102101, 2202210210, 221120101, 2201101012, 2022210012, 2220010212, 1110120101, 2202011101, 2020211101, 220211101, 221101012, 1110102101, 1111210210, 2201101210, 1111012210, 2021120101, 2220011101, 2201102101, 221102101, 2021101012, 1111012012, 222210210, 2201100121, 2021100121, 221100121, 1111210012, 1111010212, 2220210210, 2022210210, 2220012210, 2202012210, 2022012210, 222012210, 2200212210, 2020212210, 220212210, 2220210012, 2202210012, 222210012, 2220012012, 2202012012, 2022012012, 222012012, 2200212012, 2020212012, 220212012, 2202010212, 2022010212, 222010212, 2200210212, 2020210212, 220210212],
    .go [(false, 2), (false, 3)] <| .go [(false, 3), (true, 3)] <| .go [(true, 3), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0)]] [([1], [])]),
  ((false, 2), (false, 1), [1110100111, 1110101220, 2201100111, 2021100111, 221100111, 1110101202, 1110101022, 2202012220, 2022012202, 222012022, 1111011111, 2021101220, 221101220, 2201101202, 221101202, 2201101022, 2021101022, 2220010222, 1111210220, 2201101220, 2200211111, 2020211111, 220211111, 1111210202, 2021101202, 1111210022, 221101022, 1111012220, 2220011111, 2202011111, 2022011111, 222011111, 1111012202, 1111012022, 1111010222, 2220210220, 2202210220, 2022210220, 222210220, 2220012220, 2022012220, 222012220, 2200212220, 2020212220, 220212220, 2220210202, 2202210202, 2022210202, 222210202, 2220012202, 2202012202, 222012202, 2200212202, 2020212202, 220212202, 2220210022, 2202210022, 2022210022, 222210022, 2220012022, 2202012022, 2022012022, 2200212022, 2020212022, 220212022, 2202010222, 2022010222, 222010222, 2200210222, 2020210222, 220210222],
    .go [(false, 2), (true, 2)] <| .go [(true, 2), (true, 3)] <| .go [(true, 3), (false, 3)] <| .go [(false, 3), (true, 3), (true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1)]] [([1], [])]),
  ((false, 2), (false, 3), [1100110111, 1100111220, 1100111202, 1100111022, 2011110111, 211110111, 1101201111, 1101021111, 2012202220, 212022220, 212202202, 2012022202, 1101220220, 1101220202, 1101220022, 1101202022, 1101022022, 1101200222, 1101020222, 2010222022, 210222022, 1101202220, 1101022220, 2210201111, 2210021111, 1101202202, 1101022202, 2011111220, 211111220, 2012201111, 212201111, 2012021111, 212021111, 2010221111, 210221111, 2011111202, 211111202, 2011111022, 211111022, 2210220220, 2012220220, 212220220, 2210202220, 212202220, 2210022220, 2012022220, 2010222220, 210222220, 2210220202, 2012220202, 212220202, 2210202202, 2012202202, 2210022202, 212022202, 2010222202, 210222202, 2210220022, 2012220022, 212220022, 2210202022, 2012202022, 212202022, 2210022022, 2012022022, 212022022, 2210200222, 2012200222, 212200222, 2210020222, 2012020222, 212020222, 2010220222, 210220222],
    .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (true, 3)] <| .stop [[(true, 3), (false, 3)]] [([1], [])]),
  ((false, 2), (true, 0), [1110101011, 1110120120, 2201101011, 2021101011, 221101011, 1111011102, 1111010211, 2220011120, 1110120102, 2200210211, 2200211102, 1110102120, 1110102102, 1110100122, 2201120120, 2021120120, 221120120, 2202011120, 2022011120, 222011120, 2022210011, 2220012011, 222010211, 2020211102, 220211102, 1111011120, 2202012011, 2022012011, 2020212011, 220212011, 2201120102, 2021120102, 221120102, 1111210011, 1111012011, 2200211120, 2020211120, 220211120, 2201102120, 2021102120, 221102120, 2220210011, 2202210011, 222210011, 222012011, 2200212011, 2220010211, 2202010211, 2022010211, 2020210211, 220210211, 2220011102, 2202011102, 2022011102, 222011102, 2201102102, 2021102102, 221102102, 2201100122, 2021100122, 221100122],
    .go [(false, 2), (false, 3)] <| .go [(false, 3), (true, 3)] <| .go [(true, 3), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0), (true, 0)]] [([1], [])]),
  ((false, 2), (true, 1), [1111010111, 1110101111, 1110120220, 2200210111, 2022010111, 222010111, 1110120202, 1110120022, 2220011220, 2201102220, 2202011202, 2021102202, 2020211022, 221102022, 220211202, 1111011022, 1110100222, 2021120220, 221120220, 2201120202, 1111011220, 1110102220, 2220010111, 2202010111, 2020210111, 220210111, 2201101111, 2021101111, 221101111, 1111011202, 1110102202, 1110102022, 2202011220, 2022011220, 222011220, 221120202, 2022011202, 2201120022, 2021120022, 2202011022, 222011022, 2201120220, 2200211220, 2020211220, 220211220, 2021102220, 221102220, 2021120202, 2220011202, 222011202, 2200211202, 2020211202, 2201102202, 221102202, 221120022, 2220011022, 2022011022, 2200211022, 220211022, 2201102022, 2021102022, 2201100222, 2021100222, 221100222],
    .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (true, 3)] <| .stop [[(true, 3), (false, 3), (true, 3), (true, 2), (true, 1)], [(true, 3), (false, 3), (false, 2), (true, 2), (true, 1)], [(true, 3), (false, 3), (false, 2), (false, 1), (false, 0), (true, 0), (true, 1)]] [([1], []), ([0, 0, 1], []), ([0, 1], [])]),
  ((false, 2), (true, 2), [2200110111, 1110202220, 2020110111, 220110111, 1110022202, 1110220022, 1110201111, 2200111220, 2200111202, 2200111022, 2021022220, 2021202202, 221202022, 1111110111, 1110021111, 1110220220, 220111220, 1110220202, 220111202, 2020111022, 1110022022, 1110200222, 1110020222, 2020111220, 1110022220, 2201201111, 2201021111, 221021111, 2020111202, 1110202202, 220111022, 1110202022, 1111111220, 2021201111, 221201111, 2021021111, 1111111202, 1111111022, 2201220220, 2021220220, 221220220, 2201202220, 2021202220, 221202220, 2201022220, 221022220, 2201220202, 2021220202, 221220202, 2201202202, 221202202, 2201022202, 2021022202, 221022202, 2201220022, 2021220022, 221220022, 2201202022, 2021202022, 2201022022, 2021022022, 221022022, 2201200222, 2021200222, 221200222, 2201020222, 2021020222, 221020222],
    .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (true, 3)] <| .stop [[(true, 3), (false, 3), (false, 2), (true, 2)]] [([1], [])]),
  ((false, 2), (true, 3), [2100110111, 1011110111, 120110111, 1210202220, 2100111220, 2100111202, 2100111022, 1210022202, 121202220, 121022202, 1210220022, 1012022220, 1012202202, 1210201111, 2101201111, 2101021111, 120111022, 1011111022, 120111220, 1011111220, 1210021111, 1010221111, 120111202, 1011111202, 1210220220, 2101220220, 2101022220, 1210220202, 2101220202, 2101202202, 2101220022, 1210202022, 2101202022, 1210022022, 2101022022, 1210200222, 2101200222, 1210020222, 2101020222, 121201111, 1012201111, 121021111, 1012021111, 121220220, 1012220220, 2101202220, 1012202220, 1210022220, 121022220, 1010222220, 121220202, 1012220202, 1210202202, 121202202, 2101022202, 1012022202, 1010222202, 121220022, 1012220022, 121202022, 1012202022, 121022022, 1012022022, 1010222022, 121200222, 1012200222, 121020222, 1012020222, 1010220222],
    .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .go [(true, 1), (true, 2)] <| .go [(true, 2), (true, 3)] <| .stop [[(true, 3), (false, 3), (true, 3)]] [([1], [])]),
  ((false, 3), (false, 0), [1101011101, 2011101210, 210211101, 1101210012, 1120101210, 2011100121, 1120100121, 211101012, 211120101, 1102101012, 1101210210, 2012011101, 2210012210, 2010212012, 212010212, 211101210, 1100121210, 1120120101, 2011102101, 1102102101, 1100120121, 1101012012, 2010210212, 1101012210, 2210011101, 212011101, 2010211101, 211102101, 1120101012, 2011101012, 1101010212, 1102101210, 2011120101, 1102120101, 1120102101, 1100122101, 211100121, 1102100121, 1100121012, 2210210210, 2012210210, 212210210, 2012012210, 212012210, 2010212210, 210212210, 2210210012, 2012210012, 212210012, 2210012012, 2012012012, 212012012, 210212012, 2210010212, 2012010212, 210210212],
    .go [(false, 3), (true, 3)] <| .go [(true, 3), (true, 2)] <| .go [(true, 2), (false, 2)] <| .ask [0, 0, 0, 0, 0, 0, 1, 0, 0, 0] 19 (.go [(false, 2), (true, 2), (true, 1)] <| .ask [0, 0, 0, 1, 0, 0, 0, 0, 0, 0] 19 (.go [(true, 1), (false, 1)] <| .ask [0, 0, 0, 2, 0, 0, 0, 0, 0, 2] 35 (.go [(false, 1), (true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0)]] [([1], [100, 0, 200]), ([1], []), ([1], [100]), ([1], [0, 0, 200])]) <| .go [(false, 1), (false, 0)] <| .stop [[(false, 0), (true, 0), (false, 0)]] [([1], [0, 0, 200]), ([1], [0, 100]), ([1], [50]), ([1], [0, 100, 200])]) <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0)]] [([1], []), ([1], [199]), ([1], [199, 200])]) <| .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (false, 1), (false, 0)], [(true, 0), (true, 1), (true, 0), (false, 0)]] [([0, 1], [99]), ([1], []), ([0, 1], [])]),
  ((false, 3), (false, 1), [2011100111, 1120100111, 1101011111, 211100111, 1101210220, 1100121220, 1101210202, 1101210022, 2011101202, 1102101202, 2011101022, 2210012220, 2011101220, 1120101022, 212012202, 210212022, 1102100111, 211101220, 2010211111, 1101012022, 1101010222, 2210210202, 1100120111, 1120101220, 1101012220, 2012011111, 1120101202, 211101202, 1101012202, 211101022, 1102101022, 1102101220, 2210011111, 212011111, 210211111, 1100121202, 1100121022, 2210210220, 2012210220, 212210220, 2012012220, 212012220, 2010212220, 210212220, 2012210202, 212210202, 2210012202, 2012012202, 2010212202, 210212202, 2210210022, 2012210022, 212210022, 2210012022, 2012012022, 212012022, 2010212022, 2210010222, 2012010222, 212010222, 2010210222, 210210222],
    .go [(false, 3), (true, 3)] <| .go [(true, 3), (true, 2)] <| .go [(true, 2), (false, 2)] <| .go [(false, 2), (true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1)]] [([1], [])]),
  ((false, 3), (false, 2), [1100110111, 1100111220, 1100111202, 1100111022, 2011110111, 211110111, 1101201111, 1101021111, 2012202220, 212022220, 212202202, 2012022202, 1101220220, 1101220202, 1101220022, 1101202022, 1101022022, 1101200222, 1101020222, 2010222022, 210222022, 1101202220, 1101022220, 2210201111, 2210021111, 1101202202, 1101022202, 2011111220, 211111220, 2012201111, 212201111, 2012021111, 212021111, 2010221111, 210221111, 2011111202, 211111202, 2011111022, 211111022, 2210220220, 2012220220, 212220220, 2210202220, 212202220, 2210022220, 2012022220, 2010222220, 210222220, 2210220202, 2012220202, 212220202, 2210202202, 2012202202, 2210022202, 212022202, 2010222202, 210222202, 2210220022, 2012220022, 212220022, 2210202022, 2012202022, 212202022, 2210022022, 2012022022, 212022022, 2210200222, 2012200222, 212200222, 2210020222, 2012020222, 212020222, 2010220222, 210220222],
    .go [(false, 3), (true, 3)] <| .go [(true, 3), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .go [(false, 0), (false, 1)] <| .stop [[(false, 1), (false, 2)]] [([1], [])]),
  ((false, 3), (true, 0), [1101011120, 2011101011, 1120101011, 1101010211, 211101011, 1101011102, 2210210011, 1100120122, 1102101011, 1101012011, 2011120120, 2010211120, 211120102, 210211102, 1120120120, 212011120, 211102120, 2012010211, 212010211, 1120120102, 2012011102, 2011102102, 1101210011, 1100121011, 2210011120, 1120102120, 2210012011, 2010212011, 210212011, 1120102102, 1120100122, 2011100122, 211120120, 1102120120, 2012011120, 210211120, 2011102120, 1102102120, 1100122120, 2012210011, 212210011, 2012012011, 212012011, 2210010211, 2010210211, 210210211, 2011120102, 1102120102, 2210011102, 212011102, 2010211102, 211102102, 1102102102, 1100122102, 211100122, 1102100122],
    .go [(false, 3), (true, 3)] <| .go [(true, 3), (true, 2)] <| .go [(true, 2), (false, 2)] <| .ask [0, 0, 0, 0, 0, 0, 1, 0, 0, 0] 19 (.go [(false, 2), (true, 2), (true, 1)] <| .ask [0, 0, 0, 2, 0, 0, 0, 0, 0, -2] 19 (.go [(true, 1), (false, 1)] <| .go [(false, 1), (false, 0)] <| .stop [[(false, 0), (true, 0)]] [([1], [50]), ([1], [50, 200])]) <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .stop [[(false, 0), (false, 1), (false, 0), (true, 0)]] [([1], []), ([1], [100]), ([1], [100, 200]), ([1], [0, 200])]) <| .go [(false, 2), (false, 1)] <| .ask [0, 0, 0, 1, 0, 0, 0, 0, 0, 0] 19 (.go [(false, 1), (true, 1)] <| .ask [0, 0, 2, 0, 0, 0, 0, 0, 0, 0] 19 (.go [(true, 1), (true, 0)] <| .stop [[(true, 0), (false, 0), (true, 0)]] [([1], []), ([1], [0, 100]), ([1], [0, 0, 99])]) <| .go [(true, 1), (false, 1), (false, 0)] <| .stop [[(false, 0), (true, 0)]] [([1], [100, 200]), ([1], []), ([1], [0, 0, 99]), ([1], [100, 200, 99])]) <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1), (true, 0)]] [([1], [199]), ([1], [])]),
  ((false, 3), (true, 1), [1101010111, 1101011220, 2010210111, 1101011202, 1101011022, 211101111, 1120101111, 2011120220, 212010111, 1120120220, 210211220, 211120202, 2011102202, 2210010111, 2012010111, 211102220, 1102102220, 1120120202, 2010211202, 1120120022, 2011120022, 2010211022, 211102022, 210210111, 2011101111, 1100121111, 2012011220, 212011202, 1120102202, 212011022, 1120102022, 1120100222, 2011100222, 1102101111, 211120220, 1102120220, 2210011220, 212011220, 2010211220, 1120102220, 2011102220, 1100122220, 2011120202, 1102120202, 2210011202, 2012011202, 210211202, 211102202, 1102102202, 1100122202, 211120022, 1102120022, 2210011022, 2012011022, 210211022, 2011102022, 1102102022, 1100122022, 211100222, 1102100222, 1100120222],
    .go [(false, 3), (true, 3)] <| .go [(true, 3), (true, 2)] <| .go [(true, 2), (false, 2)] <| .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .stop [[(true, 0), (true, 1)]] [([1], [])]),
  ((false, 3), (true, 2), [2010110111, 1101110111, 210110111, 1120202220, 2010111220, 2010111202, 2010111022, 1120022202, 211202220, 211022202, 1120220022, 1102022220, 1102202202, 1120201111, 2011201111, 2011021111, 210111022, 1101111022, 210111220, 1101111220, 1120021111, 1100221111, 210111202, 1101111202, 1120220220, 2011220220, 2011022220, 1120220202, 2011220202, 2011202202, 2011220022, 1120202022, 2011202022, 1120022022, 2011022022, 1120200222, 2011200222, 1120020222, 2011020222, 211201111, 1102201111, 211021111, 1102021111, 211220220, 1102220220, 2011202220, 1102202220, 1120022220, 211022220, 1100222220, 211220202, 1102220202, 1120202202, 211202202, 2011022202, 1102022202, 1100222202, 211220022, 1102220022, 211202022, 1102202022, 211022022, 1102022022, 1100222022, 211200222, 1102200222, 211020222, 1102020222, 1100220222],
    .go [(false, 3), (true, 3)] <| .go [(true, 3), (false, 3), (false, 2)] <| .go [(false, 2), (false, 1)] <| .go [(false, 1), (false, 0)] <| .go [(false, 0), (true, 0)] <| .go [(true, 0), (true, 1)] <| .stop [[(true, 1), (true, 2)]] [([1], [])]),
  ((false, 3), (true, 3), [110110111, 110111220, 110111202, 110111022, 1201110111, 1021110111, 111201111, 111021111, 1202202220, 1022022220, 1022202202, 1202022202, 111220220, 111220202, 111220022, 111202022, 111022022, 111200222, 111020222, 1200222022, 1020222022, 111202220, 111022220, 1220201111, 1220021111, 111202202, 111022202, 1201111220, 1021111220, 1202201111, 1022201111, 1202021111, 1022021111, 1200221111, 1020221111, 1201111202, 1021111202, 1201111022, 1021111022, 1220220220, 1202220220, 1022220220, 1220202220, 1022202220, 1220022220, 1202022220, 1200222220, 1020222220, 1220220202, 1202220202, 1022220202, 1220202202, 1202202202, 1220022202, 1022022202, 1200222202, 1020222202, 1220220022, 1202220022, 1022220022, 1220202022, 1202202022, 1022202022, 1220022022, 1202022022, 1022022022, 1220200222, 1202200222, 1022200222, 1220020222, 1202020222, 1022020222, 1200220222, 1020220222],
    .go [(false, 3), (true, 3)] <| .go [(true, 3), (true, 2)] <| .go [(true, 2), (true, 1)] <| .go [(true, 1), (true, 0)] <| .go [(true, 0), (false, 0)] <| .go [(false, 0), (false, 1)] <| .stop [[(false, 1), (false, 2), (false, 3), (true, 3)]] [([1], [])])]

/-- The cuts of the ladder with `n = 2` whose two parts are connected: the nodes of one part, and the links between the parts. -/
def fanAboveHumpLongCutsTwo : List (List FanAboveHumpLongNode × List ℕ) := [
  ([(false, 0)], [0, 1]), ([(true, 0)], [0, 2]), ([(false, 2)], [4, 6]), ([(true, 2)], [5, 6]), ([(false, 0), (true, 0)], [1, 2]), ([(false, 2), (true, 2)], [4, 5]), ([(false, 1)], [1, 3, 4]), ([(true, 1)], [2, 3, 5]), ([(false, 0), (false, 1)], [0, 3, 4]), ([(true, 0), (true, 1)], [0, 3, 5]), ([(false, 1), (false, 2)], [1, 3, 6]), ([(true, 1), (true, 2)], [2, 3, 6]), ([(false, 0), (true, 0), (false, 1)], [2, 3, 4]), ([(false, 0), (true, 0), (true, 1)], [1, 3, 5]), ([(false, 0), (false, 1), (false, 2)], [0, 3, 6])]

/-- The cuts of the ladder with `n = 3` whose two parts are connected: the nodes of one part, and the links between the parts. -/
def fanAboveHumpLongCutsThree : List (List FanAboveHumpLongNode × List ℕ) := [
  ([(false, 0)], [0, 1]), ([(true, 0)], [0, 2]), ([(false, 3)], [7, 9]), ([(true, 3)], [8, 9]), ([(false, 0), (true, 0)], [1, 2]), ([(false, 3), (true, 3)], [7, 8]), ([(false, 0), (true, 0), (false, 1), (true, 1)], [4, 5]), ([(false, 1)], [1, 3, 4]), ([(true, 1)], [2, 3, 5]), ([(false, 2)], [4, 6, 7]), ([(true, 2)], [5, 6, 8]), ([(false, 0), (false, 1)], [0, 3, 4]), ([(true, 0), (true, 1)], [0, 3, 5]), ([(false, 2), (false, 3)], [4, 6, 9]), ([(true, 2), (true, 3)], [5, 6, 9]), ([(false, 0), (true, 0), (false, 1)], [2, 3, 4]), ([(false, 0), (true, 0), (true, 1)], [1, 3, 5]), ([(false, 2), (false, 3), (true, 3)], [4, 6, 8]), ([(true, 2), (false, 3), (true, 3)], [5, 6, 7]), ([(false, 1), (false, 2)], [1, 3, 6, 7]), ([(true, 1), (true, 2)], [2, 3, 6, 8]), ([(false, 0), (false, 1), (false, 2)], [0, 3, 6, 7]), ([(true, 0), (true, 1), (true, 2)], [0, 3, 6, 8]), ([(false, 1), (false, 2), (false, 3)], [1, 3, 6, 9]), ([(true, 1), (true, 2), (true, 3)], [2, 3, 6, 9]), ([(false, 0), (true, 0), (false, 1), (false, 2)], [2, 3, 6, 7]), ([(false, 0), (true, 0), (true, 1), (true, 2)], [1, 3, 6, 8]), ([(false, 0), (false, 1), (false, 2), (false, 3)], [0, 3, 6, 9])]

/-- Four times the bounds of the weights for `n = 2`, `ϑ = 15/4`; `e = 0` for a link of any size, `e = 1` for full size. -/
def fanAboveHumpLongBoxTwo (e₁ e₂ e₃ e₄ : ℤ) : List (ℤ × ℤ) := [(4, 15), (4 * e₁, 15), (4 * e₂, 15), (8, 30), (8 * e₃, 30), (8 * e₄, 30), (4, 15)]

/-- Four times the bounds of the weights for `n = 3`, full size, `ϑ = 15/4`. -/
def fanAboveHumpLongBoxThree : List (ℤ × ℤ) := [(4, 15), (4, 15), (4, 15), (8, 30), (8, 30), (8, 30), (8, 30), (8, 30), (8, 30), (4, 15)]

/-- The cuts are cuts. -/
theorem fanAboveHumpLong_cuts_two : fanAboveHumpLongCutsTwo.all (fanAboveHumpLongCut 2) = true := by decide +kernel
/-- The cuts are cuts. -/
theorem fanAboveHumpLong_cuts_three : fanAboveHumpLongCutsThree.all (fanAboveHumpLongCut 3) = true := by decide +kernel
/-- Each row of this table passes both checks. -/
theorem fanAboveHumpLong_full_ok : fanAboveHumpLongFull.all (fanAboveHumpLongRowOk 2 39 20 (fanAboveHumpLongBoxTwo 1 1 1 1) fanAboveHumpLongCutsTwo) = true := by decide +kernel
/-- Each row of this table passes both checks. -/
theorem fanAboveHumpLong_ff_ok : fanAboveHumpLongShortFF.all (fanAboveHumpLongRowOk 2 199 100 (fanAboveHumpLongBoxTwo 0 1 0 1) fanAboveHumpLongCutsTwo) = true := by decide +kernel
/-- Each row of this table passes both checks. -/
theorem fanAboveHumpLong_ft_ok : fanAboveHumpLongShortFT.all (fanAboveHumpLongRowOk 2 199 100 (fanAboveHumpLongBoxTwo 0 1 1 0) fanAboveHumpLongCutsTwo) = true := by decide +kernel
/-- Each row of this table passes both checks. -/
theorem fanAboveHumpLong_tf_ok : fanAboveHumpLongShortTF.all (fanAboveHumpLongRowOk 2 199 100 (fanAboveHumpLongBoxTwo 1 0 0 1) fanAboveHumpLongCutsTwo) = true := by decide +kernel
/-- Each row of this table passes both checks. -/
theorem fanAboveHumpLong_tt_ok : fanAboveHumpLongShortTT.all (fanAboveHumpLongRowOk 2 199 100 (fanAboveHumpLongBoxTwo 1 0 1 0) fanAboveHumpLongCutsTwo) = true := by decide +kernel
/-- Each row of this table passes both checks. -/
theorem fanAboveHumpLong_three_ok : fanAboveHumpLongThree.all (fanAboveHumpLongRowOk 3 199 100 fanAboveHumpLongBoxThree fanAboveHumpLongCutsThree) = true := by decide +kernel

/-! ## The ratios -/

section Ratios

/-- **From a checked table to instances**: rungs of full size, side links with lower ends `e a j` at most the size. -/
theorem fanAboveHumpLong_ratio {n bn bd : ℕ} (bn0 : 0 < bn) (bd0 : 0 < bd) {box : List (ℤ × ℤ)} {rows : List FanAboveHumpLongRow} {cuts : List (List FanAboveHumpLongNode × List ℕ)} (hq : cuts.all (fanAboveHumpLongCut n) = true) (ok : rows.all (fanAboveHumpLongRowOk n bn bd box cuts) = true) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ}
    (he : ∀ a j, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) (hr : (rows.any fun r => decide (r.1 = (false, x) ∧ r.2.1 = ((b' ^^ b), y))) = true)
    (hb : ∀ W : ℕ → ℝ, (∀ i ≤ n, 4 * 2 ^ min i (n - i) ≤ W (3 * i) ∧ W (3 * i) ≤ 15 * 2 ^ min i (n - i)) → (∀ a, ∀ j < n, 4 * e (a ^^ b) j ≤ W (3 * j + if a then 2 else 1) ∧ W (3 * j + if a then 2 else 1) ≤ 15 * 2 ^ min j (n - j)) → FanAboveHumpLongBox W 0 box) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (bn / bd)) J ∧ ratio (fanAboveLastRule (bn / bd)) J ≤ bn / bd := by
  have pp : ∀ i : ℕ, (0 : ℝ) < 2 ^ min i (n - i) := fun i => by positivity
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := n) (r := fun i => 2 ^ min i (n - i)) (α := e false) (β := e true) pp (fun j => (he false j).1) (fun j => (he true j).1) h1 hx hy hne
  have side : ∀ a, ∀ j < n, rungsSide c I.lo a j = e a j := fun a j hj => by
    cases a
    exacts [e3 j hj, e2 j hj]
  refine ⟨I, c, H, hv, hhi, e1, side, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have up : ∀ {l m : ℝ}, 0 < l → l ≤ m → 4 * (θ * l) ≤ 15 * m := fun {l m} l0 lm => by nlinarith
  have hbox : ∀ w : Sym2 (Fin I'.n) → ℝ, (∀ E ∈ I'.G.edgeSet, I'.lo E ≤ w E ∧ w E ≤ I'.hi E) → FanAboveHumpLongBox (fanAboveHumpLongWeight (fun a j => c (a ^^ b) j) w) 0 box := fun w hw => by
    refine hb _ (fun i hi => ?_) fun a j hj => ?_
    · have a : I'.lo s(c false i, c true i) ≤ rungsRung c w i ∧ rungsRung c w i ≤ I'.hi s(c false i, c true i) := hw _ (H.rung false hi).1
      have a' : I'.lo s(c false i, c true i) = 2 ^ min i (n - i) := e1 i hi
      rw [hhi, a'] at a
      have f : rungsRung (fun a j => c (a ^^ b) j) w i = rungsRung c w i := by
        cases b
        · rfl
        · exact congrArg w Sym2.eq_swap
      rw [fanAboveHumpLong_rung, f]
      exact ⟨by linarith [a.1], (mul_le_mul_of_nonneg_left a.2 (by norm_num)).trans (up (pp i) le_rfl)⟩
    · have k : I'.lo s(c (a ^^ b) j, c (a ^^ b) (j + 1)) ≤ rungsSide c w (a ^^ b) j ∧ rungsSide c w (a ^^ b) j ≤ I'.hi s(c (a ^^ b) j, c (a ^^ b) (j + 1)) := hw _ (H.side _ hj).1
      have k' : I'.lo s(c (a ^^ b) j, c (a ^^ b) (j + 1)) = e (a ^^ b) j := side _ j hj
      rw [hhi, k'] at k
      have f : rungsSide (fun a j => c (a ^^ b) j) w a j = rungsSide c w (a ^^ b) j := rfl
      rw [fanAboveHumpLong_side, f]
      exact ⟨by linarith [k.1], (mul_le_mul_of_nonneg_left k.2 (by norm_num)).trans (up (he _ j).1 (he _ j).2)⟩
  obtain ⟨W, hW⟩ := fanAboveHumpLong_table (b := b) (b' := b') (Ok := fun w => ∀ E ∈ I'.G.edgeSet, I'.lo E ≤ w E ∧ w E ≤ I'.hi E) H bn0 bd0 hq ok hx hy hr hbox fun w hw u v huv => (I'.lo_pos _ huv.1).le.trans (hw _ huv.1).1
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (div_pos (Nat.cast_pos.2 bn0) (Nat.cast_pos.2 bd0)) ⟨W, opposite_global le_rfl hW fun w hw => hw⟩

/-- The box for `n = 2`. -/
theorem fanAboveHumpLong_box_two {W : ℕ → ℝ} {e₁ e₂ e₃ e₄ : ℤ} {l : Bool → ℕ → ℝ} (hr : ∀ i ≤ 2, 4 * 2 ^ min i (2 - i) ≤ W (3 * i) ∧ W (3 * i) ≤ 15 * 2 ^ min i (2 - i)) (hs : ∀ a, ∀ j < 2, 4 * l a j ≤ W (3 * j + if a then 2 else 1) ∧ W (3 * j + if a then 2 else 1) ≤ 15 * 2 ^ min j (2 - j))
    (h1 : (e₁ : ℝ) ≤ l false 0) (h2 : (e₂ : ℝ) ≤ l true 0) (h3 : 2 * (e₃ : ℝ) ≤ l false 1) (h4 : 2 * (e₄ : ℝ) ≤ l true 1) : FanAboveHumpLongBox W 0 (fanAboveHumpLongBoxTwo e₁ e₂ e₃ e₄) := by
  have r0 := hr 0 (by omega)
  have r1 := hr 1 (by omega)
  have r2 := hr 2 (by omega)
  have s0 := hs false 0 (by omega)
  have t0 := hs true 0 (by omega)
  have s1 := hs false 1 (by omega)
  have t1 := hs true 1 (by omega)
  norm_num at r0 r1 r2 s0 t0 s1 t1
  simp only [fanAboveHumpLongBoxTwo, FanAboveHumpLongBox, Nat.zero_add, Nat.reduceAdd]
  push_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩ <;> linarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, s0.1, s0.2, s1.1, s1.2, t0.1, t0.2, t1.1, t1.2]

/-- The box for `n = 3`, full size. -/
theorem fanAboveHumpLong_box_three {W : ℕ → ℝ} (hr : ∀ i ≤ 3, 4 * 2 ^ min i (3 - i) ≤ W (3 * i) ∧ W (3 * i) ≤ 15 * 2 ^ min i (3 - i)) (hs : ∀ a : Bool, ∀ j < 3, 4 * 2 ^ min j (3 - j) ≤ W (3 * j + if a then 2 else 1) ∧ W (3 * j + if a then 2 else 1) ≤ 15 * 2 ^ min j (3 - j)) :
    FanAboveHumpLongBox W 0 fanAboveHumpLongBoxThree := by
  have r0 := hr 0 (by omega)
  have r1 := hr 1 (by omega)
  have r2 := hr 2 (by omega)
  have r3 := hr 3 (by omega)
  have s0 := hs false 0 (by omega)
  have t0 := hs true 0 (by omega)
  have s1 := hs false 1 (by omega)
  have t1 := hs true 1 (by omega)
  have s2 := hs false 2 (by omega)
  have t2 := hs true 2 (by omega)
  norm_num at r0 r1 r2 r3 s0 t0 s1 t1 s2 t2
  simp only [fanAboveHumpLongBoxThree, FanAboveHumpLongBox, Nat.zero_add, Nat.reduceAdd, Int.cast_ofNat]
  exact ⟨r0, s0, t0, r1, s1, t1, r2, s2, t2, r3, trivial⟩

/-- The full table contains all pairs. -/
theorem fanAboveHumpLong_full_any : ∀ (a : Bool) (x y : Fin 3), (false, x.1) ≠ (a, y.1) → (fanAboveHumpLongFull.any fun r => decide (r.1 = (false, x.1) ∧ r.2.1 = (a, y.1))) = true := by decide +kernel

/-- The tables with links of any size contain all pairs but one in two of them. -/
theorem fanAboveHumpLong_short_any : ∀ (a : Bool) (x y : Fin 3), (false, x.1) ≠ (a, y.1) → (fanAboveHumpLongShortFF.any fun r => decide (r.1 = (false, x.1) ∧ r.2.1 = (a, y.1))) = true ∧ (fanAboveHumpLongShortFT.any fun r => decide (r.1 = (false, x.1) ∧ r.2.1 = (a, y.1))) = true ∧
    ((x.1 = 0 ∧ y.1 = 2 ∧ a = false) ∨ (fanAboveHumpLongShortTF.any fun r => decide (r.1 = (false, x.1) ∧ r.2.1 = (a, y.1))) = true) ∧ ((x.1 = 0 ∧ y.1 = 2 ∧ a = true) ∨ (fanAboveHumpLongShortTT.any fun r => decide (r.1 = (false, x.1) ∧ r.2.1 = (a, y.1))) = true) := by decide +kernel

/-- The table for `n = 3` contains all pairs but one. -/
theorem fanAboveHumpLong_three_any : ∀ (a : Bool) (x y : Fin 4), (false, x.1) ≠ (a, y.1) → (x.1 = 0 ∧ y.1 = 3 ∧ a = true) ∨ (fanAboveHumpLongThree.any fun r => decide (r.1 = (false, x.1) ∧ r.2.1 = (a, y.1))) = true := by decide +kernel

/-- Exchange of the sides keeps the ends different. -/
theorem fanAboveHumpLong_ne {b b' : Bool} {x y : ℕ} (h : (b, x) ≠ (b', y)) : (false, x) ≠ ((b' ^^ b), y) := fun e => h (by
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  cases b <;> cases b' <;> simp at e1 ⊢)

/-- Two sides, both different from a third one. -/
theorem fanAboveHumpLong_other {z b b' : Bool} (h : ¬ z = b) (k : (b' ^^ b) = true) : z = b' := by revert z b b'; decide

/-- Two sides, both equal to a third one. -/
theorem fanAboveHumpLong_same {z b b' : Bool} (h : z = b) (k : (b' ^^ b) = false) : z = b' := by revert z b b'; decide

/-- **`n = 2`, full-size links, `1 ≤ ϑ ≤ 15/4`** (item (1) of the task, for the whole range): rungs `1, 2, 1`, both side links `1` in gap `0` and `2` in gap `1`, `s`, `t` any two different nodes: ratio at most `39/20` for all weights. -/
theorem fanAboveHumpLong_two {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 2 c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ 2, rungsRung c I.lo i = 2 ^ min i (2 - i)) ∧ (∀ a, ∀ j < 2, rungsSide c I.lo a j = 2 ^ min j (2 - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  have r := fanAboveHumpLong_ratio (by norm_num) (by norm_num) fanAboveHumpLong_cuts_two fanAboveHumpLong_full_ok h1 h2 (e := fun _ j => 2 ^ min j (2 - j)) (fun _ j => ⟨by positivity, le_rfl⟩) b b' hx hy hne
    (fanAboveHumpLong_full_any _ ⟨x, by omega⟩ ⟨y, by omega⟩ (fanAboveHumpLong_ne hne)) fun W hr hs => fanAboveHumpLong_box_two (l := fun _ j => 2 ^ min j (2 - j)) hr hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast r

/-- The same for `2 < ϑ < 941/251`, so for all `ϑ` between `5997/1990 = 3.0135…` and `941/251`: the ratio is at most `min ϑ 2 - 1/20`. -/
theorem fanAboveHumpLong_two_below {θ : ℝ} (h1 : 2 < θ) (h2 : θ < 941 / 251) (b b' : Bool) {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 2 c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ 2, rungsRung c I.lo i = 2 ^ min i (2 - i)) ∧ (∀ a, ∀ j < 2, rungsSide c I.lo a j = 2 ^ min j (2 - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ min θ 2 - 1 / 20 := by
  have r := fanAboveHumpLong_two (by linarith) (by linarith) b b' hx hy hne
  rwa [min_eq_right h1.le, show (2 : ℝ) - 1 / 20 = 39 / 20 by norm_num]

/-- **`n = 3`, full-size links, `1 ≤ ϑ ≤ 15/4`**: rungs `1, 2, 2, 1`, side links `1, 2, 2`; `s`, `t` any two different nodes, except `s` in column `0` and `t` in column `3` on the other side: ratio at most `199/100` for all weights. -/
theorem fanAboveHumpLong_three {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ 3) (hy : y ≤ 3) (hne : (b, x) ≠ (b', y)) (hex : ¬ (x = 0 ∧ y = 3 ∧ b' ≠ b)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 3 c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ 3, rungsRung c I.lo i = 2 ^ min i (3 - i)) ∧ (∀ a, ∀ j < 3, rungsSide c I.lo a j = 2 ^ min j (3 - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ 199 / 100 := by
  have r := fanAboveHumpLong_ratio (by norm_num) (by norm_num) fanAboveHumpLong_cuts_three fanAboveHumpLong_three_ok h1 h2 (e := fun _ j => 2 ^ min j (3 - j)) (fun _ j => ⟨by positivity, le_rfl⟩) b b' hx hy hne
    ((fanAboveHumpLong_three_any _ ⟨x, by omega⟩ ⟨y, by omega⟩ (fanAboveHumpLong_ne hne)).resolve_left fun h => hex ⟨h.1, h.2.1, by rintro rfl; simp at h⟩) fun W hr hs => fanAboveHumpLong_box_three hr hs
  exact_mod_cast r

/-- **`n = 2`, one side link of any size in each gap, `1 ≤ ϑ ≤ 15/4`** (item (3) of the task for `n = 2`, up to one configuration): rungs `1, 2, 1`; in gap `j` the side link on the side `h j` has any lower end `l j` in `(0, 2 ^ min j (2 - j)]`, the other one the full size.
`s`, `t` are any two different nodes, except the case that `s` is in column `0`, `t` in column `2`, the link of any size of gap `0` is on the side opposite `s`, and that of gap `1` is on the side of `t`.  The ratio is at most `199/100` for all weights. -/
theorem fanAboveHumpLong_two_second {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (h : ℕ → Bool) {l : ℕ → ℝ} (hl : ∀ j, 0 < l j ∧ l j ≤ 2 ^ min j (2 - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hne : (b, x) ≠ (b', y)) (hex : ¬ (x = 0 ∧ y = 2 ∧ h 0 ≠ b ∧ h 1 = b')) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 2 c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ 2, rungsRung c I.lo i = 2 ^ min i (2 - i)) ∧ (∀ j < 2, rungsSide c I.lo (h j) j = l j ∧ rungsSide c I.lo (!h j) j = 2 ^ min j (2 - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ 199 / 100 := by
  obtain ⟨e, he⟩ : ∃ e : Bool → ℕ → ℝ, ∀ a j, e a j = if h j = a then l j else 2 ^ min j (2 - j) := ⟨_, fun _ _ => rfl⟩
  have e0 : ∀ a j, 0 < e a j ∧ e a j ≤ 2 ^ min j (2 - j) := fun a j => by
    rw [he]; split_ifs
    exacts [hl j, ⟨by positivity, le_rfl⟩]
  have own : ∀ j, e (h j) j = l j := fun j => by rw [he, ite_eq_left rfl]
  have other : ∀ a j, h j ≠ a → e a j = 2 ^ min j (2 - j) := fun a j k => by rw [he, ite_eq_right k]
  have zero : ∀ a, ((0 : ℤ) : ℝ) ≤ e a 0 ∧ 2 * ((0 : ℤ) : ℝ) ≤ e a 1 := fun a => ⟨by simpa using (e0 a 0).1.le, by simpa using (e0 a 1).1.le⟩
  have one0 : ∀ a, h 0 ≠ a → ((1 : ℤ) : ℝ) ≤ e a 0 := fun a k => by rw [other a 0 k]; norm_num
  have one1 : ∀ a, h 1 ≠ a → 2 * ((1 : ℤ) : ℝ) ≤ e a 1 := fun a k => by rw [other a 1 k]; norm_num
  obtain ⟨a1, a2, a3, a4⟩ := fanAboveHumpLong_short_any (b' ^^ b) ⟨x, by omega⟩ ⟨y, by omega⟩ (fanAboveHumpLong_ne hne)
  have r : ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 2 c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ 2, rungsRung c I.lo i = 2 ^ min i (2 - i)) ∧ (∀ a, ∀ j < 2, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule ((199 : ℕ) / (100 : ℕ))) J ∧ ratio (fanAboveLastRule ((199 : ℕ) / (100 : ℕ))) J ≤ (199 : ℕ) / (100 : ℕ) := by
    by_cases k0 : h 0 = b <;> by_cases k1 : h 1 = b
    · exact fanAboveHumpLong_ratio (by norm_num) (by norm_num) fanAboveHumpLong_cuts_two fanAboveHumpLong_ff_ok h1 h2 e0 b b' hx hy hne a1 fun W hr hs => fanAboveHumpLong_box_two (l := fun a j => e (a ^^ b) j) hr hs (zero _).1 (one0 _ (by rw [k0]; cases b <;> decide)) (zero _).2 (one1 _ (by rw [k1]; cases b <;> decide))
    · exact fanAboveHumpLong_ratio (by norm_num) (by norm_num) fanAboveHumpLong_cuts_two fanAboveHumpLong_ft_ok h1 h2 e0 b b' hx hy hne a2 fun W hr hs => fanAboveHumpLong_box_two (l := fun a j => e (a ^^ b) j) hr hs (zero _).1 (one0 _ (by rw [k0]; cases b <;> decide)) (one1 _ (by simpa using k1)) (zero _).2
    · exact fanAboveHumpLong_ratio (by norm_num) (by norm_num) fanAboveHumpLong_cuts_two fanAboveHumpLong_tf_ok h1 h2 e0 b b' hx hy hne (a3.resolve_left fun q => hex ⟨q.1, q.2.1, k0, fanAboveHumpLong_same k1 q.2.2⟩) fun W hr hs =>
        fanAboveHumpLong_box_two (l := fun a j => e (a ^^ b) j) hr hs (one0 _ (by simpa using k0)) (zero _).1 (zero _).2 (one1 _ (by rw [k1]; cases b <;> decide))
    · exact fanAboveHumpLong_ratio (by norm_num) (by norm_num) fanAboveHumpLong_cuts_two fanAboveHumpLong_tt_ok h1 h2 e0 b b' hx hy hne (a4.resolve_left fun q => hex ⟨q.1, q.2.1, k0, fanAboveHumpLong_other k1 q.2.2⟩) fun W hr hs =>
        fanAboveHumpLong_box_two (l := fun a j => e (a ^^ b) j) hr hs (one0 _ (by simpa using k0)) (zero _).1 (one1 _ (by simpa using k1)) (zero _).2
  obtain ⟨I, c, H, hv, hhi, e1, e2, g1, g2, r⟩ := r
  refine ⟨I, c, H, hv, hhi, e1, fun j hj => ⟨by rw [e2 _ j hj, own], by rw [e2 _ j hj, other _ j (by cases h j <;> decide)]⟩, g1, g2, ?_⟩
  exact_mod_cast r

end Ratios

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLong
