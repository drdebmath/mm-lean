module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpLong
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)` and side links of any length up to their size, two short links in the same gap allowed: `n = 1`, and `n = 2` up to one case, ratio `39/20` for all `ϑ ≤ 15/4`

Hub task #8093 (continues `EstimatesFanAboveHumpOddBoth`, #8074, and `EstimatesFanAboveHumpLong`, #7949), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task** (can short side links force ratios near `2`; small games) is answered by a computation only, see below: no sign of it for `n ≤ 4`.
**Item (2)** (one constant for all `n`, side links at least a fixed part of their size) **is not proved**, for no `n ≥ 3`.
**Item (3)** (side links of any length) **is proved for `n = 1`, and for `n = 2` except the case `FanAboveHumpShortAllLeft`**; nothing for `n ≥ 3`, and no family with ratio `2`.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  Rungs have their size as lower end; the side link of gap `j` on the side `a` has **any** lower end `e a j` in `(0, size]`; upper ends are `ϑ` times the lower ends, `1 ≤ ϑ ≤ 15/4`.

* `fanAboveHumpShortAll_one`: `n = 1`, all pairs `s ≠ t`: ratio at most `39/20`.  (`fanAboveHumpEqual_one` needs one of the two side links of full size, with `19/10`.)
* `fanAboveHumpShortAll_two`: `n = 2` (rungs `1, 2, 1`, side links up to `1` and `2`), `s ≠ t`: ratio at most `39/20` if a side link of gap `1` has its full size `2` (the other three are free), or if `s` and `t` are neighbours other than the two nodes of column `1` (all four are free).
* What is left for `n = 2` is `FanAboveHumpShortAllLeft`: both side links of gap `1` are shorter than `2`, and `s`, `t` are not such neighbours.
* `fanAboveHumpShortAll_two_second`: `n = 2`, one side link of any size in each gap, on any sides, **all** pairs `s ≠ t`.  These are the instances of `fanAboveHumpLong_two_second` without its exception (`s` in column `0`, `t` in column `2`, the short link of gap `0` opposite `s`, that of gap `1` on the side of `t`), so that exception is settled.
* `fanAboveHumpShortAll_two_below`: for `2 < ϑ < 941/251` the bound is `min(ϑ, 2) - 1/20`.

## The rules

A rule is a tree (`FanAboveHumpShortAllTree`).  It differs from `FanAboveHumpLongTree` in two points:

* `go`: the robot walks to the next new node by the **cheapest** of some known ways, so a choice of the way needs no test;
* `ask`: a test compares a form in the weights seen so far **plus a form in the lower ends** with a number.  The lower ends of all links are known from the start, so one rule serves all lengths of the side links.

## Proof

*The check of a leaf* (`fanAboveHumpShortAllFits`).  What is paid must be at most `39/20` times each tour.  The cheapest way of each step is at most each mean of its ways, and the tests are added with multipliers.  What remains is a form `a · w + d · l` for each link with weight `w` and lower end `l`, where `l ≤ w ≤ 15/4 l` and `0 ≤ l ≤ size`.
Its least value has a closed form (`fanAboveHumpShortAll_link`): `size · min(0, min(4 a, 15 a) + 4 d)` in the unit used here, and the same without `min(0, ·)` if `l` is the size.
*From a check to a plan* (`fanAboveHumpShortAll_sound`): induction over the tree with `fanAboveEnd_after` and `fanAboveEnd_fixed`.  Forms, walks, the scan of all tours and the cuts are those of `EstimatesFanAboveHumpLong`.
*The tables* are data, found by the search below; the proof uses only that they pass the checks, which the kernel evaluates (`decide +kernel`).

## By computation (no theorem rests on this)

Local C++, about 28 CPU-minutes for all searches of this task by estimate (the task allows 30).

* **Small exact games, item (1).**  A finite set of weights for each link, so each value is a lower estimate for its lower ends; the lower ends were sampled or improved by local search, `ϑ` was `3.74` or `15/4`.  Highest values found: `1.66` for `n = 2` (3 to 5 weights), `1.64` for `n = 3` (2 weights; `1.60` with 3 weights, few samples), `1.57` for `n = 4` (2 weights, 155 samples).  So no family near `2` was seen; this proves nothing about larger `n`, or about the lengths not tried.
* **The lower ends matter.**  If the rule may not use them, so that a side link is anywhere between `0` and `15/4` times its size, the value for `n = 2` grows with the number of weights: `1.69` (3), `1.90` (6), `1.96` (9).
* For the case `FanAboveHumpShortAllLeft` no table was found in this time.  The values above suggest that this is a limit of the search, not a lower bound.

## Status

"Ladder" means `RungsLadder`; "tour" means `ModesTour`; "plan" means `ModesPlan` or `FanAboveEndPlan`; "box" means `FanAboveHumpShortAllBox`; "known" means that the weights at visited nodes are fixed.

| source | Lean | status |
|---|---|---|
| (none) weights with lower ends, least value of a form | `FanAboveHumpShortAllBox`, `fanAboveHumpShortAllLow` | DEFINED |
| (none) first coefficient | `fanAboveHumpShortAll_head` | PROVED (no hypotheses) |
| (none) one link; all links | `fanAboveHumpShortAll_link`, `fanAboveHumpShortAll_low` | PROVED (hypotheses: `l ≤ v`, `4 v ≤ 15 l`, `0 ≤ l ≤ 4 s`, and `l = 4 s` if not marked; for the second one the box, and forms not longer than it) |
| (none) steps with a choice, conditions | `FanAboveHumpShortAllPaid`, `fanAboveHumpShortAllMix`, `…Tot`, `…Right` | DEFINED |
| (none) means of the ways; sums of conditions | `fanAboveHumpShortAll_mean`, `fanAboveHumpShortAll_right` | PROVED (hypotheses: the multipliers of each step have the sum `k`, and what is paid is at most each way; the conditions hold) |
| (none) one leaf against one tour, all tours | `fanAboveHumpShortAllFits`, `…FitsAll`; `fanAboveHumpShortAll_fits`, `fanAboveHumpShortAll_fits_all` | DEFINED; PROVED (hypotheses: the check, the box, the conditions, what is paid; for the last one only the check) |
| (none) rules and their check | `FanAboveHumpShortAllTree`, `fanAboveHumpShortAllCheck`, `FanAboveHumpShortAllRow`, `fanAboveHumpShortAllRowOk`, `…Has` | DEFINED |
| (none) **a checked rule is a plan against the listed tours** | `fanAboveHumpShortAll_sound` | PROVED (hypotheses: ladder, `bn, bd > 0`, tours not empty, `t` in a column `≤ n`, the check, known, the box, the tests hold, what is paid) |
| (none) **from the checks to the plan** | `fanAboveHumpShortAll_run`, `fanAboveHumpShortAll_table` | PROVED (hypotheses: ladder, `bn, bd > 0`, columns `≤ n`, checked cuts, checks of the rule and of the scan, the box, weights `≥ 0`; for the second one the pair is in the table) |
| (none) the data | `fanAboveHumpShortAllOne`, `…Near`, `…FullF`, `…FullT`, `…Cuts`, `…BoxOne`, `…BoxTwo` | DEFINED |
| (none) the data pass the checks and contain the pairs | `fanAboveHumpShortAll_cuts`, `…_one_ok`, `…_near_ok`, `…_fullF_ok`, `…_fullT_ok`, `…_one_any`, `…_two_any` | PROVED (finite checks by the kernel) |
| (none) neighbours; the case left out | `FanAboveHumpShortAllNext`, `FanAboveHumpShortAllLeft` | DEFINED |
| (none) from a table to instances | `fanAboveHumpShortAll_ratio` | PROVED (hypotheses: checked cuts and table, `bn, bd > 0`, `1 ≤ θ ≤ 15/4`, lower ends of side links in `(0, size]`, `x, y ≤ n`, two different nodes, the pair is in the table, the box contains the weights) |
| (none) **`n = 1`, side links of any size** (item (3) for `n = 1`) | `fanAboveHumpShortAll_one` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, `0 < e a j ≤ size`, `x, y ≤ 1`, two different nodes) |
| (none) the box for `n = 2` | `fanAboveHumpShortAll_box_two` | PROVED (hypotheses: bounds of weights and lower ends; an unmarked link of gap `1` has the lower end `2`) |
| (none) **`n = 2`, side links of any size** (item (3) for `n = 2`, a part) | `fanAboveHumpShortAll_two` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, `0 < e a j ≤ size`, `x, y ≤ 2`, two different nodes, not `FanAboveHumpShortAllLeft`) |
| (none) the same as `min θ 2 - 1/20` | `fanAboveHumpShortAll_two_below` | PROVED (hypotheses: as before, `2 < θ < 941/251`) |
| (none) **`n = 2`, one side link of any size in each gap, all pairs** | `fanAboveHumpShortAll_two_second` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, `0 < l j ≤ size`, `x, y ≤ 2`, two different nodes) |
| (none) the case `FanAboveHumpShortAllLeft` | none | NOT STATED: no rule found, no lower bound |
| (none) item (2): one constant for all `n`, side links at least a fixed part of their size | none | NOT STATED: no rule, no lower bound |
| (none) item (3) for `n ≥ 3` | none | NOT STATED beyond `fanAboveHumpEqual_second` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **`n = 2`, both side links of gap `1` shorter than `2`, `s` and `t` not neighbours, or the two nodes of column `1`** (`FanAboveHumpShortAllLeft`): no rule and no lower bound.
2. **Side links shorter than the size for `n ≥ 3`**, below `1990/5997 ϑ` times the size, or at all for `ϑ > 5997/1990`: so items (2) and (3) of the task for all `n ≥ 3`.  The tool works for each fixed `n`, but the tables grow with `n`.
3. **A lower bound for every rule** at some `ϑ < 941/251`, or a family that forces ratios near `2`.
4. Rungs with other lower ends than the sizes.
5. `ϑ > 15/4`.
6. **Factors other than `2`** (`q ^ min(j, n - j)`, `q ≠ 2`): not treated in this file.
7. The case `s = t`, and the ladder with one column (`n = 0`).
8. The constant `39/20` is not optimised.
9. The growing ladder; graphs that are not ladders; randomised algorithms; row E2 itself.

-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpShortAll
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLong

/-! ## Weights with known lower ends -/

section Forms

variable {W L : ℕ → ℝ}

/-- `W` are the weights and `L` their lower ends, both taken four times: each weight is between its lower end and `15/4` times it, each lower end is at most the size, and equal to it if the link is not marked `true`. -/
def FanAboveHumpShortAllBox (W L : ℕ → ℝ) : ℕ → List (Bool × ℤ) → Prop
  | _, [] => True
  | i, (k, s) :: m => (L i ≤ W i ∧ 4 * W i ≤ 15 * L i ∧ 0 ≤ L i ∧ L i ≤ 4 * s ∧ (k = false → L i = 4 * s)) ∧ FanAboveHumpShortAllBox W L (i + 1) m

/-- The least value of a form in the weights plus a form in the lower ends. -/
def fanAboveHumpShortAllLow : List (Bool × ℤ) → List ℤ → List ℤ → ℤ
  | [], _, _ => 0
  | (k, s) :: m, f, g => s * (if k then min 0 (min (4 * f.headD 0) (15 * f.headD 0) + 4 * g.headD 0) else min (4 * f.headD 0) (15 * f.headD 0) + 4 * g.headD 0) + fanAboveHumpShortAllLow m f.tail g.tail

/-- The first coefficient and the rest. -/
theorem fanAboveHumpShortAll_head (W : ℕ → ℝ) (i : ℕ) (f : List ℤ) : fanAboveHumpLongEv W i f = (f.headD 0 : ℤ) * W i + fanAboveHumpLongEv W (i + 1) f.tail := by
  cases f <;> simp [fanAboveHumpLongEv]

/-- One link: no value is below the least one. -/
theorem fanAboveHumpShortAll_link {k : Bool} {s a d : ℤ} {v l : ℝ} (h1 : l ≤ v) (h2 : 4 * v ≤ 15 * l) (h3 : 0 ≤ l) (h4 : l ≤ 4 * s) (h5 : k = false → l = 4 * s) :
    ((s * (if k then min 0 (min (4 * a) (15 * a) + 4 * d) else min (4 * a) (15 * a) + 4 * d) : ℤ) : ℝ) ≤ a * v + d * l := by
  obtain ⟨e, he⟩ : ∃ e, e = min (4 * a) (15 * a) := ⟨_, rfl⟩
  have e1 : ((e : ℤ) : ℝ) * l ≤ 4 * (a * v) := by
    rcases le_total 0 a with h | h
    · have : e = 4 * a := by omega
      have a0 : (0 : ℝ) ≤ a := by exact_mod_cast h
      rw [this]; push_cast; nlinarith [mul_le_mul_of_nonneg_left h1 a0]
    · have : e = 15 * a := by omega
      have a0 : (a : ℝ) ≤ 0 := by exact_mod_cast h
      rw [this]; push_cast; nlinarith [mul_le_mul_of_nonpos_left h2 a0]
  rw [← he]
  cases k
  · have := h5 rfl
    subst this
    simp only [Bool.false_eq_true, ite_false]
    push_cast; nlinarith
  · simp only [ite_true]
    rcases le_total 0 (e + 4 * d) with h | h
    · have h' : (0 : ℝ) ≤ e + 4 * d := by exact_mod_cast h
      rw [min_eq_left h]; push_cast; nlinarith [mul_nonneg h' h3]
    · have h' : (e : ℝ) + 4 * d ≤ 0 := by exact_mod_cast h
      rw [min_eq_right h]; push_cast; nlinarith [mul_le_mul_of_nonpos_left h4 h']

/-- No value in the box is below the least one. -/
theorem fanAboveHumpShortAll_low : ∀ (m : List (Bool × ℤ)) (f g : List ℤ) (i : ℕ), f.length ≤ m.length → g.length ≤ m.length → FanAboveHumpShortAllBox W L i m → (fanAboveHumpShortAllLow m f g : ℝ) ≤ fanAboveHumpLongEv W i f + fanAboveHumpLongEv L i g
  | [], f, g, i, hf, hg, _ => by
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hf)
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hg)
    simp [fanAboveHumpShortAllLow, fanAboveHumpLongEv]
  | (k, s) :: m, f, g, i, hf, hg, ⟨⟨h1, h2, h3, h4, h5⟩, hb⟩ => by
    have ih := fanAboveHumpShortAll_low m f.tail g.tail (i + 1) (by simp at hf ⊢; omega) (by simp at hg ⊢; omega) hb
    have a := fanAboveHumpShortAll_link (a := f.headD 0) (d := g.headD 0) h1 h2 h3 h4 h5
    rw [fanAboveHumpShortAll_head W i f, fanAboveHumpShortAll_head L i g, fanAboveHumpShortAllLow, Int.cast_add]
    linarith

/-- What is paid for steps with a choice: for each step at most each of its ways. -/
def FanAboveHumpShortAllPaid (W : ℕ → ℝ) : List (List (List ℤ)) → ℝ → Prop
  | [], z => z ≤ 0
  | P :: Ps, z => ∃ y, (∀ f ∈ P, y ≤ fanAboveHumpLongEv W 0 f) ∧ FanAboveHumpShortAllPaid W Ps (z - y)

/-- The sum of the means of the ways of all steps. -/
def fanAboveHumpShortAllMix : List (List ℕ) → List (List (List ℤ)) → List ℤ
  | q :: qs, P :: Ps => fanAboveHumpLongAdd (fanAboveHumpLongMix q P) (fanAboveHumpShortAllMix qs Ps)
  | _, _ => []

/-- The multipliers of each step add up to `k`. -/
def fanAboveHumpShortAllTot (k : ℕ) : List (List ℕ) → List (List (List ℤ)) → Bool
  | q :: qs, P :: Ps => decide (fanAboveHumpLongTot q P = k) && fanAboveHumpShortAllTot k qs Ps
  | _, [] => true
  | [], _ :: _ => false

/-- What is paid is at most the sum of the means. -/
theorem fanAboveHumpShortAll_mean {k : ℕ} : ∀ (qs : List (List ℕ)) (Ps : List (List (List ℤ))) (z : ℝ), fanAboveHumpShortAllTot k qs Ps = true → FanAboveHumpShortAllPaid W Ps z → (k : ℝ) * z ≤ fanAboveHumpLongEv W 0 (fanAboveHumpShortAllMix qs Ps)
  | [], [], z, _, hz => by
    simp only [fanAboveHumpShortAllMix, fanAboveHumpLongEv]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hz
  | _ :: _, [], z, _, hz => by
    simp only [fanAboveHumpShortAllMix, fanAboveHumpLongEv]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hz
  | [], _ :: _, _, h, _ => by simp [fanAboveHumpShortAllTot] at h
  | q :: qs, P :: Ps, z, h, ⟨y, hy, hz⟩ => by
    simp only [fanAboveHumpShortAllTot, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := fanAboveHumpShortAll_mean qs Ps (z - y) h.2 hz
    have a := fanAboveHumpLong_mean q P hy
    rw [h.1] at a
    rw [fanAboveHumpShortAllMix, fanAboveHumpLong_add]
    linarith

/-- The right sides of the conditions with multipliers. -/
def fanAboveHumpShortAllRight : List ℕ → List (List ℤ × List ℤ × ℤ) → ℤ
  | k :: ks, g :: gs => k * g.2.2 + fanAboveHumpShortAllRight ks gs
  | _, _ => 0

/-- Conditions may be added with multipliers. -/
theorem fanAboveHumpShortAll_right : ∀ (ks : List ℕ) (gs : List (List ℤ × List ℤ × ℤ)), (∀ g ∈ gs, fanAboveHumpLongEv W 0 g.1 + fanAboveHumpLongEv L 0 g.2.1 ≤ g.2.2) →
    fanAboveHumpLongEv W 0 (fanAboveHumpLongMix ks (gs.map fun g => g.1)) + fanAboveHumpLongEv L 0 (fanAboveHumpLongMix ks (gs.map fun g => g.2.1)) ≤ fanAboveHumpShortAllRight ks gs
  | [], gs, _ => by simp [fanAboveHumpShortAllRight, fanAboveHumpLongMix, fanAboveHumpLongEv]
  | k :: ks, [], _ => by simp [fanAboveHumpShortAllRight, fanAboveHumpLongMix, fanAboveHumpLongEv]
  | k :: ks, g :: gs, h => by
    have ih := fanAboveHumpShortAll_right ks gs fun g hg => h g (List.mem_cons_of_mem _ hg)
    have a := mul_le_mul_of_nonneg_left (h g List.mem_cons_self) (Nat.cast_nonneg (α := ℝ) k)
    simp only [fanAboveHumpShortAllRight, List.map_cons, fanAboveHumpLongMix, fanAboveHumpLong_add, fanAboveHumpLong_mul]
    push_cast; linarith

/-- **One leaf against one tour** `T`: `acc` is paid for steps without a choice, `Ps` are the ways of the other steps, `R` the conditions; `q` are the multipliers: their sum for each step, those of the ways, those of the conditions. -/
def fanAboveHumpShortAllFits (bn bd : ℕ) (box : List (Bool × ℤ)) (R : List (List ℤ × List ℤ × ℤ)) (acc : List ℤ) (Ps : List (List (List ℤ))) (T : List ℤ) (q : ℕ × List (List ℕ) × List ℕ) : Bool :=
  let F := fanAboveHumpLongAdd (fanAboveHumpLongAdd (fanAboveHumpLongMul (q.1 * bn) T) (fanAboveHumpLongMul (-(q.1 * bd)) acc)) (fanAboveHumpLongAdd (fanAboveHumpLongMul (-bd) (fanAboveHumpShortAllMix q.2.1 Ps)) (fanAboveHumpLongMix q.2.2 (R.map fun g => g.1)))
  let F' := fanAboveHumpLongMix q.2.2 (R.map fun g => g.2.1)
  decide (0 < q.1) && fanAboveHumpShortAllTot q.1 q.2.1 Ps && decide (F.length ≤ box.length) && decide (F'.length ≤ box.length) && decide (fanAboveHumpShortAllRight q.2.2 R ≤ fanAboveHumpShortAllLow box F F')

/-- What the check of one leaf against one tour says. -/
theorem fanAboveHumpShortAll_fits {bn bd : ℕ} {box : List (Bool × ℤ)} {R : List (List ℤ × List ℤ × ℤ)} {acc T : List ℤ} {Ps : List (List (List ℤ))} {q : ℕ × List (List ℕ) × List ℕ} {z : ℝ} (h : fanAboveHumpShortAllFits bn bd box R acc Ps T q = true) (hb : FanAboveHumpShortAllBox W L 0 box)
    (hR : ∀ g ∈ R, fanAboveHumpLongEv W 0 g.1 + fanAboveHumpLongEv L 0 g.2.1 ≤ g.2.2) (hz : FanAboveHumpShortAllPaid W Ps z) : bd * (fanAboveHumpLongEv W 0 acc + z) ≤ bn * fanAboveHumpLongEv W 0 T := by
  simp only [fanAboveHumpShortAllFits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨L0, ht⟩, hl⟩, hl'⟩, h⟩ := h
  have a := fanAboveHumpShortAll_low _ _ _ 0 hl hl' hb
  simp only [fanAboveHumpLong_add, fanAboveHumpLong_mul] at a
  have b := fanAboveHumpShortAll_right q.2.2 R hR
  have d := mul_le_mul_of_nonneg_left (fanAboveHumpShortAll_mean q.2.1 Ps z ht hz) (Nat.cast_nonneg (α := ℝ) bd)
  have h' : (fanAboveHumpShortAllRight q.2.2 R : ℝ) ≤ _ := Int.cast_le.2 h
  have L1 : (0 : ℝ) < q.1 := Nat.cast_pos.2 L0
  push_cast at a
  refine le_of_mul_le_mul_left ?_ L1
  nlinarith [h'.trans a]

end Forms

/-! ## Rules with a choice of ways and tests on lower ends -/

section Trees

/-- **A rule**: go to the next node by the cheapest of some known ways; or compare a form in the seen weights plus a form in the lower ends with a number; `stop` at `t` holds the multipliers, and for each tour the place of its multipliers. -/
inductive FanAboveHumpShortAllTree
  | stop (cert : List (ℕ × List (List ℕ) × List ℕ)) (at_ : List ℕ)
  | go (ways : List (List FanAboveHumpLongNode)) (next : FanAboveHumpShortAllTree)
  | ask (f g : List ℤ) (r : ℤ) (yes no : FanAboveHumpShortAllTree)

/-- A leaf fits each tour. -/
def fanAboveHumpShortAllFitsAll (bn bd : ℕ) (box : List (Bool × ℤ)) (R : List (List ℤ × List ℤ × ℤ)) (acc : List ℤ) (Ps : List (List (List ℤ))) (qs : List (ℕ × List (List ℕ) × List ℕ)) : List (List ℤ) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | T :: Ts, i :: is => fanAboveHumpShortAllFits bn bd box R acc Ps T (qs.getD i (0, [], [])) && fanAboveHumpShortAllFitsAll bn bd box R acc Ps qs Ts is

/-- **The check of a rule**: `S` are the visited nodes, `p` the place of the robot, `t` the end, `Ts` the tours. -/
def fanAboveHumpShortAllCheck (n bn bd : ℕ) (box : List (Bool × ℤ)) (Ts : List (List ℤ)) (t : FanAboveHumpLongNode) : FanAboveHumpShortAllTree → List FanAboveHumpLongNode → FanAboveHumpLongNode → List ℤ → List (List (List ℤ)) → List (List ℤ × List ℤ × ℤ) → Bool
  | .stop cert is, S, p, acc, Ps, R => decide (p = t) && (fanAboveHumpLongNodes n).all (fun x => decide (x ∈ S)) && fanAboveHumpShortAllFitsAll bn bd box R acc Ps cert Ts is
  | .go ways next, S, p, acc, Ps, R =>
    match (ways.headD []).getLast? with
    | none => false
    | some q => (!ways.isEmpty && ways.all fun l => fanAboveHumpLongWalk n l && decide (l.head? = some p) && decide (l.getLast? = some q) && fanAboveHumpLongSeen S 0 (fanAboveHumpLongPay l)) &&
        fanAboveHumpShortAllCheck n bn bd box Ts t next (q :: S) q (if ways.length = 1 then fanAboveHumpLongAdd acc (fanAboveHumpLongPay (ways.headD [])) else acc) (if ways.length = 1 then Ps else ways.map fanAboveHumpLongPay :: Ps) R
  | .ask f g r yes no, S, p, acc, Ps, R =>
    fanAboveHumpLongSeen S 0 f && fanAboveHumpShortAllCheck n bn bd box Ts t yes S p acc Ps ((f, g, r) :: R) && fanAboveHumpShortAllCheck n bn bd box Ts t no S p acc Ps ((fanAboveHumpLongMul (-1) f, fanAboveHumpLongMul (-1) g, -r) :: R)

/-- Each tour has multipliers that fit. -/
theorem fanAboveHumpShortAll_fits_all {bn bd : ℕ} {box : List (Bool × ℤ)} {R : List (List ℤ × List ℤ × ℤ)} {acc : List ℤ} {Ps : List (List (List ℤ))} {qs : List (ℕ × List (List ℕ) × List ℕ)} : ∀ (Ts : List (List ℤ)) (is : List ℕ), fanAboveHumpShortAllFitsAll bn bd box R acc Ps qs Ts is = true →
    ∀ T ∈ Ts, ∃ q, fanAboveHumpShortAllFits bn bd box R acc Ps T q = true
  | [], _, _, T, hT => by simp at hT
  | _ :: _, [], h, _, _ => by simp [fanAboveHumpShortAllFitsAll] at h
  | T' :: Ts, i :: is, h, T, hT => by
    simp only [fanAboveHumpShortAllFitsAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hT with rfl | hT
    · exact ⟨_, h.1⟩
    · exact fanAboveHumpShortAll_fits_all Ts is h.2 T hT

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {n : ℕ} {c : Bool → ℕ → V}

/-- **A checked rule is a plan** with ratio `bn / bd` against the cheapest of the tours `Ts`; `L` are the lower ends, `z` what was paid for the steps with a choice. -/
theorem fanAboveHumpShortAll_sound (H : RungsLadder G B n c) {bn bd : ℕ} (bn0 : 0 < bn) (bd0 : 0 < bd) {box : List (Bool × ℤ)} {Ts : List (List ℤ)} (h0 : Ts ≠ []) {t : FanAboveHumpLongNode} (ht : t.2 ≤ n) (L : ℕ → ℝ) : ∀ (T : FanAboveHumpShortAllTree) (S : List FanAboveHumpLongNode) (p : FanAboveHumpLongNode) (acc : List ℤ) (Ps : List (List (List ℤ))) (R : List (List ℤ × List ℤ × ℤ)) (Kn : (Sym2 V → ℝ) → Prop) (z : (Sym2 V → ℝ) → ℝ),
    fanAboveHumpShortAllCheck n bn bd box Ts t T S p acc Ps R = true → (∀ w w', Kn w → Kn w' → ∀ x ∈ S, ∀ e, c x.1 x.2 ∈ e → w e = w' e) → (∀ w, Kn w → FanAboveHumpShortAllBox (fanAboveHumpLongWeight c w) L 0 box) →
    (∀ w, Kn w → ∀ g ∈ R, fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 g.1 + fanAboveHumpLongEv L 0 g.2.1 ≤ g.2.2) → (∀ w, Kn w → FanAboveHumpShortAllPaid (fanAboveHumpLongWeight c w) Ps (z w)) →
    FanAboveEndPlan G B Kn (c p.1 p.2) (c t.1 t.2) (fun v => ∃ x : FanAboveHumpLongNode, x.2 ≤ n ∧ x ∉ S ∧ v = c x.1 x.2) fun w =>
      ((bn : ℝ) / bd * fanAboveHumpLongLeast Ts (fanAboveHumpLongWeight c w) - fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 acc - z w) / 4
  | .stop cert is, S, p, acc, Ps, R, Kn, z, h, _, hb, hR, hz => by
    simp only [fanAboveHumpShortAllCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hv⟩, hf⟩ := h
    refine fanAboveEnd_fixed (L := [c p.1 p.2]) ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ ht⟩ (fun v ⟨x, hx, hxS, _⟩ => absurd (hv x (fanAboveHumpLong_nodes hx)) hxS) fun w hw => ?_
    have d0 : (0 : ℝ) < bd := Nat.cast_pos.2 bd0
    have n0 : (0 : ℝ) < bn := Nat.cast_pos.2 bn0
    have key : (bd : ℝ) * (fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 acc + z w) / bn ≤ fanAboveHumpLongLeast Ts (fanAboveHumpLongWeight c w) :=
      fanAboveHumpLong_least_ge h0 fun T hT => by
        obtain ⟨q, hq⟩ := fanAboveHumpShortAll_fits_all Ts is hf T hT
        rw [div_le_iff₀ n0, mul_comm _ (bn : ℝ)]
        exact fanAboveHumpShortAll_fits hq (hb w hw) (hR w hw) (hz w hw)
    have last : fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 acc + z w ≤ (bn : ℝ) / bd * fanAboveHumpLongLeast Ts (fanAboveHumpLongWeight c w) := by
      rw [div_le_iff₀ n0] at key
      rw [div_mul_eq_mul_div, le_div_iff₀ d0]; linarith
    simp only [walkWeight]
    linarith
  | .go ways next, S, p, acc, Ps, R, Kn, z, h, hS, hb, hR, hz => by
    rw [fanAboveHumpShortAllCheck] at h
    rcases hq : (ways.headD []).getLast? with _ | q
    · rw [hq] at h; exact absurd h Bool.false_ne_true
    simp only [hq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨ne, hw⟩, h3⟩ := h
    obtain ⟨l, hl, small⟩ : ∃ l ∈ ways, ∀ w, Kn w → ∀ l' ∈ ways, fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 (fanAboveHumpLongPay l) ≤ fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 (fanAboveHumpLongPay l') := by
      by_cases k : ∃ w, Kn w
      · obtain ⟨w₀, k⟩ := k
        obtain ⟨l, hl, hm⟩ := Set.exists_min_image {l | l ∈ ways} (fun l => fanAboveHumpLongEv (fanAboveHumpLongWeight c w₀) 0 (fanAboveHumpLongPay l)) (List.finite_toSet ways) (List.exists_mem_of_ne_nil _ ne)
        refine ⟨l, hl, fun w hw' l' hl' => ?_⟩
        rw [fanAboveHumpLong_seen (hS w w₀ hw' k) _ 0 (hw l hl).2, fanAboveHumpLong_seen (hS w w₀ hw' k) _ 0 (hw l' hl').2]
        exact hm l' hl'
      · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ ne
        exact ⟨l, hl, fun w hw' => absurd ⟨w, hw'⟩ k⟩
    obtain ⟨⟨⟨w1, w2⟩, w3⟩, -⟩ := hw l hl
    have ql : q ∈ l := List.mem_of_mem_getLast? w3
    have know : ∀ ν : Sym2 V → ℝ, ∀ w w', (Kn w ∧ ∀ e, (∃ x ∈ fanAboveHumpLongMap c l, x ∈ e) → w e = ν e) → (Kn w' ∧ ∀ e, (∃ x ∈ fanAboveHumpLongMap c l, x ∈ e) → w' e = ν e) → ∀ x ∈ q :: S, ∀ e, c x.1 x.2 ∈ e → w e = w' e := fun ν w w' kw kw' x hx e he => by
      rcases List.mem_cons.1 hx with rfl | hx
      · have m : c x.1 x.2 ∈ fanAboveHumpLongMap c l := List.mem_map.2 ⟨x, ql, rfl⟩
        rw [kw.2 e ⟨_, m, he⟩, kw'.2 e ⟨_, m, he⟩]
      · exact hS w w' kw.1 kw'.1 x hx e he
    refine fanAboveEnd_after (fanAboveHumpLong_walk H w1 w2 w3) (U₁ := fun v => ∃ x : FanAboveHumpLongNode, x.2 ≤ n ∧ x ∉ q :: S ∧ v = c x.1 x.2) (fun ν => ?_) fun v hv => ?_
    · by_cases one : ways.length = 1
      · obtain ⟨l₁, rfl⟩ := List.length_eq_one_iff.1 one
        obtain rfl := List.mem_singleton.1 hl
        simp only [List.length_singleton, ite_true, List.headD_cons] at h3
        refine (fanAboveHumpShortAll_sound H bn0 bd0 h0 ht L next (q :: S) q _ Ps R _ z h3 (know ν) (fun w hw => hb w hw.1) (fun w hw => hR w hw.1) fun w hw => hz w hw.1).mono (fun w hw => hw) (fun v hv => hv) fun w _ => ?_
        have pay := fanAboveHumpLong_pay (w := w) H w1
        rw [fanAboveHumpLong_add]; linarith
      · rw [ite_eq_right one, ite_eq_right one] at h3
        refine (fanAboveHumpShortAll_sound H bn0 bd0 h0 ht L next (q :: S) q _ _ R _ (fun w => z w + fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 (fanAboveHumpLongPay l)) h3 (know ν) (fun w hw => hb w hw.1) (fun w hw => hR w hw.1) fun w hw => ⟨fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 (fanAboveHumpLongPay l), fun f hf => ?_, by simpa using hz w hw.1⟩).mono (fun w hw => hw) (fun v hv => hv) fun w _ => ?_
        · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hf
          exact small w hw.1 l' hl'
        · have pay := fanAboveHumpLong_pay (w := w) H w1
          linarith
    · obtain ⟨x, hx, hxS, rfl⟩ := hv
      by_cases e : x = q
      · exact Or.inl (List.mem_map.2 ⟨x, e ▸ ql, rfl⟩)
      · exact Or.inr ⟨x, hx, by simp [e, hxS], rfl⟩
  | .ask f g r yes no, S, p, acc, Ps, R, Kn, z, h, hS, hb, hR, hz => by
    simp only [fanAboveHumpShortAllCheck, Bool.and_eq_true] at h
    obtain ⟨⟨hf, h1⟩, h2⟩ := h
    by_cases k : ∃ w, Kn w ∧ fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 f + fanAboveHumpLongEv L 0 g ≤ r
    · obtain ⟨w₀, k0, k⟩ := k
      refine fanAboveHumpShortAll_sound H bn0 bd0 h0 ht L yes S p acc Ps _ Kn z h1 hS hb (fun w hw g' hg => ?_) hz
      rcases List.mem_cons.1 hg with rfl | hg
      · dsimp only; rw [fanAboveHumpLong_seen (hS w w₀ hw k0) _ 0 hf]; exact k
      · exact hR w hw g' hg
    · refine fanAboveHumpShortAll_sound H bn0 bd0 h0 ht L no S p acc Ps _ Kn z h2 hS hb (fun w hw g' hg => ?_) hz
      rcases List.mem_cons.1 hg with rfl | hg
      · have k' : ¬ fanAboveHumpLongEv (fanAboveHumpLongWeight c w) 0 f + fanAboveHumpLongEv L 0 g ≤ r := fun a => k ⟨w, hw, a⟩
        dsimp only
        rw [fanAboveHumpLong_mul, fanAboveHumpLong_mul]; push_cast; linarith [not_le.1 k']
      · exact hR w hw g' hg

end Trees

/-! ## From the checks to the plan -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {n : ℕ} {c : Bool → ℕ → V} {Ok : (Sym2 V → ℝ) → Prop} {s t : FanAboveHumpLongNode} {box : List (Bool × ℤ)} {bn bd : ℕ}

/-- **A rule that passes both checks is a plan** with ratio `bn / bd` for all weights in the box. -/
theorem fanAboveHumpShortAll_run (H : RungsLadder G B n c) (bn0 : 0 < bn) (bd0 : 0 < bd) (hs : s.2 ≤ n) (ht : t.2 ≤ n) {Tn : List (List ℕ)} {Ts : List (List ℤ)} (hT : Ts = Tn.map (List.map (Nat.cast : ℕ → ℤ))) (h0 : Ts ≠ []) {T : FanAboveHumpShortAllTree} (h1 : fanAboveHumpShortAllCheck n bn bd box Ts t T [s] s [] [] [] = true)
    {cuts : List (List FanAboveHumpLongNode × List ℕ)} (hq : cuts.all (fanAboveHumpLongCut n) = true) (h2 : fanAboveHumpLongScan s t n (fanAboveHumpLongFinal Tn cuts) 0 0 0 = true) (L : ℕ → ℝ) (hb : ∀ w, Ok w → FanAboveHumpShortAllBox (fanAboveHumpLongWeight c w) L 0 box) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) :
    ∃ W, ModesPlan G Ok B (c s.1 s.2) (c t.1 t.2) (bn / bd) W := by
  have way : LooksWay G B (c s.1 s.2) (c s.1 s.2) [c s.1 s.2] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ hs⟩
  have P : FanAboveEndPlan G B Ok (c s.1 s.2) (c t.1 t.2) (fun v => v ∈ B) fun w => ((bn : ℝ) / bd * fanAboveHumpLongLeast Ts (fanAboveHumpLongWeight c w)) / 4 := by
    refine fanAboveEnd_after way (U₁ := fun v => ∃ x : FanAboveHumpLongNode, x.2 ≤ n ∧ x ∉ [s] ∧ v = c x.1 x.2) (fun ν => ?_) fun v hv => ?_
    · refine (fanAboveHumpShortAll_sound H bn0 bd0 h0 ht L T [s] s [] [] [] _ (fun _ => 0) h1 (fun w w' hw hw' x hx e he => ?_) (fun w hw => hb w hw.1) (fun w _ g hg => by simp at hg) fun w _ => le_refl (0 : ℝ)).mono (fun w hw => hw) (fun v hv => hv) fun w _ => le_of_eq ?_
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
  have f := fanAboveHumpLong_scan u k2 m2 n _ 0 (by omega) (by simpa using h2)
  rw [fanAboveHumpLongFinal, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at f
  obtain ⟨T', hT', f⟩ := f.resolve_left fun ⟨q, q1, q2⟩ => by
    rw [fanAboveHumpLong_cut u (List.all_eq_true.1 hq q q1)] at q2
    exact Bool.false_ne_true q2
  have a1 := fanAboveHumpLong_below _ _ 0 f fun j hj => show 0 ≤ fanAboveHumpLongWeight c w (0 + j) by
    rw [fanAboveHumpLong_length] at hj
    rw [Nat.zero_add]
    unfold fanAboveHumpLongWeight
    refine mul_nonneg (by norm_num) ?_
    split_ifs with e
    · exact nn w hw _ _ (H.rung false (by omega))
    · exact nn w hw _ _ (H.side _ (by omega))
  have a2 := fanAboveHumpLong_cost (m := m) (k := k) (c := c) (w := w) n 0
  simp only [Nat.zero_add, Nat.mul_zero] at a2
  have a4 : fanAboveHumpLongLeast Ts (fanAboveHumpLongWeight c w) ≤ 4 * walkWeight w Q := ((fanAboveHumpLong_least (hT ▸ List.mem_map_of_mem hT')).trans (a1.trans_eq a2)).trans (mul_le_mul_of_nonneg_left (hc w (nn w hw)) (by norm_num))
  have a5 := mul_le_mul_of_nonneg_left a4 (by positivity : (0 : ℝ) ≤ bn / bd)
  linarith

/-- A row of a table: the two ends, the tours, and the rule. -/
abbrev FanAboveHumpShortAllRow := FanAboveHumpLongNode × FanAboveHumpLongNode × List ℕ × FanAboveHumpShortAllTree

/-- Both checks for one row. -/
def fanAboveHumpShortAllRowOk (n bn bd : ℕ) (box : List (Bool × ℤ)) (cuts : List (List FanAboveHumpLongNode × List ℕ)) (r : FanAboveHumpShortAllRow) : Bool :=
  let Tn := r.2.2.1.map (fanAboveHumpLongDigits (3 * n + 1))
  let Ts := Tn.map (List.map (Nat.cast : ℕ → ℤ))
  !Ts.isEmpty && fanAboveHumpShortAllCheck n bn bd box Ts r.2.1 r.2.2.2 [r.1] r.1 [] [] [] && fanAboveHumpLongScan r.1 r.2.1 n (fanAboveHumpLongFinal Tn cuts) 0 0 0

/-- The pair is in the table; `s` is on the side `false`. -/
def fanAboveHumpShortAllHas (rows : List FanAboveHumpShortAllRow) (a : Bool) (x y : ℕ) : Bool := rows.any fun r => decide (r.1 = (false, x) ∧ r.2.1 = (a, y))

/-- **A checked table gives plans** for the pairs in it, and by the exchange of the sides for the pairs with `s` on the other side. -/
theorem fanAboveHumpShortAll_table (H : RungsLadder G B n c) (bn0 : 0 < bn) (bd0 : 0 < bd) {rows : List FanAboveHumpShortAllRow} {cuts : List (List FanAboveHumpLongNode × List ℕ)} (hq : cuts.all (fanAboveHumpLongCut n) = true) (ok : rows.all (fanAboveHumpShortAllRowOk n bn bd box cuts) = true) {b b' : Bool} {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n)
    (hr : fanAboveHumpShortAllHas rows (b' ^^ b) x y = true) (L : ℕ → ℝ) (hb : ∀ w, Ok w → FanAboveHumpShortAllBox (fanAboveHumpLongWeight (fun a j => c (a ^^ b) j) w) L 0 box) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (bn / bd) W := by
  obtain ⟨⟨s, t, Ts, T⟩, hr, h⟩ := List.any_eq_true.1 hr
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
  have k := List.all_eq_true.1 ok _ hr
  simp only [fanAboveHumpShortAllRowOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at k
  have r := fanAboveHumpShortAll_run (fanAboveHumpLong_flip H b) bn0 bd0 (s := (false, x)) (t := ((b' ^^ b), y)) hx hy rfl k.1.1 k.1.2 hq k.2 L hb nn
  simpa using r

end Plans

/-! ## The tables -/

/-- Rules for `n = 1`, both side links of any size. -/
def fanAboveHumpShortAllOne : List FanAboveHumpShortAllRow := [
  ((false, 0), (true, 0), [1110, 2201, 2021, 221],
    .go [[(false, 0), (false, 1)]] <| .ask [1, 0, 0, -1] [0, 0, 1] (-3) (.go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .stop [(1, [], [39]), (1, [], [78]), (1, [], [0])] [0, 1, 0, 2]) <| .go [[(false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)]] <| .stop [(1, [[1, 0]], [0]), (1, [[1, 0]], [20])] [0, 0, 0, 1]),
  ((false, 0), (false, 1), [2210, 1101, 2012, 212],
    .ask [1] [0, -1, -1] 9 (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1)], [(true, 1), (false, 1)]] <| .stop [(1, [[0, 1]], [20]), (1, [[0, 1]], [0]), (1, [[1, 0]], [0])] [0, 1, 1, 2]) <| .go [[(false, 0), (false, 1)]] <| .go [[(false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1)], [(true, 0), (true, 1), (false, 1)]] <| .stop [(1, [[0, 1], [1, 0]], [0]), (1, [[0, 1], [1, 0]], [39]), (1, [[1, 0], [1, 0]], [58])] [0, 1, 1, 2]),
  ((false, 0), (true, 1), [1210, 2101, 121, 1012],
    .ask [1, -1] [0, 0, -1] (-4) (.go [[(false, 0), (true, 0)]] <| .ask [1, 1] [0, 0, -1] 15 (.go [[(true, 0), (false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0), (true, 1)], [(false, 1), (true, 1)]] <| .stop [(1, [[0, 1]], [11, 30]), (1, [[0, 1]], [20, 0]), (1, [[1, 0]], [0, 38])] [0, 1, 2, 0]) <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1)], [(true, 1), (false, 1)]] <| .go [[(false, 1), (true, 1)]] <| .stop [(1, [[0, 1]], [9, 29]), (1, [[0, 1]], [0, 0]), (1, [[1, 0]], [30, 30])] [0, 1, 2, 0]) <| .go [[(false, 0), (false, 1)]] <| .ask [1, 0, 0, -1] [0, 0, -1] 0 (.go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .stop [(1, [[0, 1]], [21, 1]), (1, [[0, 1]], [40, 40]), (1, [[0, 1]], [0, 0])] [0, 1, 2, 0]) <| .go [[(false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [[1, 0]], [0, 0]), (1, [[1, 0]], [39, 0]), (1, [[0, 1]], [59, 0])] [0, 0, 1, 2]),
  ((false, 1), (false, 0), [2210, 1101, 2012, 212],
    .ask [0, 0, 0, 1] [0, -1, -1] 9 (.go [[(false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)], [(true, 0), (true, 1), (false, 1), (false, 0)]] <| .stop [(1, [[0, 1]], [0]), (1, [[1, 0]], [0]), (1, [[1, 0]], [20])] [0, 1, 1, 2]) <| .go [[(false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0)], [(true, 1), (false, 1), (false, 0)]] <| .stop [(1, [[0, 1], [0, 1]], [58]), (1, [[1, 0], [0, 1]], [39]), (1, [[1, 0], [0, 1]], [0])] [0, 1, 0, 2]),
  ((false, 1), (true, 0), [1120, 2011, 211, 1102],
    .ask [0, 1, 0, -1] [0, 0, 1] 4 (.go [[(false, 1), (false, 0)]] <| .ask [1, 0, 0, -1] [0, 0, 1] 0 (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .stop [(1, [[0, 1]], [39, 0]), (1, [[1, 0]], [59, 0]), (1, [[0, 1]], [0, 0])] [0, 1, 2, 0]) <| .go [[(false, 0), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)]] <| .stop [(1, [[1, 0]], [0, 0]), (1, [[1, 0]], [21, 1]), (1, [[1, 0]], [40, 40])] [0, 0, 1, 2]) <| .go [[(false, 1), (true, 1)]] <| .ask [0, 1, 0, 1] [0, 0, -1] 13 (.go [[(true, 1), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)], [(false, 0), (false, 1), (true, 1), (true, 0)]] <| .stop [(1, [[0, 1]], [0, 38]), (1, [[1, 0]], [0, 19]), (1, [[1, 0]], [10, 29]), (1, [[1, 0]], [20, 0])] [0, 1, 2, 3]) <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)], [(true, 0), (true, 1), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .stop [(1, [[0, 1]], [30, 30]), (1, [[1, 0]], [39, 0]), (1, [[1, 0]], [8, 30]), (1, [[1, 0]], [0, 0])] [0, 1, 2, 3]),
  ((false, 1), (true, 1), [1220, 111, 1202, 1022],
    .go [[(false, 1), (false, 0)]] <| .ask [1, 0, 0, -1] [0, 0, -1] 3 (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [], [20]), (1, [], [0])] [0, 1, 0, 1]) <| .go [[(false, 0), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [[1, 0]], [0]), (1, [[1, 0]], [39]), (1, [[1, 0]], [78])] [0, 1, 2, 1])]

/-- Rules for `n = 2`, all four side links of any size, `s` and `t` as in `FanAboveHumpShortAllNext`. -/
def fanAboveHumpShortAllNear : List FanAboveHumpShortAllRow := [
  ((false, 0), (true, 0), [1110110, 2201110, 2021110, 221110, 2220201, 1111201, 2202201, 2022201, 222201, 2220021, 1111021, 2202021, 2022021, 222021, 2200221, 2020221, 220221],
    .go [[(false, 0), (false, 1)]] <| .ask [1, 0, 0, 0, -1] [0, 0, 1] (-6) (.go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0)], [(false, 2), (false, 1), (true, 1), (true, 0)], [(false, 2), (true, 2), (true, 1), (true, 0)]] <| .stop [(1, [[0, 0, 1]], [38]), (1, [[0, 0, 1]], [0]), (1, [[0, 1, 0]], [58]), (1, [[1, 0, 0]], [58])] [0, 1, 2, 2, 0, 0, 1, 2, 2, 0, 0, 1, 2, 0, 1, 3, 3]) <| .go [[(false, 1), (false, 2)]] <| .ask [1, 0, 0, 0, 0, 0, -1] [] (-6) (.go [[(false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0)], [(true, 2), (true, 1), (false, 1), (false, 0), (true, 0)], [(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)], [(true, 2), (false, 2), (false, 1), (true, 1), (true, 0)]] <| .stop [(1, [[1, 0, 0, 0], [0, 0, 1], [0, 1]], [38, 2]), (1, [[1, 0, 0, 0], [0, 0, 1], [0, 1]], [78, 40]), (1, [[0, 0, 0, 1], [0, 1, 0], [0, 1]], [40, 0]), (1, [[1, 0, 0, 0], [0, 0, 1], [0, 1]], [20, 0]), (1, [[1, 0, 0, 0], [0, 0, 1], [0, 1]], [78, 0]), (1, [[0, 0, 1, 0], [1, 0, 0], [0, 1]], [40, 0]), (1, [[1, 0, 0, 0], [0, 0, 1], [0, 1]], [0, 0])] [0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 1, 5, 6]) <| .ask [1, 1] [0, 0, 0, 0, 1] 7 (.ask [0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 1] 7 (.go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .stop [(1, [[1, 0, 0], [1, 0]], [0, 0, 0, 0]), (1, [[1, 0, 0], [1, 0]], [0, 16, 0, 16]), (1, [[1, 0, 0], [1, 0]], [75, 0, 0, 0]), (1, [[1, 0, 0], [1, 0]], [20, 0, 0, 0])] [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3]) <| .go [[(false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0)], [(true, 2), (true, 1), (false, 1), (false, 0), (true, 0)], [(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)], [(true, 2), (false, 2), (false, 1), (true, 1), (true, 0)]] <| .stop [(20, [[19, 0, 1, 0], [0, 0, 20], [0, 20]], [0, 420, 0, 0]), (1, [[1, 0, 0, 0], [0, 0, 1], [0, 1]], [38, 150, 0, 0]), (1, [[0, 0, 1, 0], [1, 0, 0], [0, 1]], [0, 59, 0, 0]), (1, [[0, 0, 1, 0], [0, 0, 1], [0, 1]], [58, 1, 0, 0]), (4, [[0, 3, 1, 0], [0, 0, 4], [4, 0]], [14, 84, 0, 0]), (1, [[0, 0, 1, 0], [0, 1, 0], [1, 0]], [0, 21, 0, 0]), (1, [[0, 0, 1, 0], [1, 0, 0], [0, 1]], [0, 21, 0, 0]), (1, [[1, 0, 0, 0], [0, 0, 1], [0, 1]], [0, 0, 0, 0])] [0, 1, 2, 0, 0, 0, 1, 2, 0, 3, 4, 1, 5, 0, 1, 6, 7]) <| .go [[(false, 2), (true, 2)]] <| .ask [1, 0, 0, 0, 0, -1] [0, 0, 0, 0, 1] (-9) (.go [[(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (false, 0), (false, 1), (false, 2), (true, 2), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .stop [(1, [[1, 0, 0], [0, 0, 1]], [39, 0, 1, 0]), (1, [[1, 0, 0], [0, 0, 1]], [78, 0, 0, 19]), (1, [[1, 0, 0], [0, 0, 1]], [0, 0, 0, 0])] [0, 1, 2, 0, 0, 0, 1, 2, 0, 0, 0, 1, 2, 0, 1, 2, 1]) <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .stop [(1, [[1, 0, 0], [1, 0]], [0, 0, 0, 0]), (1, [[1, 0, 0], [1, 0]], [0, 0, 0, 20]), (1, [[1, 0, 0], [0, 1]], [0, 0, 0, 0]), (1, [[1, 0, 0], [1, 0]], [20, 19, 0, 0]), (1, [[1, 0, 0], [1, 0]], [0, 19, 20, 0])] [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4]),
  ((false, 0), (false, 1), [2220210, 1111210, 2202210, 2022210, 222210, 1110101, 2201101, 2021101, 221101, 2220012, 1111012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .ask [1, -1] [0, -1] 4 (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .ask [0, 1, 0, 0, 0, -1] [0, 0, 0, 0, 0, -1] (-22) (.go [[(true, 1), (true, 0), (false, 0), (false, 1)], [(true, 1), (false, 1)]] <| .go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (false, 2), (false, 1)]] <| .stop [(1, [[1, 0]], [78, 40]), (1, [[0, 1]], [0, 20]), (1, [[1, 0]], [38, 2]), (1, [[1, 0]], [0, 0])] [0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 0]) <| .go [[(true, 1), (true, 2)]] <| .ask [0, 0, 0, 0, 0, 0, 1] [0, -1, 0, 0, 0, -1] 9 (.go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1)], [(false, 2), (true, 2), (true, 1), (true, 0), (false, 0), (false, 1)], [(false, 2), (true, 2), (true, 1), (false, 1)]] <| .stop [(1, [[1, 0, 0]], [0, 0, 20]), (1, [[1, 0, 0]], [0, 0, 0]), (1, [[0, 1, 0]], [0, 0, 0]), (1, [[1, 0, 0]], [0, 16, 0]), (1, [[1, 0, 0]], [20, 0, 0])] [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 2, 3, 4]) <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1)], [(true, 2), (true, 1), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0), (true, 1), (true, 2), (false, 2)], [(false, 1), (true, 1), (true, 2), (false, 2)], [(false, 1), (false, 2)]] <| .go [[(false, 2), (false, 1)], [(false, 2), (true, 2), (true, 1), (true, 0), (false, 0), (false, 1)], [(false, 2), (true, 2), (true, 1), (false, 1)]] <| .stop [(1, [[1, 0, 0], [0, 0, 1], [1, 0]], [78, 0, 31]), (1, [[0, 1, 0], [0, 1, 0], [0, 1]], [38, 0, 30]), (1, [[1, 0, 0], [0, 0, 1], [0, 1]], [0, 0, 20]), (1, [[1, 0, 0], [0, 0, 1], [1, 0]], [39, 0, 0]), (1, [[0, 1, 0], [0, 1, 0], [0, 1]], [47, 0, 0]), (1, [[1, 0, 0], [0, 0, 1], [1, 0]], [106, 9, 0]), (1, [[1, 0, 0], [0, 0, 1], [0, 1]], [0, 0, 0]), (1, [[0, 1, 0], [1, 0, 0], [1, 0]], [47, 0, 0]), (1, [[1, 0, 0], [0, 0, 1], [1, 0]], [0, 0, 0])] [0, 0, 1, 0, 2, 3, 4, 5, 6, 0, 2, 1, 0, 2, 7, 0, 8]) <| .go [[(false, 0), (false, 1)]] <| .ask [1, 0, 0, 0, -1] [0, 0, 0, 0, -1] (-10) (.go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 2), (true, 1), (false, 1), (false, 2)], [(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1)], [(false, 2), (true, 2), (true, 1), (true, 0), (false, 0), (false, 1)], [(false, 2), (true, 2), (true, 1), (false, 1)]] <| .stop [(1, [[1, 0, 0], [0, 0, 1], [0, 1]], [29, 9]), (1, [[0, 0, 1], [0, 0, 1], [0, 1]], [0, 1]), (1, [[1, 0, 0], [0, 0, 1], [0, 1]], [13, 32]), (1, [[0, 0, 1], [0, 0, 1], [0, 1]], [0, 32]), (1, [[0, 1, 0], [0, 0, 1], [0, 1]], [0, 38])] [0, 0, 1, 0, 0, 2, 3, 2, 0, 0, 0, 1, 0, 0, 4, 0, 0]) <| .go [[(false, 1), (false, 2)]] <| .ask [1] [0, 1, 0, 0, 1] 9 (.go [[(false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1)], [(true, 2), (true, 1), (false, 1)], [(true, 2), (false, 2), (false, 1)]] <| .stop [(1, [[0, 0, 1], [0, 0, 1], [0, 1]], [20, 0, 0]), (2, [[0, 1, 1], [0, 0, 2], [0, 2]], [52, 0, 0]), (1, [[1, 0, 0], [0, 0, 1], [0, 1]], [62, 19, 4]), (20, [[13, 0, 7], [0, 0, 20], [0, 20]], [594, 0, 713]), (1, [[1, 0, 0], [0, 0, 1], [0, 1]], [55, 20, 35]), (1, [[0, 0, 1], [0, 1, 0], [0, 1]], [10, 0, 29]), (1, [[0, 1, 0], [0, 0, 1], [1, 0]], [7, 30, 15]), (1, [[1, 0, 0], [0, 0, 1], [0, 1]], [7, 30, 15]), (1, [[0, 0, 1], [1, 0, 0], [0, 1]], [0, 2, 36]), (1, [[1, 0, 0], [0, 0, 1], [0, 1]], [0, 0, 38])] [0, 1, 2, 0, 0, 3, 4, 5, 3, 0, 1, 6, 0, 0, 7, 8, 9]) <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1)], [(true, 0), (true, 1), (false, 1)], [(true, 0), (true, 1), (true, 2), (false, 2), (false, 1)]] <| .stop [(1, [[0, 0, 1], [1, 0, 0], [1, 0]], [0, 0, 0]), (1, [[0, 1, 0], [1, 0, 0], [1, 0]], [0, 16, 0]), (1, [[0, 1, 0], [1, 0, 0], [0, 1]], [0, 0, 0]), (1, [[0, 0, 1], [1, 0, 0], [1, 0]], [7, 0, 24]), (1, [[0, 1, 0], [1, 0, 0], [0, 1]], [18, 0, 20]), (1, [[0, 1, 0], [1, 0, 0], [1, 0]], [18, 0, 20]), (1, [[1, 0, 0], [0, 0, 1], [1, 0]], [20, 0, 20]), (1, [[1, 0, 0], [1, 0, 0], [1, 0]], [20, 20, 18]), (1, [[1, 0, 0], [1, 0, 0], [1, 0]], [38, 0, 20])] [0, 0, 1, 2, 0, 3, 1, 4, 5, 6, 5, 1, 2, 6, 7, 8, 8]),
  ((false, 1), (false, 0), [2220210, 1111210, 2202210, 2022210, 222210, 1110101, 2201101, 2021101, 221101, 2220012, 1111012, 2202012, 2022012, 222012, 2200212, 2020212, 220212],
    .ask [0, 1] [0, 1, 0, 0, -1] 0 (.go [[(false, 1), (false, 0)]] <| .ask [1, 0, 0, 0, -1] [0, 0, 0, 0, -1] (-10) (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0)], [(false, 2), (true, 2), (true, 1), (true, 0), (false, 0)], [(false, 2), (true, 2), (true, 1), (false, 1), (false, 0)]] <| .stop [(1, [[1, 0, 0]], [29, 0]), (1, [[0, 0, 1]], [0, 1]), (1, [[0, 1, 0]], [11, 17]), (1, [[1, 0, 0]], [13, 32]), (1, [[0, 1, 0]], [0, 0])] [0, 0, 1, 0, 0, 2, 2, 3, 3, 0, 0, 1, 0, 0, 4, 0, 0]) <| .go [[(false, 0), (false, 1), (false, 2)]] <| .ask [1, 0, 0, 0, 1] [0, 0, 0, 0, 1] 9 (.go [[(false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0)], [(true, 2), (false, 2), (false, 1), (false, 0)], [(true, 2), (false, 2), (false, 1), (true, 1), (true, 0), (false, 0)]] <| .stop [(1, [[0, 1, 0], [0, 1], [0, 1]], [20, 0, 58]), (1, [[0, 1, 0], [0, 1], [0, 1]], [24, 0, 30]), (1, [[1, 0, 0], [0, 1], [0, 1]], [37, 0, 19]), (10, [[9, 1, 0], [0, 10], [0, 10]], [251, 0, 482]), (1, [[1, 0, 0], [0, 1], [0, 1]], [45, 0, 48]), (1, [[0, 1, 0], [1, 0], [0, 1]], [40, 0, 78])] [0, 1, 2, 0, 0, 3, 4, 5, 3, 0, 1, 2, 0, 0, 2, 5, 3]) <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0)], [(true, 0), (true, 1), (false, 1), (false, 0)], [(true, 0), (true, 1), (true, 2), (false, 2), (false, 1), (false, 0)]] <| .stop [(1, [[0, 0, 1], [1, 0], [1, 0]], [0, 0, 17]), (1, [[0, 1, 0], [1, 0], [1, 0]], [0, 19, 17]), (1, [[0, 1, 0], [1, 0], [0, 1]], [0, 0, 17]), (1, [[1, 0, 0], [1, 0], [1, 0]], [0, 6, 32]), (1, [[1, 0, 0], [1, 0], [1, 0]], [0, 20, 32]), (1, [[1, 0, 0], [1, 0], [0, 1]], [3, 0, 32]), (1, [[1, 0, 0], [1, 0], [1, 0]], [29, 0, 1])] [0, 0, 1, 2, 0, 3, 4, 5, 3, 3, 3, 1, 2, 3, 4, 6, 6]) <| .go [[(false, 1), (false, 2)]] <| .ask [0, 1, 0, 0, 0, 0, -1] [0, 0, 0, 0, 1] (-6) (.go [[(false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0)], [(true, 2), (true, 1), (false, 1), (false, 0)], [(true, 2), (false, 2), (false, 1), (false, 0)]] <| .stop [(1, [[0, 0, 1], [0, 1], [0, 1]], [58, 0]), (2, [[0, 1, 1], [0, 2], [0, 2]], [57, 28]), (1, [[0, 1, 0], [0, 1], [0, 1]], [100, 50]), (1, [[0, 1, 0], [0, 1], [0, 1]], [0, 0]), (1, [[1, 0, 0], [0, 1], [0, 1]], [38, 0]), (1, [[1, 0, 0], [0, 1], [0, 1]], [21, 0]), (1, [[1, 0, 0], [0, 1], [0, 1]], [94, 56]), (1, [[0, 0, 1], [1, 0], [0, 1]], [38, 0]), (1, [[1, 0, 0], [0, 1], [0, 1]], [0, 0])] [0, 1, 2, 0, 3, 4, 2, 0, 5, 0, 1, 2, 0, 1, 6, 7, 8]) <| .go [[(false, 2), (true, 2)]] <| .ask [0, 0, 0, 0, 0, 1] [0, -1, 0, 0, -1] 15 (.go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)], [(true, 0), (true, 1), (false, 1), (false, 0)], [(true, 0), (true, 1), (true, 2), (false, 2), (false, 1), (false, 0)]] <| .stop [(1, [[0, 0, 1]], [0, 0, 0]), (1, [[0, 1, 0]], [0, 0, 19]), (1, [[1, 0, 0]], [0, 0, 0]), (1, [[1, 0, 0]], [0, 0, 39]), (1, [[1, 0, 0]], [20, 0, 9]), (1, [[1, 0, 0]], [0, 20, 9])] [0, 0, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4, 5]) <| .go [[(true, 2), (false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (false, 0), (false, 1), (false, 2), (true, 2), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0)], [(true, 1), (false, 1), (false, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0)]] <| .stop [(1, [[1, 0, 0], [0, 0, 1]], [78, 0, 19]), (1, [[0, 1, 0], [0, 0, 1]], [39, 1, 0]), (1, [[0, 1, 0], [0, 0, 1]], [0, 0, 0]), (1, [[1, 0, 0], [0, 0, 1]], [39, 0, 0]), (1, [[1, 0, 0], [0, 0, 1]], [0, 0, 0])] [0, 1, 0, 2, 0, 3, 0, 4, 0, 0, 1, 0, 2, 0, 0, 4, 0]),
  ((false, 1), (false, 2), [2210220, 1101220, 2012220, 212220, 1100111, 2011111, 211111, 2210202, 1101202, 2012202, 212202, 2210022, 1101022, 2012022, 212022, 2010222, 210222],
    .go [[(false, 1), (false, 0)]] <| .ask [1, 0, 0, 0, -1] [0, -1] 7 (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .ask [0, 0, 0, 0, 1, -1] [0, 0, 0, 0, 0, -1] (-21) (.go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 1), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .stop [(1, [[1, 0]], [78, 40]), (1, [[0, 1]], [39, 19]), (1, [[0, 1]], [0, 19]), (1, [[1, 0]], [39, 0]), (1, [[1, 0]], [0, 0])] [0, 1, 2, 0, 3, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 4, 0]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 2), (false, 2)]] <| .stop [(1, [[0, 1]], [0, 20]), (1, [[0, 1]], [0, 0]), (1, [[0, 1]], [16, 0]), (1, [[1, 0]], [0, 0])] [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 3]) <| .go [[(false, 0), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (false, 2)], [(true, 0), (true, 1), (false, 1), (false, 2)], [(true, 0), (true, 1), (true, 2), (false, 2)]] <| .stop [(1, [[0, 0, 1], [1, 0], [1, 0]], [0]), (1, [[0, 0, 1], [1, 0], [1, 0]], [21]), (1, [[0, 1, 0], [1, 0], [0, 1]], [21]), (1, [[0, 1, 0], [1, 0], [1, 0]], [32]), (1, [[1, 0, 0], [0, 1], [1, 0]], [38]), (1, [[1, 0, 0], [1, 0], [1, 0]], [58])] [0, 1, 2, 0, 1, 2, 3, 1, 1, 2, 3, 4, 1, 2, 4, 5, 5]),
  ((false, 2), (false, 1), [2210220, 1101220, 2012220, 212220, 1100111, 2011111, 211111, 2210202, 1101202, 2012202, 212202, 2210022, 1101022, 2012022, 212022, 2010222, 210222],
    .ask [0, 0, 0, 0, 1, 0, -1] [] (-5) (.go [[(false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .ask [1, -1, 0, 0, 0, 0, -1] [] 1 (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1)], [(true, 2), (true, 1), (false, 1)], [(true, 2), (false, 2), (false, 1)]] <| .stop [(1, [[0, 0, 1], [0, 1]], [20, 38]), (1, [[0, 1, 0], [0, 1]], [17, 21]), (1, [[0, 1, 0], [0, 1]], [0, 0]), (1, [[1, 0, 0], [0, 1]], [0, 38]), (1, [[0, 0, 1], [0, 1]], [0, 58]), (1, [[0, 0, 1], [1, 0]], [0, 38]), (1, [[1, 0, 0], [0, 1]], [0, 0])] [0, 1, 0, 2, 3, 0, 2, 4, 3, 4, 2, 0, 1, 0, 2, 5, 6]) <| .go [[(false, 0), (false, 1), (false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1)], [(true, 0), (true, 1), (false, 1)], [(true, 0), (true, 1), (true, 2), (false, 2), (false, 1)]] <| .stop [(1, [[0, 0, 1], [1, 0], [1, 0]], [0, 38]), (1, [[0, 1, 0], [1, 0], [1, 0]], [21, 40]), (1, [[0, 1, 0], [1, 0], [0, 1]], [0, 38]), (1, [[0, 1, 0], [1, 0], [1, 0]], [21, 1]), (1, [[1, 0, 0], [1, 0], [1, 0]], [21, 40]), (1, [[0, 0, 1], [1, 0], [1, 0]], [78, 116]), (1, [[1, 0, 0], [1, 0], [1, 0]], [58, 116]), (1, [[0, 0, 1], [1, 0], [1, 0]], [78, 38])] [0, 1, 2, 3, 4, 2, 3, 5, 1, 1, 1, 4, 1, 2, 3, 6, 7]) <| .go [[(false, 2), (true, 2)]] <| .ask [0, 0, 0, 0, 1, -1] [0, 0, 0, 0, 0, -1] (-19) (.go [[(true, 2), (false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1)], [(true, 1), (false, 1)], [(true, 1), (true, 2), (false, 2), (false, 1)]] <| .stop [(1, [[0, 0, 1], [0, 1]], [58, 0]), (1, [[0, 1, 0], [0, 1]], [39, 1]), (1, [[0, 1, 0], [0, 1]], [0, 0]), (1, [[1, 0, 0], [0, 1]], [38, 2]), (1, [[1, 0, 0], [0, 1]], [0, 0])] [0, 1, 2, 0, 3, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 4, 3]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .ask [1, 0, 0, 0, -1] [0, 0, -1] 6 (.go [[(true, 0), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1), (false, 1)], [(false, 0), (false, 1)]] <| .stop [(1, [[0, 1]], [20, 0, 0]), (1, [[0, 1]], [0, 0, 0]), (1, [[0, 1]], [0, 16, 0]), (1, [[0, 1]], [0, 0, 20])] [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 3]) <| .go [[(true, 0), (true, 1), (false, 1)], [(true, 0), (true, 1), (true, 2), (false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)], [(false, 1), (false, 2), (true, 2), (true, 1), (true, 0), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1), (false, 1)], [(false, 0), (true, 0), (true, 1), (true, 2), (false, 2), (false, 1)], [(false, 0), (false, 1)]] <| .stop [(1, [[0, 0, 1], [1, 0], [0, 1]], [0, 0, 0]), (1, [[0, 0, 1], [1, 0], [1, 0]], [0, 0, 0]), (1, [[0, 0, 1], [1, 0], [0, 1]], [39, 1, 1]), (1, [[0, 0, 1], [1, 0], [1, 0]], [38, 16, 0]), (1, [[0, 0, 1], [1, 0], [0, 1]], [38, 0, 41]), (1, [[0, 1, 0], [0, 1], [0, 1]], [40, 0, 0]), (1, [[0, 0, 1], [1, 0], [0, 1]], [78, 32, 0])] [0, 1, 1, 0, 2, 3, 4, 5, 2, 3, 4, 2, 2, 3, 4, 6, 4]),
  ((false, 2), (true, 2), [1220220, 111220, 1202220, 1022220, 110111, 1201111, 1021111, 1220202, 111202, 1202202, 1022202, 1220022, 111022, 1202022, 1022022, 1200222, 1020222],
    .ask [0, 0, 0, 0, 1, 0, -1] [0, 0, 0, 0, 0, 1] 8 (.go [[(false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .ask [1, 0, 0, 0, 0, 0, -1] [0, 0, 0, 0, -1] 3 (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .stop [(1, [[0, 1]], [20, 0]), (1, [[0, 1]], [0, 0]), (1, [[0, 1]], [19, 20]), (1, [[1, 0]], [0, 0]), (1, [[0, 1]], [0, 20])] [0, 1, 2, 0, 1, 2, 3, 0, 1, 1, 0, 0, 1, 1, 0, 4, 3]) <| .ask [1] [0, -1, 0, 0, 0, -1] 6 (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .stop [(1, [[0, 0, 1]], [58, 38, 0]), (1, [[0, 0, 1]], [20, 0, 0]), (1, [[0, 1, 0]], [20, 0, 0]), (1, [[0, 0, 1]], [0, 58, 0]), (1, [[1, 0, 0]], [0, 38, 0])] [0, 1, 0, 2, 1, 0, 2, 3, 1, 0, 2, 0, 1, 0, 2, 0, 4]) <| .go [[(false, 0), (false, 1), (false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 0), (true, 1), (false, 1), (false, 2), (true, 2)], [(true, 0), (true, 1), (true, 2)]] <| .stop [(1, [[0, 0, 1], [1, 0, 0], [1, 0]], [0, 0, 0]), (1, [[0, 0, 1], [1, 0, 0], [1, 0]], [0, 21, 0]), (1, [[0, 0, 1], [1, 0, 0], [1, 0]], [0, 17, 36]), (1, [[0, 1, 0], [1, 0, 0], [0, 1]], [0, 21, 0]), (1, [[0, 0, 1], [1, 0, 0], [1, 0]], [78, 0, 0]), (1, [[1, 0, 0], [0, 0, 1], [1, 0]], [8, 30, 0]), (1, [[1, 0, 0], [1, 0, 0], [1, 0]], [0, 62, 0]), (1, [[1, 0, 0], [1, 0, 0], [1, 0]], [57, 1, 0])] [0, 1, 2, 3, 1, 2, 3, 4, 4, 2, 4, 5, 6, 2, 6, 2, 7]) <| .go [[(false, 2), (true, 2)]] <| .ask [0, 0, 0, 0, 0, 1] [0, 0, 1] 10 (.go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .ask [1, 0, -1, -1] [] 0 (.go [[(true, 0), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1), (false, 1)], [(false, 0), (true, 0), (true, 1), (true, 2), (false, 2), (false, 1)], [(false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 1), (true, 1), (true, 2)], [(false, 1), (false, 2), (true, 2)]] <| .stop [(1, [[0, 0, 1], [0, 0, 1]], [0, 0, 58]), (2, [[0, 1, 1], [0, 0, 2]], [40, 0, 59]), (1, [[0, 1, 0], [0, 0, 1]], [20, 0, 0]), (1, [[0, 0, 1], [0, 0, 1]], [20, 20, 58]), (2, [[1, 0, 1], [0, 0, 2]], [0, 0, 59]), (1, [[1, 0, 0], [0, 0, 1]], [0, 0, 0]), (1, [[0, 0, 1], [0, 0, 1]], [0, 20, 58])] [0, 1, 2, 3, 4, 2, 0, 0, 1, 2, 0, 0, 4, 2, 0, 5, 6]) <| .go [[(true, 0), (true, 1), (false, 1)]] <| .go [[(false, 1), (false, 0)], [(false, 1), (true, 1), (true, 0), (false, 0)], [(false, 1), (false, 2), (true, 2), (true, 1), (true, 0), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1), (false, 1), (false, 2), (true, 2)], [(false, 0), (true, 0), (true, 1), (true, 2)], [(false, 0), (false, 1), (true, 1), (true, 2)], [(false, 0), (false, 1), (false, 2), (true, 2)]] <| .stop [(1, [[0, 0, 0, 1], [1, 0, 0]], [20, 0, 58]), (2, [[0, 0, 1, 1], [2, 0, 0]], [0, 0, 59]), (1, [[0, 0, 1, 0], [1, 0, 0]], [0, 0, 0]), (1, [[0, 0, 0, 1], [1, 0, 0]], [0, 20, 58]), (2, [[0, 1, 0, 1], [2, 0, 0]], [57, 0, 59]), (1, [[0, 1, 0, 0], [1, 0, 0]], [58, 0, 0]), (1, [[0, 0, 0, 1], [1, 0, 0]], [78, 20, 58])] [0, 1, 2, 3, 4, 2, 0, 0, 4, 2, 3, 0, 4, 2, 0, 5, 6]) <| .ask [0, 0, 0, 0, 0, 0, 1] [0, 0, -1] 9 (.go [[(true, 2), (false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (false, 0), (false, 1), (false, 2), (true, 2), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .stop [(1, [[0, 0, 1], [0, 0, 1]], [0, 58, 58]), (1, [[0, 0, 1], [0, 0, 1]], [21, 19, 19]), (1, [[0, 0, 1], [0, 0, 1]], [1, 58, 0]), (1, [[0, 1, 0], [0, 0, 1]], [0, 0, 38]), (1, [[0, 0, 1], [0, 0, 1]], [21, 0, 19]), (1, [[1, 0, 0], [0, 0, 1]], [0, 0, 38])] [0, 1, 2, 3, 4, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 5]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1), (false, 1)], [(false, 0), (true, 0), (true, 1), (true, 2), (false, 2), (false, 1)], [(false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 1), (true, 1), (true, 2)], [(false, 1), (false, 2), (true, 2)]] <| .stop [(1, [[0, 0, 1], [0, 0, 1]], [57, 58, 58]), (15, [[0, 8, 7], [0, 0, 15]], [0, 127, 443]), (1, [[0, 1, 0], [0, 0, 1]], [19, 38, 0]), (1, [[0, 0, 1], [0, 0, 1]], [57, 0, 58]), (1, [[1, 0, 0], [0, 0, 1]], [17, 0, 38])] [0, 1, 2, 3, 4, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3])]

/-- Rules for `n = 2`, the other pairs, the side link of gap `1` on the side `false` of full size, the other three of any size. -/
def fanAboveHumpShortAllFullF : List FanAboveHumpShortAllRow := [
  ((false, 0), (true, 1), [1110210, 2201210, 2021210, 221210, 2220101, 1111101, 2202101, 2022101, 222101, 2200121, 2020121, 220121, 1110012, 2201012, 2021012, 221012],
    .go [[(false, 0), (false, 1)]] <| .ask [1, 0, 0, 0, -1] [] (-4) (.go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1)], [(false, 2), (false, 1), (true, 1)], [(false, 2), (true, 2), (true, 1)]] <| .stop [(1, [[0, 0, 1]], [21]), (1, [[0, 0, 1]], [0]), (1, [[0, 1, 0]], [20]), (1, [[1, 0, 0]], [1])] [0, 1, 2, 0, 0, 0, 1, 2, 0, 1, 3, 0, 0, 1, 2, 0]) <| .ask [1] [0, 1, -1] 8 (.go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1)], [(false, 2), (false, 1), (true, 1)], [(false, 2), (true, 2), (true, 1)]] <| .stop [(1, [[0, 0, 1]], [21, 0]), (1, [[0, 1, 0]], [20, 0]), (1, [[1, 0, 0]], [0, 0])] [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0]) <| .go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (false, 0), (false, 1), (false, 2), (true, 2), (true, 1)], [(true, 0), (true, 1)]] <| .stop [(1, [[0, 0, 1], [1, 0]], [0, 0]), (1, [[0, 0, 1], [1, 0]], [0, 20]), (1, [[0, 0, 1], [1, 0]], [78, 0])] [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0]),
  ((false, 0), (false, 2), [2210210, 1101210, 2012210, 212210, 1120101, 2011101, 211101, 1102101, 1100121, 2210012, 1101012, 2012012, 212012, 2010212, 210212],
    .ask [1, -1] [0, -1] (-7) (.go [[(false, 0), (true, 0)]] <| .ask [0, 1, -1] [0, 0, -1] (-2) (.go [[(true, 0), (false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0), (true, 1)], [(false, 1), (true, 1)]] <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .stop [(1, [[1, 0]], [59, 59]), (1, [[0, 1]], [33, 7]), (1, [[1, 0]], [19, 57]), (1, [[1, 0]], [0, 0])] [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 3, 1, 1, 0, 0]) <| .go [[(true, 0), (true, 1)]] <| .ask [0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 1] 14 (.ask [0, 1, -1] [0, 0, -1] 6 (.go [[(true, 1), (true, 0), (false, 0), (false, 1)], [(true, 1), (false, 1)]] <| .ask [0, 0, 0, 1, -1] [] 13 (.go [[(false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 1), (true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .stop [(1, [[0, 1], [1, 0]], [21, 19, 0, 0, 39]), (1, [[0, 1], [0, 1]], [0, 28, 0, 0, 66]), (3, [[0, 3], [1, 2]], [101, 19, 0, 0, 0]), (1, [[0, 1], [0, 1]], [0, 9, 16, 0, 8]), (1, [[0, 1], [0, 1]], [0, 9, 0, 0, 8]), (1, [[1, 0], [1, 0]], [0, 0, 0, 17, 21]), (2, [[0, 2], [1, 1]], [54, 0, 0, 52, 0]), (1, [[0, 1], [0, 1]], [0, 0, 0, 17, 21]), (1, [[1, 0], [1, 0]], [0, 9, 16, 0, 8]), (1, [[1, 0], [1, 0]], [0, 9, 0, 0, 8])] [0, 1, 0, 0, 2, 3, 4, 3, 5, 6, 7, 3, 1, 8, 9]) <| .ask [1, 1, 1] [] 20 (.go [[(false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 1), (true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .stop [(1, [[1, 0], [1, 0]], [21, 0, 19, 0, 0, 39]), (1, [[1, 0], [1, 0]], [21, 39, 19, 0, 0, 39]), (1, [[1, 0], [1, 0]], [34, 0, 6, 0, 0, 0]), (1, [[1, 0], [1, 0]], [34, 39, 6, 16, 0, 0]), (1, [[1, 0], [1, 0]], [34, 39, 6, 0, 0, 0]), (1, [[1, 0], [1, 0]], [0, 0, 0, 0, 17, 21]), (1, [[1, 0], [1, 0]], [27, 0, 0, 0, 26, 0]), (1, [[1, 0], [1, 0]], [27, 39, 0, 0, 26, 0]), (1, [[1, 0], [1, 0]], [0, 0, 9, 16, 0, 8]), (1, [[1, 0], [1, 0]], [0, 0, 9, 0, 0, 8])] [0, 1, 0, 0, 2, 3, 4, 1, 5, 6, 7, 1, 1, 8, 9]) <| .go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .stop [(1, [[1, 0]], [0, 0, 21, 0, 0, 40]), (1, [[1, 0]], [0, 38, 19, 0, 0, 39]), (1, [[1, 0]], [0, 0, 0, 0, 0, 0]), (2, [[1, 1]], [0, 51, 13, 0, 0, 0]), (1, [[1, 0]], [20, 20, 0, 0, 17, 21]), (1, [[1, 0]], [0, 0, 0, 0, 26, 0]), (1, [[1, 0]], [0, 32, 0, 0, 26, 0]), (1, [[1, 0]], [25, 0, 6, 0, 0, 0])] [0, 1, 0, 0, 2, 1, 3, 1, 4, 5, 6, 0, 1, 0, 7]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1)], [(true, 2), (true, 1), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0), (true, 1), (true, 2), (false, 2)], [(false, 1), (true, 1), (true, 2), (false, 2)], [(false, 1), (false, 2)]] <| .stop [(1, [[0, 0, 1], [1, 0]], [0, 0, 0, 40]), (2, [[0, 2, 0], [0, 2]], [0, 33, 0, 76]), (1, [[0, 0, 1], [0, 1]], [0, 32, 0, 39]), (1, [[0, 0, 1], [1, 0]], [0, 1, 0, 0]), (1, [[0, 0, 1], [0, 1]], [0, 32, 0, 0]), (1, [[0, 1, 0], [0, 1]], [0, 17, 0, 0]), (1, [[1, 0, 0], [1, 0]], [17, 17, 0, 21]), (1, [[0, 0, 1], [1, 0]], [0, 32, 0, 19])] [0, 1, 2, 0, 3, 4, 3, 5, 6, 3, 1, 2, 0, 7, 0]) <| .go [[(true, 1), (true, 0), (false, 0), (false, 1)], [(true, 1), (false, 1)]] <| .go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 2), (false, 1), (true, 1), (true, 2)], [(false, 2), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .stop [(1, [[0, 0, 1], [1, 0]], [39, 0, 40]), (1, [[0, 0, 1], [0, 1]], [20, 0, 39]), (1, [[0, 0, 1], [0, 1]], [0, 0, 0]), (1, [[0, 0, 1], [0, 1]], [39, 0, 0]), (1, [[0, 0, 1], [1, 0]], [20, 1, 57]), (1, [[0, 0, 1], [1, 0]], [0, 0, 19])] [0, 1, 1, 0, 0, 2, 3, 3, 4, 0, 1, 1, 0, 5, 0]) <| .go [[(false, 0), (false, 1)]] <| .ask [0, 1] [0, 1] 14 (.go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .ask [0, 0, 0, 0, 1, -1] [] (-11) (.go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 1), (false, 1), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 2), (false, 1), (true, 1), (true, 2)], [(false, 2), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .stop [(1, [[0, 0, 1], [1, 0], [0, 1]], [78, 17, 0]), (1, [[0, 0, 1], [0, 1], [0, 1]], [39, 1, 0]), (1, [[0, 0, 1], [0, 1], [0, 1]], [0, 13, 19]), (1, [[0, 0, 1], [1, 0], [0, 1]], [0, 0, 17])] [0, 1, 1, 0, 1, 2, 0, 1, 1, 0, 1, 1, 0, 3, 0]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 2), (true, 1), (false, 1), (false, 2)], [(true, 2), (false, 2)]] <| .stop [(1, [[0, 0, 1], [0, 1]], [0, 1, 0]), (1, [[0, 0, 1], [0, 1]], [20, 13, 19]), (1, [[0, 0, 1], [0, 1]], [0, 13, 19])] [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0]) <| .go [[(false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1), (true, 2)], [(true, 0), (true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 2), (true, 1), (false, 1), (false, 2)], [(true, 2), (false, 2)]] <| .stop [(1, [[0, 0, 1], [0, 1], [1, 0]], [19, 0]), (1, [[0, 0, 1], [0, 1], [1, 0]], [23, 39]), (1, [[0, 0, 1], [0, 1], [1, 0]], [97, 39]), (1, [[0, 0, 1], [0, 1], [1, 0]], [97, 78])] [0, 0, 0, 0, 1, 1, 1, 0, 2, 3, 0, 0, 0, 3, 3]),
  ((false, 0), (true, 2), [1210210, 2101210, 121210, 1012210, 2120101, 1011101, 2102101, 122101, 2100121, 120121, 1210012, 2101012, 121012, 1012012, 1010212],
    .ask [] [0, 0, 4] 8 (.go [[(false, 0), (false, 1)]] <| .ask [4, 4, 0, 0, -4] [] 27 (.ask [4, 4, 0, -4] [] 28 (.go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .ask [0, 0, 0, 0, 4, -4] [0, 0, 0, 0, 0, -4] (-30) (.go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 1), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(4, [[4, 0]], [39, 0, 40, 0]), (4, [[0, 4]], [20, 19, 0, 0]), (4, [[0, 4]], [0, 1, 19, 0]), (4, [[0, 4]], [0, 19, 19, 0]), (4, [[4, 0]], [20, 0, 0, 4]), (4, [[4, 0]], [39, 0, 21, 150]), (4, [[4, 0]], [0, 0, 19, 0])] [0, 1, 0, 2, 0, 3, 1, 0, 4, 0, 5, 1, 1, 2, 6]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(4, [], [0, 0, 20, 0]), (4, [], [0, 20, 0, 0]), (4, [], [16, 17, 23, 0]), (4, [], [0, 0, 0, 0]), (4, [], [16, 0, 1, 0])] [0, 1, 0, 0, 0, 2, 1, 0, 3, 3, 0, 1, 0, 0, 4]) <| .go [[(false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)]] <| .ask [0, 0, 0, 0, 4, -4] [0, 0, 0, 0, 0, -4] (-34) (.go [[(true, 0), (false, 0), (false, 1), (false, 2)], [(true, 0), (true, 1), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(4, [[0, 4], [4, 0]], [78, 97, 97, 0]), (4, [[0, 4], [4, 0]], [39, 19, 19, 0]), (4, [[0, 4], [4, 0]], [0, 19, 19, 0]), (4, [[0, 4], [4, 0]], [39, 57, 19, 0]), (4, [[0, 4], [4, 0]], [0, 40, 19, 0])] [0, 1, 1, 2, 1, 2, 1, 1, 3, 3, 0, 1, 1, 2, 4]) <| .go [[(true, 0), (false, 0), (false, 1), (true, 1), (true, 2)], [(true, 0), (true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(4, [[0, 4], [4, 0]], [0, 39, 39, 0]), (4, [[0, 4], [4, 0]], [0, 0, 0, 0]), (4, [[0, 4], [4, 0]], [16, 3, 23, 4]), (4, [[0, 4], [4, 0]], [0, 39, 0, 4]), (4, [[0, 4], [4, 0]], [0, 58, 39, 150]), (4, [[0, 4], [4, 0]], [16, 42, 23, 0])] [0, 1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1, 3, 2, 5]) <| .ask [] [0, 0, 0, 0, 0, 4] 10 (.go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1), (false, 1), (false, 2), (true, 2)], [(true, 0), (true, 1), (true, 2)]] <| .stop [(4, [[0, 4], [4, 0], [4, 0]], [0, 0, 0]), (4, [[0, 4], [4, 0], [4, 0]], [4, 20, 0]), (4, [[0, 4], [4, 0], [4, 0]], [150, 0, 0])] [0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 2, 2]) <| .ask [0, 0, 0, 4] [0, 0, 0, 0, 0, -4] 52 (.go [[(false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .ask [4, -4, 0, 0, 0, -4] [] (-36) (.go [[(true, 0), (false, 0), (false, 1), (false, 2)], [(true, 0), (true, 1), (false, 1), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 2), (true, 2)]] <| .stop [(8, [[0, 8], [4, 4]], [19, 61, 76, 0, 0]), (4, [[0, 4], [0, 4]], [20, 1, 18, 20, 0]), (4, [[0, 4], [0, 4]], [0, 0, 0, 0, 0]), (4, [[0, 4], [0, 4]], [0, 39, 0, 0, 0]), (4, [[0, 4], [4, 0]], [9, 20, 9, 28, 0]), (4, [[0, 4], [4, 0]], [0, 20, 58, 0, 75]), (4, [[0, 4], [0, 4]], [0, 0, 39, 20, 146]), (4, [[0, 4], [4, 0]], [0, 20, 0, 0, 0])] [0, 1, 1, 2, 3, 2, 1, 1, 4, 4, 5, 6, 1, 2, 7]) <| .go [[(true, 0), (false, 0), (false, 1), (true, 1), (true, 2)], [(true, 0), (true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 2), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(4, [[0, 4], [0, 4]], [0, 20, 38, 0, 0]), (4, [[0, 4], [0, 4]], [0, 0, 19, 0, 0]), (4, [[0, 4], [0, 4]], [30, 0, 10, 10, 4]), (4, [[0, 4], [0, 4]], [0, 20, 0, 39, 4]), (4, [[0, 4], [0, 4]], [30, 20, 68, 49, 150]), (4, [[0, 4], [0, 4]], [30, 20, 0, 49, 0])] [0, 1, 1, 1, 0, 2, 0, 0, 3, 3, 4, 1, 4, 2, 5]) <| .go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .ask [4, 0, 0, 0, 0, -4] [] (-38) (.go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 1), (false, 1), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 2), (true, 2)]] <| .stop [(4, [[0, 4], [4, 0], [0, 4]], [78, 0, 0, 0, 0]), (4, [[0, 4], [0, 4], [0, 4]], [44, 19, 0, 20, 0]), (4, [[0, 4], [4, 0], [0, 4]], [39, 0, 0, 0, 4]), (4, [[0, 4], [0, 4], [0, 4]], [5, 19, 0, 0, 0]), (4, [[0, 4], [4, 0], [0, 4]], [0, 0, 0, 0, 0])] [0, 1, 1, 1, 2, 3, 1, 1, 1, 0, 0, 1, 1, 1, 4]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 2), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(4, [[0, 4], [0, 4]], [0, 0, 58, 0, 0]), (4, [[0, 4], [0, 4]], [0, 39, 58, 0, 0]), (4, [[0, 4], [0, 4]], [10, 39, 0, 0, 0]), (4, [[0, 4], [0, 4]], [0, 0, 19, 19, 0]), (4, [[0, 4], [0, 4]], [20, 0, 0, 0, 0])] [0, 1, 1, 1, 0, 2, 0, 1, 0, 3, 0, 0, 0, 1, 4]) <| .ask [0, 4] [0, 4, 0, 0, 0, 4] 61 (.go [[(false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .ask [0, 0, 0, 0, 0, 4] [0, 0, -4, 0, 0, 4] 88 (.go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 2), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(4, [[0, 4], [0, 4]], [0, 1, 58]), (4, [[0, 4], [0, 4]], [9, 32, 10])] [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 1), (false, 1), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 2), (true, 2)]] <| .stop [(4, [[0, 4], [4, 0], [0, 4]], [78, 17, 116]), (4, [[0, 4], [0, 4], [0, 4]], [39, 1, 97]), (4, [[0, 4], [0, 4], [0, 4]], [0, 1, 58]), (4, [[0, 4], [0, 4], [0, 4]], [7, 32, 26]), (4, [[0, 4], [4, 0], [0, 4]], [39, 0, 35]), (4, [[0, 4], [4, 0], [0, 4]], [3, 17, 41])] [0, 1, 1, 2, 1, 3, 1, 0, 4, 0, 0, 1, 1, 2, 5]) <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .ask [0, 4, 0, 0, 0, -4] [0, 0, 0, 0, 0, -4] 0 (.go [[(true, 1), (true, 0), (false, 0), (false, 1)], [(true, 1), (false, 1)]] <| .go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 2), (true, 2)]] <| .stop [(4, [[0, 4], [4, 0]], [20, 39, 38]), (4, [[0, 4], [0, 4]], [0, 39, 58]), (4, [[0, 4], [0, 4]], [0, 0, 19]), (4, [[0, 4], [4, 0]], [0, 39, 0])] [0, 1, 0, 1, 0, 2, 2, 0, 3, 0, 0, 1, 0, 1, 1]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1)], [(false, 2), (true, 2), (true, 1), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 1), (true, 1), (true, 2)], [(false, 1), (false, 2), (true, 2)]] <| .stop [(4, [[0, 0, 4], [4, 0]], [0, 38, 57]), (4, [[0, 4, 0], [0, 4]], [20, 19, 58]), (4, [[0, 0, 4], [4, 0]], [20, 19, 58]), (4, [[0, 0, 4], [4, 0]], [17, 0, 19]), (4, [[4, 0, 0], [4, 0]], [20, 39, 0])] [0, 1, 0, 2, 0, 3, 1, 0, 4, 0, 0, 1, 0, 2, 2]),
  ((false, 1), (true, 0), [1110120, 2201120, 2021120, 221120, 2220011, 1111011, 2202011, 2022011, 222011, 2200211, 2020211, 220211, 1110102, 2201102, 2021102, 221102],
    .go [[(false, 1), (false, 0)]] <| .ask [1, 0, 0, 0, -1] [] (-4) (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0)], [(false, 2), (false, 1), (true, 1), (true, 0)], [(false, 2), (true, 2), (true, 1), (true, 0)]] <| .stop [(1, [[0, 0, 1]], [21]), (1, [[0, 0, 1]], [0]), (1, [[1, 0, 0]], [40]), (1, [[0, 1, 0]], [0])] [0, 1, 2, 0, 0, 0, 1, 2, 0, 1, 2, 0, 0, 1, 3, 0]) <| .ask [1, -1] [0, -1] (-1) (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0)], [(false, 2), (false, 1), (true, 1), (true, 0)], [(false, 2), (true, 2), (true, 1), (true, 0)]] <| .stop [(1, [[0, 0, 1]], [28, 7]), (1, [[0, 1, 0]], [26, 0]), (1, [[1, 0, 0]], [0, 0]), (1, [[0, 0, 1]], [0, 57]), (1, [[0, 1, 0]], [0, 57])] [0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 2, 2, 3, 3, 4, 2]) <| .go [[(false, 0), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .stop [(1, [[1, 0]], [0, 0]), (1, [[1, 0]], [0, 20]), (1, [[1, 0]], [32, 46])] [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0]),
  ((false, 1), (true, 1), [1110220, 2201220, 2021220, 221220, 2200111, 2020111, 220111, 1111111, 1110202, 2201202, 2021202, 221202, 1110022, 2201022, 2021022, 221022],
    .go [[(false, 1), (false, 0)]] <| .ask [1, -1, 0, 0, -1] [] (-4) (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1)], [(false, 2), (false, 1), (true, 1)], [(false, 2), (true, 2), (true, 1)]] <| .stop [(1, [[0, 0, 1]], [21]), (1, [[0, 0, 1]], [0]), (1, [[1, 0, 0]], [39]), (1, [[1, 0, 0]], [0]), (1, [[0, 1, 0]], [0])] [0, 1, 2, 0, 1, 3, 0, 0, 1, 1, 4, 1, 0, 1, 4, 0]) <| .ask [1, 0, 0, 0, -1] [] 2 (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1)], [(false, 2), (false, 1), (true, 1)], [(false, 2), (true, 2), (true, 1)]] <| .stop [(1, [[0, 0, 1]], [21, 0]), (1, [[0, 0, 1]], [0, 0]), (1, [[0, 1, 0]], [20, 0]), (1, [[1, 0, 0]], [0, 0])] [0, 1, 2, 0, 1, 3, 1, 0, 0, 1, 2, 0, 0, 1, 2, 0]) <| .go [[(false, 0), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (false, 0), (false, 1), (false, 2), (true, 2), (true, 1)], [(true, 0), (true, 1)]] <| .stop [(1, [[0, 0, 1], [1, 0]], [0, 0]), (1, [[0, 0, 1], [1, 0]], [20, 0])] [0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0]),
  ((false, 1), (true, 2), [1210220, 2101220, 121220, 1012220, 2100111, 120111, 1011111, 1210202, 2101202, 121202, 1012202, 1210022, 2101022, 121022, 1012022, 1010222],
    .go [[(false, 1), (false, 0)]] <| .ask [1, 0, 0, 0, -1] [0, 0, 0, 0, 0, -1] (-2) (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .ask [0, 0, 0, 0, 1, -1] [0, 0, 0, 0, 0, -1] (-11) (.go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 1), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(1, [[1, 0]], [78, 40]), (1, [[0, 1]], [39, 19]), (1, [[0, 1]], [0, 19]), (1, [[1, 0]], [39, 0]), (1, [[1, 0]], [0, 0])] [0, 1, 1, 2, 3, 3, 2, 0, 1, 1, 2, 0, 1, 1, 2, 4]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(1, [], [0, 21]), (1, [], [0, 0]), (1, [], [16, 0])] [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 2]) <| .ask [1, 0, 0, -1] [0, 0, 0, 0, 0, 1] 5 (.go [[(false, 0), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 0), (true, 1), (false, 1), (false, 2), (true, 2)], [(true, 0), (true, 1), (true, 2)]] <| .stop [(1, [[0, 0, 1], [1, 0], [1, 0]], [0, 0]), (1, [[0, 0, 1], [1, 0], [1, 0]], [20, 20]), (1, [[0, 0, 1], [1, 0], [1, 0]], [75, 75]), (1, [[0, 0, 1], [1, 0], [1, 0]], [0, 39]), (1, [[0, 0, 1], [1, 0], [0, 1]], [22, 60]), (1, [[1, 0, 0], [1, 0], [1, 0]], [0, 59])] [0, 1, 0, 2, 3, 0, 4, 3, 3, 0, 2, 3, 3, 0, 2, 5]) <| .go [[(false, 0), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1), (true, 2)], [(true, 0), (true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1), (true, 1), (true, 2)], [(false, 2), (true, 2)]] <| .stop [(1, [[0, 1], [0, 1], [0, 1]], [20, 0]), (1, [[0, 1], [0, 1], [0, 1]], [0, 0]), (1, [[0, 1], [0, 1], [0, 1]], [0, 39]), (1, [[0, 1], [0, 1], [0, 1]], [20, 58])] [0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 3]),
  ((false, 2), (false, 0), [2210210, 1101210, 2012210, 212210, 1120101, 2011101, 211101, 1102101, 1100121, 2210012, 1101012, 2012012, 212012, 2010212, 210212],
    .go [[(false, 2), (true, 2)]] <| .ask [0, 0, 0, 0, 1, -1] [0, 0, 0, 0, 0, -1] (-14) (.go [[(true, 2), (false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0)], [(true, 1), (false, 1), (false, 0)]] <| .stop [(1, [[1, 0]], [78]), (1, [[0, 1]], [39]), (1, [[0, 1]], [0]), (1, [[1, 0]], [0]), (1, [[1, 0]], [39])] [0, 1, 2, 0, 0, 3, 0, 0, 4, 0, 1, 1, 0, 3, 0]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .ask [0, 0, 0, 1, 0, 0, -1] [] (-2) (.go [[(true, 0), (true, 1), (false, 1)]] <| .go [[(false, 1), (false, 0)], [(false, 1), (false, 2), (true, 2), (true, 1), (true, 0), (false, 0)]] <| .stop [(1, [[1, 0]], [58, 0]), (1, [[1, 0]], [0, 0]), (1, [[1, 0]], [20, 0])] [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2]) <| .ask [0, 0, 1, 1] [0, -1] 10 (.go [[(true, 0), (true, 1), (false, 1)]] <| .go [[(false, 1), (false, 0)], [(false, 1), (false, 2), (true, 2), (true, 1), (true, 0), (false, 0)]] <| .stop [(1, [[1, 0]], [19, 0, 0]), (1, [[1, 0]], [1, 0, 16]), (1, [[1, 0]], [1, 20, 0])] [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0]) <| .go [[(true, 0), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1), (false, 1)], [(false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0)], [(false, 1), (true, 1), (true, 0), (false, 0)]] <| .stop [(1, [[1, 0], [0, 1]], [0, 0, 0]), (1, [[1, 0], [0, 1]], [19, 0, 16]), (1, [[1, 0], [0, 1]], [19, 20, 0])] [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0]),
  ((false, 2), (true, 0), [1120120, 2011120, 211120, 1102120, 2210011, 1101011, 2012011, 212011, 2010211, 210211, 1120102, 2011102, 211102, 1102102, 1100122],
    .ask [0, 0, 0, 0, 1, 0, -1] [0, 0, 0, 0, 0, 1] 1 (.go [[(false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .ask [0, 1, 0, 1] [0, 0, -1] 12 (.go [[(false, 0), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0)], [(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .stop [(1, [[1, 0]], [20, 39]), (1, [[1, 0]], [0, 78]), (1, [[1, 0]], [0, 0]), (1, [[1, 0]], [1, 39]), (1, [[0, 1]], [20, 59]), (1, [[1, 0]], [20, 0]), (1, [[1, 0]], [40, 78])] [0, 1, 2, 0, 0, 3, 1, 0, 4, 5, 0, 6, 2, 0, 0]) <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0)]] <| .stop [(1, [[0, 1]], [0, 39]), (1, [[0, 1]], [39, 78]), (1, [[0, 1]], [39, 0]), (1, [[0, 1]], [19, 39]), (1, [[1, 0]], [0, 59]), (1, [[0, 1]], [0, 0]), (1, [[0, 1]], [0, 77])] [0, 1, 2, 0, 0, 3, 1, 2, 4, 5, 0, 6, 0, 0, 0]) <| .go [[(false, 2), (true, 2)]] <| .ask [0, 0, 0, 0, 1, -1] [0, 0, 0, 0, 0, -1] (-11) (.go [[(true, 2), (false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .stop [(1, [[0, 1]], [39, 1]), (1, [[0, 1]], [0, 0])] [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1), (false, 1)], [(false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0)], [(false, 1), (true, 1), (true, 0)], [(false, 1), (false, 2), (true, 2), (true, 1), (true, 0)]] <| .stop [(1, [[0, 0, 1], [0, 1]], [0, 0]), (1, [[0, 1, 0], [0, 1]], [16, 0]), (1, [[0, 1, 0], [0, 1]], [0, 20]), (1, [[0, 1, 0], [0, 1]], [0, 0]), (1, [[1, 0, 0], [0, 1]], [0, 0]), (1, [[1, 0, 0], [0, 1]], [17, 0]), (1, [[1, 0, 0], [0, 1]], [0, 21])] [0, 1, 2, 3, 4, 4, 1, 2, 5, 6, 0, 1, 2, 3, 4]),
  ((false, 2), (true, 1), [1120220, 2011220, 211220, 1102220, 2010111, 210111, 1101111, 1120202, 2011202, 211202, 1102202, 1120022, 2011022, 211022, 1102022, 1100222],
    .ask [0, 0, 0, 0, 1, 0, -1] [0, 0, 0, 0, 0, 1] 4 (.go [[(false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .ask [] [0, 1, 1, 0, 0, -1] (-4) (.go [[(false, 0), (false, 1), (false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [], [38, 19]), (1, [], [0, 52]), (1, [], [59, 1]), (1, [], [59, 40])] [0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 3]) <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .stop [(1, [[1, 0], [0, 1], [0, 1]], [0, 39]), (1, [[1, 0], [0, 1], [0, 1]], [58, 73]), (1, [[1, 0], [0, 1], [0, 1]], [0, 0]), (1, [[1, 0], [1, 0], [0, 1]], [0, 59])] [0, 1, 2, 0, 3, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0]) <| .go [[(false, 2), (true, 2)]] <| .ask [0, 0, 0, 0, 1, -1] [0, 0, 0, 0, 0, -1] (-10) (.go [[(true, 2), (false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .stop [(1, [[0, 1]], [39, 1]), (1, [[0, 1]], [0, 0])] [0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1), (false, 1)], [(false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0), (true, 1)], [(false, 1), (true, 1)], [(false, 1), (false, 2), (true, 2), (true, 1)]] <| .stop [(1, [[0, 0, 1], [0, 1]], [0, 0]), (1, [[0, 1, 0], [0, 1]], [16, 0]), (1, [[0, 1, 0], [0, 1]], [0, 20]), (1, [[0, 1, 0], [0, 1]], [0, 0]), (1, [[1, 0, 0], [0, 1]], [17, 0]), (1, [[1, 0, 0], [0, 1]], [0, 21]), (1, [[1, 0, 0], [0, 1]], [0, 0])] [0, 1, 2, 3, 4, 5, 3, 0, 1, 2, 2, 0, 1, 2, 2, 6])]

/-- Rules for `n = 2`, the other pairs, the side link of gap `1` on the side `true` of full size, the other three of any size. -/
def fanAboveHumpShortAllFullT : List FanAboveHumpShortAllRow := [
  ((false, 0), (true, 1), [1110210, 2201210, 2021210, 221210, 2220101, 1111101, 2202101, 2022101, 222101, 2200121, 2020121, 220121, 1110012, 2201012, 2021012, 221012],
    .go [[(false, 0), (false, 1)]] <| .go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .ask [1] [0, 1, 0, 0, 1] 13 (.ask [0, 0, 0, 0, 1] [0, 0, -1, 0, 1] 20 (.go [[(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [], [0, 20]), (1, [], [27, 20]), (1, [], [1, 0])] [0, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1, 0, 0]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [[1, 0]], [19, 0]), (1, [[1, 0]], [0, 0])] [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]) <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [[1, 0], [1, 0]], [0]), (1, [[1, 0], [0, 1]], [0]), (1, [[1, 0], [1, 0]], [39])] [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0]),
  ((false, 0), (false, 2), [2210210, 1101210, 2012210, 212210, 1120101, 2011101, 211101, 1102101, 1100121, 2210012, 1101012, 2012012, 212012, 2010212, 210212],
    .ask [1, -1] [0, 0, 0, 0, 1] 6 (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .ask [0, 1] [0, 0, 0, 0, -1] 12 (.go [[(true, 1), (true, 0), (false, 0), (false, 1)], [(true, 1), (false, 1)]] <| .go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .stop [(1, [[1, 0]], [0, 19]), (1, [[0, 1]], [0, 39]), (1, [[1, 0]], [19, 0]), (1, [[0, 1]], [0, 0]), (1, [[1, 0]], [0, 58])] [0, 1, 0, 0, 2, 2, 2, 3, 4, 0, 1, 0, 0, 0, 0]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (false, 1)], [(false, 2), (true, 2), (true, 1), (false, 1)]] <| .go [[(false, 1), (false, 2)]] <| .stop [(1, [[1, 0]], [39, 0]), (1, [[1, 0]], [150, 0]), (1, [[1, 0]], [4, 0])] [0, 1, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0]) <| .go [[(false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .ask [0, 0, 0, 0, 1, -1] [0, 0, 0, 0, -1] (-19) (.go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 1), (false, 1), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0), (true, 0), (true, 1), (true, 2)], [(false, 2), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .stop [(1, [[0, 1], [1, 0], [0, 1]], [78, 19]), (1, [[0, 1], [0, 1], [0, 1]], [39, 0]), (1, [[0, 1], [0, 1], [0, 1]], [0, 1]), (1, [[0, 1], [1, 0], [0, 1]], [39, 58]), (1, [[0, 1], [0, 1], [0, 1]], [0, 19]), (1, [[0, 1], [1, 0], [0, 1]], [0, 21])] [0, 1, 2, 0, 3, 4, 0, 1, 1, 0, 1, 1, 0, 5, 0]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 2), (false, 2)]] <| .stop [(1, [[0, 1], [0, 1]], [0, 1]), (1, [[0, 1], [0, 1]], [20, 1]), (1, [[0, 1], [0, 1]], [0, 40]), (1, [[0, 1], [0, 1]], [20, 39])] [0, 0, 1, 0, 2, 3, 2, 0, 0, 0, 0, 0, 0, 1, 0]),
  ((false, 0), (true, 2), [1210210, 2101210, 121210, 1012210, 2120101, 1011101, 2102101, 122101, 2100121, 120121, 1210012, 2101012, 121012, 1012012, 1010212],
    .ask [1, -1] [0, -1] (-3) (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1)], [(true, 1), (false, 1)]] <| .go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(1, [[1, 0]], [19]), (1, [[0, 1]], [20]), (1, [[1, 0]], [0])] [0, 1, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0]) <| .go [[(false, 0), (false, 1)]] <| .ask [1, 0, 0, 0, -1] [0, 0, 0, 0, -1] 1 (.go [[(false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .ask [1, 0, 0, 0, 1, -1] [] 13 (.ask [1, 1, 0, 0, 0, -1] [] 15 (.go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 1), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(1, [[1, 0], [0, 1]], [21, 6, 13, 0]), (1, [[0, 1], [0, 1]], [0, 20, 0, 0]), (1, [[0, 1], [0, 1]], [0, 0, 29, 1]), (1, [[1, 0], [0, 1]], [10, 0, 29, 39]), (1, [[0, 1], [0, 1]], [0, 0, 9, 32]), (1, [[1, 0], [0, 1]], [0, 20, 0, 0]), (1, [[1, 0], [0, 1]], [0, 0, 29, 0]), (1, [[1, 0], [0, 1]], [0, 0, 9, 17])] [0, 1, 2, 2, 3, 4, 1, 2, 5, 6, 7, 1, 2, 2, 7]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(1, [[0, 1]], [0, 1, 20, 1]), (1, [[0, 1]], [0, 14, 7, 1]), (1, [[0, 1]], [10, 0, 39, 9]), (2, [[0, 2]], [40, 0, 39, 95]), (1, [[0, 1]], [49, 0, 39, 9])] [0, 1, 2, 2, 2, 3, 1, 3, 1, 4, 0, 1, 2, 2, 3]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(1, [[0, 1]], [0, 20, 1]), (1, [[0, 1]], [0, 0, 1]), (1, [[0, 1]], [12, 33, 1]), (1, [[0, 1]], [20, 9, 32]), (1, [[0, 1]], [39, 20, 0])] [0, 1, 2, 2, 2, 3, 1, 3, 1, 4, 0, 1, 2, 2, 3]) <| .go [[(false, 1), (false, 2)]] <| .ask [1, 1, 0, -1] [] 1 (.go [[(false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .stop [(1, [[0, 0, 1], [0, 1]], [0, 1, 1]), (1, [[0, 0, 1], [0, 1]], [39, 32, 0]), (1, [[0, 1, 0], [0, 1]], [37, 17, 0]), (1, [[0, 0, 1], [0, 1]], [0, 0, 32]), (1, [[0, 1, 0], [0, 1]], [19, 17, 17]), (1, [[0, 0, 1], [0, 1]], [0, 32, 0]), (1, [[1, 0, 0], [0, 1]], [0, 17, 17])] [0, 1, 0, 2, 3, 4, 1, 0, 5, 0, 0, 1, 0, 0, 6]) <| .go [[(false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1), (true, 2)], [(true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 0), (true, 1), (false, 1), (false, 2), (true, 2)], [(true, 0), (true, 1), (true, 2)]] <| .stop [(1, [[0, 0, 0, 1], [1, 0]], [20, 1, 1]), (1, [[0, 0, 0, 1], [1, 0]], [0, 32, 0]), (1, [[0, 0, 1, 0], [1, 0]], [0, 17, 0]), (1, [[0, 0, 0, 1], [1, 0]], [20, 0, 32]), (1, [[0, 0, 1, 0], [1, 0]], [0, 17, 17]), (1, [[0, 0, 0, 1], [1, 0]], [20, 32, 0]), (1, [[0, 0, 1, 0], [1, 0]], [40, 17, 17])] [0, 1, 0, 2, 3, 4, 1, 0, 5, 0, 0, 1, 0, 2, 6]),
  ((false, 1), (true, 0), [1110120, 2201120, 2021120, 221120, 2220011, 1111011, 2202011, 2022011, 222011, 2200211, 2020211, 220211, 1110102, 2201102, 2021102, 221102],
    .ask [0, 1] [0, 1] 10 (.go [[(false, 1), (false, 0)]] <| .go [[(false, 0), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .ask [1, 0, 0, 0, 0, -1] [0, 0, 0, 0, 1] (-9) (.go [[(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .stop [(1, [], [39, 0]), (1, [], [0, 0]), (1, [], [39, 17]), (1, [], [0, 17]), (1, [], [78, 17]), (1, [], [39, 47]), (1, [], [0, 47])] [0, 0, 1, 0, 0, 2, 2, 3, 0, 4, 3, 2, 5, 4, 6, 2]) <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .stop [(1, [[1, 0], [1, 0]], [0, 0]), (1, [[1, 0], [0, 1]], [0, 0]), (1, [[1, 0], [1, 0]], [20, 1]), (1, [[1, 0], [1, 0]], [0, 32])] [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 1, 0]) <| .go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .ask [0, 0, 0, 0, 1, -1] [0, 0, 0, 0, 1] 0 (.go [[(true, 2), (false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .stop [(1, [[0, 1]], [1, 58]), (1, [[0, 1]], [32, 58]), (1, [[0, 1]], [1, 19])] [0, 1, 0, 0, 0, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 2]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)], [(true, 0), (true, 1), (false, 1), (false, 0)], [(true, 0), (true, 1), (true, 2), (false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .stop [(1, [[1, 0, 0]], [10, 78]), (1, [[0, 1, 0]], [0, 59]), (1, [[1, 0, 0]], [0, 39]), (1, [[1, 0, 0]], [29, 39])] [0, 1, 0, 0, 0, 0, 2, 0, 0, 2, 3, 0, 2, 2, 3, 0]),
  ((false, 1), (true, 1), [1110220, 2201220, 2021220, 221220, 2200111, 2020111, 220111, 1111111, 1110202, 2201202, 2021202, 221202, 1110022, 2201022, 2021022, 221022],
    .ask [0, 1] [0, 1, -1] 8 (.go [[(false, 1), (false, 0)]] <| .go [[(false, 0), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .ask [1, 0, 0, 0, 1, 0, 1] [] 17 (.go [[(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [], [20, 0]), (1, [], [40, 17]), (1, [], [0, 17]), (1, [], [1, 47])] [0, 0, 0, 0, 1, 2, 1, 0, 3, 1, 3, 3, 0, 0, 0, 0]) <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [[1, 0], [1, 0]], [0, 0]), (1, [[1, 0], [0, 1]], [0, 0]), (1, [[1, 0], [1, 0]], [39, 1]), (1, [[1, 0], [1, 0]], [19, 32]), (1, [[1, 0], [1, 0]], [19, 0])] [0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 1, 0, 4, 0, 1, 0]) <| .go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .ask [0, 1, 0, 0, 1] [0, 0, 0, 0, 1] 29 (.go [[(true, 2), (false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .stop [(1, [[0, 1]], [1, 59]), (1, [[0, 1]], [32, 90]), (1, [[0, 1]], [32, 51]), (1, [[0, 1]], [0, 19]), (1, [[0, 1]], [1, 0])] [0, 1, 0, 0, 2, 3, 3, 0, 4, 2, 3, 3, 0, 0, 0, 0]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)], [(true, 0), (true, 1), (false, 1), (false, 0)], [(true, 0), (true, 1), (true, 2), (false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1)], [(false, 0), (false, 1), (true, 1)], [(false, 0), (false, 1), (false, 2), (true, 2), (true, 1)]] <| .stop [(1, [[1, 0, 0], [1, 0, 0]], [19, 59]), (1, [[0, 1, 0], [0, 1, 0]], [0, 39]), (1, [[1, 0, 0], [1, 0, 0]], [0, 39]), (1, [[1, 0, 0], [1, 0, 0]], [39, 0])] [0, 1, 0, 0, 2, 3, 0, 0, 3, 2, 3, 0, 0, 0, 0, 0]),
  ((false, 1), (true, 2), [1210220, 2101220, 121220, 1012220, 2100111, 120111, 1011111, 1210202, 2101202, 121202, 1012202, 1210022, 2101022, 121022, 1012022, 1010222],
    .ask [0, 1, 0, 0, -1] [0, 0, 0, 0, -1] (-2) (.go [[(false, 1), (false, 0)]] <| .ask [1, 0, 0, 0, -1] [0, 0, 0, 0, -1] 0 (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .ask [1, 0, 0, 0, 1] [0, 0, 0, 0, 1] 28 (.go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2)], [(true, 1), (false, 1), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(1, [[1, 0]], [15, 25, 0]), (1, [[0, 1]], [18, 2, 0]), (1, [[0, 1]], [0, 29, 0]), (1, [[1, 0]], [16, 0, 0]), (1, [[1, 0]], [0, 28, 1]), (1, [[1, 0]], [0, 0, 19])] [0, 1, 2, 0, 3, 4, 0, 5, 1, 2, 1, 5, 1, 2, 1, 5]) <| .go [[(true, 1), (true, 2)]] <| .go [[(true, 2), (false, 2)]] <| .go [[(false, 2), (true, 2)]] <| .stop [(1, [], [0, 19, 0]), (1, [], [0, 0, 0]), (1, [], [10, 30, 0]), (1, [], [0, 20, 0]), (1, [], [29, 10, 0])] [0, 1, 2, 3, 1, 4, 4, 0, 1, 2, 0, 0, 1, 2, 0, 4]) <| .go [[(false, 0), (false, 1), (false, 2)]] <| .ask [0, 0, 0, 1] [] 19 (.ask [1] [] 10 (.go [[(false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .stop [(1, [[0, 0, 1], [0, 1]], [21, 0, 1, 0]), (1, [[0, 0, 1], [0, 1]], [52, 0, 32, 0]), (1, [[0, 1, 0], [0, 1]], [37, 0, 17, 0]), (1, [[0, 0, 1], [0, 1]], [34, 0, 53, 21]), (1, [[0, 0, 1], [0, 1]], [0, 0, 2, 21]), (1, [[0, 1, 0], [0, 1]], [19, 0, 38, 21]), (1, [[0, 0, 1], [0, 1]], [3, 0, 61, 60]), (1, [[1, 0, 0], [0, 1]], [0, 0, 19, 2])] [0, 1, 0, 2, 3, 4, 5, 6, 3, 4, 6, 0, 1, 0, 2, 7]) <| .go [[(false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1), (true, 2)], [(true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 0), (true, 1), (false, 1), (false, 2), (true, 2)], [(true, 0), (true, 1), (true, 2)]] <| .stop [(1, [[0, 0, 0, 1], [1, 0]], [0, 20, 1, 0]), (1, [[0, 0, 0, 1], [1, 0]], [0, 0, 32, 0]), (1, [[0, 0, 1, 0], [1, 0]], [0, 0, 17, 0]), (1, [[0, 0, 0, 1], [1, 0]], [6, 20, 33, 1]), (1, [[0, 0, 0, 1], [1, 0]], [39, 20, 0, 19]), (1, [[0, 0, 0, 1], [1, 0]], [37, 20, 41, 40]), (1, [[0, 1, 0, 0], [1, 0]], [41, 20, 17, 0])] [0, 1, 0, 2, 3, 4, 2, 5, 1, 4, 2, 5, 1, 4, 2, 6]) <| .go [[(false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .stop [(1, [[0, 0, 1], [0, 1]], [0, 1, 0]), (1, [[0, 0, 1], [0, 1]], [39, 32, 0]), (1, [[0, 0, 1], [0, 1]], [78, 1, 0]), (2, [[0, 0, 2], [0, 2]], [0, 105, 42]), (1, [[0, 0, 1], [0, 1]], [0, 2, 21]), (1, [[0, 0, 1], [0, 1]], [39, 22, 21]), (1, [[1, 0, 0], [0, 1]], [0, 19, 2])] [0, 1, 0, 2, 3, 4, 5, 3, 1, 1, 2, 0, 1, 0, 0, 6]) <| .go [[(false, 1), (false, 2)]] <| .go [[(false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0), (false, 1), (false, 2), (true, 2)], [(true, 1), (false, 1), (false, 2), (true, 2)], [(true, 1), (true, 2)]] <| .stop [(1, [[0, 0, 1], [0, 1]], [1]), (1, [[0, 0, 1], [0, 1]], [32]), (1, [[0, 1, 0], [0, 1]], [17]), (1, [[1, 0, 0], [0, 1]], [17])] [0, 1, 0, 2, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0, 3]),
  ((false, 2), (false, 0), [2210210, 1101210, 2012210, 212210, 1120101, 2011101, 211101, 1102101, 1100121, 2210012, 1101012, 2012012, 212012, 2010212, 210212],
    .ask [0, 0, 0, 0, 1] [0, -1] 7 (.go [[(false, 2), (false, 1)]] <| .go [[(false, 1), (false, 2), (true, 2)]] <| .ask [0, 1, 0, 0, 0, -1] [0, 1] (-20) (.go [[(true, 2), (false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0), (false, 0)], [(true, 1), (false, 1), (false, 0)]] <| .stop [(1, [[1, 0]], [78, 21]), (1, [[0, 1]], [39, 60]), (1, [[0, 1]], [1, 21]), (1, [[1, 0]], [21, 21]), (1, [[1, 0]], [39, 60]), (1, [[1, 0]], [0, 21])] [0, 1, 2, 0, 0, 3, 0, 1, 4, 0, 1, 2, 0, 5, 0]) <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)], [(true, 0), (true, 1), (false, 1), (false, 0)], [(true, 0), (true, 1), (true, 2), (false, 2), (false, 1), (false, 0)]] <| .stop [(1, [[1, 0, 0], [1, 0]], [0, 1]), (1, [[0, 1, 0], [1, 0]], [0, 40]), (1, [[0, 1, 0], [0, 1]], [0, 21]), (1, [[1, 0, 0], [1, 0]], [0, 40]), (1, [[1, 0, 0], [1, 0]], [20, 1])] [0, 1, 2, 0, 0, 0, 0, 1, 3, 0, 3, 0, 0, 4, 0]) <| .go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .ask [1, 0, 0, -1] [0, 1] (-4) (.go [[(true, 0), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1), (false, 1)], [(false, 0), (true, 0), (true, 1), (true, 2), (false, 2), (false, 1)], [(false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0)], [(false, 1), (true, 1), (true, 0), (false, 0)]] <| .stop [(1, [[1, 0], [0, 0, 1]], [0, 39]), (1, [[1, 0], [0, 0, 1]], [20, 0]), (1, [[1, 0], [0, 0, 1]], [39, 39]), (1, [[1, 0], [0, 0, 1]], [0, 0])] [0, 1, 0, 0, 0, 2, 0, 1, 3, 0, 1, 0, 0, 0, 0]) <| .go [[(true, 0), (true, 1), (false, 1)], [(true, 0), (true, 1), (true, 2), (false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)], [(false, 1), (true, 1), (true, 0), (false, 0)], [(false, 1), (false, 2), (true, 2), (true, 1), (true, 0), (false, 0)]] <| .stop [(1, [[1, 0, 0], [0, 1]], [0, 19]), (1, [[1, 0, 0], [1, 0]], [0, 0]), (1, [[1, 0, 0], [1, 0]], [0, 39]), (1, [[1, 0, 0], [1, 0]], [20, 0]), (1, [[1, 0, 0], [1, 0]], [39, 39])] [0, 1, 1, 0, 0, 2, 0, 1, 3, 0, 1, 2, 0, 4, 0]),
  ((false, 2), (true, 0), [1120120, 2011120, 211120, 1102120, 2210011, 1101011, 2012011, 212011, 2010211, 210211, 1120102, 2011102, 211102, 1102102, 1100122],
    .ask [0, 0, 0, 0, 1, 0, -1] [0, 0, 0, 0, 1] 1 (.ask [0, 0, 0, 0, 0, 0, 1] [] 7 (.go [[(false, 2), (true, 2)]] <| .go [[(true, 2), (false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .ask [1, -1, 0, 0, 0, -1] [] (-4) (.go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .stop [(1, [[0, 1]], [20, 1, 0]), (1, [[0, 1]], [0, 0, 0]), (5, [[5, 0]], [0, 84, 79]), (1, [[0, 1]], [0, 17, 16])] [0, 1, 0, 0, 0, 2, 1, 0, 1, 0, 1, 1, 1, 1, 3]) <| .go [[(false, 0), (false, 1), (true, 1)], [(false, 0), (false, 1), (false, 2), (true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .stop [(1, [[1, 0, 0], [0, 1]], [0, 21, 0]), (1, [[1, 0, 0], [1, 0]], [0, 0, 0]), (1, [[0, 1, 0], [1, 0]], [20, 17, 16]), (1, [[1, 0, 0], [0, 1]], [39, 0, 1]), (1, [[1, 0, 0], [0, 1]], [39, 61, 1]), (1, [[1, 0, 0], [0, 1]], [78, 53, 32])] [0, 1, 0, 1, 0, 2, 1, 0, 3, 4, 3, 1, 3, 2, 5]) <| .go [[(false, 2), (false, 1)]] <| .ask [0, 1] [0, 1, -1] 7 (.go [[(false, 1), (false, 0)]] <| .go [[(false, 0), (false, 1), (false, 2), (true, 2)]] <| .ask [0, 0, 0, 0, 0, 1, -1] [0, 0, -1] 12 (.go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .stop [(1, [[1, 0, 0], [1, 0]], [0, 0, 19, 0]), (1, [[1, 0, 0], [1, 0]], [19, 0, 36, 2]), (1, [[1, 0, 0], [1, 0]], [0, 0, 0, 32]), (1, [[1, 0, 0], [1, 0]], [0, 32, 19, 0])] [0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 3, 1, 0, 2, 2]) <| .go [[(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (false, 0), (false, 1), (false, 2), (true, 2), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .stop [(1, [[0, 0, 1]], [39, 0, 38, 0]), (1, [[0, 0, 1]], [0, 0, 21, 17]), (1, [[0, 0, 1]], [78, 0, 21, 17]), (1, [[0, 0, 1]], [39, 0, 0, 47]), (1, [[0, 0, 1]], [48, 17, 0, 47]), (1, [[0, 0, 1]], [0, 17, 21, 17]), (1, [[0, 0, 1]], [0, 47, 21, 17])] [0, 1, 2, 3, 2, 4, 5, 2, 5, 2, 0, 6, 2, 3, 3]) <| .go [[(false, 1), (false, 2), (true, 2)]] <| .ask [0, 1, 0, 0, 0, 0, 1] [0, 0, 1] 15 (.go [[(true, 2), (false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (false, 0), (false, 1), (false, 2), (true, 2), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .stop [(1, [[0, 0, 1]], [1, 29, 0, 0]), (1, [[0, 0, 1]], [0, 29, 21, 17]), (1, [[0, 0, 1]], [57, 57, 0, 17]), (1, [[0, 0, 1]], [48, 53, 0, 47]), (1, [[0, 0, 1]], [65, 85, 17, 47]), (1, [[0, 0, 1]], [20, 0, 19, 0])] [0, 1, 2, 3, 1, 4, 1, 2, 1, 2, 5, 1, 2, 3, 3]) <| .go [[(true, 2), (true, 1)], [(true, 2), (false, 2), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)], [(true, 0), (true, 1), (false, 1), (false, 0)], [(true, 0), (true, 1), (true, 2), (false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .stop [(1, [[1, 0, 0], [1, 0]], [19, 30, 0, 0]), (1, [[0, 1, 0], [0, 1]], [21, 21, 0, 17]), (1, [[0, 1, 0], [1, 0]], [0, 26, 0, 32]), (1, [[1, 0, 0], [1, 0]], [0, 39, 0, 32]), (1, [[1, 0, 0], [1, 0]], [39, 0, 18, 1]), (1, [[1, 0, 0], [1, 0]], [0, 0, 19, 0])] [0, 1, 0, 2, 0, 3, 0, 0, 4, 0, 5, 5, 5, 2, 3]) <| .go [[(false, 2), (true, 2)]] <| .ask [0, 0, 0, 0, 1, -1] [] 0 (.go [[(true, 2), (false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .ask [0, 1, 0, 1] [0, 0, -1] 14 (.go [[(false, 0), (false, 1), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (false, 1), (false, 0), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .stop [(1, [[1, 0, 0]], [19, 0, 28]), (1, [[1, 0, 0]], [0, 0, 9]), (1, [[1, 0, 0]], [0, 21, 1]), (1, [[1, 0, 0]], [20, 0, 9]), (1, [[1, 0, 0]], [20, 21, 1])] [0, 1, 0, 2, 1, 2, 1, 0, 3, 3, 0, 1, 0, 2, 4]) <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (false, 0), (false, 1), (false, 2), (true, 2), (true, 1)], [(true, 0), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .stop [(1, [[0, 0, 1]], [0, 0, 29]), (1, [[0, 0, 1]], [39, 0, 10]), (1, [[0, 0, 1]], [58, 21, 1]), (1, [[0, 0, 1]], [0, 0, 9]), (1, [[0, 0, 1]], [19, 21, 1])] [0, 1, 1, 2, 3, 4, 1, 0, 3, 0, 0, 1, 0, 2, 4]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1), (false, 1)], [(false, 0), (true, 0), (true, 1), (true, 2), (false, 2), (false, 1)], [(false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0)], [(false, 1), (true, 1), (true, 0)]] <| .stop [(1, [[1, 0], [0, 0, 1]], [78, 0]), (1, [[0, 1], [0, 0, 1]], [39, 0]), (1, [[0, 1], [0, 0, 1]], [0, 0]), (1, [[1, 0], [0, 0, 1]], [39, 0]), (1, [[1, 0], [0, 0, 1]], [0, 0])] [0, 1, 1, 2, 3, 4, 1, 1, 3, 3, 0, 1, 1, 2, 4]),
  ((false, 2), (true, 1), [1120220, 2011220, 211220, 1102220, 2010111, 210111, 1101111, 1120202, 2011202, 211202, 1102202, 1120022, 2011022, 211022, 1102022, 1100222],
    .ask [0, 0, 0, 0, 1, 0, -1] [0, 0, 0, 0, 1] 3 (.go [[(false, 2), (false, 1)]] <| .ask [0, 1, 0, 0, 0, 0, -1] [0, 1] (-2) (.go [[(false, 1), (false, 0)]] <| .go [[(false, 0), (false, 1), (false, 2), (true, 2)]] <| .ask [1, 0, 0, 0, 0, -1, 1] [] 3 (.ask [0, 0, 0, 0, 0, 0, 1] [] 11 (.go [[(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [], [0, 20, 0, 0]), (1, [], [0, 0, 0, 17]), (1, [], [0, 57, 0, 17]), (1, [], [9, 39, 0, 47]), (1, [], [0, 0, 17, 17]), (1, [], [0, 73, 17, 17]), (1, [], [26, 39, 17, 47]), (1, [], [9, 39, 47, 0]), (1, [], [26, 0, 47, 17]), (1, [], [57, 39, 47, 47])] [0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 9, 0, 1, 2, 3, 3]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [[1, 0]], [38, 19, 0, 0]), (1, [[1, 0]], [57, 0, 0, 1]), (1, [[1, 0]], [6, 19, 0, 32])] [0, 1, 0, 2, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2]) <| .ask [1, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 1] 14 (.go [[(true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .stop [(1, [[0, 1]], [20, 0, 0, 0]), (1, [[0, 1]], [20, 0, 0, 12]), (1, [[0, 1]], [40, 0, 0, 39]), (1, [[0, 1]], [0, 5, 17, 17]), (1, [[0, 1]], [60, 0, 17, 4]), (1, [[0, 1]], [54, 0, 17, 36]), (1, [[0, 1]], [48, 0, 47, 0]), (1, [[0, 1]], [87, 0, 47, 0]), (1, [[0, 1]], [79, 0, 47, 31])] [0, 1, 1, 2, 3, 4, 5, 6, 6, 7, 8, 0, 1, 1, 2, 2]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)], [(true, 1), (true, 2), (false, 2), (false, 1), (false, 0), (true, 0)]] <| .go [[(true, 0), (true, 1)]] <| .stop [(1, [[1, 0]], [0, 0, 0, 0]), (1, [[1, 0]], [0, 20, 0, 1]), (1, [[1, 0]], [0, 0, 0, 32]), (1, [[1, 0]], [0, 0, 32, 0]), (1, [[1, 0]], [19, 0, 0, 0])] [0, 1, 0, 2, 1, 0, 2, 3, 1, 0, 2, 4, 1, 0, 2, 2]) <| .go [[(false, 1), (false, 2), (true, 2)]] <| .ask [0, 0, 0, 0, 0, 0, 1] [] 10 (.go [[(true, 2), (false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (true, 1)]] <| .stop [(1, [[0, 1]], [0, 29, 0]), (1, [[0, 1]], [0, 29, 17]), (1, [[0, 1]], [19, 29, 47]), (1, [[0, 1]], [0, 9, 17]), (1, [[0, 1]], [38, 19, 17]), (1, [[0, 1]], [1, 0, 0]), (1, [[0, 1]], [48, 0, 47])] [0, 1, 1, 2, 3, 4, 2, 5, 3, 4, 6, 0, 1, 0, 2, 2]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)], [(true, 0), (true, 1), (false, 1), (false, 0)], [(true, 0), (true, 1), (true, 2), (false, 2), (false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1)], [(false, 0), (false, 1), (true, 1)], [(false, 0), (false, 1), (false, 2), (true, 2), (true, 1)]] <| .stop [(1, [[1, 0, 0], [1, 0, 0]], [97, 78, 0]), (1, [[0, 1, 0], [0, 1, 0]], [96, 39, 1]), (1, [[0, 1, 0], [0, 1, 0]], [25, 38, 32]), (1, [[1, 0, 0], [1, 0, 0]], [96, 39, 1]), (1, [[1, 0, 0], [1, 0, 0]], [18, 39, 1]), (1, [[1, 0, 0], [1, 0, 0]], [25, 38, 32]), (1, [[1, 0, 0], [1, 0, 0]], [19, 0, 0])] [0, 1, 0, 2, 3, 4, 5, 6, 3, 4, 5, 0, 3, 0, 2, 5]) <| .go [[(false, 2), (true, 2)]] <| .ask [0, 0, 0, 0, 1, -1, 1] [] 7 (.go [[(true, 2), (false, 2), (false, 1)]] <| .go [[(false, 1), (false, 0)]] <| .go [[(false, 0), (true, 0)]] <| .go [[(true, 0), (false, 0), (false, 1), (true, 1)], [(true, 0), (false, 0), (false, 1), (false, 2), (true, 2), (true, 1)], [(true, 0), (true, 1)]] <| .stop [(1, [[0, 0, 1]], [0, 29]), (1, [[0, 0, 1]], [0, 9]), (1, [[0, 0, 1]], [20, 0])] [0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2]) <| .go [[(true, 2), (true, 1)]] <| .go [[(true, 1), (true, 0)]] <| .go [[(true, 0), (false, 0)]] <| .go [[(false, 0), (true, 0), (true, 1), (false, 1)], [(false, 0), (true, 0), (true, 1), (true, 2), (false, 2), (false, 1)], [(false, 0), (false, 1)]] <| .go [[(false, 1), (false, 0), (true, 0), (true, 1)], [(false, 1), (true, 1)], [(false, 1), (false, 2), (true, 2), (true, 1)]] <| .stop [(1, [[1, 0, 0], [0, 0, 1]], [39, 20]), (1, [[0, 1, 0], [0, 0, 1]], [39, 0]), (1, [[0, 1, 0], [0, 0, 1]], [0, 0]), (1, [[1, 0, 0], [0, 0, 1]], [38, 0]), (1, [[1, 0, 0], [0, 0, 1]], [0, 0])] [0, 1, 1, 2, 3, 3, 2, 0, 1, 1, 2, 0, 1, 1, 2, 4])]

/-- Cuts of the ladder with one gap: a set of nodes and the links that leave it. -/
def fanAboveHumpShortAllCuts : List (List FanAboveHumpLongNode × List ℕ) := [([(false, 0)], [0, 1]), ([(true, 0)], [0, 2]), ([(false, 1)], [1, 3]), ([(true, 1)], [2, 3]), ([(false, 0), (true, 0)], [1, 2]), ([(false, 0), (false, 1)], [0, 3])]

/-- The sizes for `n = 1`: both side links may be shorter. -/
def fanAboveHumpShortAllBoxOne : List (Bool × ℤ) := [(false, 1), (true, 1), (true, 1), (false, 1)]

/-- The sizes for `n = 2`: `k₁`, `k₂` tell whether the side links of gap `1` may be shorter; those of gap `0` may. -/
def fanAboveHumpShortAllBoxTwo (k₁ k₂ : Bool) : List (Bool × ℤ) := [(false, 1), (true, 1), (true, 1), (false, 2), (k₁, 2), (k₂, 2), (false, 1)]

/-- The cuts are cuts. -/
theorem fanAboveHumpShortAll_cuts : fanAboveHumpShortAllCuts.all (fanAboveHumpLongCut 1) = true := by decide +kernel
/-- The rules for `n = 1` pass the checks. -/
theorem fanAboveHumpShortAll_one_ok : fanAboveHumpShortAllOne.all (fanAboveHumpShortAllRowOk 1 39 20 fanAboveHumpShortAllBoxOne fanAboveHumpShortAllCuts) = true := by decide +kernel
/-- The rules for `n = 2`, all side links of any size, pass the checks. -/
theorem fanAboveHumpShortAll_near_ok : fanAboveHumpShortAllNear.all (fanAboveHumpShortAllRowOk 2 39 20 (fanAboveHumpShortAllBoxTwo true true) fanAboveHumpLongCutsTwo) = true := by decide +kernel
/-- The rules for `n = 2`, the link of gap `1` on the side `false` full, pass the checks. -/
theorem fanAboveHumpShortAll_fullF_ok : fanAboveHumpShortAllFullF.all (fanAboveHumpShortAllRowOk 2 39 20 (fanAboveHumpShortAllBoxTwo false true) fanAboveHumpLongCutsTwo) = true := by decide +kernel
/-- The rules for `n = 2`, the link of gap `1` on the side `true` full, pass the checks. -/
theorem fanAboveHumpShortAll_fullT_ok : fanAboveHumpShortAllFullT.all (fanAboveHumpShortAllRowOk 2 39 20 (fanAboveHumpShortAllBoxTwo true false) fanAboveHumpLongCutsTwo) = true := by decide +kernel

/-- `s = (b, x)` and `t = (b', y)` are neighbours, but not the two nodes of column `1`. -/
def FanAboveHumpShortAllNext (b b' : Bool) (x y : ℕ) : Prop := (b = b' ∧ (x + 1 = y ∨ y + 1 = x)) ∨ (b ≠ b' ∧ x = y ∧ x ≠ 1)

/-- All pairs are in the table for `n = 1`. -/
theorem fanAboveHumpShortAll_one_any : ∀ (a : Bool) (x y : Fin 2), (false, x.1) ≠ (a, y.1) → fanAboveHumpShortAllHas fanAboveHumpShortAllOne a x y = true := by decide +kernel
/-- For `n = 2` each pair is in the first table, or in both others and not a pair of `FanAboveHumpShortAllNext`. -/
theorem fanAboveHumpShortAll_two_any : ∀ (a : Bool) (x y : Fin 3), (false, x.1) ≠ (a, y.1) → fanAboveHumpShortAllHas fanAboveHumpShortAllNear a x y = true ∨
    (fanAboveHumpShortAllHas fanAboveHumpShortAllFullF a x y = true ∧ fanAboveHumpShortAllHas fanAboveHumpShortAllFullT a x y = true ∧ ¬ ((false = a ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)) ∨ (false ≠ a ∧ x.1 = y.1 ∧ x.1 ≠ 1))) := by decide +kernel

/-! ## The ratios -/

section Ratios

/-- **From a table to instances**: rungs `2 ^ min(i, n - i)`, side links with any lower ends `e` up to their sizes, `1 ≤ θ ≤ 15/4`, a pair in the table. -/
theorem fanAboveHumpShortAll_ratio {n bn bd : ℕ} (bn0 : 0 < bn) (bd0 : 0 < bd) {box : List (Bool × ℤ)} {rows : List FanAboveHumpShortAllRow} {cuts : List (List FanAboveHumpLongNode × List ℕ)} (hq : cuts.all (fanAboveHumpLongCut n) = true) (ok : rows.all (fanAboveHumpShortAllRowOk n bn bd box cuts) = true) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ}
    (he : ∀ a j, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) (hr : fanAboveHumpShortAllHas rows (b' ^^ b) x y = true)
    (hb : ∀ W L : ℕ → ℝ, (∀ i, L i ≤ W i ∧ 4 * W i ≤ 15 * L i ∧ 0 ≤ L i ∨ 3 * n < i) → (∀ i ≤ n, L (3 * i) = 4 * 2 ^ min i (n - i)) → (∀ a, ∀ j < n, L (3 * j + if a then 2 else 1) = 4 * e (a ^^ b) j) → FanAboveHumpShortAllBox W L 0 box) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (bn / bd)) J ∧ ratio (fanAboveLastRule (bn / bd)) J ≤ bn / bd := by
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := n) (r := fun i => 2 ^ min i (n - i)) (α := e false) (β := e true) (fun i => by positivity) (fun j => (he false j).1) (fun j => (he true j).1) h1 hx hy hne
  have side : ∀ a, ∀ j < n, rungsSide c I.lo a j = e a j := fun a j hj => by
    cases a
    exacts [e3 j hj, e2 j hj]
  refine ⟨I, c, H, hv, hhi, e1, side, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have H' := fanAboveHumpLong_flip H b
  have hbox : ∀ w : Sym2 (Fin I'.n) → ℝ, (∀ E ∈ I'.G.edgeSet, I'.lo E ≤ w E ∧ w E ≤ I'.hi E) → FanAboveHumpShortAllBox (fanAboveHumpLongWeight (fun a j => c (a ^^ b) j) w) (fanAboveHumpLongWeight (fun a j => c (a ^^ b) j) I'.lo) 0 box := fun w hw => by
    refine hb _ _ (fun i => ?_) (fun i hi => ?_) fun a j hj => ?_
    · by_cases hi : 3 * n < i
      · exact Or.inr hi
      refine Or.inl ?_
      have key : ∀ E ∈ I'.G.edgeSet, 4 * I'.lo E ≤ 4 * w E ∧ 4 * (4 * w E) ≤ 15 * (4 * I'.lo E) ∧ 0 ≤ 4 * I'.lo E := fun E hE => by
        have a := hw E hE
        have p := I'.lo_pos E hE
        rw [hhi] at a
        exact ⟨by linarith [a.1], by nlinarith [a.2, mul_le_mul_of_nonneg_right h2 p.le], by linarith⟩
      unfold fanAboveHumpLongWeight
      split_ifs with k
      · exact key _ (H'.rung false (by omega)).1
      · exact key _ (H'.side _ (by omega)).1
    · rw [fanAboveHumpLong_rung]
      have f : rungsRung (fun a j => c (a ^^ b) j) I'.lo i = rungsRung c I'.lo i := by
        cases b
        · rfl
        · exact congrArg I'.lo Sym2.eq_swap
      rw [f, e1 i hi]
    · rw [fanAboveHumpLong_side, ← side _ j hj]; rfl
  obtain ⟨W, hW⟩ := fanAboveHumpShortAll_table (b := b) (b' := b') (Ok := fun w => ∀ E ∈ I'.G.edgeSet, I'.lo E ≤ w E ∧ w E ≤ I'.hi E) H bn0 bd0 hq ok hx hy hr _ hbox fun w hw u v huv => (I'.lo_pos _ huv.1).le.trans (hw _ huv.1).1
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (div_pos (Nat.cast_pos.2 bn0) (Nat.cast_pos.2 bd0)) ⟨W, opposite_global le_rfl hW fun w hw => hw⟩

/-- **`n = 1`, both side links of any size, all pairs `s ≠ t`, `1 ≤ ϑ ≤ 15/4`**: rungs `1, 1`, side links with any lower ends `e a 0` in `(0, 1]`; ratio at most `39/20` for all weights. -/
theorem fanAboveHumpShortAll_one {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a j, 0 < e a j ∧ e a j ≤ 2 ^ min j (1 - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 1 c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ 1, rungsRung c I.lo i = 2 ^ min i (1 - i)) ∧ (∀ a, ∀ j < 1, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  have r := fanAboveHumpShortAll_ratio (by norm_num) (by norm_num) fanAboveHumpShortAll_cuts fanAboveHumpShortAll_one_ok h1 h2 he b b' hx hy hne (fanAboveHumpShortAll_one_any _ ⟨x, by omega⟩ ⟨y, by omega⟩ (fanAboveHumpLong_ne hne)) fun W L h hr hs => by
    have k : ∀ i ≤ 3, L i ≤ W i ∧ 4 * W i ≤ 15 * L i ∧ 0 ≤ L i := fun i hi => (h i).resolve_right (by omega)
    have r0 := hr 0 (by omega)
    have r1 := hr 1 (by omega)
    have s0 := hs false 0 (by omega)
    have t0 := hs true 0 (by omega)
    have u0 := (he (false ^^ b) 0).2
    have v0 := (he (true ^^ b) 0).2
    norm_num at r0 r1 s0 t0 u0 v0
    have k0 := k 0 (by omega)
    have k1 := k 1 (by omega)
    have k2 := k 2 (by omega)
    have k3 := k 3 (by omega)
    simp only [fanAboveHumpShortAllBoxOne, FanAboveHumpShortAllBox, Nat.zero_add, Nat.reduceAdd, Int.cast_one, and_true]
    refine ⟨⟨k0.1, k0.2.1, k0.2.2, by linarith, fun _ => by linarith⟩, ⟨k1.1, k1.2.1, k1.2.2, by linarith, fun q => by simp at q⟩, ⟨k2.1, k2.2.1, k2.2.2, by linarith, fun q => by simp at q⟩, ⟨k3.1, k3.2.1, k3.2.2, by linarith, fun _ => by linarith⟩⟩
  exact_mod_cast r

/-- The box for `n = 2`. -/
theorem fanAboveHumpShortAll_box_two {W L : ℕ → ℝ} {l : Bool → ℕ → ℝ} {k₁ k₂ : Bool} (h : ∀ i, L i ≤ W i ∧ 4 * W i ≤ 15 * L i ∧ 0 ≤ L i ∨ 3 * 2 < i) (hr : ∀ i ≤ 2, L (3 * i) = 4 * 2 ^ min i (2 - i)) (hs : ∀ a, ∀ j < 2, L (3 * j + if a then 2 else 1) = 4 * l a j) (hl : ∀ a j, l a j ≤ 2 ^ min j (2 - j))
    (q1 : k₁ = false → l false 1 = 2) (q2 : k₂ = false → l true 1 = 2) : FanAboveHumpShortAllBox W L 0 (fanAboveHumpShortAllBoxTwo k₁ k₂) := by
  have k : ∀ i ≤ 6, L i ≤ W i ∧ 4 * W i ≤ 15 * L i ∧ 0 ≤ L i := fun i hi => (h i).resolve_right (by omega)
  have r0 := hr 0 (by omega)
  have r1 := hr 1 (by omega)
  have r2 := hr 2 (by omega)
  have s0 := hs false 0 (by omega)
  have t0 := hs true 0 (by omega)
  have s1 := hs false 1 (by omega)
  have t1 := hs true 1 (by omega)
  have u0 := hl false 0
  have v0 := hl true 0
  have u1 := hl false 1
  have v1 := hl true 1
  norm_num at r0 r1 r2 s0 t0 s1 t1 u0 v0 u1 v1
  have k0 := k 0 (by omega)
  have k1 := k 1 (by omega)
  have k2 := k 2 (by omega)
  have k3 := k 3 (by omega)
  have k4 := k 4 (by omega)
  have k5 := k 5 (by omega)
  have k6 := k 6 (by omega)
  simp only [fanAboveHumpShortAllBoxTwo, FanAboveHumpShortAllBox, Nat.zero_add, Nat.reduceAdd, Int.cast_one, Int.cast_ofNat, and_true]
  exact ⟨⟨k0.1, k0.2.1, k0.2.2, by linarith, fun _ => by linarith⟩, ⟨k1.1, k1.2.1, k1.2.2, by linarith, fun q => by simp at q⟩, ⟨k2.1, k2.2.1, k2.2.2, by linarith, fun q => by simp at q⟩, ⟨k3.1, k3.2.1, k3.2.2, by linarith, fun _ => by linarith⟩,
    ⟨k4.1, k4.2.1, k4.2.2, by linarith, fun q => by linarith [q1 q]⟩, ⟨k5.1, k5.2.1, k5.2.2, by linarith, fun q => by linarith [q2 q]⟩, ⟨k6.1, k6.2.1, k6.2.2, by linarith, fun _ => by linarith⟩⟩

/-- **What is left for `n = 2`**: both side links of gap `1` are shorter than their size `2`, and `s`, `t` are not a pair of `FanAboveHumpShortAllNext`. -/
def FanAboveHumpShortAllLeft (e : Bool → ℕ → ℝ) (b b' : Bool) (x y : ℕ) : Prop := (∀ a, e a 1 < 2) ∧ ¬ FanAboveHumpShortAllNext b b' x y

/-- **`n = 2`, side links of any size, `1 ≤ ϑ ≤ 15/4`**: rungs `1, 2, 1`, side links with any lower ends up to their sizes `1, 2`, two in the same gap allowed; `s ≠ t`, and not the case `FanAboveHumpShortAllLeft`; ratio at most `39/20` for all weights. -/
theorem fanAboveHumpShortAll_two {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a j, 0 < e a j ∧ e a j ≤ 2 ^ min j (2 - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hne : (b, x) ≠ (b', y)) (left : ¬ FanAboveHumpShortAllLeft e b b' x y) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 2 c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ 2, rungsRung c I.lo i = 2 ^ min i (2 - i)) ∧ (∀ a, ∀ j < 2, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  have hl : ∀ a j, e (a ^^ b) j ≤ 2 ^ min j (2 - j) := fun a j => (he _ j).2
  have r : ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 2 c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ 2, rungsRung c I.lo i = 2 ^ min i (2 - i)) ∧ (∀ a, ∀ j < 2, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule ((39 : ℕ) / (20 : ℕ))) J ∧ ratio (fanAboveLastRule ((39 : ℕ) / (20 : ℕ))) J ≤ (39 : ℕ) / (20 : ℕ) := by
    rcases fanAboveHumpShortAll_two_any (b' ^^ b) ⟨x, by omega⟩ ⟨y, by omega⟩ (fanAboveHumpLong_ne hne) with k | ⟨kF, kT, k⟩
    · exact fanAboveHumpShortAll_ratio (by norm_num) (by norm_num) fanAboveHumpLong_cuts_two fanAboveHumpShortAll_near_ok h1 h2 he b b' hx hy hne k fun W L h hr hs => fanAboveHumpShortAll_box_two (l := fun a j => e (a ^^ b) j) h hr hs hl (fun q => by simp at q) fun q => by simp at q
    · have far : ¬ FanAboveHumpShortAllNext b b' x y := fun q => k (by
        unfold FanAboveHumpShortAllNext at q
        dsimp only
        cases b <;> cases b' <;> simp at q ⊢ <;> omega)
      obtain ⟨a, ha⟩ : ∃ a, e (a ^^ b) 1 = 2 := by
        by_contra no
        push Not at no
        refine left ⟨fun a => lt_of_le_of_ne (by simpa using (he a 1).2) ?_, far⟩
        have := no (a ^^ b)
        rwa [show ((a ^^ b) ^^ b) = a by cases a <;> cases b <;> rfl] at this
      cases a
      · exact fanAboveHumpShortAll_ratio (by norm_num) (by norm_num) fanAboveHumpLong_cuts_two fanAboveHumpShortAll_fullF_ok h1 h2 he b b' hx hy hne kF fun W L h hr hs => fanAboveHumpShortAll_box_two (l := fun a j => e (a ^^ b) j) h hr hs hl (fun _ => ha) fun q => by simp at q
      · exact fanAboveHumpShortAll_ratio (by norm_num) (by norm_num) fanAboveHumpLong_cuts_two fanAboveHumpShortAll_fullT_ok h1 h2 he b b' hx hy hne kT fun W L h hr hs => fanAboveHumpShortAll_box_two (l := fun a j => e (a ^^ b) j) h hr hs hl (fun q => by simp at q) fun _ => ha
  exact_mod_cast r

/-- For `2 < ϑ < 941/251` the bound of `fanAboveHumpShortAll_two` is `min(ϑ, 2) - 1/20`. -/
theorem fanAboveHumpShortAll_two_below {θ : ℝ} (h1 : 2 < θ) (h2 : θ < 941 / 251) {e : Bool → ℕ → ℝ} (he : ∀ a j, 0 < e a j ∧ e a j ≤ 2 ^ min j (2 - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hne : (b, x) ≠ (b', y)) (left : ¬ FanAboveHumpShortAllLeft e b b' x y) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 2 c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ 2, rungsRung c I.lo i = 2 ^ min i (2 - i)) ∧ (∀ a, ∀ j < 2, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ min θ 2 - 1 / 20 := by
  have r := fanAboveHumpShortAll_two (by linarith) (h2.le.trans (by norm_num)) he b b' hx hy hne left
  rwa [min_eq_right h1.le, show (2 : ℝ) - 1 / 20 = 39 / 20 by norm_num]

/-- **`n = 2`, one side link of any size in each gap, all pairs `s ≠ t`**: the instances of `fanAboveHumpLong_two_second` without its exception; ratio at most `39/20`. -/
theorem fanAboveHumpShortAll_two_second {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (h : ℕ → Bool) {l : ℕ → ℝ} (hl : ∀ j, 0 < l j ∧ l j ≤ 2 ^ min j (2 - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 2 c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ 2, rungsRung c I.lo i = 2 ^ min i (2 - i)) ∧ (∀ j < 2, rungsSide c I.lo (h j) j = l j ∧ rungsSide c I.lo (!h j) j = 2 ^ min j (2 - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  obtain ⟨e, he⟩ : ∃ e : Bool → ℕ → ℝ, ∀ a j, e a j = if h j = a then l j else 2 ^ min j (2 - j) := ⟨_, fun _ _ => rfl⟩
  have other : ∀ j, e (!h j) j = 2 ^ min j (2 - j) := fun j => by rw [he, ite_eq_right (by cases h j <;> decide)]
  obtain ⟨I, c, H, hv, hhi, e1, e2, g1, g2, r⟩ := fanAboveHumpShortAll_two h1 h2 (e := e) (fun a j => by
    rw [he]; split_ifs
    exacts [hl j, ⟨by positivity, le_rfl⟩]) b b' hx hy hne fun left => by
      have := left.1 (!h 1)
      rw [other] at this
      norm_num at this
  exact ⟨I, c, H, hv, hhi, e1, fun j hj => ⟨by rw [e2 _ j hj, he, ite_eq_left rfl], by rw [e2 _ j hj, other]⟩, g1, g2, r⟩

end Ratios

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpShortAll
