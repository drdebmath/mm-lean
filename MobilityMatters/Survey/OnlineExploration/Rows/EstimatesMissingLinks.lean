module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesMiddleParts

@[expose] public section

/-!
# Online exploration, variant `estimates`: ratio `2 - 1/10000` at `ϑ = 2` on nested rows whose cuts have missing links

Hub task #7559 (continues #7556, `EstimatesMiddleParts`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that more families of graphs cannot prove it at `ϑ = 2`.

## Results

1. **Cuts with missing links** (`missRule_nested`, `missingLinks_levels`).  A cut between two parts `{p, q}` and `{p', q'}` may have (`MissKind`, `MissCut`)
   * `full`: all four links;  `pair`: two links without a common port;
   * `into`: two links into one port of the next part;  `out`: two links out of one port;  `one`: a single link;
   * `three`: exactly three links (added by hub task #7568; see `EstimatesThreeLinks` for the results).

   These are all 15 nonempty sets of links.  The rows may have any length and any depth, the parts any weight, and each cut its own kind and its own `ω`.  The links
   that are there have lower ends from `ω` on and upper ends up to `103/50 ω`.  `EstimatesGrowth.growthRule` has ratio at most `2 - 1/10000` for **all** true weights.
   Two conditions (`MissLayout.next`, `prev`, `cap`): a one-sided cut (`into`, `out`, `one`) or a cut with three links stands between cuts with all links that do not weigh more than it does; and a cut starts at `9/5` of the numbers `ω` of
   the outermost cuts of the parts beside it, or above.  `pair` cuts may follow each other without limit.
2. **Every kind of cut occurs at every depth** (`missLevels_exist`), so the theorem is not empty.
3. **No family of trees of such blocks proves row E2 at `ϑ = 2`** (`missingLinks_no_family`).  `MissTree` contains all instances of `EstimatesMiddleParts.middleParts_no_family`, and a part of a row may be any
   `EstimatesMiddleParts.MiddlePart`, whose cuts have the factor `26/25`.

## Why it works

As in `EstimatesMiddleParts` every part has one number `L ≥ 0`: a round trip costs at most `2 Z - A / 5000 + L`, a walk from port to port at most `2 Z - A / 5000 - 2/3 L`.  A row has
`L' = max 0 (24/25 ∑ ω - 2/3 ∑ L)` (`missLoop`).
* *Forward* (`MissRow.fwd`, `fwd_door`, `exit`).  If a part can be left at one port only (the door), a robot that arrives there pays `L`, and a robot that arrives at the other port gains `2/3 L`.  So the cut before that
  part is chosen for both parts together: round trip or walk before the cut, then into the door or into the other port.  One of the four ways is good enough (`miss_step_door`).
* *There and back* (`MissRow.turn`).  The potential is the **mean** of the ways home from the two ports, not `3/5` and `2/5` as before: over a `pair` cut the two ways home change places at every cut, and only equal
  shares survive this.  A cut with all links, or a pair, loses at most `4799/5000 ω`.
* *One-sided cuts there and back.*  The cut beside a one-sided cut can lose `53/50 ω`, more than `24/25 ω`: the robot must use a cheap link on one way and a dear one on the other.  The one-sided cut itself loses little (its
  links are used twice, or are known in advance), so it pays `11/100 ω` for each such neighbour (`MissOnce`, `MissDoor`).  This is where the two conditions on one-sided cuts are used.
* *Offline* (`MissLayout.off`).  Every missing link is added with the weight `2 ω`.  A tour does not use it, and the least link of the cut, capped at `2 ω`, stays the same; so `MixedLayout.off` applies.

* *Three links there and back* (`MissRow.two_three`).  Such a cut can lose `ω` when one way home is much dearer than the other.  A cut with all links behind it needs only one way home, for `11/100 ω` more
  (`MissOnce`), and this brings the loss of the cut with three links down to `4799/5000 ω`.

## First step: the smallest games, by program

One level with `k` components `p - m - q` (inner links in `[W/2, W]`), all cut links `[1, 2]`, for sets of present links in the cuts.  Every true weight is the lower or the upper end of its interval, so the numbers are
lower bounds for the values of the games; bisection in `9` steps.  This is a computation, not a Lean proof, and no theorem uses it.

| components, `W` | all links | largest value with a missing link | where |
|---|---|---|---|
| 2, `W = 0.5` | 1.400 | 1.223 | several, e.g. one link missing at an end |
| 2, `W = 1` | 1.400 | 1.334 | a pair in the middle cut |
| 2, `W = 2` | 1.287 | 1.287 | a pair in the middle cut |
| 3, `W = 1` | 1.428 (#7556) | 1.334 | pairs in both middle cuts |

For two components these are all patterns (the first cut up to exchange of the ports).  For three components and `W = 1` they are all 135 patterns with at most 14 links, of 165 up to symmetry, and 4 of those with 15
or 16 links.  **No computed pattern had a larger value than the game with all links**, so no pattern was taken to a second level.  Three-part patterns with one three-link cut were not run: the `three` kind was added later (hub task #7568).

## Status

| source | Lean | status |
|---|---|---|
| (none) one cut, forward | `miss_step`, `miss_step_door` | PROVED (hypotheses: the intervals, the thresholds, a cut counts its least link or at least `9/5 ω`) |
| (none) one cut, there and back | `miss_skip`, `miss_visit`, `miss_pair_skip`, `miss_once_skip` | PROVED (the same kind of hypotheses) |
| (none) a row with missing links, online | `MissRow.onward`, `MissRow.turn`, `MissRow.join` | PROVED (hypothesis: `MissRow`, that is kinds, intervals, neighbours of one-sided cuts, and plans for the parts) |
| (none) the same, offline | `MissLayout.off` | PROVED (hypotheses: `MissLayout`, and the same bound for the parts) |
| (none) both halves for nested rows | `MissPart.main`, `MissChain.plan` | PROVED (hypothesis: `MissPart`; for the plan also lower ends `≥ 0`) |
| (none) item (1): ratio at most `2 - 1/10000` on nested rows with missing links | `missRule_nested` | PROVED (hypothesis: `MissNested`) |
| (none) the same on trees of blocks | `missRule_tree` | PROVED (hypotheses: a layout `BranchTree` whose blocks are `MissBlock`) |
| (none) the same for levels of every depth; the instances exist, with `ϑ = 2` and at least `n + 2` nodes | `missingLinks_levels` | PROVED (hypotheses: `m ≥ 1`, `o 0 ≥ 9/5`, `o (n + 1) ≥ 9/5 o n`, `MissLevels`) |
| (none) every kind of cut occurs at every depth | `missLevels_exist` | PROVED (hypotheses: `m ≥ 2` and the same on `o`) |
| (none) item (3): no family of these instances proves row E2 at `ϑ = 2` | `missingLinks_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) a cut with three links between cuts with all links, there and back | `miss_three_poor`, `miss_three_skip`, `miss_three_rich`, `MissRow.two_three` | PROVED (hypotheses: `MissRow`, the next cut has all links and does not weigh more) |
| (none) item (1) for one-sided cuts beside cuts that miss links or weigh more (for three-link cuts see `EstimatesThreeRow`) | none | NOT STATED |
| (none) item (2): a factor above `26/25` with parts of middle weight | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* (#7573) Rows with cuts of four links, a `pair` or three links in **any** order: see `EstimatesThreeRow`.  It uses `miss_spec`, `MissFrame.off`, `miss_cut_copy`, `miss_box_cut_of` and `miss_known_of`, which ask nothing of
  neighbouring cuts.
* **Cuts with exactly three links next to each other**, next to a `pair`, or next to a heavier cut: not in this file, but in `EstimatesThreeRow`, as long as every row keeps a gain (open: long rows at the critical growth).  Next to a one-sided cut: open.
* **One-sided cuts next to each other, next to a `pair`, or next to a heavier cut.**  Then the robot may have to go through one part twice, or many cuts lose `ω`; the tour must do the same, but the offline bound here (a
  tree of first visits) does not see it.  A bound that counts a closed tour through a part is what is missing, as for item (2).
* A part that hangs at one port only (one-sided cuts at the same port on both sides): that port is a cut node, and the part is a block of its own with a closed tour.
* Item (2), the factor `3/2` for parts of middle weight: not attempted.  The factor here is `103/100` for rows with missing links.
* Cuts that start below `9/5` of the numbers `ω` beside them.  `s` or `t` inside a part.  `ϑ > 2`.  For `ϑ < 2 - 1/10000` the bound says nothing new.  Other graphs.  Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesMissingLinks

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.EstimatesGames
open MobilityMatters.Survey.OnlineExploration.EstimatesNested
open MobilityMatters.Survey.OnlineExploration.EstimatesGrowth
open MobilityMatters.Survey.OnlineExploration.EstimatesFirstLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesMixedCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesMiddleParts

/-! ## One cut: the inequalities -/

/-- **One cut forward, after a walk** through the part before it.  `x` is the least link seen at the port of entry; the round trip was too dear; `f` is the least link at the other port. -/
theorem miss_step {o L x f y θ : ℝ} (h0 : 0 < o) (hL : 0 ≤ L) (hθ : θ = 0 ∨ θ = 1) (hx : 2 * o - o / 5000 - θ * (16 / 25 * o - 4 / 9 * L) < L + x) (f1 : f ≤ 103 / 50 * o)
    (y0 : o ≤ y) (hy : 9 / 5 * o ≤ y ∨ x ≤ y ∨ f ≤ y) : f - 2 / 3 * L ≤ 2 * y - o / 5000 - θ * (16 / 25 * o - 4 / 9 * L) := by
  rcases hθ with rfl | rfl
  · rcases le_total L (36 / 25 * o) with h | h <;> rcases hy with h' | h' | h' <;> linarith
  · rcases hy with h' | h' | h' <;> linarith

/-- **One cut forward into a part that can be left at one port only**, after a walk through the part before the cut.  `P`, `R` are the excesses of the two parts, `x`, `x'` the links from the port of entry to the
door and to the other port, `f`, `f'` those from the port where the robot stands. -/
theorem miss_step_door {o P R x x' f f' y θ : ℝ} (h0 : 0 < o) (hP : 0 ≤ P) (hR : 0 ≤ R) (hθ : θ = 0 ∨ θ = 1)
    (h1 : 2 * o - o / 5000 - θ * (16 / 25 * o - 4 / 9 * (P + R)) < P + x + R) (h2 : 2 * o - o / 5000 - θ * (16 / 25 * o - 4 / 9 * (P + R)) < P + x' - 2 / 3 * R)
    (f0 : o ≤ f) (f1 : f ≤ 103 / 50 * o) (f1' : f' ≤ 103 / 50 * o) (y0 : o ≤ y)
    (hy : 9 / 5 * o ≤ y ∨ y = x ∨ y = x' ∨ y = f' ∨ (y = f ∧ 2 * min f (9 / 5 * o) - o / 5000 - θ * (16 / 25 * o - 4 / 9 * (P + R)) < f + R - 2 / 3 * P)) :
    f' - 2 / 3 * (P + R) ≤ 2 * y - o / 5000 - θ * (16 / 25 * o - 4 / 9 * (P + R)) := by
  rcases hθ with rfl | rfl
  · rcases le_total (P + R) (36 / 25 * o) with h | h <;> rcases hy with h' | h' | h' | h' | ⟨h', h3⟩ <;> try linarith
    all_goals rcases min_choice f (9 / 5 * o) with e | e <;> rw [e] at h3 <;> linarith
  · rcases hy with h' | h' | h' | h' | ⟨h', h3⟩ <;> try linarith
    rcases min_choice f (9 / 5 * o) with e | e <;> rw [e] at h3 <;> linarith

/-- The estimate for the way back from the port `b'` of a cut with all links, when the part before the cut was left out on the way there. -/
noncomputable def missGuess (o A B x x' h : ℝ) : ℝ := max (min (x' + B) (o + A)) (min (x' + B) (103 / 50 * o + A) - 2 * (min (min x h) (9 / 5 * o) - o))

/-- **There and back over a cut with all links, the part before it left out on the way there.** -/
theorem miss_skip {o A B x x' h k y : ℝ} (h0 : 0 < o) (x1 : x ≤ 178 / 125 * o) (x2 : x' ≤ 103 / 50 * o) (a0 : o ≤ h) (k0 : o ≤ k) (k1 : k ≤ 103 / 50 * o)
    (y0 : o ≤ y) (hy : 9 / 5 * o ≤ y ∨ x ≤ y ∨ y = h ∨ y = k) :
    x + (min (x + B) (h + A) + missGuess o A B x x' h) / 2 ≤ (A + B) / 2 + 2 * y + 4799 / 5000 * o ∧
    x + (min (x + B) (h + A) + missGuess o A B x x' h) / 2 + (min (x' + B) (k + A) - missGuess o A B x x' h) ≤ (A + B) / 2 + 2 * y + 4799 / 5000 * o := by
  have e1 := min_le_left (x + B) (h + A)
  have e2 := min_le_right (x + B) (h + A)
  have key : x + (min (x + B) (h + A) + missGuess o A B x x' h) / 2 ≤ (A + B) / 2 + 2 * o + 4799 / 5000 * o := by
    unfold missGuess
    have := min_le_left (x' + B) (o + A)
    have := min_le_right (x' + B) (o + A)
    have := min_le_left (x' + B) (103 / 50 * o + A)
    have := min_le_right (x' + B) (103 / 50 * o + A)
    rcases max_cases (min (x' + B) (o + A)) (min (x' + B) (103 / 50 * o + A) - 2 * (min (min x h) (9 / 5 * o) - o)) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3]
    · linarith
    · rcases min_choice (min x h) (9 / 5 * o) with e | e <;> rw [e]
      · rcases min_choice x h with e | e <;> rw [e] <;> linarith
      · linarith
  refine ⟨by linarith, ?_⟩
  have g1 : min (x' + B) (o + A) ≤ missGuess o A B x x' h := le_max_left _ _
  have g2 : min (x' + B) (103 / 50 * o + A) - 2 * (min (min x h) (9 / 5 * o) - o) ≤ missGuess o A B x x' h := le_max_right _ _
  have m1 := (min_le_left (min x h) (9 / 5 * o)).trans (min_le_left _ _)
  have m2 := (min_le_left (min x h) (9 / 5 * o)).trans (min_le_right _ _)
  have m3 := min_le_right (min x h) (9 / 5 * o)
  have m4 : min (x' + B) (k + A) ≤ min (x' + B) (103 / 50 * o + A) := min_le_min_left _ (by linarith)
  have m5 : min (x' + B) (k + A) ≤ min (x' + B) (o + A) + (k - o) := by
    rcases min_choice (x' + B) (o + A) with e | e <;> rw [e]
    · linarith [min_le_left (x' + B) (k + A)]
    · linarith [min_le_right (x' + B) (k + A)]
  rcases hy with h' | h' | h' | h' <;> linarith

/-- **There and back over a cut with all links, the part before it visited on the way there.** -/
theorem miss_visit {o A B x x' f f' y : ℝ} (h0 : 0 < o) (x0 : 178 / 125 * o ≤ x) (x3 : 178 / 125 * o ≤ x') (x1 : x ≤ 103 / 50 * o) (x2 : x' ≤ 103 / 50 * o) (f0 : o ≤ f) (hf : f ≤ f') (f2 : f' ≤ 103 / 50 * o)
    (hy : 9 / 5 * o ≤ y ∨ y = x ∨ y = x' ∨ f ≤ y) :
    f + (min (f + B) (x + A) + min (f' + B) (x' + A)) / 2 ≤ (A + B) / 2 + 2 * y + 4799 / 5000 * o := by
  have e1 := min_le_left (f + B) (x + A)
  have e2 := min_le_right (f + B) (x + A)
  have e3 := min_le_left (f' + B) (x' + A)
  have e4 := min_le_right (f' + B) (x' + A)
  rcases hy with h | h | h | h <;> linarith

/-- **A cut that is a pair of links**, `x` at the port of entry and `k` at the other one: the part before it left out on the way there. -/
theorem miss_pair_skip {o x k y : ℝ} (h0 : 0 < o) (x1 : x ≤ 3 / 2 * o) (k1 : k ≤ 103 / 50 * o) (y0 : o ≤ y) (hy : 9 / 5 * o ≤ y ∨ y = x ∨ y = k) :
    x + (x + (221 / 100 * o - x)) / 2 ≤ 2 * y + 4799 / 5000 * o ∧ x + (x + (221 / 100 * o - x)) / 2 + (k - (221 / 100 * o - x)) ≤ 2 * y + 4799 / 5000 * o := by
  refine ⟨by linarith, ?_⟩
  rcases hy with h | h | h <;> linarith

/-- **There and back when the robot can come home from the port of entry only**, the part left out on the way there. -/
theorem miss_once_skip {o x h k y : ℝ} (h0 : 0 < o) (x1 : x ≤ 29 / 20 * o) (a1 : h ≤ 103 / 50 * o) (k1 : k ≤ 103 / 50 * o) (y0 : o ≤ y)
    (hy : 9 / 5 * o ≤ y ∨ x ≤ y ∨ y = h ∨ y = k) :
    x + (h + (613 / 100 * o - 2 * x - h)) / 2 ≤ 2 * y + 5349 / 5000 * o ∧
      x + (h + (613 / 100 * o - 2 * x - h)) / 2 + (k - (613 / 100 * o - 2 * x - h)) ≤ 2 * y + 5349 / 5000 * o := by
  refine ⟨by linarith, ?_⟩
  rcases hy with h | h | h | h <;> linarith

/-- **A cut with three links, there and back, from a port with one link**: the part before it visited on the way there.  `x` is the link at the port of entry, `z` the other link to the same port ahead, `z'` the third
link.  The robot goes on over `z` with one way home, or over `z'` with two, whichever costs less. -/
theorem miss_three_poor {o A B x z z' y : ℝ} (h0 : 0 < o) (hc : (A + B) / 2 + 2 * o + 4799 / 5000 * o < x + (x + B) + 11 / 100 * o) (x1 : x ≤ 103 / 50 * o) (z0 : o ≤ z) (z1 : z ≤ 103 / 50 * o)
    (w0 : o ≤ z') (w1 : z' ≤ 103 / 50 * o) (hy : 9 / 5 * o ≤ y ∨ y = x ∨ y = z ∨ y = z') :
    z + min (z + B) (x + A) + 11 / 100 * o ≤ (A + B) / 2 + 2 * y + 4799 / 5000 * o ∨ z' + ((z' + B) + min (z + B) (x + A)) / 2 ≤ (A + B) / 2 + 2 * y + 4799 / 5000 * o := by
  have e1 := min_le_left (z + B) (x + A)
  have e2 := min_le_right (z + B) (x + A)
  rcases hy with h | rfl | rfl | rfl
  · left; linarith
  · left
    rcases le_total y (3 / 2 * o) with h | h <;> linarith
  · left; linarith
  · right; linarith

/-- **From a port with two links, the part before the cut left out**: `x` leads to the port that both ports reach, `x'` to the other one, `z` is the third link; one way home is used. -/
theorem miss_three_skip {o A B x x' z y : ℝ} (h0 : 0 < o) (hc : (A + B) / 2 + 2 * o + 4799 / 5000 * o < x' + (x' + B) + 11 / 100 * o) (x0 : o ≤ x) (x1 : x ≤ 153 / 100 * o) (z1 : z ≤ 103 / 50 * o)
    (hy : 9 / 5 * o ≤ y ∨ y = x ∨ y = x' ∨ y = z) (y0 : o ≤ y) :
    x + min (x + B) (z + A) + 11 / 100 * o ≤ (A + B) / 2 + 2 * y + 4799 / 5000 * o := by
  have e1 := min_le_left (x + B) (z + A)
  have e2 := min_le_right (x + B) (z + A)
  rcases hy with h | rfl | rfl | rfl <;> linarith

/-- **From a port with two links, the part before the cut visited on the way there.** -/
theorem miss_three_rich {o A B x x' z y : ℝ} (h0 : 0 < o) (hc : (A + B) / 2 + 2 * o + 4799 / 5000 * o < x' + (x' + B) + 11 / 100 * o) (x0 : 153 / 100 * o ≤ x) (x1 : x ≤ 103 / 50 * o) (x2 : x' ≤ 103 / 50 * o)
    (z0 : o ≤ z) (z1 : z ≤ 103 / 50 * o) (hy : 9 / 5 * o ≤ y ∨ y = x ∨ y = x' ∨ y = z) :
    z + min (z + B) (x + A) + 11 / 100 * o ≤ (A + B) / 2 + 2 * y + 4799 / 5000 * o ∨ z + (min (z + B) (x + A) + (x' + A)) / 2 ≤ (A + B) / 2 + 2 * y + 4799 / 5000 * o := by
  have e1 := min_le_left (z + B) (x + A)
  have e2 := min_le_right (z + B) (x + A)
  rcases hy with h | rfl | rfl | rfl
  · right; linarith
  · left; linarith
  · right
    rcases le_total A B with h | h <;> linarith
  · right; linarith

/-! ## Cuts with missing links -/

/-- **Which links a cut has**: all four, two links without a common port, two links into one port of the next part, two links out of one port, one link, or three links (#7568). -/
inductive MissKind
  | full | pair | into | out | one | three

/-- The kind of a cut read from the other end. -/
def MissKind.rev : MissKind → MissKind
  | .full => .full
  | .pair => .pair
  | .into => .out
  | .out => .into
  | .one => .one
  | .three => .three

/-- **Cuts that need neighbours with all links**: the one-sided cuts (on one side at least all links are at one port), and the cuts with exactly three links. -/
def MissKind.Sided (k : MissKind) : Prop := k = .into ∨ k = .out ∨ k = .one ∨ k = .three

/-- The part before the cut can be left at one port only. -/
def MissKind.Shut (k : MissKind) : Prop := k = .out ∨ k = .one

/-- The links of cut `i` are those of the kind `k`, and no others. -/
def MissCut {V : Type} (G : SimpleGraph V) (p q : ℕ → V) (i : ℕ) : MissKind → Prop
  | .full => ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y
  | .pair => ∃ a a' b b', GrowthPair p q i a a' ∧ GrowthPair p q (i + 1) b b' ∧ G.Adj a b ∧ G.Adj a' b' ∧ ¬ G.Adj a b' ∧ ¬ G.Adj a' b
  | .into => ∃ b b', GrowthPair p q (i + 1) b b' ∧ ∀ x, (x = p i ∨ x = q i) → G.Adj x b ∧ ¬ G.Adj x b'
  | .out => ∃ c c', GrowthPair p q i c c' ∧ ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y ∧ ¬ G.Adj c' y
  | .one => ∃ c c' b b', GrowthPair p q i c c' ∧ GrowthPair p q (i + 1) b b' ∧ G.Adj c b ∧ ¬ G.Adj c b' ∧ ¬ G.Adj c' b ∧ ¬ G.Adj c' b'
  | .three => ∃ a a' b b', GrowthPair p q i a a' ∧ GrowthPair p q (i + 1) b b' ∧ G.Adj a b ∧ G.Adj a b' ∧ G.Adj a' b ∧ ¬ G.Adj a' b'

section Online

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω : ℕ → ℝ} {k : ℕ → MissKind} {H : ℝ} {i : ℕ} {a a' b b' c c' e : V} {w : Sym2 V → ℝ}
  {Kn : (Sym2 V → ℝ) → Prop} {U : Finset V} {C T : (Sym2 V → ℝ) → ℝ}

/-- The weights `w` on the links of `G`, and `m` on every pair that is no link. -/
noncomputable def missWeight (G : SimpleGraph V) (m : ℝ) (w : Sym2 V → ℝ) : Sym2 V → ℝ := by
  classical exact fun e => if e ∈ G.edgeSet then w e else m

theorem missWeight_adj {m : ℝ} (h : G.Adj a b) : missWeight G m w s(a, b) = w s(a, b) := ite_eq_left h
theorem missWeight_not {m : ℝ} (h : ¬ G.Adj a b) : missWeight G m w s(a, b) = m := ite_eq_right h

/-- **What a cut counts offline**: its least link, but at most `H` and `2 ω`.  Only the links that are there count. -/
noncomputable def missCut (G : SimpleGraph V) (p q : ℕ → V) (H : ℝ) (ω : ℕ → ℝ) (j : ℕ) (w : Sym2 V → ℝ) : ℝ := firstCut (mixedCap H ω j) p q j (missWeight G (2 * ω j) w)

/-- The offline bound of a row with missing links. -/
noncomputable def missLow (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (H : ℝ) (ω : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), Z j w + ∑ j ∈ Finset.range N, missCut G p q H ω j w

/-- **A row whose cuts may have missing links**, online.  The links of cut `i` that are there have lower ends from `ω` on (the `range` field asks no upper bound of `103/100 ω`) and upper ends up to `103/50 ω`.  A one-sided cut, or a cut with three links,
stands between cuts with all links, which do not weigh more. -/
structure MissRow (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L : ℕ → ℝ)
    (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω : ℕ → ℝ) (k : ℕ → MissKind) (H : ℝ) : Prop where
  run : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (middleW (L i)) (L i) (Z i)
  sub : ∀ i ≤ N, S i ⊆ B
  first : p 0 = q 0
  last : p N = q N
  pos : ∀ i < N, 0 < ω i
  cut : ∀ i < N, MissCut G p q i (k i)
  range : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → ω i ≤ lo s(x, y) ∧ hi s(x, y) ≤ 103 / 50 * ω i
  next : ∀ i, i + 1 < N → (k i).Sided → k (i + 1) = .full ∧ ω (i + 1) ≤ ω i
  prev : ∀ i, i + 1 < N → (k (i + 1)).Sided → k i = .full ∧ ω i ≤ ω (i + 1)
  cap : ∀ i < N, 9 / 5 * ω i ≤ H

theorem miss_swap (h : GrowthPair p q i a a') : GrowthPair p q i a' a := h.symm.imp And.symm And.symm

theorem miss_port (h : GrowthPair p q i a a') {x : V} (hx : x = p i ∨ x = q i) : x = a ∨ x = a' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hx, hx.symm]

/-- Two ways to name the ports of a part. -/
theorem miss_pair_eq (h : GrowthPair p q i a a') (h' : GrowthPair p q i b b') : (a = b ∧ a' = b') ∨ (a = b' ∧ a' = b) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- **What a cut counts**: its least link, or at least `9/5 ω`.  Only the lower ends of its links and the cap matter. -/
theorem miss_spec (o0 : 0 < ω i) (hc : 9 / 5 * ω i ≤ H) (lim : ∀ {x y : V}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → ω i ≤ w s(x, y))
    (h : GrowthPair p q i a a') (h' : GrowthPair p q (i + 1) b b') :
    ω i ≤ missCut G p q H ω i w ∧ (9 / 5 * ω i ≤ missCut G p q H ω i w ∨ (G.Adj a b ∧ missCut G p q H ω i w = w s(a, b)) ∨ (G.Adj a b' ∧ missCut G p q H ω i w = w s(a, b')) ∨
      (G.Adj a' b ∧ missCut G p q H ω i w = w s(a', b)) ∨ (G.Adj a' b' ∧ missCut G p q H ω i w = w s(a', b'))) := by
  have key : ∀ {x y : V}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → (G.Adj x y ∧ missWeight G (2 * ω i) w s(x, y) = w s(x, y) ∧ ω i ≤ w s(x, y)) ∨ missWeight G (2 * ω i) w s(x, y) = 2 * ω i := fun {x y} hx hy => by
    by_cases hxy : G.Adj x y
    · exact Or.inl ⟨hxy, missWeight_adj hxy, lim hx hy hxy⟩
    · exact Or.inr (missWeight_not hxy)
  have cp : 9 / 5 * ω i ≤ mixedCap H ω i := le_min hc (by linarith)
  unfold missCut firstCut
  rcases min_choice (growthCut p q i (missWeight G (2 * ω i) w)) (mixedCap H ω i) with e | e <;> rw [e]
  · have fin : ∀ {x y : V} {P : Prop}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → growthCut p q i (missWeight G (2 * ω i) w) = missWeight G (2 * ω i) w s(x, y) →
        (G.Adj x y ∧ growthCut p q i (missWeight G (2 * ω i) w) = w s(x, y) → P) → ω i ≤ growthCut p q i (missWeight G (2 * ω i) w) ∧ (9 / 5 * ω i ≤ growthCut p q i (missWeight G (2 * ω i) w) ∨ P) :=
      fun {x y P} hx hy h1 h2 => by
        rcases key hx hy with ⟨k1, k2, k3⟩ | k2
        · exact ⟨by rw [h1, k2]; exact k3, Or.inr (h2 ⟨k1, h1.trans k2⟩)⟩
        · rw [h1, k2]; exact ⟨by linarith, Or.inl (by linarith)⟩
    rcases growthCut_cases h h' (missWeight G (2 * ω i) w) with h1 | h1 | h1 | h1
    · exact fin h.left h'.left h1 fun h => Or.inl h
    · exact fin h.left h'.right h1 fun h => Or.inr (Or.inl h)
    · exact fin h.right h'.left h1 fun h => Or.inr (Or.inr (Or.inl h))
    · exact fin h.right h'.right h1 fun h => Or.inr (Or.inr (Or.inr h))
  · exact ⟨by linarith, Or.inl cp⟩

namespace MissRow

variable (R : MissRow G B lo hi N S p q A L Z ω k H)

include R

theorem mem (hi' : i ≤ N) (h : a = p i ∨ a = q i) : a ∈ B := by
  refine R.sub i hi' ?_
  rcases h with rfl | rfl
  exacts [(R.run i hi').memp, (R.run i hi').memq]

theorem link (hi' : i < N) (hx : a = p i ∨ a = q i) (hy : b = p (i + 1) ∨ b = q (i + 1)) (h : G.Adj a b) : BranchLink G B a b :=
  ⟨h, R.mem hi'.le hx, R.mem hi' hy⟩

theorem lim (hi' : i < N) (hw : GrowthOk G B lo hi w) (hx : a = p i ∨ a = q i) (hy : b = p (i + 1) ∨ b = q (i + 1)) (h : G.Adj a b) :
    ω i ≤ w s(a, b) ∧ w s(a, b) ≤ 103 / 50 * ω i := by
  obtain ⟨h1, h2⟩ := R.range i hi' a b hx hy h
  have := hw a b (R.link hi' hx hy h)
  exact ⟨h1.trans this.1, this.2.trans h2⟩

theorem walk (hi' : i ≤ N) (h : GrowthPair p q i a a') : GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) (growthThru (A i) (middleW (L i)) (Z i)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(R.run i hi').thru, (R.run i hi').back]

theorem round (hi' : i ≤ N) (h : GrowthPair p q i a a') : GrowthPlan G B (GrowthOk G B lo hi) a a (S i) fun w => 2 * Z i w - A i / 5000 + L i := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(R.run i hi').loop, (R.run i hi').pool]

theorem pair_last (h : GrowthPair p q N a a') : a = p N ∧ a' = p N := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨rfl, R.last.symm⟩, ⟨R.last.symm, rfl⟩]

/-- What a cut counts: its least link, or at least `9/5 ω`. -/
theorem spec (hi' : i < N) (hw : GrowthOk G B lo hi w) (h : GrowthPair p q i a a') (h' : GrowthPair p q (i + 1) b b') :
    ω i ≤ missCut G p q H ω i w ∧ (9 / 5 * ω i ≤ missCut G p q H ω i w ∨ (G.Adj a b ∧ missCut G p q H ω i w = w s(a, b)) ∨ (G.Adj a b' ∧ missCut G p q H ω i w = w s(a, b')) ∨
      (G.Adj a' b ∧ missCut G p q H ω i w = w s(a', b)) ∨ (G.Adj a' b' ∧ missCut G p q H ω i w = w s(a', b'))) :=
  miss_spec (R.pos i hi') (R.cap i hi') (fun hx hy hxy => (R.lim hi' hw hx hy hxy).1) h h'

omit R in
/-- A cut counts at most each of its links. -/
theorem spec_le (hx : a = p i ∨ a = q i) (hy : b = p (i + 1) ∨ b = q (i + 1)) (h : G.Adj a b) : missCut G p q H ω i w ≤ w s(a, b) :=
  (min_le_left _ _).trans ((growthCut_le p q hx hy _).trans (missWeight_adj h).le)

/-- Back over one link. -/
theorem cross (hN : i < N) (h : a = p i ∨ a = q i) (hb : b = p (i + 1) ∨ b = q (i + 1)) (hab : G.Adj a b)
    (P : GrowthPlan G B Kn a c U C) : GrowthPlan G B Kn b c U fun w => w s(a, b) + C w := by
  refine growth_cross (R.link hN h hb hab).symm fun _ => ?_
  refine P.mono (fun _ h => h.1) subset_rfl fun w _ => ?_
  rw [Sym2.eq_swap (a := b)]; linarith

/-- A walk through a part, then a plan. -/
theorem enter [DecidableEq V] (hN : i ≤ N) (h : GrowthPair p q i a a') (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (P : GrowthPlan G B Kn a' c U C) :
    GrowthPlan G B Kn a c (U ∪ S i) fun w => growthThru (A i) (middleW (L i)) (Z i) w + C w :=
  ((R.walk hN h).mono hK subset_rfl fun _ _ => le_rfl).seq (U₂ := U) (fun _ => P.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith) fun v hv => (Finset.mem_union.1 hv).symm

/-- Back over one link, then through the part that was left out. -/
theorem via [DecidableEq V] (hN : i < N) (h : GrowthPair p q i a a') (hb : b = p (i + 1) ∨ b = q (i + 1)) (hab : G.Adj a b)
    (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (P : GrowthPlan G B Kn a' c U C) :
    GrowthPlan G B Kn b c (U ∪ S i) fun w => w s(a, b) + (growthThru (A i) (middleW (L i)) (Z i) w + C w) :=
  R.cross hN h.left hb hab (R.enter hN.le h hK P)

/-! ### The kinds of cuts -/

/-- The first cut is open, since the first part has one port. -/
theorem open_zero (h0 : 0 < N) : ¬ (k 0).Shut := by
  have := R.cut 0 h0
  have f := R.first
  rintro (h | h) <;> rw [h] at this
  · obtain ⟨c, c', h1, h2⟩ := this
    have : c = c' := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f]
    subst this
    exact (h2 _ (Or.inl rfl)).2 (h2 _ (Or.inl rfl)).1
  · obtain ⟨c, c', b, b', h1, -, h2, -, h3, -⟩ := this
    have : c = c' := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f]
    subst this
    exact h3 h2

/-- **A door**: all links of a cut are at one port `c` of the part before it. -/
theorem door (hN : i < N) (h : (k i).Shut) : ∃ c c', GrowthPair p q i c c' ∧ (∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c' y) ∧ ∃ b, (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj c b := by
  have := R.cut i hN
  rcases h with h | h <;> rw [h] at this
  · obtain ⟨c, c', h1, h2⟩ := this
    exact ⟨c, c', h1, fun y hy => (h2 y hy).2, _, Or.inl rfl, (h2 _ (Or.inl rfl)).1⟩
  · obtain ⟨c, c', b, b', h1, h1', h2, -, h3, h4⟩ := this
    refine ⟨c, c', h1, fun y hy => ?_, b, h1'.left, h2⟩
    rcases miss_port h1' hy with rfl | rfl <;> assumption

omit R in
/-- The nearest port behind a port that has a link. -/
theorem near (hb : b = p (i + 1) ∨ b = q (i + 1)) (h : G.Adj a b) (ν : Sym2 V → ℝ) : ∃ b b', GrowthPair p q (i + 1) b b' ∧ G.Adj a b ∧ (G.Adj a b' → ν s(a, b) ≤ ν s(a, b')) := by
  obtain ⟨b', hb'⟩ : ∃ b', GrowthPair p q (i + 1) b b' := by
    rcases hb with rfl | rfl
    exacts [⟨_, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, Or.inr ⟨rfl, rfl⟩⟩]
  by_cases h1 : G.Adj a b' ∧ ν s(a, b') < ν s(a, b)
  · exact ⟨b', b, miss_swap hb', h1.1, fun _ => h1.2.le⟩
  · exact ⟨b, b', hb', h, fun h2 => not_lt.1 fun h3 => h1 ⟨h2, h3⟩⟩

/-- In an open cut every port of the part before it has a link. -/
theorem ahead (hN : i < N) (h : ¬ (k i).Shut) (ha : a = p i ∨ a = q i) : ∃ b, (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj a b := by
  have := R.cut i hN
  match hk : k i with
  | .full => rw [hk] at this; exact ⟨_, Or.inl rfl, this _ _ ha (Or.inl rfl)⟩
  | .pair =>
    rw [hk] at this
    obtain ⟨x, x', y, y', h1, h2, h3, h4, -⟩ := this
    rcases miss_port h1 ha with rfl | rfl
    exacts [⟨y, h2.left, h3⟩, ⟨y', h2.right, h4⟩]
  | .into =>
    rw [hk] at this
    obtain ⟨y, y', h1, h2⟩ := this
    exact ⟨y, h1.left, (h2 a ha).1⟩
  | .out => exact absurd (Or.inl hk) h
  | .one => exact absurd (Or.inr hk) h
  | .three =>
    rw [hk] at this
    obtain ⟨x, x', y, y', h1, h2, h3, -, h4, -⟩ := this
    rcases miss_port h1 ha with rfl | rfl
    exacts [⟨y, h2.left, h3⟩, ⟨y, h2.left, h4⟩]

end MissRow

/-! ## From end to end -/

section Forward

variable [DecidableEq V]

/-- What the parts and cuts from part `i` on cost at most on the way from end to end.  `θ = 1` is used if the row keeps a reserve, `θ = 0` if it keeps none. -/
noncomputable def missOn (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (A L : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω : ℕ → ℝ) (H θ : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i N, (2 * Z j w + 2 * missCut G p q H ω j w - A j / 5000 - ω j / 5000 - θ * (16 / 25 * ω j - 4 / 9 * L j)) + (2 * Z N w - A N / 5000 + θ * (4 / 9 * L N))

omit [DecidableEq V] in
theorem missOn_succ {θ : ℝ} (hN : i < N) : missOn G N p q A L Z ω H θ i w =
    (2 * Z i w + 2 * missCut G p q H ω i w - A i / 5000 - ω i / 5000 - θ * (16 / 25 * ω i - 4 / 9 * L i)) + missOn G N p q A L Z ω H θ (i + 1) w := by
  unfold missOn; rw [Finset.sum_eq_sum_Ico_succ_bot hN]; ring

/-- From either port of part `i` to the end. -/
def MissFwd (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω : ℕ → ℝ) (H θ : ℝ) (i : ℕ) : Prop :=
  ∀ a a', GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a (p N) ((Finset.Icc i N).biUnion S) (missOn G N p q A L Z ω H θ i)

/-- From the door `c` of part `i`, which has been visited, to the end. -/
def MissExit (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω : ℕ → ℝ) (H θ : ℝ) (i : ℕ) (c : V) : Prop :=
  GrowthPlan G B (GrowthOk G B lo hi) c (p N) ((Finset.Icc (i + 1) N).biUnion S) fun w => missOn G N p q A L Z ω H θ i w - (2 * Z i w - A i / 5000 + θ * (4 / 9 * L i))

namespace MissRow

variable (R : MissRow G B lo hi N S p q A L Z ω k H) {θ : ℝ}

include R

/-- Out through a door, over the least link there. -/
theorem exit (hθ : θ = 0 ∨ θ = 1) (hN : i < N) (hc : GrowthPair p q i c c') (hd : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c' y) (hb : b = p (i + 1) ∨ b = q (i + 1)) (h : G.Adj c b)
    (F : MissFwd G B lo hi N S p q A L Z ω H θ (i + 1)) : MissExit G B lo hi N S p q A L Z ω H θ i c := by
  have o0 := R.pos i hN
  refine growth_look (R.mem hN.le hc.left) fun ν => ?_
  obtain ⟨e, e', he, h1, h2⟩ := near (G := G) hb h ν
  refine growth_cross (R.link hN hc.left he.left h1) fun _ => ?_
  refine (F e e' he).mono (fun _ h => h.1.1) subset_rfl fun w hw => ?_
  obtain ⟨⟨hw, hν⟩, -⟩ := hw
  rw [missOn_succ hN]
  rw [← hν _ (Sym2.mem_mk_left c e), ← hν _ (Sym2.mem_mk_left c e')] at h2
  have f := R.lim hN hw hc.left he.left h1
  obtain ⟨y0, hy⟩ := R.spec hN hw hc he
  have hy : 9 / 5 * ω i ≤ missCut G p q H ω i w ∨ w s(c, e) ≤ missCut G p q H ω i w := by
    rcases hy with h | ⟨-, h⟩ | ⟨h3, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [Or.inl h, Or.inr h.ge, Or.inr (h ▸ h2 h3), absurd h (hd _ he.left), absurd h (hd _ he.right)]
  rcases hθ with rfl | rfl <;> rcases hy with h | h <;> linarith

/-- **One step forward**, if the next part is open too. -/
theorem fwd (hθ : θ = 0 ∨ θ = 1) (hN : i < N) (ho : ¬ (k i).Shut) (F : MissFwd G B lo hi N S p q A L Z ω H θ (i + 1)) : MissFwd G B lo hi N S p q A L Z ω H θ i := by
  intro a a' h
  have l0 := (R.run i hN.le).posL
  have o0 := R.pos i hN
  refine growth_look (R.mem hN.le h.left) fun ν => ?_
  obtain ⟨b₀, hb₀, hab₀⟩ := R.ahead hN ho h.left
  obtain ⟨b, b', hb, hab, hbb⟩ := near (G := G) hb₀ hab₀ ν
  by_cases hc : L i + ν s(a, b) ≤ 2 * ω i - ω i / 5000 - θ * (16 / 25 * ω i - 4 / 9 * L i)
  · refine ((R.round hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun _ => ?_) fun v hv => growth_cover hN S hv
    refine growth_cross (R.link hN h.left hb.left hab) fun _ => ?_
    refine (F b b' hb).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, hν⟩, -⟩, -⟩ := hw
    rw [missOn_succ hN]
    rw [← hν s(a, b) (Sym2.mem_mk_left a b)] at hc
    linarith [(R.spec hN hw h hb).1]
  · refine ((R.walk hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν' => ?_) fun v hv => growth_cover hN S hv
    obtain ⟨e₀, he₀, hae₀⟩ := R.ahead hN ho h.right
    obtain ⟨e, e', he, hae, hee⟩ := near (G := G) he₀ hae₀ ν'
    refine growth_cross (R.link hN h.right he.left hae) fun _ => ?_
    refine (F e e' he).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, hν⟩, hν'⟩, -⟩ := hw
    rw [missOn_succ hN]
    rw [← hν' _ (Sym2.mem_mk_left a' e), ← hν' _ (Sym2.mem_mk_left a' e')] at hee
    rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
    rw [← hν _ (Sym2.mem_mk_left a b)] at hc
    obtain ⟨y0, hy⟩ := R.spec hN hw h hb
    have hy : 9 / 5 * ω i ≤ missCut G p q H ω i w ∨ w s(a, b) ≤ missCut G p q H ω i w ∨ w s(a', e) ≤ missCut G p q H ω i w := by
      have k2 : ∀ {x}, (x = e ∨ x = e') → G.Adj a' x → w s(a', e) ≤ w s(a', x) := fun hx hh => by
        rcases hx with rfl | rfl
        exacts [le_rfl, hee hh]
      rcases hy with h1 | ⟨-, h1⟩ | ⟨h3, h1⟩ | ⟨h3, h1⟩ | ⟨h3, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1.ge)
      · exact Or.inr (Or.inl (h1 ▸ hbb h3))
      · exact Or.inr (Or.inr (h1 ▸ k2 (miss_port he hb.left) h3))
      · exact Or.inr (Or.inr (h1 ▸ k2 (miss_port he hb.right) h3))
    have := miss_step o0 l0 hθ (not_le.1 hc) (R.lim hN hw h.right he.left hae).2 y0 hy
    simp only [growthThru, middleW]
    linarith

/-- **One step forward to a part with a door `c`**, over a cut with all links.  The robot chooses among four ways: with or without a round trip before the cut, and into the door or into the other port. -/
theorem fwd_door (hθ : θ = 0 ∨ θ = 1) (hN : i < N) (hf : k i = .full) (hc : GrowthPair p q (i + 1) c c') (F : MissExit G B lo hi N S p q A L Z ω H θ (i + 1) c) :
    MissFwd G B lo hi N S p q A L Z ω H θ i := by
  intro a a' h
  have l0 := (R.run i hN.le).posL
  have l1 := (R.run (i + 1) hN).posL
  have o0 := R.pos i hN
  have full : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y := by have := R.cut i hN; rwa [hf] at this
  have cov : ∀ v ∈ (Finset.Icc (i + 1) N).biUnion S, v ∈ S (i + 1) ∨ v ∈ (Finset.Icc (i + 1 + 1) N).biUnion S := fun v hv => by
    rcases Nat.lt_or_ge (i + 1) N with h1 | h1
    · exact growth_cover h1 S hv
    · obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.1 hv
      rw [Finset.mem_Icc] at hj
      obtain rfl : j = i + 1 := by omega
      exact Or.inl hv
  -- into the door, and into the other port
  have P1 : GrowthPlan G B (GrowthOk G B lo hi) c (p N) ((Finset.Icc (i + 1) N).biUnion S) fun w => missOn G N p q A L Z ω H θ (i + 1) w + (L (i + 1) - θ * (4 / 9 * L (i + 1))) :=
    (R.round hN hc).seq (fun _ => F.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith) cov
  have P2 : GrowthPlan G B (GrowthOk G B lo hi) c' (p N) ((Finset.Icc (i + 1) N).biUnion S) fun w => missOn G N p q A L Z ω H θ (i + 1) w + (- (2 / 3 * L (i + 1)) - θ * (4 / 9 * L (i + 1))) :=
    (R.walk hN (miss_swap hc)).seq (fun _ => F.mono (fun _ h => h.1) subset_rfl fun w _ => by simp only [growthThru, middleW]; linarith) cov
  refine growth_look (R.mem hN.le h.left) fun ν => ?_
  by_cases h1 : L i + ν s(a, c) + L (i + 1) ≤ 2 * ω i - ω i / 5000 - θ * (16 / 25 * ω i - 4 / 9 * (L i + L (i + 1)))
  · refine ((R.round hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun _ => ?_) fun v hv => growth_cover hN S hv
    refine growth_cross (R.link hN h.left hc.left (full _ _ h.left hc.left)) fun _ => ?_
    refine P1.mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, hν⟩, -⟩, -⟩ := hw
    rw [missOn_succ hN]
    rw [← hν _ (Sym2.mem_mk_left a c)] at h1
    linarith [(R.spec hN hw h hc).1]
  by_cases h2 : L i + ν s(a, c') - 2 / 3 * L (i + 1) ≤ 2 * ω i - ω i / 5000 - θ * (16 / 25 * ω i - 4 / 9 * (L i + L (i + 1)))
  · refine ((R.round hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun _ => ?_) fun v hv => growth_cover hN S hv
    refine growth_cross (R.link hN h.left hc.right (full _ _ h.left hc.right)) fun _ => ?_
    refine P2.mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, hν⟩, -⟩, -⟩ := hw
    rw [missOn_succ hN]
    rw [← hν _ (Sym2.mem_mk_left a c')] at h2
    linarith [(R.spec hN hw h hc).1]
  refine ((R.walk hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν' => ?_) fun v hv => growth_cover hN S hv
  by_cases h3 : (ν' s(a', c) ≤ ν s(a, c) ∧ ν' s(a', c) ≤ ν s(a, c') ∧ ν' s(a', c) ≤ ν' s(a', c')) ∧
      ν' s(a', c) + L (i + 1) - 2 / 3 * L i ≤ 2 * min (ν' s(a', c)) (9 / 5 * ω i) - ω i / 5000 - θ * (16 / 25 * ω i - 4 / 9 * (L i + L (i + 1)))
  · refine growth_cross (R.link hN h.right hc.left (full _ _ h.right hc.left)) fun _ => ?_
    refine P1.mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, hν⟩, hν'⟩, -⟩ := hw
    rw [missOn_succ hN]
    rw [← hν' _ (Sym2.mem_mk_left a' c), ← hν' _ (Sym2.mem_mk_left a' c'), ← hν _ (Sym2.mem_mk_left a c), ← hν _ (Sym2.mem_mk_left a c')] at h3
    obtain ⟨⟨m1, m2, m3⟩, m4⟩ := h3
    have hy : min (w s(a', c)) (9 / 5 * ω i) ≤ missCut G p q H ω i w := by
      rcases (R.spec hN hw h hc).2 with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact (min_le_right _ _).trans h
      all_goals rw [h]; exact (min_le_left _ _).trans (by first | exact m1 | exact m2 | exact le_rfl | exact m3)
    simp only [growthThru, middleW]
    linarith
  · refine growth_cross (R.link hN h.right hc.right (full _ _ h.right hc.right)) fun _ => ?_
    refine P2.mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, hν⟩, hν'⟩, -⟩ := hw
    rw [missOn_succ hN]
    rw [← hν' _ (Sym2.mem_mk_left a' c), ← hν' _ (Sym2.mem_mk_left a' c'), ← hν _ (Sym2.mem_mk_left a c), ← hν _ (Sym2.mem_mk_left a c')] at h3
    rw [← hν _ (Sym2.mem_mk_left a c)] at h1
    rw [← hν _ (Sym2.mem_mk_left a c')] at h2
    have f1 := R.lim hN hw h.right hc.left (full _ _ h.right hc.left)
    have f2 := R.lim hN hw h.right hc.right (full _ _ h.right hc.right)
    obtain ⟨y0, hy⟩ := R.spec hN hw h hc
    have hy : 9 / 5 * ω i ≤ missCut G p q H ω i w ∨ missCut G p q H ω i w = w s(a, c) ∨ missCut G p q H ω i w = w s(a, c') ∨ missCut G p q H ω i w = w s(a', c') ∨ (missCut G p q H ω i w = w s(a', c) ∧
        2 * min (w s(a', c)) (9 / 5 * ω i) - ω i / 5000 - θ * (16 / 25 * ω i - 4 / 9 * (L i + L (i + 1))) < w s(a', c) + L (i + 1) - 2 / 3 * L i) := by
      rcases hy with h1 | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, not_le.1 fun h4 => h3 ⟨⟨?_, ?_, ?_⟩, h4⟩⟩)))
        · exact h1 ▸ spec_le h.left hc.left (full _ _ h.left hc.left)
        · exact h1 ▸ spec_le h.left hc.right (full _ _ h.left hc.right)
        · exact h1 ▸ spec_le h.right hc.right (full _ _ h.right hc.right)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    have := miss_step_door o0 l0 l1 hθ (not_le.1 h1) (not_le.1 h2) f1.1 f1.2 f2.2 y0 hy
    simp only [growthThru, middleW]
    linarith

/-- **From end to end.** -/
theorem onward (hθ : θ = 0 ∨ θ = 1) : ∀ d i, i + d = N → ((i < N → ¬ (k i).Shut) → MissFwd G B lo hi N S p q A L Z ω H θ i) ∧
    (i < N → (k i).Shut → ∃ c c', GrowthPair p q i c c' ∧ MissExit G B lo hi N S p q A L Z ω H θ i c)
  | 0, i, hd => by
    obtain rfl : i = N := by omega
    refine ⟨fun _ a a' h => ?_, fun h => absurd h (lt_irrefl _)⟩
    obtain ⟨rfl, rfl⟩ := R.pair_last h
    refine (R.walk le_rfl h).mono (fun _ h => h) (by simp) fun w _ => ?_
    have := (R.run i le_rfl).posL
    simp only [missOn, growthThru, middleW, Finset.Ico_self, Finset.sum_empty]
    rcases hθ with rfl | rfl <;> linarith
  | d + 1, i, hd => by
    have hN : i < N := by omega
    obtain ⟨F1, F2⟩ := onward hθ d (i + 1) (by omega)
    refine ⟨fun ho => ?_, fun _ hs => ?_⟩
    · by_cases h1 : i + 1 < N ∧ (k (i + 1)).Shut
      · obtain ⟨c, c', hc, F⟩ := F2 h1.1 h1.2
        exact R.fwd_door hθ hN (R.prev i h1.1 (Or.inr (h1.2.imp id Or.inl))).1 hc F
      · exact R.fwd hθ hN (ho hN) (F1 fun h2 h3 => h1 ⟨h2, h3⟩)
    · obtain ⟨c, c', hc, hd', b, hb, hcb⟩ := R.door hN hs
      refine ⟨c, c', hc, R.exit hθ hN hc hd' hb hcb (F1 fun h2 h3 => ?_)⟩
      rw [(R.next i h2 (Or.inr (hs.imp id Or.inl))).1] at h3
      rcases h3 with h3 | h3 <;> cases h3

end MissRow

end Forward

/-! ## Round trips -/

section Back

variable [DecidableEq V]

/-- **The way back so far**: plans to `e` from both ports of the part where the robot stands, with the estimates `EA` (port `a`, where it came in) and `EB`, a common error `Q`, and the budget `T`.  The potential
is the mean of the two estimates. -/
def MissPast (G : SimpleGraph V) (B : Finset V) (Kn : (Sym2 V → ℝ) → Prop) (a a' e : V) (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB : ℝ) : Prop :=
  ∃ Q : (Sym2 V → ℝ) → ℝ, GrowthPlan G B Kn a e U (fun w => EA + Q w) ∧ GrowthPlan G B Kn a' e U (fun w => EB + Q w) ∧ ∀ w, Kn w → Q w + (EA + EB) / 2 ≤ T w

omit [DecidableEq V] in
theorem MissPast.home {EA EB : ℝ} (P : MissPast G B Kn a a e U T EA EB) : GrowthPlan G B Kn a e U T := by
  obtain ⟨Q, p1, p2, h⟩ := P
  rcases le_total EA EB with h1 | h1
  · exact p1.mono (fun _ h => h) subset_rfl fun w hw => by linarith [h w hw]
  · exact p2.mono (fun _ h => h) subset_rfl fun w hw => by linarith [h w hw]

omit [DecidableEq V] in
/-- With one port both estimates are the same. -/
theorem MissPast.single (P : GrowthPlan G B Kn a e U T) : MissPast G B Kn a a e U T 0 0 :=
  ⟨T, P.mono (fun _ h => h) subset_rfl fun _ _ => by linarith, P.mono (fun _ h => h) subset_rfl fun _ _ => by linarith, fun _ _ => by linarith⟩

/-- What the parts and cuts from part `i` on cost at most there and back. -/
noncomputable def missRest (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (A L : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω : ℕ → ℝ) (H : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i N, (growthThru (A j) (middleW (L j)) (Z j) w + 2 * missCut G p q H ω j w + 4799 / 5000 * ω j) + growthThru (A N) (middleW (L N)) (Z N) w

omit [DecidableEq V] in
theorem missRest_succ (hN : i < N) : missRest G N p q A L Z ω H i w =
    (growthThru (A i) (middleW (L i)) (Z i) w + 2 * missCut G p q H ω i w + 4799 / 5000 * ω i) + missRest G N p q A L Z ω H (i + 1) w := by
  unfold missRest; rw [Finset.sum_eq_sum_Ico_succ_bot hN]; ring

/-- On from part `i` and back to `e`, when there are ways home from both ports. -/
def MissTwo (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω : ℕ → ℝ) (H : ℝ) (e : V) (i : ℕ) : Prop :=
  ∀ a a', GrowthPair p q i a a' → ∀ Kn : (Sym2 V → ℝ) → Prop, (∀ w, Kn w → GrowthOk G B lo hi w) → ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB : ℝ), MissPast G B Kn a a' e U T EA EB →
    GrowthPlan G B Kn a e (U ∪ (Finset.Icc i N).biUnion S) fun w => T w + missRest G N p q A L Z ω H i w

/-- The same when there is a way home from the port of entry only; this may cost `11/100 ω` more. -/
def MissOnce (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω : ℕ → ℝ) (H : ℝ) (e : V) (i : ℕ) : Prop :=
  ∀ a a', GrowthPair p q i a a' → ∀ Kn : (Sym2 V → ℝ) → Prop, (∀ w, Kn w → GrowthOk G B lo hi w) → ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ), GrowthPlan G B Kn a e U T →
    GrowthPlan G B Kn a e (U ∪ (Finset.Icc i N).biUnion S) fun w => T w + missRest G N p q A L Z ω H i w + 11 / 100 * ω i

/-- The same for a part with a door `c`, when there is a way home from the port that is not the port of entry; this costs `11/100 ω` less. -/
def MissDoor (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω : ℕ → ℝ) (H : ℝ) (e : V) (i : ℕ) : Prop :=
  ∀ a a', GrowthPair p q i a a' → ∀ Kn : (Sym2 V → ℝ) → Prop, (∀ w, Kn w → GrowthOk G B lo hi w) → ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ), GrowthPlan G B Kn a' e U T →
    GrowthPlan G B Kn a e (U ∪ (Finset.Icc i N).biUnion S) fun w => T w + missRest G N p q A L Z ω H i w - 11 / 100 * ω i

omit [DecidableEq V] in
theorem miss_better {x y : ℝ} {Q : (Sym2 V → ℝ) → ℝ} (h1 : GrowthPlan G B Kn a c U fun w => x + Q w) (h2 : GrowthPlan G B Kn a c U fun w => y + Q w) :
    GrowthPlan G B Kn a c U fun w => min x y + Q w := middle_better h1 h2

theorem miss_cover (hN : i < N) (S : ℕ → Finset V) (U : Finset V) : U ∪ (Finset.Icc i N).biUnion S ⊆ (U ∪ S i) ∪ (Finset.Icc (i + 1) N).biUnion S := fun v hv => by
  rcases Finset.mem_union.1 hv with hv | hv
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  · rcases growth_cover hN S hv with hv | hv
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
    · exact Finset.mem_union_right _ hv

theorem miss_cover' (hN : i < N) (S : ℕ → Finset V) (U : Finset V) : ∀ v ∈ U ∪ (Finset.Icc i N).biUnion S, v ∈ S i ∨ v ∈ U ∪ (Finset.Icc (i + 1) N).biUnion S := fun v hv => by
  rcases Finset.mem_union.1 hv with hv | hv
  · exact Or.inr (Finset.mem_union_left _ hv)
  · exact (growth_cover hN S hv).imp id (Finset.mem_union_right _)

namespace MissRow

variable (R : MissRow G B lo hi N S p q A L Z ω k H)

include R

omit [DecidableEq V] in
theorem all (hN : i < N) (hf : k i = .full) (hx : a = p i ∨ a = q i) (hy : b = p (i + 1) ∨ b = q (i + 1)) : G.Adj a b := by
  have := R.cut i hN; rw [hf] at this; exact this _ _ hx hy

/-- At the last part. -/
theorem two_last : MissTwo G B lo hi N S p q A L Z ω H e N := by
  intro a a' h Kn hK U T EA EB P
  obtain ⟨rfl, rfl⟩ := R.pair_last h
  refine (R.enter le_rfl h hK P.home).mono (fun _ h => h) (by simp) fun w _ => ?_
  simp only [missRest, Finset.Ico_self, Finset.sum_empty]; linarith

/-- **A part with a door**: one visit, then out and back over the links of the door. -/
theorem door_step (hN : i < N) (hs : (k i).Shut) (F1 : MissTwo G B lo hi N S p q A L Z ω H e (i + 1)) (F2 : i + 1 < N → MissOnce G B lo hi N S p q A L Z ω H e (i + 1)) :
    MissDoor G B lo hi N S p q A L Z ω H e i := by
  have o0 := R.pos i hN
  obtain ⟨c, c', hc, hd, b₀, hb₀, hcb₀⟩ := R.door hN hs
  -- the part has been visited, and the robot stands at the door
  have key : ∀ Kn : (Sym2 V → ℝ) → Prop, (∀ w, Kn w → GrowthOk G B lo hi w) → ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ), GrowthPlan G B Kn c e U T →
      GrowthPlan G B Kn c e (U ∪ (Finset.Icc (i + 1) N).biUnion S) fun w => T w + (2 * missCut G p q H ω i w + 4799 / 5000 * ω i) + missRest G N p q A L Z ω H (i + 1) w - 11 / 100 * ω i := by
    intro Kn hK U T P
    refine growth_look (R.mem hN.le hc.left) fun ν => ?_
    obtain ⟨b, b', hb, h1, h2⟩ := near (G := G) hb₀ hcb₀ ν
    have val : ∀ w, GrowthOk G B lo hi w → (∀ e, c ∈ e → w e = ν e) → (ω i ≤ w s(c, b) ∧ w s(c, b) ≤ 103 / 50 * ω i) ∧ (9 / 5 * ω i ≤ missCut G p q H ω i w ∨ w s(c, b) ≤ missCut G p q H ω i w) := fun w hw hν => by
      rw [← hν _ (Sym2.mem_mk_left c b), ← hν _ (Sym2.mem_mk_left c b')] at h2
      refine ⟨R.lim hN hw hc.left hb.left h1, ?_⟩
      rcases (R.spec hN hw hc hb).2 with h | ⟨-, h⟩ | ⟨h3, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [Or.inl h, Or.inr h.ge, Or.inr (h ▸ h2 h3), absurd h (hd _ hb.left), absurd h (hd _ hb.right)]
    refine growth_cross (R.link hN hc.left hb.left h1) fun ν₂ => ?_
    have hK' : ∀ w, ((Kn w ∧ ∀ e, c ∈ e → w e = ν e) ∧ ∀ e, b ∈ e → w e = ν₂ e) → GrowthOk G B lo hi w := fun w hw => hK w hw.1.1
    have P' := P.mono (Kn' := fun w => (Kn w ∧ ∀ e, c ∈ e → w e = ν e) ∧ ∀ e, b ∈ e → w e = ν₂ e) (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl
    by_cases h3 : G.Adj c b'
    · refine (F1 b b' hb _ hK' U (fun w => T w + (ν s(c, b) + ν s(c, b')) / 2) (ν s(c, b)) (ν s(c, b')) ⟨T, ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) subset_rfl fun w hw => ?_
      · exact (R.cross hN hc.left hb.left h1 P').mono (fun _ h => h) subset_rfl fun w hw => by rw [hw.1.2 _ (Sym2.mem_mk_left c b)]
      · exact (R.cross hN hc.left hb.right h3 P').mono (fun _ h => h) subset_rfl fun w hw => by rw [hw.1.2 _ (Sym2.mem_mk_left c b')]
      · obtain ⟨⟨hw, hν⟩, -⟩ := hw
        obtain ⟨f1, hy⟩ := val w (hK w hw) hν
        have f2 := R.lim hN (hK w hw) hc.left hb.right h3
        rw [← hν _ (Sym2.mem_mk_left c b), ← hν _ (Sym2.mem_mk_left c b')]
        rcases hy with h | h <;> linarith
    · have h4 : i + 1 < N := by
        by_contra h4
        obtain rfl : N = i + 1 := by omega
        obtain ⟨rfl, rfl⟩ := R.pair_last hb
        exact h3 h1
      refine (F2 h4 b b' hb _ hK' U (fun w => ν s(c, b) + T w) ?_).mono (fun _ h => h) subset_rfl fun w hw => ?_
      · exact (R.cross hN hc.left hb.left h1 P').mono (fun _ h => h) subset_rfl fun w hw => by rw [hw.1.2 _ (Sym2.mem_mk_left c b)]
      · obtain ⟨⟨hw, hν⟩, -⟩ := hw
        obtain ⟨f1, hy⟩ := val w (hK w hw) hν
        have := (R.next i h4 (Or.inr (hs.imp id Or.inl))).2
        rw [← hν _ (Sym2.mem_mk_left c b)]
        rcases hy with h | h <;> linarith
  intro a a' h Kn hK U T P
  rcases miss_pair_eq h hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine (key Kn hK (U ∪ S i) _ (R.enter hN.le hc hK P)).mono (fun _ h => h) (miss_cover hN S U) fun w _ => ?_
    rw [missRest_succ hN]; linarith
  · refine ((R.walk hN.le h).mono hK subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S)
      (fun ν => (key _ (fun w hw => hK w hw.1) U T (P.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w _ => ?_) (miss_cover' hN S U)
    rw [missRest_succ hN]; linarith

/-- **Home from the port of entry only, next part open.** -/
theorem once_two (hN : i < N) (hf : k i = .full) (F : MissTwo G B lo hi N S p q A L Z ω H e (i + 1)) : MissOnce G B lo hi N S p q A L Z ω H e i := by
  intro a a' h Kn hK U T P
  have o0 := R.pos i hN
  refine growth_look (R.mem hN.le h.left) fun ν => ?_
  obtain ⟨b, b', hb, hbb⟩ := growth_pick p q (i + 1) a ν
  by_cases hc : ν s(a, b) ≤ 29 / 20 * ω i
  · refine growth_cross (R.link hN h.left hb.left (R.all hN hf h.left hb.left)) fun ν₂ => ?_
    have hK' : ∀ w, ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, b ∈ e → w e = ν₂ e) → GrowthOk G B lo hi w := fun w hw => hK w hw.1.1
    have P' := P.mono (Kn' := fun w => (Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, b ∈ e → w e = ν₂ e) (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl
    let g : ℝ := 613 / 100 * ω i - 2 * ν s(a, b) - ν₂ s(a', b)
    let Q : (Sym2 V → ℝ) → ℝ := fun w => T w + growthThru (A i) (middleW (L i)) (Z i) w + max 0 (w s(a', b') - g)
    refine (F b b' hb _ hK' (U ∪ S i) (fun w => Q w + (ν₂ s(a', b) + g) / 2) (ν₂ s(a', b)) g ⟨Q, ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
    · refine (R.via hN (miss_swap h) hb.left (R.all hN hf h.right hb.left) hK' P').mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.2 _ (Sym2.mem_mk_right a' b)]
      have := le_max_left 0 (w s(a', b') - g)
      simp only [Q]; linarith
    · refine (R.via hN (miss_swap h) hb.right (R.all hN hf h.right hb.right) hK' P').mono (fun _ h => h) subset_rfl fun w hw => ?_
      have := le_max_right 0 (w s(a', b') - g)
      simp only [Q]; linarith
    · obtain ⟨⟨hw, hν⟩, hν₂⟩ := hw
      have ho := hK w hw
      rw [missRest_succ hN]
      simp only [Q, g]
      rw [← hν₂ _ (Sym2.mem_mk_right a' b), ← hν _ (Sym2.mem_mk_left a b)]
      rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
      rw [← hν _ (Sym2.mem_mk_left a b)] at hc
      have f3 := R.lim hN ho h.right hb.left (R.all hN hf h.right hb.left)
      have f4 := R.lim hN ho h.right hb.right (R.all hN hf h.right hb.right)
      obtain ⟨y0, hy⟩ := R.spec hN ho h hb
      have hy : 9 / 5 * ω i ≤ missCut G p q H ω i w ∨ w s(a, b) ≤ missCut G p q H ω i w ∨ missCut G p q H ω i w = w s(a', b) ∨ missCut G p q H ω i w = w s(a', b') := by
        rcases hy with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
        exacts [Or.inl h, Or.inr (Or.inl h.ge), Or.inr (Or.inl (h ▸ hbb)), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
      obtain ⟨k1, k2⟩ := miss_once_skip o0 hc f3.2 f4.2 y0 hy
      rcases max_choice 0 (w s(a', b') - (613 / 100 * ω i - 2 * w s(a, b) - w s(a', b))) with e | e <;> rw [e] <;> linarith
  · refine ((R.walk hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    obtain ⟨e₁, e₂, he, hee⟩ := growth_pick p q (i + 1) a' ν₁
    refine growth_cross (R.link hN h.right he.left (R.all hN hf h.right he.left)) fun ν₂ => ?_
    have P' := P.mono (Kn' := fun w => ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, e₁ ∈ e → w e = ν₂ e) (fun _ h => h.1.1.1) subset_rfl fun _ _ => le_rfl
    refine (F e₁ e₂ he _ (fun w hw => hK w hw.1.1.1) U (fun w => T w + (ν s(a, e₁) + ν s(a, e₂)) / 2) (ν s(a, e₁)) (ν s(a, e₂)) ⟨T, ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) subset_rfl fun w hw => ?_
    · exact (R.cross hN h.left he.left (R.all hN hf h.left he.left) P').mono (fun _ h => h) subset_rfl fun w hw => by rw [hw.1.1.2 _ (Sym2.mem_mk_left a e₁)]
    · exact (R.cross hN h.left he.right (R.all hN hf h.left he.right) P').mono (fun _ h => h) subset_rfl fun w hw => by rw [hw.1.1.2 _ (Sym2.mem_mk_left a e₂)]
    · obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
      have ho := hK w hw
      rw [missRest_succ hN]
      rw [← hν _ (Sym2.mem_mk_left a e₁), ← hν _ (Sym2.mem_mk_left a e₂)]
      rw [← hν₁ _ (Sym2.mem_mk_left a' e₁), ← hν₁ _ (Sym2.mem_mk_left a' e₂)] at hee
      rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
      rw [← hν _ (Sym2.mem_mk_left a b)] at hc
      have hc := not_le.1 hc
      have f1 := R.lim hN ho h.right he.left (R.all hN hf h.right he.left)
      have f2 := R.lim hN ho h.left he.left (R.all hN hf h.left he.left)
      have f3 := R.lim hN ho h.left he.right (R.all hN hf h.left he.right)
      have g : 29 / 20 * ω i < w s(a, e₁) ∧ 29 / 20 * ω i < w s(a, e₂) := by
        rcases miss_pair_eq hb he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
      rcases (R.spec hN ho h he).2 with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> linarith

/-- **Home from the port of entry only, next part with a door.** -/
theorem once_door (hN : i < N) (hf : k i = .full) (hω : ω i ≤ ω (i + 1)) (F : MissDoor G B lo hi N S p q A L Z ω H e (i + 1)) : MissOnce G B lo hi N S p q A L Z ω H e i := by
  intro a a' h Kn hK U T P
  have o0 := R.pos i hN
  obtain ⟨b, b', hb⟩ : ∃ b b', GrowthPair p q (i + 1) b b' := ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩
  have l : ∀ {x y : V}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y := fun hx hy => R.all hN hf hx hy
  refine growth_look (R.mem hN.le h.left) fun ν => ?_
  refine ((R.walk hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
  obtain ⟨x, x', hx, hxx⟩ : ∃ x x', GrowthPair p q (i + 1) x x' ∧ ν₁ s(a', x) + ν s(a, x') ≤ ν₁ s(a', x') + ν s(a, x) := by
    rcases le_total (ν₁ s(a', b) + ν s(a, b')) (ν₁ s(a', b') + ν s(a, b)) with h | h
    exacts [⟨b, b', hb, h⟩, ⟨b', b, miss_swap hb, h⟩]
  refine growth_cross (R.link hN h.right hx.left (l h.right hx.left)) fun ν₂ => ?_
  refine (F x x' hx _ (fun w hw => hK w hw.1.1.1) U _ (R.cross hN h.left hx.right (l h.left hx.right) (P.mono (fun _ h => h.1.1.1) subset_rfl fun _ _ => le_rfl))).mono (fun _ h => h) subset_rfl fun w hw => ?_
  obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
  have ho := hK w hw
  rw [missRest_succ hN]
  rw [← hν₁ _ (Sym2.mem_mk_left a' x), ← hν₁ _ (Sym2.mem_mk_left a' x'), ← hν _ (Sym2.mem_mk_left a x), ← hν _ (Sym2.mem_mk_left a x')] at hxx
  have f1 := R.lim hN ho h.right hx.left (l h.right hx.left)
  have f2 := R.lim hN ho h.right hx.right (l h.right hx.right)
  have f3 := R.lim hN ho h.left hx.left (l h.left hx.left)
  have f4 := R.lim hN ho h.left hx.right (l h.left hx.right)
  rcases (R.spec hN ho h hx).2 with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> linarith

/-- **Home from both ports, a cut with all links, next part with a door.** -/
theorem two_door (hN : i < N) (hf : k i = .full) (hω : ω i ≤ ω (i + 1)) (F : MissDoor G B lo hi N S p q A L Z ω H e (i + 1)) : MissTwo G B lo hi N S p q A L Z ω H e i := by
  intro a a' h Kn hK U T EA EB P
  obtain ⟨Q, p1, p2, hQ⟩ := P
  have o0 := R.pos i hN
  have l : ∀ {x y : V}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y := fun hx hy => R.all hN hf hx hy
  obtain ⟨b, b', hb⟩ : ∃ b b', GrowthPair p q (i + 1) b b' := ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩
  refine growth_look (R.mem hN.le h.left) fun ν => ?_
  by_cases hc : ν s(a, b) + ν s(a, b') - (EA - EB) / 2 ≤ 15349 / 5000 * ω i
  · refine growth_cross (R.link hN h.left hb.left (l h.left hb.left)) fun ν₂ => ?_
    refine (F b b' hb _ (fun w hw => hK w hw.1.1) (U ∪ S i) _ (R.via hN h hb.right (l h.left hb.right) (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl))).mono
      (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
    obtain ⟨⟨hw, hν⟩, -⟩ := hw
    have r := hQ w hw
    have y0 := (R.spec hN (hK w hw) h hb).1
    rw [missRest_succ hN]
    rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hc
    linarith
  · refine ((R.walk hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    have hc := not_le.1 hc
    -- the least of the three ways, for the weights that are known now
    have num : ∀ w, Kn w → (∀ e, a ∈ e → w e = ν e) → (∀ e, a' ∈ e → w e = ν₁ e) →
        (ν₁ s(a', b) + ν₁ s(a', b') + EB ≤ (EA + EB) / 2 + 2 * missCut G p q H ω i w + 5349 / 5000 * ω i ∨ ν₁ s(a', b) + ν s(a, b') + EA ≤ (EA + EB) / 2 + 2 * missCut G p q H ω i w + 5349 / 5000 * ω i ∨
          ν₁ s(a', b') + ν s(a, b) + EA ≤ (EA + EB) / 2 + 2 * missCut G p q H ω i w + 5349 / 5000 * ω i) := fun w hw hν hν₁ => by
      have ho := hK w hw
      rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hc
      rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b'), ← hν₁ _ (Sym2.mem_mk_left a' b), ← hν₁ _ (Sym2.mem_mk_left a' b')]
      have f1 := R.lim hN ho h.right hb.left (l h.right hb.left)
      have f2 := R.lim hN ho h.right hb.right (l h.right hb.right)
      have f3 := R.lim hN ho h.left hb.left (l h.left hb.left)
      have f4 := R.lim hN ho h.left hb.right (l h.left hb.right)
      rcases (R.spec hN ho h hb).2 with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · rcases le_total EA EB with h1 | h1
        · right; left; linarith
        · left; linarith
      · right; right; linarith
      · right; left; linarith
      · rcases le_total EA EB with h1 | h1
        · right; left; linarith
        · left; linarith
      · rcases le_total EA EB with h1 | h1
        · right; right; linarith
        · left; linarith
    -- a way over `x`, and back over `y` from the other port
    have go : ∀ {x x' z : V} {E₀ : ℝ}, GrowthPair p q (i + 1) x x' → (z = p i ∨ z = q i) → GrowthPlan G B Kn z e U (fun w => E₀ + Q w) →
        (∀ w, Kn w → (∀ e, a ∈ e → w e = ν e) → (∀ e, a' ∈ e → w e = ν₁ e) → w s(a', x) + w s(z, x') + E₀ ≤ (EA + EB) / 2 + 2 * missCut G p q H ω i w + 5349 / 5000 * ω i) →
        GrowthPlan G B (fun w => (Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) a' e (U ∪ (Finset.Icc (i + 1) N).biUnion S)
          fun w => T w + missRest G N p q A L Z ω H i w - growthThru (A i) (middleW (L i)) (Z i) w := fun {x x' z E₀} hx hz P₀ hle => by
      refine growth_cross (R.link hN h.right hx.left (l h.right hx.left)) fun ν₂ => ?_
      refine (F x x' hx _ (fun w hw => hK w hw.1.1.1) U _ (R.cross hN hz hx.right (l hz hx.right) (P₀.mono (fun _ h => h.1.1.1) subset_rfl fun _ _ => le_rfl))).mono (fun _ h => h) subset_rfl fun w hw => ?_
      obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
      have r := hQ w hw
      have := hle w hw hν hν₁
      rw [missRest_succ hN]
      linarith
    by_cases c1 : ν₁ s(a', b) + ν₁ s(a', b') + EB ≤ ν₁ s(a', b) + ν s(a, b') + EA ∧ ν₁ s(a', b) + ν₁ s(a', b') + EB ≤ ν₁ s(a', b') + ν s(a, b) + EA
    · refine go hb h.right p2 fun w hw hν hν₁ => ?_
      rw [hν₁ _ (Sym2.mem_mk_left a' b), hν₁ _ (Sym2.mem_mk_left a' b')]
      rcases num w hw hν hν₁ with h | h | h <;> linarith [c1.1, c1.2]
    by_cases c2 : ν₁ s(a', b) + ν s(a, b') + EA ≤ ν₁ s(a', b') + ν s(a, b) + EA
    · refine go hb h.left p1 fun w hw hν hν₁ => ?_
      rw [hν₁ _ (Sym2.mem_mk_left a' b), hν _ (Sym2.mem_mk_left a b')]
      rcases num w hw hν hν₁ with h | h | h
      · by_contra h4; exact c1 ⟨by linarith, by linarith⟩
      · exact h
      · linarith
    · refine go (miss_swap hb) h.left p1 fun w hw hν hν₁ => ?_
      rw [hν₁ _ (Sym2.mem_mk_left a' b'), hν _ (Sym2.mem_mk_left a b)]
      rcases num w hw hν hν₁ with h | h | h
      · by_contra h4; exact c1 ⟨by linarith, by linarith⟩
      · linarith
      · exact h

/-- **Home from both ports, a cut into one port.** -/
theorem two_into (hN : i < N) (hf : k i = .into) (F : MissOnce G B lo hi N S p q A L Z ω H e (i + 1)) (hω : ω (i + 1) ≤ ω i) : MissTwo G B lo hi N S p q A L Z ω H e i := by
  intro a a' h Kn hK U T EA EB P
  obtain ⟨Q, p1, p2, hQ⟩ := P
  have o0 := R.pos i hN
  obtain ⟨b, b', hb, hl⟩ : ∃ b b', GrowthPair p q (i + 1) b b' ∧ ∀ x, (x = p i ∨ x = q i) → G.Adj x b ∧ ¬ G.Adj x b' := by have := R.cut i hN; rwa [hf] at this
  have l1 := (hl a h.left).1
  have l2 := (hl a' h.right).1
  have val : ∀ w, GrowthOk G B lo hi w → 9 / 5 * ω i ≤ missCut G p q H ω i w ∨ missCut G p q H ω i w = w s(a, b) ∨ missCut G p q H ω i w = w s(a', b) := fun w hw => by
    rcases (R.spec hN hw h hb).2 with h3 | ⟨-, h3⟩ | ⟨h3, -⟩ | ⟨-, h3⟩ | ⟨h3, -⟩
    exacts [Or.inl h3, Or.inr (Or.inl h3), absurd h3 (hl a h.left).2, Or.inr (Or.inr h3), absurd h3 (hl a' h.right).2]
  refine growth_look (R.mem hN.le h.left) fun ν => ?_
  by_cases hc : ν s(a, b) ≤ 153 / 100 * ω i
  · refine growth_cross (R.link hN h.left hb.left l1) fun ν₂ => ?_
    have hK' : ∀ w, ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, b ∈ e → w e = ν₂ e) → GrowthOk G B lo hi w := fun w hw => hK w hw.1.1
    have hm : ∀ w, ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, b ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1
    refine (F b b' hb _ hK' (U ∪ S i) (fun w => min (ν s(a, b) + EB) (ν₂ s(a', b) + EA) + (Q w + growthThru (A i) (middleW (L i)) (Z i) w)) (miss_better ?_ ?_)).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
    · refine (R.via hN h hb.left l1 hK' (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a b)]; linarith
    · refine (R.via hN (miss_swap h) hb.left l2 hK' (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.2 _ (Sym2.mem_mk_right a' b)]; linarith
    · obtain ⟨⟨hw, hν⟩, hν₂⟩ := hw
      have ho := hK w hw
      have r := hQ w hw
      rw [missRest_succ hN]
      rw [← hν₂ _ (Sym2.mem_mk_right a' b), ← hν _ (Sym2.mem_mk_left a b)]
      rw [← hν _ (Sym2.mem_mk_left a b)] at hc
      have f1 := R.lim hN ho h.left hb.left l1
      have f2 := R.lim hN ho h.right hb.left l2
      have m1 := min_le_left (w s(a, b) + EB) (w s(a', b) + EA)
      have m2 := min_le_right (w s(a, b) + EB) (w s(a', b) + EA)
      rcases val w ho with h | h | h <;> linarith
  · refine ((R.walk hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    refine growth_cross (R.link hN h.right hb.left l2) fun ν₂ => ?_
    have hm : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, b ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1.1
    refine (F b b' hb _ (fun w hw => hK w (hm w hw)) U (fun w => min (ν₁ s(a', b) + EB) (ν s(a, b) + EA) + Q w) (miss_better ?_ ?_)).mono (fun _ h => h) subset_rfl fun w hw => ?_
    · refine (R.cross hN h.right hb.left l2 (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a' b)]; linarith
    · refine (R.cross hN h.left hb.left l1 (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.1.2 _ (Sym2.mem_mk_left a b)]; linarith
    · obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
      have ho := hK w hw
      have r := hQ w hw
      rw [missRest_succ hN]
      rw [← hν₁ _ (Sym2.mem_mk_left a' b), ← hν _ (Sym2.mem_mk_left a b)]
      rw [← hν _ (Sym2.mem_mk_left a b)] at hc
      have hc := not_le.1 hc
      have f1 := R.lim hN ho h.left hb.left l1
      have f2 := R.lim hN ho h.right hb.left l2
      have m1 := min_le_left (w s(a', b) + EB) (w s(a, b) + EA)
      have m2 := min_le_right (w s(a', b) + EB) (w s(a, b) + EA)
      rcases val w ho with h | h | h <;> linarith

/-- **Home from both ports, a cut that is a pair of links.** -/
theorem two_pair (hN : i < N) (hf : k i = .pair) (F : MissTwo G B lo hi N S p q A L Z ω H e (i + 1)) : MissTwo G B lo hi N S p q A L Z ω H e i := by
  intro a a' h Kn hK U T EA EB P
  obtain ⟨Q, p1, p2, hQ⟩ := P
  have o0 := R.pos i hN
  obtain ⟨b, b', hb, l1, l2, l3, l4⟩ : ∃ b b', GrowthPair p q (i + 1) b b' ∧ G.Adj a b ∧ G.Adj a' b' ∧ ¬ G.Adj a b' ∧ ¬ G.Adj a' b := by
    have := R.cut i hN
    rw [hf] at this
    obtain ⟨x, x', y, y', h1, h2, h3, h4, h5, h6⟩ := this
    rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨y, y', h2, h3, h4, h5, h6⟩, ⟨y', y, miss_swap h2, h4, h3, h6, h5⟩]
  have val : ∀ w, GrowthOk G B lo hi w → 9 / 5 * ω i ≤ missCut G p q H ω i w ∨ missCut G p q H ω i w = w s(a, b) ∨ missCut G p q H ω i w = w s(a', b') := fun w hw => by
    rcases (R.spec hN hw h hb).2 with h3 | ⟨-, h3⟩ | ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨-, h3⟩
    exacts [Or.inl h3, Or.inr (Or.inl h3), absurd h3 l3, absurd h3 l4, Or.inr (Or.inr h3)]
  refine growth_look (R.mem hN.le h.left) fun ν => ?_
  by_cases hc : ν s(a, b) ≤ 3 / 2 * ω i
  · refine growth_cross (R.link hN h.left hb.left l1) fun ν₂ => ?_
    have hK' : ∀ w, ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, b ∈ e → w e = ν₂ e) → GrowthOk G B lo hi w := fun w hw => hK w hw.1.1
    have hm : ∀ w, ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, b ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1
    let g : ℝ := 221 / 100 * ω i - ν s(a, b)
    let Q' : (Sym2 V → ℝ) → ℝ := fun w => Q w + growthThru (A i) (middleW (L i)) (Z i) w + max 0 (w s(a', b') - g)
    refine (F b b' hb _ hK' (U ∪ S i) (fun w => Q' w + ((ν s(a, b) + EB) + (g + EA)) / 2) (ν s(a, b) + EB) (g + EA) ⟨Q', ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
    · refine (R.via hN h hb.left l1 hK' (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a b)]
      have := le_max_left 0 (w s(a', b') - g)
      simp only [Q']; linarith
    · refine (R.via hN (miss_swap h) hb.right l2 hK' (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      have := le_max_right 0 (w s(a', b') - g)
      simp only [Q']; linarith
    · obtain ⟨⟨hw, hν⟩, -⟩ := hw
      have ho := hK w hw
      have r := hQ w hw
      rw [missRest_succ hN]
      simp only [Q', g]
      rw [← hν _ (Sym2.mem_mk_left a b)]
      rw [← hν _ (Sym2.mem_mk_left a b)] at hc
      have f2 := R.lim hN ho h.right hb.right l2
      obtain ⟨k1, k2⟩ := miss_pair_skip o0 hc f2.2 (R.spec hN ho h hb).1 (val w ho)
      rcases max_choice 0 (w s(a', b') - (221 / 100 * ω i - w s(a, b))) with e | e <;> rw [e] <;> linarith
  · refine ((R.walk hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    refine growth_cross (R.link hN h.right hb.right l2) fun ν₂ => ?_
    have hm : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, b' ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1.1
    refine (F b' b (miss_swap hb) _ (fun w hw => hK w (hm w hw)) U (fun w => Q w + ((ν₁ s(a', b') + EB) + (ν s(a, b) + EA)) / 2) (ν₁ s(a', b') + EB) (ν s(a, b) + EA) ⟨Q, ?_, ?_, fun _ _ => le_rfl⟩).mono
      (fun _ h => h) subset_rfl fun w hw => ?_
    · refine (R.cross hN h.right hb.right l2 (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a' b')]; linarith
    · refine (R.cross hN h.left hb.left l1 (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.1.2 _ (Sym2.mem_mk_left a b)]; linarith
    · obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
      have ho := hK w hw
      have r := hQ w hw
      rw [missRest_succ hN]
      rw [← hν₁ _ (Sym2.mem_mk_left a' b'), ← hν _ (Sym2.mem_mk_left a b)]
      rw [← hν _ (Sym2.mem_mk_left a b)] at hc
      have hc := not_le.1 hc
      have f1 := R.lim hN ho h.left hb.left l1
      have f2 := R.lim hN ho h.right hb.right l2
      rcases val w ho with h | h | h <;> linarith

/-- **Home from both ports, a cut with all links, next part open.** -/
theorem two_full (hN : i < N) (hf : k i = .full) (F : MissTwo G B lo hi N S p q A L Z ω H e (i + 1)) : MissTwo G B lo hi N S p q A L Z ω H e i := by
  intro a a' h Kn hK U T EA EB P
  obtain ⟨Q, p1, p2, hQ⟩ := P
  have o0 := R.pos i hN
  have l : ∀ {x y : V}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y := fun hx hy => R.all hN hf hx hy
  refine growth_look (R.mem hN.le h.left) fun ν => ?_
  obtain ⟨b, b', hb, hbb⟩ := growth_pick p q (i + 1) a ν
  by_cases hc : ν s(a, b) ≤ 178 / 125 * ω i
  · refine growth_cross (R.link hN h.left hb.left (l h.left hb.left)) fun ν₂ => ?_
    have hK' : ∀ w, ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, b ∈ e → w e = ν₂ e) → GrowthOk G B lo hi w := fun w hw => hK w hw.1.1
    have hm : ∀ w, ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, b ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1
    let g : ℝ := missGuess (ω i) EA EB (ν s(a, b)) (ν s(a, b')) (ν₂ s(a', b))
    let Q' : (Sym2 V → ℝ) → ℝ := fun w => Q w + growthThru (A i) (middleW (L i)) (Z i) w + max 0 (min (ν s(a, b') + EB) (w s(a', b') + EA) - g)
    refine (F b b' hb _ hK' (U ∪ S i) (fun w => Q' w + (min (ν s(a, b) + EB) (ν₂ s(a', b) + EA) + g) / 2) (min (ν s(a, b) + EB) (ν₂ s(a', b) + EA)) g ⟨Q', miss_better ?_ ?_, ?_, fun _ _ => le_rfl⟩).mono
      (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
    · refine (R.via hN h hb.left (l h.left hb.left) hK' (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a b)]
      have := le_max_left 0 (min (ν s(a, b') + EB) (w s(a', b') + EA) - g)
      simp only [Q']; linarith
    · refine (R.via hN (miss_swap h) hb.left (l h.right hb.left) hK' (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.2 _ (Sym2.mem_mk_right a' b)]
      have := le_max_left 0 (min (ν s(a, b') + EB) (w s(a', b') + EA) - g)
      simp only [Q']; linarith
    · refine growth_look (R.mem hN hb.right) fun ν₃ => ?_
      have hK₃ : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, b ∈ e → w e = ν₂ e) ∧ ∀ e, b' ∈ e → w e = ν₃ e) → Kn w := fun w hw => hw.1.1.1
      refine (miss_better (x := ν s(a, b') + EB) (y := ν₃ s(a', b') + EA) (Q := fun w => Q w + growthThru (A i) (middleW (L i)) (Z i) w) ?_ ?_).mono (fun _ h => h) subset_rfl fun w hw => ?_
      · refine (R.via hN h hb.right (l h.left hb.right) (fun w hw => hK w (hK₃ w hw)) (p2.mono hK₃ subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.1.2 _ (Sym2.mem_mk_left a b')]; linarith
      · refine (R.via hN (miss_swap h) hb.right (l h.right hb.right) (fun w hw => hK w (hK₃ w hw)) (p1.mono hK₃ subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.2 _ (Sym2.mem_mk_right a' b')]; linarith
      · rw [← hw.2 _ (Sym2.mem_mk_right a' b')]
        have := le_max_right 0 (min (ν s(a, b') + EB) (w s(a', b') + EA) - g)
        simp only [Q']; linarith
    · obtain ⟨⟨hw, hν⟩, hν₂⟩ := hw
      have ho := hK w hw
      have r := hQ w hw
      rw [missRest_succ hN]
      simp only [Q', g]
      rw [← hν₂ _ (Sym2.mem_mk_right a' b), ← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')]
      rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
      rw [← hν _ (Sym2.mem_mk_left a b)] at hc
      have f2 := R.lim hN ho h.left hb.right (l h.left hb.right)
      have f3 := R.lim hN ho h.right hb.left (l h.right hb.left)
      have f4 := R.lim hN ho h.right hb.right (l h.right hb.right)
      obtain ⟨y0, hy⟩ := R.spec hN ho h hb
      have hy : 9 / 5 * ω i ≤ missCut G p q H ω i w ∨ w s(a, b) ≤ missCut G p q H ω i w ∨ missCut G p q H ω i w = w s(a', b) ∨ missCut G p q H ω i w = w s(a', b') := by
        rcases hy with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
        exacts [Or.inl h, Or.inr (Or.inl h.ge), Or.inr (Or.inl (h ▸ hbb)), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
      obtain ⟨k1, k2⟩ := miss_skip (A := EA) (B := EB) o0 hc f2.2 f3.1 f4.1 f4.2 y0 hy
      rcases max_choice 0 (min (w s(a, b') + EB) (w s(a', b') + EA) - missGuess (ω i) EA EB (w s(a, b)) (w s(a, b')) (w s(a', b))) with e | e <;> rw [e] <;> linarith
  · refine ((R.walk hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    obtain ⟨e₁, e₂, he, hee⟩ := growth_pick p q (i + 1) a' ν₁
    refine growth_cross (R.link hN h.right he.left (l h.right he.left)) fun ν₂ => ?_
    have hm : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, e₁ ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1.1
    have back : ∀ {x : V}, (x = p (i + 1) ∨ x = q (i + 1)) → GrowthPlan G B (fun w => ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, e₁ ∈ e → w e = ν₂ e) x e U
        fun w => min (ν₁ s(a', x) + EB) (ν s(a, x) + EA) + Q w := fun {x} hx => by
      refine miss_better ?_ ?_
      · refine (R.cross hN h.right hx (l h.right hx) (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.2 _ (Sym2.mem_mk_left a' x)]; linarith
      · refine (R.cross hN h.left hx (l h.left hx) (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.1.2 _ (Sym2.mem_mk_left a x)]; linarith
    refine (F e₁ e₂ he _ (fun w hw => hK w (hm w hw)) U (fun w => Q w + (min (ν₁ s(a', e₁) + EB) (ν s(a, e₁) + EA) + min (ν₁ s(a', e₂) + EB) (ν s(a, e₂) + EA)) / 2) _ _ ⟨Q, back he.left, back he.right, fun _ _ => le_rfl⟩).mono
      (fun _ h => h) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
    have ho := hK w hw
    have r := hQ w hw
    rw [missRest_succ hN]
    rw [← hν₁ _ (Sym2.mem_mk_left a' e₁), ← hν₁ _ (Sym2.mem_mk_left a' e₂), ← hν _ (Sym2.mem_mk_left a e₁), ← hν _ (Sym2.mem_mk_left a e₂)]
    rw [← hν₁ _ (Sym2.mem_mk_left a' e₁), ← hν₁ _ (Sym2.mem_mk_left a' e₂)] at hee
    rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
    rw [← hν _ (Sym2.mem_mk_left a b)] at hc
    have hc := (not_le.1 hc).le
    have f1 := R.lim hN ho h.right he.left (l h.right he.left)
    have f2 := R.lim hN ho h.right he.right (l h.right he.right)
    have f3 := R.lim hN ho h.left he.left (l h.left he.left)
    have f4 := R.lim hN ho h.left he.right (l h.left he.right)
    have g : 178 / 125 * ω i ≤ w s(a, e₁) ∧ 178 / 125 * ω i ≤ w s(a, e₂) := by
      rcases miss_pair_eq hb he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
    have hy : 9 / 5 * ω i ≤ missCut G p q H ω i w ∨ missCut G p q H ω i w = w s(a, e₁) ∨ missCut G p q H ω i w = w s(a, e₂) ∨ w s(a', e₁) ≤ missCut G p q H ω i w := by
      rcases (R.spec hN ho h he).2 with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h.ge)), Or.inr (Or.inr (Or.inr (h ▸ hee)))]
    have := miss_visit (A := EA) (B := EB) o0 g.1 g.2 f3.2 f4.2 f1.1 hee f2.2 hy
    linarith

/-- **Home from both ports, a cut with three links, next cut with all links.**  The robot leaves the part out if one known way home is cheap enough, and otherwise visits it; behind the cut it uses one way home or both. -/
theorem two_three (hN : i < N) (hf : k i = .three) (F1 : MissTwo G B lo hi N S p q A L Z ω H e (i + 1)) (F2 : MissOnce G B lo hi N S p q A L Z ω H e (i + 1)) (hω : ω (i + 1) ≤ ω i) :
    MissTwo G B lo hi N S p q A L Z ω H e i := by
  intro a a' h Kn hK U T EA EB P
  obtain ⟨Q, p1, p2, hQ⟩ := P
  have o0 := R.pos i hN
  obtain ⟨x, x', y, y', h1, hb, l1, l2, l3, l4⟩ : ∃ a a' b b', GrowthPair p q i a a' ∧ GrowthPair p q (i + 1) b b' ∧ G.Adj a b ∧ G.Adj a b' ∧ G.Adj a' b ∧ ¬ G.Adj a' b' := by have := R.cut i hN; rwa [hf] at this
  have val : ∀ w, GrowthOk G B lo hi w → ω i ≤ missCut G p q H ω i w ∧
      (9 / 5 * ω i ≤ missCut G p q H ω i w ∨ missCut G p q H ω i w = w s(x, y) ∨ missCut G p q H ω i w = w s(x, y') ∨ missCut G p q H ω i w = w s(x', y)) := fun w hw => by
    obtain ⟨y0, h3⟩ := R.spec hN hw h1 hb
    refine ⟨y0, ?_⟩
    rcases h3 with h3 | ⟨-, h3⟩ | ⟨-, h3⟩ | ⟨-, h3⟩ | ⟨h3, -⟩
    exacts [Or.inl h3, Or.inr (Or.inl h3), Or.inr (Or.inr (Or.inl h3)), Or.inr (Or.inr (Or.inr h3)), absurd h3 l4]
  -- a part left out, and one way home over the link that was used
  have back : ∀ {b b' : V}, GrowthPair p q (i + 1) b b' → G.Adj a b → ∀ ν : Sym2 V → ℝ, ν s(a, b) + (ν s(a, b) + EB) + 11 / 100 * ω i ≤ (EA + EB) / 2 + 2 * ω i + 4799 / 5000 * ω i →
      GrowthPlan G B (fun w => Kn w ∧ ∀ e, a ∈ e → w e = ν e) a e (U ∪ (Finset.Icc i N).biUnion S) fun w => T w + missRest G N p q A L Z ω H i w := fun {b b'} hb hab ν hc => by
    refine growth_cross (R.link hN h.left hb.left hab) fun ν₂ => ?_
    refine (F2 b b' hb _ (fun w hw => hK w hw.1.1) (U ∪ S i) _ (R.via hN h hb.left hab (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl))).mono
      (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
    obtain ⟨⟨hw, hν⟩, -⟩ := hw
    have r := hQ w hw
    have y0 := (val w (hK w hw)).1
    rw [missRest_succ hN]
    rw [← hν _ (Sym2.mem_mk_left a b)] at hc
    linarith
  refine growth_look (R.mem hN.le h.left) fun ν => ?_
  rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- the port of entry has two links
    by_cases hc : ν s(a, y') + (ν s(a, y') + EB) + 11 / 100 * ω i ≤ (EA + EB) / 2 + 2 * ω i + 4799 / 5000 * ω i
    · exact back (miss_swap hb) l2 ν hc
    have hc := not_le.1 hc
    by_cases hx : ν s(a, y) ≤ 153 / 100 * ω i
    · refine growth_cross (R.link hN h.left hb.left l1) fun ν₂ => ?_
      have hK' : ∀ w, ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, y ∈ e → w e = ν₂ e) → GrowthOk G B lo hi w := fun w hw => hK w hw.1.1
      have hm : ∀ w, ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, y ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1
      refine (F2 y y' hb _ hK' (U ∪ S i) (fun w => min (ν s(a, y) + EB) (ν₂ s(a', y) + EA) + (Q w + growthThru (A i) (middleW (L i)) (Z i) w)) (miss_better ?_ ?_)).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
      · refine (R.via hN h hb.left l1 hK' (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.2 _ (Sym2.mem_mk_left a y)]; linarith
      · refine (R.via hN (miss_swap h) hb.left l3 hK' (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.2 _ (Sym2.mem_mk_right a' y)]; linarith
      · obtain ⟨⟨hw, hν⟩, hν₂⟩ := hw
        have ho := hK w hw
        have r := hQ w hw
        rw [missRest_succ hN]
        rw [← hν₂ _ (Sym2.mem_mk_right a' y), ← hν _ (Sym2.mem_mk_left a y)]
        rw [← hν _ (Sym2.mem_mk_left a y')] at hc
        rw [← hν _ (Sym2.mem_mk_left a y)] at hx
        obtain ⟨y0, hy⟩ := val w ho
        have := miss_three_skip o0 hc (R.lim hN ho h.left hb.left l1).1 hx (R.lim hN ho h.right hb.left l3).2 hy y0
        linarith
    · have hx := (not_le.1 hx).le
      refine ((R.walk hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
      refine growth_cross (R.link hN h.right hb.left l3) fun ν₂ => ?_
      have hm : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, y ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1.1
      let g : ℝ := min (ν₁ s(a', y) + EB) (ν s(a, y) + EA)
      have b1 : GrowthPlan G B (fun w => ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, y ∈ e → w e = ν₂ e) y e U fun w => g + Q w := by
        refine miss_better ?_ ?_
        · refine (R.cross hN h.right hb.left l3 (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
          rw [hw.1.2 _ (Sym2.mem_mk_left a' y)]; linarith
        · refine (R.cross hN h.left hb.left l1 (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
          rw [hw.1.1.2 _ (Sym2.mem_mk_left a y)]; linarith
      have num : ∀ w, Kn w → (∀ e, a ∈ e → w e = ν e) → (∀ e, a' ∈ e → w e = ν₁ e) →
          (ν₁ s(a', y) + g + 11 / 100 * ω i ≤ (EA + EB) / 2 + 2 * missCut G p q H ω i w + 4799 / 5000 * ω i ∨ ν₁ s(a', y) + (g + (ν s(a, y') + EA)) / 2 ≤ (EA + EB) / 2 + 2 * missCut G p q H ω i w + 4799 / 5000 * ω i) := fun w hw hν hν₁ => by
        have ho := hK w hw
        simp only [g]
        rw [← hν _ (Sym2.mem_mk_left a y')] at hc ⊢
        rw [← hν _ (Sym2.mem_mk_left a y)] at hx ⊢
        rw [← hν₁ _ (Sym2.mem_mk_left a' y)]
        exact miss_three_rich o0 hc hx (R.lim hN ho h.left hb.left l1).2 (R.lim hN ho h.left hb.right l2).2 (R.lim hN ho h.right hb.left l3).1 (R.lim hN ho h.right hb.left l3).2 (val w ho).2
      by_cases c : g + 11 / 100 * ω i ≤ (g + (ν s(a, y') + EA)) / 2
      · refine (F2 y y' hb _ (fun w hw => hK w (hm w hw)) U _ b1).mono (fun _ h => h) subset_rfl fun w hw => ?_
        obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
        have r := hQ w hw
        rw [missRest_succ hN, hν₁ _ (Sym2.mem_mk_left a' y)]
        rcases num w hw hν hν₁ with h | h <;> linarith
      · have c := not_le.1 c
        refine (F1 y y' hb _ (fun w hw => hK w (hm w hw)) U (fun w => Q w + (g + (ν s(a, y') + EA)) / 2) g (ν s(a, y') + EA) ⟨Q, b1, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) subset_rfl fun w hw => ?_
        · refine (R.cross hN h.left hb.right l2 (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
          rw [hw.1.1.2 _ (Sym2.mem_mk_left a y')]; linarith
        · obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
          have r := hQ w hw
          rw [missRest_succ hN, hν₁ _ (Sym2.mem_mk_left a' y)]
          rcases num w hw hν hν₁ with h | h <;> linarith
  · -- the port of entry has one link
    by_cases hc : ν s(a, y) + (ν s(a, y) + EB) + 11 / 100 * ω i ≤ (EA + EB) / 2 + 2 * ω i + 4799 / 5000 * ω i
    · exact back hb l3 ν hc
    have hc := not_le.1 hc
    refine ((R.walk hN.le h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    let g : ℝ := min (ν₁ s(a', y) + EB) (ν s(a, y) + EA)
    have b1 : ∀ K' : (Sym2 V → ℝ) → Prop, (∀ w, K' w → (Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) → GrowthPlan G B K' y e U fun w => g + Q w := fun K' hm => by
      refine miss_better ?_ ?_
      · refine (R.cross hN h.right hb.left l1 (p2.mono (fun w hw => (hm w hw).1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [(hm w hw).2 _ (Sym2.mem_mk_left a' y)]; linarith
      · refine (R.cross hN h.left hb.left l3 (p1.mono (fun w hw => (hm w hw).1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [(hm w hw).1.2 _ (Sym2.mem_mk_left a y)]; linarith
    have num : ∀ w, Kn w → (∀ e, a ∈ e → w e = ν e) → (∀ e, a' ∈ e → w e = ν₁ e) →
        (ν₁ s(a', y) + g + 11 / 100 * ω i ≤ (EA + EB) / 2 + 2 * missCut G p q H ω i w + 4799 / 5000 * ω i ∨ ν₁ s(a', y') + ((ν₁ s(a', y') + EB) + g) / 2 ≤ (EA + EB) / 2 + 2 * missCut G p q H ω i w + 4799 / 5000 * ω i) := fun w hw hν hν₁ => by
      have ho := hK w hw
      simp only [g]
      rw [← hν _ (Sym2.mem_mk_left a y)] at hc ⊢
      rw [← hν₁ _ (Sym2.mem_mk_left a' y), ← hν₁ _ (Sym2.mem_mk_left a' y')]
      have f1 := R.lim hN ho h.right hb.left l1
      have f2 := R.lim hN ho h.right hb.right l2
      refine miss_three_poor o0 hc (R.lim hN ho h.left hb.left l3).2 f1.1 f1.2 f2.1 f2.2 ?_
      rcases (val w ho).2 with h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inl h)]
    by_cases c : ν₁ s(a', y) + g + 11 / 100 * ω i ≤ ν₁ s(a', y') + ((ν₁ s(a', y') + EB) + g) / 2
    · refine growth_cross (R.link hN h.right hb.left l1) fun ν₂ => ?_
      refine (F2 y y' hb _ (fun w hw => hK w hw.1.1.1) U _ (b1 _ fun w hw => hw.1)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
      have r := hQ w hw
      rw [missRest_succ hN, hν₁ _ (Sym2.mem_mk_left a' y)]
      rcases num w hw hν hν₁ with h | h <;> linarith
    · have c := not_le.1 c
      refine growth_cross (R.link hN h.right hb.right l2) fun ν₂ => ?_
      refine (F1 y' y (miss_swap hb) _ (fun w hw => hK w hw.1.1.1) U (fun w => Q w + ((ν₁ s(a', y') + EB) + g) / 2) (ν₁ s(a', y') + EB) g ⟨Q, ?_, b1 _ fun w hw => hw.1, fun _ _ => le_rfl⟩).mono (fun _ h => h) subset_rfl fun w hw => ?_
      · refine (R.cross hN h.right hb.right l2 (p2.mono (fun w hw => hw.1.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.2 _ (Sym2.mem_mk_left a' y')]; linarith
      · obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
        have r := hQ w hw
        rw [missRest_succ hN, hν₁ _ (Sym2.mem_mk_left a' y')]
        rcases num w hw hν hν₁ with h | h <;> linarith

/-- **There and back.** -/
theorem turn (e : V) : ∀ d i, i + d = N → ((i < N → ¬ (k i).Shut) → MissTwo G B lo hi N S p q A L Z ω H e i) ∧ (i < N → k i = .full → MissOnce G B lo hi N S p q A L Z ω H e i) ∧
    (i < N → (k i).Shut → MissDoor G B lo hi N S p q A L Z ω H e i)
  | 0, i, hd => by
    obtain rfl : i = N := by omega
    exact ⟨fun _ => R.two_last, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  | d + 1, i, hd => by
    have hN : i < N := by omega
    obtain ⟨F1, F2, F3⟩ := turn e d (i + 1) (by omega)
    have nx : (k i).Sided → ∀ h : i + 1 < N, k (i + 1) = .full ∧ ω (i + 1) ≤ ω i := fun hs h => R.next i h hs
    have op : (k i).Sided → i + 1 < N → ¬ (k (i + 1)).Shut := fun hs h h' => by
      rw [(nx hs h).1] at h'; rcases h' with h' | h' <;> cases h'
    refine ⟨fun ho => ?_, fun _ hf => ?_, fun _ hs => R.door_step hN hs (F1 (op (Or.inr (hs.imp id Or.inl)))) fun h => F2 h (nx (Or.inr (hs.imp id Or.inl)) h).1⟩
    · by_cases h1 : i + 1 < N ∧ (k (i + 1)).Shut
      · obtain ⟨h2, h3⟩ := R.prev i h1.1 (Or.inr (h1.2.imp id Or.inl))
        exact R.two_door hN h2 h3 (F3 h1.1 h1.2)
      · have F1 := F1 fun h2 h3 => h1 ⟨h2, h3⟩
        match hk : k i with
        | .full => exact R.two_full hN hk F1
        | .pair => exact R.two_pair hN hk F1
        | .into =>
          have hs : (k i).Sided := Or.inl hk
          have h4 : i + 1 < N := by
            by_contra h4
            obtain rfl : N = i + 1 := by omega
            have := R.cut i hN
            rw [hk] at this
            obtain ⟨b, b', hb, hl⟩ := this
            obtain ⟨rfl, rfl⟩ := R.pair_last hb
            exact (hl _ (Or.inl rfl)).2 (hl _ (Or.inl rfl)).1
          exact R.two_into hN hk (F2 h4 (nx hs h4).1) (nx hs h4).2
        | .out => exact absurd (Or.inl hk) (ho hN)
        | .one => exact absurd (Or.inr hk) (ho hN)
        | .three =>
          have hs : (k i).Sided := Or.inr (Or.inr (Or.inr hk))
          have h4 : i + 1 < N := by
            by_contra h4
            obtain rfl : N = i + 1 := by omega
            have := R.cut i hN
            rw [hk] at this
            obtain ⟨x, x', y, y', -, hb, -, -, l3, l4⟩ := this
            obtain ⟨rfl, rfl⟩ := R.pair_last hb
            exact l4 l3
          exact R.two_three hN hk F1 (F2 h4 (nx hs h4).1) (nx hs h4).2
    · by_cases h1 : i + 1 < N ∧ (k (i + 1)).Shut
      · exact R.once_door hN hf (R.prev i h1.1 (Or.inr (h1.2.imp id Or.inl))).2 (F3 h1.1 h1.2)
      · exact R.once_two hN hf (F1 fun h2 h3 => h1 ⟨h2, h3⟩)

end MissRow

end Back

/-! ## A row with missing links is a part, online -/

section Join

variable [DecidableEq V]

/-- What a round trip through a row costs more than `2 Z - A / 5000`: `24/25` of the cuts, less the reserves of the parts, and at least `0`. -/
noncomputable def missLoop (N : ℕ) (L ω : ℕ → ℝ) : ℝ := max 0 (24 / 25 * ∑ j ∈ Finset.range N, ω j - 2 / 3 * ∑ j ∈ Finset.range (N + 1), L j)

omit [DecidableEq V] in
theorem miss_pair_rev {j : ℕ} (h : GrowthPair p q j a a') (hj : N - i = j) : GrowthPair (fun j => q (N - j)) (fun j => p (N - j)) i a a' := by
  subst hj; exact Or.symm h

omit [DecidableEq V] in
theorem miss_cut_rev {κ : MissKind} (hi' : i < N) (h : MissCut G p q (N - 1 - i) κ) : MissCut G (fun j => q (N - j)) (fun j => p (N - j)) i κ.rev := by
  have e1 : N - i = N - 1 - i + 1 := by omega
  have e2 : N - (i + 1) = N - 1 - i := by omega
  cases κ with
  | full =>
    intro x y hx hy
    simp only [e1, e2] at hx hy
    exact (h y x hy.symm hx.symm).symm
  | pair =>
    obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨b, b', a, a', miss_pair_rev h2 e1, miss_pair_rev h1 e2, h3.symm, h4.symm, fun h => h6 h.symm, fun h => h5 h.symm⟩
  | into =>
    obtain ⟨b, b', h1, h2⟩ := h
    refine ⟨b, b', miss_pair_rev h1 e1, fun y hy => ?_⟩
    simp only [e2] at hy
    exact ⟨(h2 y hy.symm).1.symm, fun h => (h2 y hy.symm).2 h.symm⟩
  | out =>
    obtain ⟨c, c', h1, h2⟩ := h
    refine ⟨c, c', miss_pair_rev h1 e2, fun x hx => ?_⟩
    simp only [e1] at hx
    exact ⟨(h2 x hx.symm).1.symm, fun h => (h2 x hx.symm).2 h.symm⟩
  | one =>
    obtain ⟨c, c', b, b', h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨b, b', c, c', miss_pair_rev h2 e1, miss_pair_rev h1 e2, h3.symm, fun h => h5 h.symm, fun h => h4 h.symm, fun h => h6 h.symm⟩
  | three =>
    obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨b, b', a, a', miss_pair_rev h2 e1, miss_pair_rev h1 e2, h3.symm, h5.symm, h4.symm, fun h => h6 h.symm⟩

theorem MissKind.sided_rev {κ : MissKind} (h : κ.rev.Sided) : κ.Sided := by
  cases κ <;> simp_all [MissKind.rev, MissKind.Sided]

omit [DecidableEq V] in
/-- **The row read from the other end.** -/
theorem MissRow.rev (R : MissRow G B lo hi N S p q A L Z ω k H) : MissRow G B lo hi N (fun j => S (N - j)) (fun j => q (N - j)) (fun j => p (N - j))
    (fun j => A (N - j)) (fun j => L (N - j)) (fun j => Z (N - j)) (fun j => ω (N - 1 - j)) (fun j => (k (N - 1 - j)).rev) H where
  run i _ := by
    have h := R.run (N - i) (Nat.sub_le _ _)
    exact ⟨h.memq, h.memp, h.posA, h.posW, h.posL, h.back, h.thru, h.pool, h.loop⟩
  sub i _ := R.sub _ (Nat.sub_le _ _)
  first := by simpa using R.last.symm
  last := by simpa using R.first.symm
  pos i hi := R.pos _ (by omega)
  cut i hi := miss_cut_rev hi (R.cut _ (by omega))
  range i hi x y hx hy hxy := by
    have e1 : N - i = N - 1 - i + 1 := by omega
    have e2 : N - (i + 1) = N - 1 - i := by omega
    simp only [e1, e2] at hx hy
    rw [Sym2.eq_swap (a := x)]
    exact R.range (N - 1 - i) (by omega) y x hy.symm hx.symm hxy.symm
  next i hi h := by
    have e : N - 1 - i = N - 1 - (i + 1) + 1 := by omega
    have := R.prev (N - 1 - (i + 1)) (by omega) (e ▸ MissKind.sided_rev h)
    exact ⟨by rw [this.1]; rfl, by rw [e]; exact this.2⟩
  prev i hi h := by
    have e : N - 1 - i = N - 1 - (i + 1) + 1 := by omega
    have := R.next (N - 1 - (i + 1)) (by omega) (MissKind.sided_rev h)
    exact ⟨by rw [e, this.1]; rfl, by rw [e]; exact this.2⟩
  cap i hi := R.cap _ (by omega)

omit [DecidableEq V] in
theorem miss_low_rev : missLow G N (fun j => q (N - j)) (fun j => p (N - j)) H (fun j => ω (N - 1 - j)) (fun j => Z (N - j)) = missLow G N p q H ω Z := by
  funext w
  rw [missLow, missLow, growth_sum_rev N fun j => Z j w, ← Finset.sum_range_reflect (fun j => missCut G p q H ω j w) N]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [missCut, missCut, firstCut, firstCut, growthCut_rev p q (Finset.mem_range.1 hj)]; rfl)

/-- From the first node of a row to the last one: the row keeps the reserve `2/3 missLoop`. -/
theorem MissRow.total (R : MissRow G B lo hi N S p q A L Z ω k H) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S)
    (growthThru (growthAll N A ω) (middleW (missLoop N L ω)) (missLow G N p q H ω Z)) := by
  obtain ⟨θ, hθ, e⟩ : ∃ θ : ℝ, (θ = 0 ∨ θ = 1) ∧ missLoop N L ω = θ * (24 / 25 * ∑ j ∈ Finset.range N, ω j - 2 / 3 * ∑ j ∈ Finset.range (N + 1), L j) := by
    unfold missLoop
    rcases max_choice 0 (24 / 25 * ∑ j ∈ Finset.range N, ω j - 2 / 3 * ∑ j ∈ Finset.range (N + 1), L j) with h | h
    exacts [⟨0, Or.inl rfl, by rw [h, zero_mul]⟩, ⟨1, Or.inr rfl, by rw [h, one_mul]⟩]
  refine ((R.onward hθ N 0 (by omega)).1 R.open_zero _ _ (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) (growth_nodes_Icc N S).le fun w _ => le_of_eq ?_
  simp only [missOn, growthThru, middleW, e, growthAll, missLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- A round trip through a row. -/
theorem MissRow.circle (R : MissRow G B lo hi N S p q A L Z ω k H) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S)
    fun w => 2 * missLow G N p q H ω Z w - growthAll N A ω / 5000 + missLoop N L ω := by
  have hB : p 0 ∈ B := R.mem (Nat.zero_le _) (Or.inl rfl)
  have st : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) ∅ fun _ => 0 := growth_stay hB (by simp) fun _ _ => le_rfl
  refine ((R.turn (p 0) N 0 (by omega)).1 R.open_zero (p 0) (p 0) (Or.inl ⟨rfl, R.first⟩) _ (fun w hw => hw) ∅ (fun _ => 0) 0 0 (MissPast.single st)).mono (fun _ h => h)
    (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w _ => ?_
  have h : 24 / 25 * ∑ j ∈ Finset.range N, ω j - 2 / 3 * ∑ j ∈ Finset.range (N + 1), L j ≤ missLoop N L ω := le_max_right _ _
  refine le_trans (le_of_eq ?_) (add_le_add_right h _)
  simp only [missRest, growthThru, middleW, growthAll, missLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- **A row with missing links is a part**, online. -/
theorem MissRow.join (R : MissRow G B lo hi N S p q A L Z ω k H) :
    MixedRun G B lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (middleW (missLoop N L ω)) (missLoop N L ω) (missLow G N p q H ω Z) := by
  have o0 : 0 ≤ ∑ j ∈ Finset.range N, ω j := Finset.sum_nonneg fun j hj => (R.pos j (Finset.mem_range.1 hj)).le
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), (R.run i hi).memp⟩
  have l0 : 0 ≤ missLoop N L ω := le_max_left _ _
  have t := R.rev.total
  have c := R.rev.circle
  have e : missLoop N (fun j => L (N - j)) (fun j => ω (N - 1 - j)) = missLoop N L ω := by
    unfold missLoop; rw [Finset.sum_range_reflect ω N, growth_sum_rev N L]
  simp only [firstLinks_nodes_rev, e, firstLinks_all_rev, miss_low_rev, Nat.sub_zero, Nat.sub_self, ← R.first, ← R.last] at t c
  exact ⟨mem 0 (Nat.zero_le _), mem N le_rfl, add_nonneg (Finset.sum_nonneg fun j hj => (R.run j (by have := Finset.mem_range.1 hj; omega)).posA) o0,
    mul_nonneg (by norm_num) l0, l0, R.total, t, R.circle, c⟩

end Join

end Online

/-! ## A row with missing links is a part, offline -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H ω : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ}

/-- **The layout of a row with missing links.**  Cut `i` has the links of the kind `k i`, with lower ends in `[ω i, 103/100 ω i]` in the instances below, and upper ends up to `103/50 ω i`.  `H i` is a lower
bound for the links into part `i` from outside, `H'` for those into the row.  A one-sided cut, or a cut with three links, stands between cuts with all links, which do not weigh more. -/
structure MissLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H ω : ℕ → ℝ) (k : ℕ → MissKind) (H' : ℝ) : Prop where
  some : 0 < N
  first : p 0 = q 0
  last : p N = q N
  pos : ∀ i < N, 0 < ω i
  cut : ∀ i < N, MissCut G p q i (k i)
  range : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → ω i ≤ lo s(x, y) ∧ hi s(x, y) ≤ 103 / 50 * ω i
  apart : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → Disjoint (S i) (S j)
  only : ∀ i j, i < j → j ≤ N → ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y → j = i + 1 ∧ (x = p i ∨ x = q i) ∧ (y = p j ∨ y = q j)
  heavy : ∀ i < N, H i ≤ ω i ∧ H (i + 1) ≤ ω i
  cap : ∀ i < N, 9 / 5 * ω i ≤ H'
  next : ∀ i, i + 1 < N → (k i).Sided → k (i + 1) = .full ∧ ω (i + 1) ≤ ω i
  prev : ∀ i, i + 1 < N → (k (i + 1)).Sided → k i = .full ∧ ω i ≤ ω (i + 1)

/-- **A layout without a condition on neighbouring cuts**: `MissLayout` without `next` and `prev`, and with any upper ends.  The offline bound needs no more (#7573). -/
structure MissFrame (G : SimpleGraph V) (lo : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H ω : ℕ → ℝ) (k : ℕ → MissKind) (H' : ℝ) : Prop where
  some : 0 < N
  first : p 0 = q 0
  last : p N = q N
  pos : ∀ i < N, 0 < ω i
  cut : ∀ i < N, MissCut G p q i (k i)
  low : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → ω i ≤ lo s(x, y)
  apart : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → Disjoint (S i) (S j)
  only : ∀ i j, i < j → j ≤ N → ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y → j = i + 1 ∧ (x = p i ∨ x = q i) ∧ (y = p j ∨ y = q j)
  heavy : ∀ i < N, H i ≤ ω i ∧ H (i + 1) ≤ ω i
  cap : ∀ i < N, 9 / 5 * ω i ≤ H'

omit [DecidableEq V] in
theorem MissLayout.frame (X : MissLayout G lo hi N S p q H ω k H') : MissFrame G lo N S p q H ω k H' :=
  ⟨X.some, X.first, X.last, X.pos, X.cut, fun i hi x y hx hy h => (X.range i hi x y hx hy h).1, X.apart, X.only, X.heavy, X.cap⟩

/-- The graph `G` with all links between the ports of neighbouring parts. -/
def missFill (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ ∃ i < N, ((x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1))) ∨ ((y = p i ∨ y = q i) ∧ (x = p (i + 1) ∨ x = q (i + 1))))
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) fun ⟨h1, i, hi, h2⟩ => ⟨h1.symm, i, hi, h2.symm⟩⟩
  loopless := ⟨fun x h => h.elim (fun h => G.loopless.irrefl x h) fun h => h.1 rfl⟩

/-- **A row with missing links is a part**, offline: `MixedLayout.off` for the graph with all links, in which every missing link weighs `2 ω`. -/
theorem MissFrame.off (X : MissFrame G lo N S p q H ω k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (h : ∀ i ≤ N, GrowthOff G (S i) lo hi (S i) (p i) (q i) (H i) (Z i)) (hZ : ∀ i ≤ N, MixedLocal G (S i) (Z i)) :
    GrowthOff G (growthNodes N S) lo hi (growthNodes N S) (p 0) (p N) H' (missLow G N p q H' ω Z) := by
  classical
  intro w hw r u f hr hf hmin hu
  obtain ⟨ρ, hρ⟩ : ∃ ρ : V → ℕ, ∀ i ≤ N, ∀ v ∈ S i, ρ v = i := by
    have key : ∀ v, ∃ j, ∀ i ≤ N, v ∈ S i → j = i := fun v => by
      by_cases hv : ∃ j ≤ N, v ∈ S j
      · obtain ⟨j, hj, hv⟩ := hv
        exact ⟨j, fun i hi hv' => by by_contra hne; exact Finset.disjoint_left.1 (X.apart j hj i hi hne) hv hv'⟩
      · exact ⟨0, fun i hi hv' => absurd ⟨i, hi, hv'⟩ hv⟩
    choose ρ hρ using key
    exact ⟨ρ, fun i hi v hv => hρ v i hi hv⟩
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ S i := fun hi hx => by
    rcases hx with rfl | rfl
    exacts [(hm _ hi).1, (hm _ hi).2]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i < N, 2 * ω i ≤ M := ⟨∑ j ∈ Finset.range N, 2 * ω j, fun i hi =>
    Finset.single_le_sum (f := fun j => 2 * ω j) (fun j hj => by have := X.pos j (Finset.mem_range.1 hj); positivity) (Finset.mem_range.2 hi)⟩
  let G' := missFill G N p q
  have sub : ∀ {x y}, G.Adj x y → G'.Adj x y := fun h => Or.inl h
  have same : ∀ {i x y}, i ≤ N → x ∈ S i → y ∈ S i → G'.Adj x y → G.Adj x y := fun {i x y} hi hx hy hxy => by
    rcases hxy with h | ⟨-, j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact h
    all_goals
      have e1 := hρ _ hj.le _ (port hj.le h1)
      have e2 := hρ _ hj _ (port hj h2)
      rw [hρ i hi _ (by assumption)] at e1 e2
      omega
  set lo₁ := mixedAt ρ H' lo fun i _ => ω i with hlo
  set hi₁ := mixedAt ρ H' hi fun i _ => 2 * ω i with hhi
  set w₁ := mixedAt ρ H' (missWeight G M w) fun i z => min z (2 * ω i) with hw₁
  have inn : ∀ {i x y}, i ≤ N → x ∈ S i → y ∈ S i → G.Adj x y → ∀ g c, mixedAt ρ H' g c s(x, y) = g s(x, y) := fun hi hx hy hxy g c =>
    mixedAt_in H' g c hxy.ne ((hρ _ hi _ hx).trans (hρ _ hi _ hy).symm)
  have cut : ∀ {i x y}, i < N → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → ∀ g c, mixedAt ρ H' g c s(x, y) = c i (g s(x, y)) := fun hi hx hy g c =>
    mixedAt_cut H' g c (hρ _ hi.le _ (port hi.le hx)) (hρ _ hi _ (port hi hy))
  have only : ∀ i j, i < j → j ≤ N → ∀ x ∈ S i, ∀ y ∈ S j, G'.Adj x y → j = i + 1 ∧ (x = p i ∨ x = q i) ∧ (y = p j ∨ y = q j) := fun i j hij hj x hx y hy hxy => by
    have rx := hρ i (by omega) x hx
    have ry := hρ j hj y hy
    rcases hxy with h | ⟨-, c, hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact X.only i j hij hj x hx y hy h
    · have e1 := hρ _ hc.le _ (port hc.le h1)
      have e2 := hρ _ hc _ (port hc h2)
      obtain rfl : i = c := by omega
      obtain rfl : j = i + 1 := by omega
      exact ⟨rfl, h1, h2⟩
    · have e1 := hρ _ hc.le _ (port hc.le h1)
      have e2 := hρ _ hc _ (port hc h2)
      omega
  have idx : ∀ {v}, v ∈ growthNodes N S → ∃ j ≤ N, v ∈ S j := fun hv => by
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.1 hv
    exact ⟨j, by have := Finset.mem_range.1 hj; omega, h⟩
  have low₁ : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → ω i ≤ missWeight G M w s(x, y) := fun i hi x y hx hy => by
    by_cases hxy : G.Adj x y
    · rw [missWeight_adj hxy]
      exact (X.low i hi x y hx hy hxy).trans (hw x y ⟨hxy, growth_sub hi.le S (port hi.le hx), growth_sub hi S (port hi hy)⟩).1
    · rw [missWeight_not hxy]; linarith [hM i hi, X.pos i hi]
  have ok : GrowthOk G' (growthNodes N S) lo₁ hi₁ w₁ := by
    have up : ∀ i j, i < j → j ≤ N → ∀ a ∈ S i, ∀ b ∈ S j, G'.Adj a b → lo₁ s(a, b) ≤ w₁ s(a, b) ∧ w₁ s(a, b) ≤ hi₁ s(a, b) := fun i j hij hj a ha b hb hab => by
      obtain ⟨rfl, ka, kb⟩ := only i j hij hj a ha b hb hab
      have hN : i < N := by omega
      rw [hlo, hhi, hw₁, cut hN ka kb, cut hN ka kb, cut hN ka kb]
      exact ⟨le_min (low₁ i hN a b ka kb) (by linarith [X.pos i hN]), min_le_right _ _⟩
    intro a b hab
    obtain ⟨i, hi, ha⟩ := idx hab.2.1
    obtain ⟨j, hj, hb⟩ := idx hab.2.2
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact up i j hij hj a ha b hb hab.1
    · have h := same hi ha hb hab.1
      rw [hlo, hhi, hw₁, inn hi ha hb h, inn hi ha hb h, inn hi ha hb h, missWeight_adj h]
      exact hw a b ⟨h, hab.2.1, hab.2.2⟩
    · rw [Sym2.eq_swap]; exact up j i hij hi b hb a ha hab.1.symm
  have L₁ : MiddleLayout G' lo₁ hi₁ N S p q H ω H' := ⟨X.some, X.first, X.last, X.pos, fun i hi x y hx hy => by
    have ne : x ≠ y := fun e => by
      have e1 := hρ _ hi.le _ (port hi.le hx)
      have e2 := hρ _ hi _ (port hi hy)
      rw [e] at e1; omega
    rw [hlo, hhi, cut hi hx hy, cut hi hx hy]
    exact ⟨Or.inr ⟨ne, i, hi, Or.inl ⟨hx, hy⟩⟩, le_rfl, by linarith [X.pos i hi]⟩, X.apart, only, X.heavy, X.cap⟩
  have parts : ∀ i ≤ N, GrowthOff G' (S i) lo₁ hi₁ (S i) (p i) (q i) (H i) (Z i) := fun i hi w' hw' r' u' f' h1 h2 h3 h4 =>
    h i hi w' (fun a b hab => by
      have := hw' a b ⟨sub hab.1, hab.2.1, hab.2.2⟩
      rwa [hlo, hhi, inn hi hab.2.1 hab.2.2 hab.1, inn hi hab.2.1 hab.2.2 hab.1] at this) r' u' f' h1 h2 h3
      fun v hv hne => (h4 v hv hne).imp (fun h => ⟨h.1, same hi h.1 hv h.2.1, h.2.2⟩) id
  let u' : V → V := fun v => if u v ∈ growthNodes N S ∧ G.Adj (u v) v ∧ r (u v) < r v then u v else v
  have key := L₁.mixed.off hm parts (fun i hi w w' h => hZ i hi w w' fun a ha b hb hab => h a ha b hb (sub hab)) w₁ ok r u' f hr hf hmin fun v hv hne => by
    by_cases c : u v ∈ growthNodes N S ∧ G.Adj (u v) v ∧ r (u v) < r v
    · have e : u' v = u v := ite_eq_left c
      rw [e]; exact Or.inl ⟨c.1, sub c.2.1, c.2.2⟩
    · have e : u' v = v := ite_eq_right c
      rw [e]; exact Or.inr ⟨((hu v hv hne).resolve_left c).1, (mixedAt_self ρ H' _ _ v).ge⟩
  have low : mixedLow N p q (mixedCap H' ω) Z w₁ = missLow G N p q H' ω Z w := by
    have md : ∀ a b c : ℝ, min (min a b) c = min (min a c) (min b c) := fun a b c => inf_inf_distrib_right a b c
    unfold mixedLow missLow
    refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
    · have hi : i ≤ N := by have := Finset.mem_range.1 hi; omega
      exact hZ i hi _ _ fun a ha b hb hab => by rw [hw₁, inn hi ha hb hab, missWeight_adj hab]
    · have hi := Finset.mem_range.1 hi
      have one : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → min (w₁ s(x, y)) (mixedCap H' ω i) = min (missWeight G (2 * ω i) w s(x, y)) (mixedCap H' ω i) := fun x y hx hy => by
        have cp : mixedCap H' ω i ≤ 2 * ω i := min_le_right _ _
        rw [hw₁, cut hi hx hy, min_assoc, min_eq_right cp]
        by_cases hxy : G.Adj x y
        · rw [missWeight_adj hxy, missWeight_adj hxy]
        · rw [missWeight_not hxy, missWeight_not hxy, min_eq_right cp, min_eq_right (cp.trans (hM i hi))]
      unfold missCut firstCut growthCut
      have four : ∀ a b c d m : ℝ, min (min (min a b) (min c d)) m = min (min (min a m) (min b m)) (min (min c m) (min d m)) := fun a b c d m => by rw [md (min a b) (min c d) m, md a b m, md c d m]
      refine (four _ _ _ _ _).trans (Eq.trans ?_ (four _ _ _ _ _).symm)
      rw [one _ _ (Or.inl rfl) (Or.inl rfl), one _ _ (Or.inl rfl) (Or.inr rfl), one _ _ (Or.inr rfl) (Or.inl rfl), one _ _ (Or.inr rfl) (Or.inr rfl)]
  rw [← low]
  refine key.trans (Finset.sum_le_sum fun v hv => ?_)
  obtain ⟨hne, hv⟩ := Finset.mem_erase.1 hv
  by_cases c : u v ∈ growthNodes N S ∧ G.Adj (u v) v ∧ r (u v) < r v
  · have e : u' v = u v := ite_eq_left c
    rw [e]
    have up : ∀ i j, i < j → j ≤ N → ∀ a ∈ S i, ∀ b ∈ S j, G.Adj a b → w₁ s(a, b) ≤ w s(a, b) := fun i j hij hj a ha b hb hab => by
      obtain ⟨rfl, ka, kb⟩ := X.only i j hij hj a ha b hb hab
      rw [hw₁, cut (by omega) ka kb, missWeight_adj hab]; exact min_le_left _ _
    obtain ⟨i, hi, ha⟩ := idx c.1
    obtain ⟨j, hj, hb⟩ := idx hv
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact up i j hij hj _ ha _ hb c.2.1
    · rw [hw₁, inn hi ha hb c.2.1, missWeight_adj c.2.1]
    · rw [Sym2.eq_swap]; exact up j i hij hi _ hb _ ha c.2.1.symm
  · have e : u' v = v := ite_eq_right c
    rw [e, hw₁, mixedAt_self]; exact ((hu v hv hne).resolve_left c).2

/-- `MissFrame.off` for the rows of this file. -/
theorem MissLayout.off (X : MissLayout G lo hi N S p q H ω k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (h : ∀ i ≤ N, GrowthOff G (S i) lo hi (S i) (p i) (q i) (H i) (Z i)) (hZ : ∀ i ≤ N, MixedLocal G (S i) (Z i)) :
    GrowthOff G (growthNodes N S) lo hi (growthNodes N S) (p 0) (p N) H' (missLow G N p q H' ω Z) := X.frame.off hm h hZ

theorem miss_low_local (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hZ : ∀ i ≤ N, MixedLocal G (S i) (Z i)) :
    MixedLocal G (growthNodes N S) (missLow G N p q H' ω Z) := by
  intro w w' h
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun hi hx => growth_sub hi S (by
    rcases hx with rfl | rfl
    exacts [(hm _ hi).1, (hm _ hi).2])
  unfold missLow
  refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
  · have hi : i ≤ N := by have := Finset.mem_range.1 hi; omega
    exact hZ i hi w w' fun a ha b hb hab => h a (growth_sub hi S ha) b (growth_sub hi S hb) hab
  · have hi := Finset.mem_range.1 hi
    refine firstLinks_cut_congr _ fun x y hx hy => ?_
    by_cases hxy : G.Adj x y
    · rw [missWeight_adj hxy, missWeight_adj hxy]; exact h x (port hi.le hx) y (port hi hy) hxy
    · rw [missWeight_not hxy, missWeight_not hxy]

end Offline

/-! ## Nested rows with missing links -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **Nested rows with missing links.**  A part is one of `EstimatesMiddleParts.MiddlePart` (for instance a single node), or a row of parts with the layout `MissLayout`.  The numbers are as there: `A` (lower
weight of all cuts), `L` (excess of a round trip), `H` (what links from outside weigh at least) and the offline bound `Z`. -/
inductive MissPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → ℝ → ((Sym2 V → ℝ) → ℝ) → Prop
  | middle {S : Finset V} {p q : V} {A L H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : MiddlePart G lo hi S p q A L H Z) : MissPart G lo hi S p q A L H Z
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L H : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ}
      (X : MissLayout G lo hi N S p q H ω k H') (h : ∀ i, i ≤ N → MissPart G lo hi (S i) (p i) (q i) (A i) (L i) (H i) (Z i)) :
      MissPart G lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (missLoop N L ω) H' (missLow G N p q H' ω Z)

/-- **What holds for every part**: the plans, the offline bound, `Z ≤ 2 A`, and `Z` reads only links inside the part. -/
theorem MissPart.main {S : Finset V} {p q : V} {A L H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : MissPart G lo hi S p q A L H Z) :
    (∀ B, S ⊆ B → MixedRun G B lo hi S p q A (middleW L) L Z) ∧ GrowthOff G S lo hi S p q H Z ∧ (∀ w, GrowthOk G S lo hi w → Z w ≤ 2 * A) ∧ MixedLocal G S Z := by
  induction h with
  | middle h => exact h.main
  | @row N S p q A L H Z ω k H' X h ih =>
    have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by have := (ih i hi).1 _ subset_rfl; exact ⟨this.memp, this.memq⟩
    refine ⟨fun B hB => ?_, X.off hm (fun i hi => (ih i hi).2.1) fun i hi => (ih i hi).2.2.2, fun w hw => ?_, miss_low_local hm fun i hi => (ih i hi).2.2.2⟩
    · have R : MissRow G B lo hi N S p q A L Z ω k H' :=
        ⟨fun i hi => (ih i hi).1 B ((growth_sub hi S).trans hB), fun i hi => (growth_sub hi S).trans hB, X.first, X.last, X.pos, X.cut, X.range, X.next, X.prev, X.cap⟩
      exact R.join
    · unfold missLow growthAll
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun j _ => (min_le_right _ _).trans (min_le_right _ _))
      have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
      exact (ih j hj).2.2.1 w fun a b hab => hw a b ⟨hab.1, growth_sub hj S hab.2.1, growth_sub hj S hab.2.2⟩

/-- **Nested rows with missing links and nodes `S`** from `p` to `q`. -/
def MissChain (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : Prop := ∃ A L H Z, MissPart G lo hi S p q A L H Z

/-- **A plan for nested rows with missing links**, from one end to the other. -/
theorem MissChain.plan {S : Finset V} {p q : V} (h : MissChain G lo hi S p q) (h0 : ∀ a b, BranchLink G S a b → 0 ≤ lo s(a, b)) :
    ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q growthRatio T := by
  obtain ⟨A, L, H, Z, h⟩ := h
  obtain ⟨R, O, hZ, -⟩ := h.main
  have R := R S subset_rfl
  obtain ⟨T, t1, t2⟩ := R.thru
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw P hP => ((t2 w).2.2 hw).trans ?_⟩
  have key := firstLinks_tour_ge O R.memp h0 hw hP
  have := hZ w hw
  have := R.posW
  unfold growthThru growthRatio
  linarith

end Nest

/-! ## The strategy -/

section Rule

variable {I : Instance}

/-- The graph with its announced intervals consists of nested rows with missing links from `s` to `t`. -/
def MissNested (K : Known) : Prop := MissChain K.G K.lo K.hi Finset.univ K.s K.t

/-- A block of `EstimatesMiddleParts`, or nested rows with missing links from its entry to its exit. -/
def MissBlock (K : Known) (B : Finset (Fin K.n)) (g e : Fin K.n) : Prop := MiddleBlock K B g e ∨ MissChain K.G K.lo K.hi B g e

theorem miss_plan_block {K : Known} {B : Finset (Fin K.n)} {g e : Fin K.n} (h : MissChain K.G K.lo K.hi B g e) :
    ∃ T, ModesPlan K.G (fun w => ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) B g e growthRatio T := by
  obtain ⟨T, hT⟩ := h.plan fun a b hab => (K.lo_pos _ hab.1).le
  exact ⟨T, hT.online, hT.tour, fun w hw => hT.cost w fun a b hab => hw _ hab.1⟩

theorem miss_global {K : Known} (h : MissNested K) : ∃ T, ModesGlobal K growthRatio T := by
  obtain ⟨W, hW⟩ := miss_plan_block h
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩,
      fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨W, hW.online, fun w => (hM _).2 (hW.tour w), fun w hw P hP => hW.cost w hw P ((hM P).1 hP)⟩

theorem miss_layout_plan {K : Known} {C : BranchLayout K.n} (hC : BranchTree K C) (h : ∀ j, MissBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)) :
    ∃ T, ModesGlobal K growthRatio T := by
  have hβ := growthRatio_bounds.1
  refine modes_compose hC (by linarith) fun j => ?_
  have hg := C.gate_mem j
  have he := hC.exit_mem j
  rcases h j with ((hs | hl) | hl) | hl
  · exact chords_small (chords_tour_small hs hg he) hg (by
      rcases hs with ⟨a, b, -, hs⟩ | hs
      · rw [hs]; exact Finset.card_le_two
      · omega) hβ.le fun w hw a b hab => (K.lo_pos _ hab.1).trans_le (hw _ hab.1).1
  · exact mixed_plan_block hl
  · exact middle_plan_block hl
  · exact miss_plan_block hl

/-- **Nested rows with missing links, any number of nodes and any depth**: `growthRule` has ratio at most `2 - 1/10000`. -/
theorem missRule_nested (h : MissNested I.known) : ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (miss_global h)).trans (min_le_right _ _)

/-- **Trees of blocks**: the same ratio.  A tree may contain blocks of `EstimatesMixedCuts`, of `EstimatesMiddleParts`, and nested rows with missing links. -/
theorem missRule_tree {C : BranchLayout I.known.n} (hC : BranchTree I.known C) (h : ∀ j, MissBlock I.known (C.block j) (C.gate j) (C.exit I.known.s I.known.t j)) :
    ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (miss_layout_plan hC h)).trans (min_le_right _ _)

/-- **The instances of this file and of `EstimatesMiddleParts`, all together.** -/
def MissTree (K : Known) : Prop :=
  MissNested K ∨ MiddleTree K ∨ ∃ C : BranchLayout K.n, BranchTree K C ∧ ∀ j, MissBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)

/-- **No family of these trees proves row E2 at `ϑ = 2`**: a bound that some of these instances force on every strategy is at most `2 - 1/10000`. -/
theorem missingLinks_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, MissTree I.known ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 10000 := by
  obtain ⟨I, h1, h2⟩ := h growthRule fun I => (growthRule_of_plan I).1
  refine h2.trans ?_
  rcases h1 with h | (h | h | ⟨C, hC, h⟩) | ⟨C, hC, h⟩
  exacts [missRule_nested h, middleRule_nested h, mixedRule_nested h, middleRule_tree hC h, missRule_tree hC h]

end Rule

/-! ## The instances exist -/

section Copy

variable {V V' : Type} [DecidableEq V] [DecidableEq V']

omit [DecidableEq V] [DecidableEq V'] in
theorem miss_pair_copy (f : V ↪ V') {p q : ℕ → V} {i : ℕ} {a a' : V} (h : GrowthPair p q i a a') : GrowthPair (fun i => f (p i)) (fun i => f (q i)) i (f a) (f a') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

omit [DecidableEq V] [DecidableEq V'] in
/-- A copy of a cut inside another graph. -/
theorem miss_cut_copy (f : V ↪ V') {G : SimpleGraph V} {G' : SimpleGraph V'} {p q : ℕ → V} {i : ℕ} {κ : MissKind} (X : MissCut G p q i κ)
    (adj : ∀ {x y}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → (G'.Adj (f x) (f y) ↔ G.Adj x y)) : MissCut G' (fun i => f (p i)) (fun i => f (q i)) i κ := by
  have out : ∀ {i : ℕ} {x' : V'}, (x' = f (p i) ∨ x' = f (q i)) → ∃ x, x' = f x ∧ (x = p i ∨ x = q i) := fun h => by
    rcases h with rfl | rfl
    exacts [⟨_, rfl, Or.inl rfl⟩, ⟨_, rfl, Or.inr rfl⟩]
  have := X
  match hk : κ with
  | .full =>
    subst hk
    intro x' y' hx hy
    obtain ⟨x, rfl, kx⟩ := out hx
    obtain ⟨y, rfl, ky⟩ := out hy
    exact (adj kx ky).2 (this x y kx ky)
  | .pair =>
    subst hk
    obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := this
    exact ⟨f a, f a', f b, f b', miss_pair_copy f h1, miss_pair_copy f h2, (adj h1.left h2.left).2 h3, (adj h1.right h2.right).2 h4, fun h => h5 ((adj h1.left h2.right).1 h),
      fun h => h6 ((adj h1.right h2.left).1 h)⟩
  | .into =>
    subst hk
    obtain ⟨b, b', h1, h2⟩ := this
    refine ⟨f b, f b', miss_pair_copy f h1, fun x' hx => ?_⟩
    obtain ⟨x, rfl, kx⟩ := out hx
    exact ⟨(adj kx h1.left).2 (h2 x kx).1, fun h => (h2 x kx).2 ((adj kx h1.right).1 h)⟩
  | .out =>
    subst hk
    obtain ⟨c, c', h1, h2⟩ := this
    refine ⟨f c, f c', miss_pair_copy f h1, fun y' hy => ?_⟩
    obtain ⟨y, rfl, ky⟩ := out hy
    exact ⟨(adj h1.left ky).2 (h2 y ky).1, fun h => (h2 y ky).2 ((adj h1.right ky).1 h)⟩
  | .one =>
    subst hk
    obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := this
    exact ⟨f a, f a', f b, f b', miss_pair_copy f h1, miss_pair_copy f h2, (adj h1.left h2.left).2 h3, fun h => h4 ((adj h1.left h2.right).1 h), fun h => h5 ((adj h1.right h2.left).1 h),
      fun h => h6 ((adj h1.right h2.right).1 h)⟩
  | .three =>
    subst hk
    obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := this
    exact ⟨f a, f a', f b, f b', miss_pair_copy f h1, miss_pair_copy f h2, (adj h1.left h2.left).2 h3, (adj h1.left h2.right).2 h4, (adj h1.right h2.left).2 h5,
      fun h => h6 ((adj h1.right h2.right).1 h)⟩

omit [DecidableEq V'] in
/-- A copy of a layout inside another graph. -/
theorem MissLayout.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V}
    {H ω : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : MissLayout G lo hi N S p q H ω k H') (hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (hf : ∀ x ∈ growthNodes N S, ∀ y ∈ growthNodes N S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) :
    MissLayout G' lo' hi' N (fun i => (S i).map f) (fun i => f (p i)) (fun i => f (q i)) H ω k H' := by
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun hi hx => growth_sub hi S (by
    rcases hx with rfl | rfl
    exacts [(hp _ hi).1, (hp _ hi).2])
  have out : ∀ {i : ℕ} {x' : V'}, (x' = f (p i) ∨ x' = f (q i)) → ∃ x, x' = f x ∧ (x = p i ∨ x = q i) := fun h => by
    rcases h with rfl | rfl
    exacts [⟨_, rfl, Or.inl rfl⟩, ⟨_, rfl, Or.inr rfl⟩]
  have adj : ∀ {i x y}, i < N → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → (G'.Adj (f x) (f y) ↔ G.Adj x y) := fun hi hx hy => (hf _ (port hi.le hx) _ (port hi hy)).1
  refine ⟨X.some, congrArg f X.first, congrArg f X.last, X.pos, fun i hi => ?_, fun i hi x' y' hx hy hxy => ?_, fun i hi j hj hij => ?_, fun i j hij hj x' hx y' hy hxy => ?_, X.heavy, X.cap, X.next, X.prev⟩
  · exact miss_cut_copy f (X.cut i hi) (adj hi)
  · obtain ⟨x, rfl, kx⟩ := out hx
    obtain ⟨y, rfl, ky⟩ := out hy
    have h := (adj hi kx ky).1 hxy
    obtain ⟨e1, e2⟩ := (hf _ (port hi.le kx) _ (port hi ky)).2 h
    rw [e1, e2]
    exact X.range i hi x y kx ky h
  · exact (Finset.disjoint_map f).2 (X.apart i hi j hj hij)
  · obtain ⟨x, kx, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, ky, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨h1, h2, h3⟩ := X.only i j hij hj x kx y ky ((hf _ (growth_sub (by omega) S kx) _ (growth_sub hj S ky)).1.1 hxy)
    exact ⟨h1, h2.imp (congrArg f) (congrArg f), h3.imp (congrArg f) (congrArg f)⟩

/-- A copy of nested rows inside another graph. -/
theorem MissPart.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {S : Finset V} {p q : V} {A L H : ℝ}
    {Z : (Sym2 V → ℝ) → ℝ} (h : MissPart G lo hi S p q A L H Z) : (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → ∃ Z', MissPart G' lo' hi' (S.map f) (f p) (f q) A L H Z' := by
  induction h with
  | middle h =>
    intro hf
    obtain ⟨Z', hZ'⟩ := h.copy f hf
    exact ⟨Z', .middle hZ'⟩
  | @row N S p q A L H Z ω k H' X h ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by
      have := (h i hi).main.1 _ subset_rfl; exact ⟨this.memp, this.memq⟩
    choose! Z' hZ' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, MissPart.row (p := fun i => f (p i)) (q := fun i => f (q i)) (X.copy f hp hf) hZ'⟩

end Copy

/-- The box consists of nested rows with missing links, links from outside weigh at least `H`, and all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`. -/
def MissGood (X : GrowthBox) (H : ℝ) : Prop :=
  (∃ A L Z, @MissPart X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) A L H Z) ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- The links of a cut of the given kind; `false` and `true` are the two ports of a part. -/
def MissKind.mask : MissKind → Bool → Bool → Bool
  | .full, _, _ => true
  | .pair, b, b' => b == b'
  | .into, _, b' => !b'
  | .out, b, _ => !b
  | .one, b, b' => !b && !b'
  | .three, b, b' => !(b && b')

/-- The links of a row of boxes in which cut `i` is of the kind `κ i`. -/
def missAdj (X : Fin M → GrowthBox) (κ : ℕ → MissKind) (u v : GrowthSum X) : Prop := (∃ j x y, u = Sum.inr ⟨j, x⟩ ∧ v = Sum.inr ⟨j, y⟩ ∧ (X j).G.Adj x y) ∨
  ∃ i ≤ M, ∃ b b', (κ i).mask b b' = true ∧ ((u = firstDoor X b i ∧ v = firstDoor X b' (i + 1)) ∨ (v = firstDoor X b i ∧ u = firstDoor X b' (i + 1)))

theorem miss_adj_sub {κ : ℕ → MissKind} {u v : GrowthSum X} (h : missAdj X κ u v) : growthAdj X u v := by
  rcases h with h | ⟨i, hi, b, b', -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl h
  all_goals
    obtain ⟨p1, d1⟩ := firstLinks_door_pos (X := X) b (i := i) (by omega)
    obtain ⟨p2, d2⟩ := firstLinks_door_pos (X := X) b' (i := i + 1) (by omega)
  · exact Or.inr ⟨d1, d2, Or.inl (by omega)⟩
  · exact Or.inr ⟨d2, d1, Or.inr (by omega)⟩

/-- **A row of boxes with missing links**: as `mixedRow`, but cut `i` has only the links of the kind `κ i`. -/
noncomputable def missBox (X : Fin M → GrowthBox) (ω : ℝ) (c : Sym2 (GrowthSum X) → ℝ) (κ : ℕ → MissKind) : GrowthBox :=
  { mixedRow X ω c with
    G :=
      { Adj := missAdj X κ
        symm := ⟨by
          rintro u v (⟨j, x, y, h1, h2, h3⟩ | ⟨i, hi, b, b', h1, h2⟩)
          exacts [Or.inl ⟨j, y, x, h2, h1, h3.symm⟩, Or.inr ⟨i, hi, b, b', h1, h2.symm⟩]⟩
        loopless := ⟨fun u h => (growthRow X ω).G.loopless.irrefl u (miss_adj_sub h)⟩ } }

/-- **The links of a cut** in a row of boxes. -/
theorem missBox_adj {κ : ℕ → MissKind} {i : ℕ} (hi : i ≤ M) (b b' : Bool) : missAdj X κ (firstDoor X b i) (firstDoor X b' (i + 1)) ↔
    ∃ c c', (κ i).mask c c' = true ∧ firstDoor X b i = firstDoor X c i ∧ firstDoor X b' (i + 1) = firstDoor X c' (i + 1) := by
  have p1 := (firstLinks_door_pos (X := X) b (i := i) (by omega)).1
  have p2 := (firstLinks_door_pos (X := X) b' (i := i + 1) (by omega)).1
  constructor
  · rintro (⟨j, x, y, h1, h2, -⟩ | ⟨i', hi', c, c', h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩)
    · rw [h1] at p1; rw [h2] at p2; simp only [growthPos] at p1 p2; omega
    · have q1 := (firstLinks_door_pos (X := X) c (i := i') (by omega)).1
      rw [← h2, p1] at q1; subst q1
      exact ⟨c, c', h1, h2, h3⟩
    · have q1 := (firstLinks_door_pos (X := X) c (i := i') (by omega)).1
      have q2 := (firstLinks_door_pos (X := X) c' (i := i' + 1) (by omega)).1
      rw [← h2, p2] at q1; rw [← h3, p1] at q2; omega
  · rintro ⟨c, c', h1, h2, h3⟩
    exact Or.inr ⟨i, hi, c, c', h1, Or.inl ⟨h2, h3⟩⟩

/-- **Which cuts may be of which kind** in a row with `M` boxes: links can be missing only at a part with two ports, and beside a one-sided cut, or a cut with three links, stand cuts with all links. -/
def MissPattern (M : ℕ) (κ : ℕ → MissKind) : Prop :=
  (∀ i ≤ M, κ i = .full ∨ (κ i = .into ∧ i < M) ∨ (κ i = .out ∧ 1 ≤ i) ∨ (1 ≤ i ∧ i < M)) ∧
    ∀ i < M, ((κ i).Sided → κ (i + 1) = .full) ∧ ((κ (i + 1)).Sided → κ i = .full)

theorem miss_door_inj (h : ∀ j, (X j).port false ≠ (X j).port true) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ M) {b c : Bool} (e : firstDoor X b i = firstDoor X c i) : b = c := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin M, i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
  rw [firstLinks_door_box, firstLinks_door_box] at e
  have e : (X j).port b = (X j).port c := by simpa using e
  cases b <;> cases c <;> first | rfl | exact absurd e (h j) | exact absurd e.symm (h j)

/-- The cut `i` of a row of boxes is of the kind `κ i`; nothing is asked of its neighbours. -/
theorem miss_box_cut_of {κ : ℕ → MissKind} (hκ : ∀ i ≤ M, κ i = .full ∨ (κ i = .into ∧ i < M) ∨ (κ i = .out ∧ 1 ≤ i) ∨ (1 ≤ i ∧ i < M)) (h : ∀ j, (X j).port false ≠ (X j).port true) {g : SimpleGraph (GrowthSum X)} (hg : ∀ u v, g.Adj u v ↔ missAdj X κ u v) {i : ℕ} (hi : i ≤ M) :
    MissCut g (firstDoor X false) (firstDoor X true) i (κ i) := by
  have yes : ∀ b b', (κ i).mask b b' = true → g.Adj (firstDoor X b i) (firstDoor X b' (i + 1)) := fun b b' h => (hg _ _).2 ((missBox_adj hi b b').2 ⟨b, b', h, rfl, rfl⟩)
  have port : ∀ {i : ℕ} {x : GrowthSum X}, (x = firstDoor X false i ∨ x = firstDoor X true i) → ∃ b, x = firstDoor X b i := fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have pr : ∀ i, GrowthPair (firstDoor X false) (firstDoor X true) i (firstDoor X false i) (firstDoor X true i) := fun i => Or.inl ⟨rfl, rfl⟩
  have L : 1 ≤ i → ∀ {b c : Bool}, firstDoor X b i = firstDoor X c i → b = c := fun h1 => miss_door_inj h h1 hi
  have R : i < M → ∀ {b c : Bool}, firstDoor X b (i + 1) = firstDoor X c (i + 1) → b = c := fun h1 => miss_door_inj h (by omega) h1
  have pl := hκ i hi
  match hk : κ i with
  | .full =>
    intro x y hx hy
    obtain ⟨b, rfl⟩ := port hx
    obtain ⟨b', rfl⟩ := port hy
    exact yes b b' (by rw [hk]; rfl)
  | .pair =>
    have h2 : 1 ≤ i ∧ i < M := by simpa [hk] using pl
    refine ⟨_, _, _, _, pr i, pr (i + 1), yes _ _ (by rw [hk]; rfl), yes _ _ (by rw [hk]; rfl), fun h' => ?_, fun h' => ?_⟩ <;>
      obtain ⟨c, c', m, e1, e2⟩ := (missBox_adj hi _ _).1 ((hg _ _).1 h') <;> rw [hk, ← L h2.1 e1, ← R h2.2 e2] at m <;> cases m
  | .into =>
    have h2 : i < M := by rw [hk] at pl; rcases pl with h | h | h | h <;> [cases h; exact h.2; cases h.1; exact h.2]
    refine ⟨_, _, pr (i + 1), fun x hx => ?_⟩
    obtain ⟨b, rfl⟩ := port hx
    refine ⟨yes _ _ (by rw [hk]; rfl), fun h' => ?_⟩
    obtain ⟨c, c', m, e1, e2⟩ := (missBox_adj hi _ _).1 ((hg _ _).1 h')
    rw [hk, ← R h2 e2] at m; cases m
  | .out =>
    have h2 : 1 ≤ i := by rw [hk] at pl; rcases pl with h | h | h | h <;> [cases h; cases h.1; exact h.2; exact h.1]
    refine ⟨_, _, pr i, fun y hy => ?_⟩
    obtain ⟨b, rfl⟩ := port hy
    refine ⟨yes _ _ (by rw [hk]; rfl), fun h' => ?_⟩
    obtain ⟨c, c', m, e1, e2⟩ := (missBox_adj hi _ _).1 ((hg _ _).1 h')
    rw [hk, ← L h2 e1] at m; cases m
  | .one =>
    have h2 : 1 ≤ i ∧ i < M := by simpa [hk] using pl
    refine ⟨_, _, _, _, pr i, pr (i + 1), yes _ _ (by rw [hk]; rfl), fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;>
      obtain ⟨c, c', m, e1, e2⟩ := (missBox_adj hi _ _).1 ((hg _ _).1 h') <;> rw [hk, ← L h2.1 e1, ← R h2.2 e2] at m <;> cases m
  | .three =>
    have h2 : 1 ≤ i ∧ i < M := by simpa [hk] using pl
    refine ⟨_, _, _, _, pr i, pr (i + 1), yes _ _ (by rw [hk]; rfl), yes _ _ (by rw [hk]; rfl), yes _ _ (by rw [hk]; rfl), fun h' => ?_⟩
    obtain ⟨c, c', m, e1, e2⟩ := (missBox_adj hi _ _).1 ((hg _ _).1 h')
    rw [hk, ← L h2.1 e1, ← R h2.2 e2] at m; cases m

theorem miss_box_cut {κ : ℕ → MissKind} (hκ : MissPattern M κ) (h : ∀ j, (X j).port false ≠ (X j).port true) {g : SimpleGraph (GrowthSum X)} (hg : ∀ u v, g.Adj u v ↔ missAdj X κ u v) {i : ℕ} (hi : i ≤ M) :
    MissCut g (firstDoor X false) (firstDoor X true) i (κ i) := miss_box_cut_of hκ.1 h hg hi

/-- **A row of good boxes with missing links is good**, if its links start at the numbers `H j` of the boxes or above, their lower ends differ by at most the factor `103/100`, and the kinds of the cuts follow
`MissPattern`. -/
theorem missBox_good {H : Fin M → ℝ} (h : ∀ j, MissGood (X j) (H j)) {ω H' : ℝ} (h0 : 0 < ω) (hH : ∀ j, H j ≤ ω)
    {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 103 / 100) {κ : ℕ → MissKind} (hκ : MissPattern M κ) (hH' : 9 / 5 * ω ≤ H') : MissGood (missBox X ω c κ) H' := by
  have cω : ∀ e, ω ≤ c e * ω ∧ c e * ω ≤ 103 / 100 * ω := fun e => ⟨by nlinarith [(hc e).1], mul_le_mul_of_nonneg_right (hc e).2 h0.le⟩
  refine ⟨?_, fun u v huv => ?_, fun h => by cases h⟩
  swap
  · show 0 < mixedGlue (fun j => (X j).lo) (fun e => c e * ω) s(u, v) ∧ mixedGlue (fun j => (X j).lo) (fun e => c e * ω) s(u, v) ≤ mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * ω)) s(u, v) ∧
      mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * ω)) s(u, v) ≤ 2 * mixedGlue (fun j => (X j).lo) (fun e => c e * ω) s(u, v)
    rcases miss_adj_sub (show missAdj X κ u v from huv) with ⟨j, x, y, rfl, rfl, hxy⟩ | ⟨-, -, hh⟩
    · rw [mixedGlue_in, mixedGlue_in]; exact (h j).2.1 x y hxy
    · have ne : growthPos u ≠ growthPos v := by omega
      rw [mixedGlue_out _ _ ne, mixedGlue_out _ _ ne]
      have := (cω s(u, v)).1
      exact ⟨by linarith, by linarith, le_rfl⟩
  let fR : Fintype (GrowthSum X) := (missBox X ω c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X ω c κ).dec
  let g : SimpleGraph (GrowthSum X) := (missBox X ω c κ).G
  let l : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).lo) fun e => c e * ω
  let u' : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).hi) fun e => 2 * (c e * ω)
  let S : ℕ → Finset (GrowthSum X) := fun i => Finset.univ.filter fun u : GrowthSum X => growthPos (X := X) u = i
  have hS : ∀ i u, u ∈ S i ↔ growthPos u = i := fun i u => by simp [S]
  have parts : ∀ i, ∃ a b h z, i ≤ M + 1 → MissPart g l u' (S i) (firstDoor X false i) (firstDoor X true i) a b h z ∧ h ≤ ω := fun i => by
    by_cases hi : i ≤ M + 1
    · rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · refine ⟨0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩⟩
        have e : S 0 = {Sum.inl false} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
        rw [e]; exact .middle (.node _)
      · refine ⟨0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩⟩
        have e : S (M + 1) = {Sum.inl true} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
        rw [e, firstLinks_door_last, firstLinks_door_last]; exact .middle (.node _)
      · obtain ⟨⟨a, b, z, hP⟩, -, -⟩ := h j
        let fj := (X j).fin
        let dj := (X j).dec
        let f : (X j).V ↪ GrowthSum X := ⟨fun x => Sum.inr ⟨j, x⟩, fun x y h => by simpa using h⟩
        obtain ⟨z', hz'⟩ := hP.copy f (G' := g) (lo' := l) (hi' := u') fun x _ y _ => by
          refine ⟨⟨fun hh => ?_, fun hh => Or.inl ⟨j, x, y, rfl, rfl, hh⟩⟩, fun _ => ⟨mixedGlue_in _ _ j x y, mixedGlue_in _ _ j x y⟩⟩
          rcases miss_adj_sub (show missAdj X κ _ _ from hh) with ⟨j', x', y', e1, e2, e3⟩ | ⟨-, -, e3⟩
          · have e1 : (⟨j, x⟩ : Σ j, (X j).V) = ⟨j', x'⟩ := Sum.inr.inj e1
            have e2 : (⟨j, y⟩ : Σ j, (X j).V) = ⟨j', y'⟩ := Sum.inr.inj e2
            cases e1; cases e2; exact e3
          · have : growthPos (f x) = growthPos (f y) := rfl
            omega
        refine ⟨a, b, H j, z', fun _ => ⟨?_, hH j⟩⟩
        have e : S (j + 1) = Finset.univ.map f := by
          ext u
          simp only [hS, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · rcases u with (_ | _) | ⟨j', x⟩ <;> intro hu
            · exact absurd hu (by simp [growthPos])
            · exact absurd hu (by have := j.isLt; simp only [growthPos]; omega)
            · obtain rfl : j' = j := Fin.ext (by simpa [growthPos] using hu)
              exact ⟨x, rfl⟩
          · rintro ⟨x, rfl⟩; rfl
        rw [e, firstLinks_door_box, firstLinks_door_box]; exact hz'
    · exact ⟨0, 0, 0, fun _ => 0, fun h => absurd h hi⟩
  choose a b h' z hP using parts
  have base := (firstLinks_box_layout h0 (fun i hi => (hP i hi).2) (fun i _ => hS i) (g := (growthRow X ω).G) (l := (growthRow X ω).lo) (u' := (growthRow X ω).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl).base
  have K : MissLayout g l u' (M + 1) S (firstDoor X false) (firstDoor X true) h' (fun _ => ω) κ H' := by
    refine ⟨base.some, base.first, base.last, fun _ _ => h0, fun i hi => miss_box_cut hκ (fun j => (h j).2.2) (fun _ _ => Iff.rfl) (Nat.le_of_lt_succ hi), fun i hi x y hx hy _ => ?_, base.apart,
      fun i j hij hj x hx y hy hxy => base.only i j hij hj x hx y hy (miss_adj_sub hxy), base.heavy, fun _ _ => hH', fun i hi hs => ⟨(hκ.2 i (by omega)).1 hs, le_rfl⟩, fun i hi hs => ⟨(hκ.2 i (by omega)).2 hs, le_rfl⟩⟩
    have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi.le).1
    have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi).1
    have ne : growthPos x ≠ growthPos y := by omega
    have c1 : l s(x, y) = c s(x, y) * ω := mixedGlue_out _ _ ne
    have c2 : u' s(x, y) = 2 * (c s(x, y) * ω) := mixedGlue_out _ _ ne
    rw [c1, c2]
    exact ⟨(cω _).1, by linarith [(cω s(x, y)).2]⟩
  have := MissPart.row K fun i hi => (hP i hi).1
  rw [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last] at this
  exact ⟨_, _, _, this⟩

end Boxes

theorem miss_of_middle {X : GrowthBox} {H : ℝ} (h : MiddleGood X H) : MissGood X H := by
  obtain ⟨⟨A, L, Z, h1⟩, h2⟩ := h
  let _ := X.dec
  let _ := X.fin
  exact ⟨⟨A, L, Z, MissPart.middle h1⟩, h2⟩

/-- A copy of a good box, inside any graph on `Fin m`. -/
theorem MissGood.chain {X : GrowthBox} {H : ℝ} (h : MissGood X H) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    MissChain G lo hi Finset.univ (e (X.port false)) (e (X.port true)) := by
  obtain ⟨⟨A, L, Z, hP⟩, -, -⟩ := h
  let fX := X.fin
  let dX := X.dec
  obtain ⟨Z', hZ'⟩ := hP.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  exact ⟨A, L, H, Z', by simpa using hZ'⟩

/-- A copy of a good box is an instance of this file. -/
theorem MissGood.nested {X : GrowthBox} {H : ℝ} (h : MissGood X H) {K : Known} (hK : FirstCopy X K) : MissNested K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold MissNested
  rw [h3, h4]
  exact h.chain e h1 h2

/-- **Every box with a plan is an instance of the model**, with `ϑ = 2` if some interval is `[ℓ, 2 ℓ]`. -/
theorem miss_known_of {X : GrowthBox} (hX : ∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) (hne : X.port false ≠ X.port true)
    (h : ∀ {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}, (∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) → (∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) →
      (∀ a b, BranchLink G Finset.univ a b → 0 ≤ lo s(a, b)) → ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e (X.port false)) (e (X.port true)) growthRatio T) (h2 : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) :
    ∃ K : Known, FirstCopy X K ∧ K.vartheta = 2 := by
  let fX := X.fin
  let e : X.V ≃ Fin (Fintype.card X.V) := Fintype.equivFin X.V
  let G' : SimpleGraph (Fin (Fintype.card X.V)) := X.G.comap e.symm
  let lo' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.lo (E.map e.symm)
  let hi' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.hi (E.map e.symm)
  have hG : ∀ a b, G'.Adj (e a) (e b) ↔ X.G.Adj a b := fun a b => by simp [G']
  have hl : ∀ a b, lo' s(e a, e b) = X.lo s(a, b) ∧ hi' s(e a, e b) = X.hi s(a, b) := fun a b => by simp [lo', hi']
  have hE : ∀ E ∈ G'.edgeSet, 0 < lo' E ∧ lo' E ≤ hi' E ∧ hi' E ≤ 2 * lo' E := fun E hE => by
    induction E using Sym2.ind with
    | _ a b => exact hX (e.symm a) (e.symm b) hE
  obtain ⟨T, hT⟩ := h e hG hl fun a b hab => (hE s(a, b) hab.1).1.le
  have hT := hT.tour fun _ => 0
  have hconn : G'.Connected := by
    have hr : ∀ v, G'.Reachable (e (X.port false)) v := fun v => by
      match hl' : T fun _ => 0, hT with
      | [], hT => simpa using hT.head
      | x :: l, hT =>
        obtain rfl : x = e (X.port false) := by simpa using hT.head
        exact EstimatesLower.reachable_of_chain l _ (hT.chain.imp fun _ _ h => h.1) v ((hT.mem v).2 (Finset.mem_univ v))
    have : Nonempty (Fin (Fintype.card X.V)) := ⟨e (X.port false)⟩
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  let K : Known :=
    { n := Fintype.card X.V
      G := G'
      connected := hconn
      lo := lo'
      hi := hi'
      lo_pos := fun E h => (hE E h).1
      lo_le_hi := fun E h => (hE E h).2.1
      s := e (X.port false)
      t := e (X.port true)
      s_ne_t := fun h => hne (e.injective h) }
  obtain ⟨a, b, h1, h2⟩ := h2
  have h3 : s(e a, e b) ∈ K.G.edgeSet := (hG a b).2 h1
  refine ⟨K, ⟨e, hG, hl, rfl, rfl⟩, le_antisymm ?_ ?_⟩
  · have : Nonempty K.G.edgeSet := ⟨⟨_, h3⟩⟩
    exact ciSup_le fun E => (div_le_iff₀ (hE E.1 E.2).1).2 (hE E.1 E.2).2.2
  · have h4 := hi_le_vartheta_mul K h3
    rw [show K.hi s(e a, e b) = 2 * K.lo s(e a, e b) from ((hl a b).2.trans h2).trans (congrArg _ (hl a b).1.symm)] at h4
    exact le_of_mul_le_mul_right h4 (hE _ h3).1

/-- **Every good box is an instance of the model**, with `ϑ = 2` if some interval is `[ℓ, 2 ℓ]`. -/
theorem MissGood.known {X : GrowthBox} {H : ℝ} (h : MissGood X H) (h2 : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) :
    ∃ K : Known, FirstCopy X K ∧ K.vartheta = 2 :=
  miss_known_of h.2.1 h.2.2 (fun e _ _ _ h1 h3 h0 => (h.chain e h1 h3).plan h0) h2

/-! ## Levels of every depth -/

/-- **Levels with missing links.**  Level `0` is a single link `[1, 2]`.  A box of level `n + 1` is a row of `m` boxes of level `n`, which may differ; its cuts have the kinds `κ`, each row its own, and every link
has a lower end of its own in `[o n, 103/100 o n]`, and twice that as upper end. -/
inductive MissLevels (m : ℕ) (o : ℕ → ℝ) : ℕ → GrowthBox → Prop
  | zero : MissLevels m o 0 (mixedRow (M := 0) (fun j => j.elim0) 1 fun _ => 1)
  | succ {n : ℕ} {X : Fin m → GrowthBox} (h : ∀ j, MissLevels m o n (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 103 / 100) {κ : ℕ → MissKind} (hκ : MissPattern m κ) :
      MissLevels m o (n + 1) (missBox X (o n) c κ)

theorem missLevels_good {m : ℕ} {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : MissLevels m o n X) : MissGood X (o n) := by
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => linarith [h1 n]
  induction h with
  | zero => exact miss_of_middle (middleLevels_good (k := 0) h0 h1 .zero)
  | @succ n X h c hc κ hκ ih => exact missBox_good ih (pos n) (fun _ => le_rfl) hc hκ (h1 n)

theorem missLevels_link {m : ℕ} {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (h : MissLevels m o n X) : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
  cases h with
  | zero => exact mixedLevels_link (k := 0) (lam := 1) (o := o) .zero
  | @succ n X h c hc κ hκ =>
    obtain ⟨-, h2, h3⟩ := mixedRow_first_cut X (o n) c false
    exact ⟨firstDoor X false 0, firstDoor X false 1, (missBox_adj (Nat.zero_le _) false false).2 ⟨false, false, by cases κ 0 <;> rfl, rfl, rfl⟩, h3.trans (congrArg _ h2.symm)⟩

theorem missLevels_card {m : ℕ} (hm : 1 ≤ m) {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (h : MissLevels m o n X) : n + 2 ≤ Nat.card X.V := by
  have fin : ∀ X : GrowthBox, Finite X.V := fun X => let _ := X.fin; Finite.of_fintype _
  induction h with
  | zero => exact mixedLevels_card (k := 1) le_rfl (lam := 1) (o := o) .zero
  | @succ n X h c hc κ hκ ih =>
    have := fin (missBox X (o n) c κ)
    have := fin (X ⟨0, hm⟩)
    let f : Bool ⊕ (X ⟨0, hm⟩).V → GrowthSum X := Sum.map id fun x => ⟨⟨0, hm⟩, x⟩
    have hf : Function.Injective f := Function.injective_id.sumMap fun a b h => by simpa using h
    have h := Nat.card_le_card_of_injective (β := (missBox X (o n) c κ).V) f hf
    rw [Nat.card_sum] at h
    have h2 : Nat.card Bool = 2 := by simp
    have := ih ⟨0, hm⟩
    omega

/-- **Cuts with missing links, every depth and every `m ≥ 1`**: each box is an instance of the model with `ϑ = 2` and at least `n + 2` nodes, and for all true weights `growthRule` has ratio at most
`2 - 1/10000`. -/
theorem missingLinks_levels {m : ℕ} (hm : 1 ≤ m) {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : MissLevels m o n X) : MixedSolved n X := by
  have hg := missLevels_good h0 h1 h
  obtain ⟨K, h2, h3⟩ := hg.known (missLevels_link h)
  refine ⟨⟨K, h2, h3, ?_⟩, fun I hI => missRule_nested (hg.nested hI)⟩
  obtain ⟨e, -⟩ := h2
  have := missLevels_card hm h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- The pattern in which cut `1` is of the kind `κ₀` and every other cut has all links. -/
def missAt (κ₀ : MissKind) (i : ℕ) : MissKind := if i = 1 then κ₀ else .full

theorem missAt_pattern (κ₀ : MissKind) {m : ℕ} (hm : 2 ≤ m) : MissPattern m (missAt κ₀) := by
  have full : ∀ i, i ≠ 1 → missAt κ₀ i = .full := fun i hi => ite_eq_right hi
  refine ⟨fun i _ => ?_, fun i _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases h : i = 1
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inl (full i h)
  · refine full _ fun h' => ?_
    rw [full i (by omega)] at h
    rcases h with h | h | h | h <;> cases h
  · refine full _ fun h' => ?_
    rw [full (i + 1) (by omega)] at h
    rcases h with h | h | h | h <;> cases h

/-- **Every kind of cut occurs at every depth**: for every `κ₀` and `m ≥ 2` there is a box of level `n + 1` in which cut `1` has exactly the links of the kind `κ₀`. -/
theorem missLevels_exist (κ₀ : MissKind) {m : ℕ} (hm : 2 ≤ m) {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) : ∃ X : Fin m → GrowthBox, (∀ j, MissLevels m o n (X j)) ∧
    MissLevels m o (n + 1) (missBox X (o n) (fun _ => 1) (missAt κ₀)) ∧ MissCut (missBox X (o n) (fun _ => 1) (missAt κ₀)).G (firstDoor X false) (firstDoor X true) 1 κ₀ := by
  have ex : ∀ n, ∃ X, MissLevels m o n X := fun n => by
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨_, .succ (fun _ => hX) (c := fun _ => 1) (fun _ => by norm_num) (missAt_pattern κ₀ hm)⟩
  obtain ⟨Y, hY⟩ := ex n
  exact ⟨fun _ => Y, fun _ => hY, .succ (fun _ => hY) (fun _ => by norm_num) (missAt_pattern κ₀ hm), miss_box_cut (missAt_pattern κ₀ hm) (fun _ => (missLevels_good h0 h1 hY).2.2) (fun _ _ => Iff.rfl) (by omega)⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesMissingLinks
