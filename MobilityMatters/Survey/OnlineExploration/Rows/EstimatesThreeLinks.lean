module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesMissingLinks

@[expose] public section

/-!
# Online exploration, variant `estimates`: ratio `2 - 1/10000` at `ϑ = 2` on nested rows with cuts of exactly three links

Hub task #7568 (continues #7559, `EstimatesMissingLinks`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that one more kind of cut does not prove it at `ϑ = 2`.

## Results

1. **A cut with exactly three links between two cuts with all links** that do not weigh more loses at most `4799/5000 ω` there and back, as every other cut (`EstimatesMissingLinks.MissRow.two_three`).  So the kind
   `MissKind.three` is now one of the kinds of `MissLayout`, and `missRule_nested`, `missRule_tree` and `missingLinks_no_family` hold with it: ratio at most `2 - 1/10000`, any depth, any number of nodes, parts of any
   weight, all true weights.  The proof is in `EstimatesMissingLinks`, because `MissKind` is an inductive type there; no hypothesis of an older theorem was changed.
2. **Every second inner cut can have three links, at every depth** (`threeLinks_cut`, `threeLinks_ratio`): the instances exist, with `ϑ = 2` and at least `n + 2` nodes.
3. **No family of these instances, of trees of them, or of the older ones, proves row E2 at `ϑ = 2`** (`threeLinks_no_family`).

**Not reached**: cuts with three links next to each other, and item (2) of the task (one-sided cuts next to each other, next to a `pair`, or next to a heavier cut).

## Why it works

With the potential "mean of the two ways home" a cut with three links loses `ω` or more there and back, but only if one way home is much dearer than the other, or if the part before it is left out over a dear link.  A cut with
all links behind it needs only **one** way home, and then costs `11/100 ω` more (`MissOnce`).  So the robot chooses behind the cut whether it uses one way home or both:
* at a port with two links (`miss_three_skip`, `miss_three_rich`): out over the link that only this port has, if the known way back over it is cheap enough; else out over the other link, if that weighs at most `153/100 ω`;
  else through the part first;
* at a port with one link (`miss_three_poor`): out over it, if the known way back is cheap enough; else through the part first, and then over the better of the two links there.

## First step: the smallest games, by program

One level `s`, parts `p - m - q` (inner links in `[W/2, W]`), `t`; all cut links in `[1, 2]`.  Every true weight is the lower or the upper end of its interval, so the numbers are lower bounds for the values of the
games; bisection with error at most `1/80`.  This is a computation, not a Lean proof, and no theorem uses it.  First and last cut have all links.

| parts, inner cuts | `W = 1/2` | `W = 1` | `W = 2` |
|---|---|---|---|
| 3, both with all links (18 links) | 1.431 | 1.428 (#7556) | 1.300 |
| 3, all links and three links (17 links) | 1.309 | 1.288 | 1.200 |
| 3, three links twice (16 links), largest pattern computed | 1.309 | 1.288 | 1.200 |
| 3, two one-sided cuts in a row, largest of the 15 patterns computed | 1.313 | 1.288 | 1.200 |

The record of the computation (notes(7568) and `Lean/ownscratch/lane5/t7568`) does not say how many patterns of two one-sided cuts in a row exist, nor how the 15 computed ones were chosen.

**No computed pattern has a larger value than the game with all links**, so none was taken to a second level.

## Why cuts with three links next to each other are different

Also by program, not a Lean proof, in a model of long rows (`ω = 1`, links `1` or `2`, heavy parts, so that no part is crossed twice; offline each cut counts its least link):
* a long row in which every cut has three links, and the missing links of neighbouring cuts are at different ports of the part between them, costs there and back exactly `1` more per cut than twice the offline cost.  The
  accounting of this file and of `EstimatesMiddleParts` (one plan for the way through, one for the way there and back) needs a number below `1`.  So **two separate plans cannot give a constant gain on such rows**;
* an adversary that keeps both bounds at once exists if the missing link may depend on the port where the robot stands.  The graph is known in advance, so this is no instance.  For fixed periodic patterns of
  cuts (all links, pairs, three links; all words of length at most 6) no such adversary was found, within the reserves tried;
* so a strategy for these rows probably has to change between the two plans on the way.  This is neither proved nor refuted here.

## Status

| source | Lean | status |
|---|---|---|
| (none) one cut with three links, there and back | `EstimatesMissingLinks.miss_three_poor`, `miss_three_skip`, `miss_three_rich`, `MissRow.two_three` | PROVED (`miss_three_*`: real inequalities under the bounds on the links that they state; `two_three`: hypotheses `MissRow`, `k i = .three`, `ω (i + 1) ≤ ω i`, and `MissTwo` and `MissOnce` for part `i + 1`, which `turn` supplies when the next cut has all links) |
| (none) item (1): ratio at most `2 - 1/10000` on nested rows with such cuts | `EstimatesMissingLinks.missRule_nested`, `missRule_tree` | PROVED (hypothesis: `MissNested`, or a layout `BranchTree` of `MissBlock`; both ask that a cut with three links stands between cuts with all links that do not weigh more) |
| (none) the pattern and the boxes are of the model | `threeLinksAt_pattern`, `threeLinks_levels` | PROVED (no hypothesis) |
| (none) every odd inner cut has exactly three links, at every depth | `threeLinks_cut` | PROVED (hypotheses: `i` odd, `i < m`, `o 0 ≥ 9/5`, `o (n + 1) ≥ 9/5 o n`) |
| (none) the instances exist and `growthRule` has ratio at most `2 - 1/10000` on them | `threeLinks_ratio` | PROVED (hypotheses: `m ≥ 1` and the same on `o`) |
| (none) item (3): no family of these instances proves row E2 at `ϑ = 2` | `threeLinks_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) item (1) for cuts with three links next to each other, next to another cut that misses links, or next to a heavier cut | none | NOT STATED |
| (none) item (2): one-sided cuts next to each other, next to a `pair`, or next to a heavier cut | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesThreeLinks

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesGrowth
open MobilityMatters.Survey.OnlineExploration.EstimatesFirstLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesMixedCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesMissingLinks

/-- **Every second inner cut has three links**: the cuts `1, 3, 5, …` before the last one.  The others have all links. -/
def threeLinksAt (m i : ℕ) : MissKind := if i % 2 = 1 ∧ i < m then .three else .full

theorem threeLinksAt_odd {m i : ℕ} (h : i % 2 = 1) (hi : i < m) : threeLinksAt m i = .three := ite_eq_left ⟨h, hi⟩

theorem threeLinksAt_even {m i : ℕ} (h : i % 2 = 0) : threeLinksAt m i = .full := ite_eq_right fun h' => by omega

/-- A cut that is not one with all links is odd. -/
theorem threeLinksAt_sided {m i : ℕ} (h : (threeLinksAt m i).Sided) : i % 2 = 1 := by
  by_contra h1
  rw [threeLinksAt_even (by omega)] at h
  rcases h with h | h | h | h <;> cases h

/-- The pattern is allowed: beside each cut with three links stand cuts with all links. -/
theorem threeLinksAt_pattern (m : ℕ) : MissPattern m (threeLinksAt m) := by
  refine ⟨fun i _ => ?_, fun i _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases h : i % 2 = 1 ∧ i < m
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, h.2⟩))
    · exact Or.inl (ite_eq_right h)
  · have := threeLinksAt_sided h
    exact threeLinksAt_even (by omega)
  · have := threeLinksAt_sided h
    exact threeLinksAt_even (by omega)

/-- **The boxes**: level `0` is a single link `[1, 2]`; level `n + 1` is a row of `m` boxes of level `n`, with cuts `[o n, 2 o n]`, in which every second inner cut has three links. -/
noncomputable def threeLinksBox (m : ℕ) (o : ℕ → ℝ) : ℕ → GrowthBox
  | 0 => mixedRow (M := 0) (fun j => j.elim0) 1 fun _ => 1
  | n + 1 => missBox (M := m) (fun _ => threeLinksBox m o n) (o n) (fun _ => 1) (threeLinksAt m)

/-- The boxes are levels with missing links. -/
theorem threeLinks_levels (m : ℕ) (o : ℕ → ℝ) : ∀ n, MissLevels m o n (threeLinksBox m o n)
  | 0 => .zero
  | n + 1 => .succ (fun _ => threeLinks_levels m o n) (fun _ => by norm_num) (threeLinksAt_pattern m)

/-- **Every odd inner cut has exactly three links**, at every depth. -/
theorem threeLinks_cut {m : ℕ} {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {i : ℕ} (hi : i % 2 = 1) (him : i < m) :
    MissCut (threeLinksBox m o (n + 1)).G (firstDoor (fun _ : Fin m => threeLinksBox m o n) false) (firstDoor (fun _ : Fin m => threeLinksBox m o n) true) i .three := by
  have h := miss_box_cut (X := fun _ : Fin m => threeLinksBox m o n) (threeLinksAt_pattern m) (fun _ => (missLevels_good h0 h1 (threeLinks_levels m o n)).2.2)
    (g := (threeLinksBox m o (n + 1)).G) (fun _ _ => Iff.rfl) him.le
  rwa [threeLinksAt_odd hi him] at h

/-- **Cuts with three links, every depth and every `m ≥ 1`** (cuts with three links occur from `m ≥ 2` on, `threeLinks_cut`; for `m = 1` all cuts have all links): each box is an instance of the model with `ϑ = 2` and at least `n + 2` nodes, and for all true weights `growthRule` has ratio at most `2 - 1/10000`. -/
theorem threeLinks_ratio {m : ℕ} (hm : 1 ≤ m) {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) : MixedSolved n (threeLinksBox m o n) :=
  missingLinks_levels hm h0 h1 (threeLinks_levels m o n)

/-- **No family of these instances proves row E2 at `ϑ = 2`.**  `MissTree` holds nested rows whose cuts have any of the 15 sets of links, where a cut with one or three links, or with two at one port, stands between cuts with
all links that do not weigh more; it also holds the trees of blocks of the earlier files.  A bound that some of these instances force on every strategy is at most `2 - 1/10000`. -/
theorem threeLinks_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, MissTree I.known ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 10000 :=
  missingLinks_no_family h

end MobilityMatters.Survey.OnlineExploration.EstimatesThreeLinks
