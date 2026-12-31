module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesLooks

@[expose] public section

/-!
# Online exploration, variant `estimates`: any number of long paths between two nodes, a gain that depends on `ϑ` only

Hub task #7527, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  This file gives a robot strategy on one more class of
graphs, not on all instances.  **Ladders and outerplanar graphs are not covered** (see the end).

## Results

1. **`r` long paths between `s` and `t`** (`laddersRule_theta`): every number `r` of paths, any lengths, all announced intervals.  The ratio is at most
   `min(ϑ, 2) - 1/40000` for `5/3 ≤ ϑ ≤ 2`.  More exactly it is at most `ϑ - laddersGain ϑ` with `laddersGain ϑ = (ϑ - 1) looksGain ϑ/(64 ϑ²)`, for all `1 < ϑ ≤ 3`
   (`laddersRule_theta_gain`, `laddersRule_paths`).  **The gain depends neither on `r` nor on the lengths**; `chordsRule` has a gain that tends to `0` with `r`, and
   `looksRule` needs `r ≤ 3` or paths with two links.  The gain is small (`1/8448` at `ϑ = 2`) and was not optimised.
2. **Trees of blocks** (`laddersRule_tree`): every block is a single link, or is a `ChordsTwo` block with at most `|B| + 1` links, or consists of long paths from its entry to its exit.
3. One algorithm, `laddersRule`, does this; on every instance its ratio is at most `ϑ` (`laddersRule_solves`).

## The rule (`LaddersPaths.plan`)

For the lower ends let `X` be the dearest link of a path and `N` the weight of the rest.  An offline walk from `s` to `t` crosses an odd number of the paths; on every
other path it leaves out at most one link, the *gap*, and uses the rest at least twice (`LaddersPaths.offline`).

* **One path** (`ladders_one`, `ladders_share`).  If `X ≤ N`, the robot crosses the path.  Otherwise it leaves a gap at one of the two dearest links: it walks from `s` to the
  first of them, sees its weight, and leaves the gap there if the weight is above `(1 + ϑ)/2` times the lower end of the second one, otherwise at the second one.  In both
  cases it pays at most `(1 + ϑ)/2` times what the offline walk pays on this path.
* If the number of crossed paths is odd, this is a walk, with ratio `(1 + ϑ)/2`: first the near parts from `s`, then the crossings, then the far parts from `t`.
* Otherwise one path `f` is served in the other way, the one with the least `|X - N|`.  The offline walk also serves some path in the other way.  Together these two paths have
  ratio at most `ϑ`, all others `(1 + ϑ)/2` (`ladders_spread`).  This is enough if the others carry a fixed part of the lower weight.
* Otherwise `f` and one more path carry nearly all of it.  Then the robot can look at the dearest link of every other path cheaply (`LaddersPaths.peek`).  It takes the
  path with the cheapest of these links as a third path, and follows the plan `looks_plan` for three paths.

The gain does not depend on `r` because the ratio `(1 + ϑ)/2` holds path by path, and only the parity of the number of crossings joins the paths.

## Numerical search (before the proofs, not used in them; about 11 CPU-minutes)

*Ladders* (two paths of `k` nodes joined by `k` rungs), `s` a corner.  For given lower ends and two weights `lo`, `ϑ lo` per link, the best ratio of any strategy was computed
exactly (up to rounding), and the lower ends were changed by local search.  The values are the worst instances found, so they are not upper limits; for `k = 4` only about `10⁴` instances were
tried in each case.

| `t` | `ϑ = 2`, `k = 2, 3, 4` | `ϑ = 5/3`, `k = 2, 3, 4` |
|---|---|---|
| last column, side of `s` | 1.166, 1.482, 1.489 | 1.125, 1.401, 1.390 |
| last column, other side | 1.400, 1.500, 1.498 | 1.333, 1.400, 1.382 |
| `t = s` | 1.129, 1.142, 1.144 | 1.103, 1.111, 1.105 |
| first column, other side | 1.166, 1.166, 1.164 | 1.125, 1.125, 1.123 |

The best ratio does not seem to grow with `k`.  This speaks for a strategy and against a lower bound on ladders.  No rule for ladders was tried in the search.

*Long paths.*  The claims on one path held in `5.7 · 10⁶` random cases.  Without the case of few paths the rule reaches `ϑ` (found with 4 paths), so that case is needed.

## Status

| source | Lean | status |
|---|---|---|
| (none) where to leave the gap on one path | `ladders_one` | PROVED (hypotheses: `1 < θ ≤ 3`, at least one link, lower ends `> 0`) |
| (none) one path in its natural way, and in the other way | `ladders_share`, `ladders_flip` | PROVED (hypotheses: `1 < θ`, the relations between the numbers of one path) |
| (none) what an offline walk pays | `LaddersPaths.offline` | PROVED (hypotheses: `LaddersPaths`, weights `≥ 0`) |
| (none) every choice with an odd number of crossings is a walk | `LaddersPaths.walk` | PROVED (hypotheses: `LaddersPaths`, the number of crossings is odd) |
| (none) online walks that choose the gaps on the way | `LaddersPaths.tails`, `LaddersPaths.modes` | PROVED (hypotheses: `LaddersPaths`, `p i ≤ q i < m i`; for `modes` also an odd number of crossings) |
| (none) the sum over the paths when the weight is spread | `ladders_spread` | PROVED (hypotheses: the bounds of `ladders_share` and `ladders_flip` for the paths) |
| (none) a plan for at most three of the paths | `LaddersPaths.sub`, `LaddersPaths.few_plan` | PROVED (hypotheses: `LaddersPaths`, at most 3 paths, `1 < θ`, lower ends `> 0`) |
| (none) few paths carry the weight | `LaddersPaths.peek` | PROVED (hypotheses: `LaddersPaths`, `1 < θ`, lower ends `> 0`, at most two paths in `E` and one outside) |
| (none) a plan with ratio `θ - laddersGain θ` | `LaddersPaths.plan` | PROVED (hypotheses: `LaddersPaths`, `1 < θ ≤ 3`, lower ends `> 0`) |
| (none) the same as a ratio of `laddersRule` | `laddersRule_paths`, `laddersRule_theta_gain` | PROVED (hypotheses: the graph consists of paths between `s` and `t`, `1 < ϑ ≤ 3`) |
| (none) ratio at most `min(ϑ, 2) - 1/40000` | `laddersRule_theta` | PROVED (hypotheses: `LaddersTheta r` between `s` and `t`, `5/3 ≤ ϑ ≤ 2`) |
| (none) trees of blocks | `ladders_layout`, `laddersRule_tree` | PROVED (hypotheses: a layout `BranchTree` whose blocks are `LaddersBlock`, `1 < ϑ ≤ 3`) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `laddersRule` | `laddersRule_solves` | PROVED (no hypothesis: every instance) |
| (none) such instances exist for every number of paths, every length `≥ 2` and `ϑ ≥ 1` | `laddersKnown`, `laddersKnown_vartheta` | PROVED |
| (none) ladders, every `k`, a gain that depends on `ϑ` only (item (1) of the brief) | none | NOT STATED: open |
| (none) all 2-connected outerplanar graphs (first half of item (2)) | none | NOT STATED: open |
| (none) a class that forces `min(ϑ, 2)` (item (3)) | none | NOT STATED: none found |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Ladders and outerplanar graphs.**  Three ideas were examined on paper only, without a proof:
  cutting the ladder at the cheapest of `M` rungs loses about `1/M` of the weight, and the known gain for a piece with `M` rungs is far smaller than that;
  contracting the links shared by the walk `P` and a bad walk `Q` (as in `chords_shared`) leaves graphs in which parallel links are nested without a bound, and exchanging two of them
  changes the parity at many nodes;
  replanning after every step gives a gain on fans whose rungs are all revealed, but it is not clear which part of the gain is kept when the other columns are hidden.
* `s` or `t` inside a path, and a round trip `s = t` at a hub (it can occur in a tree of blocks).
* `ϑ > 2 + laddersGain ϑ`: there the bound is above `2`.  Randomised algorithms.
* A lower bound for every strategy.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesLadders
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks

/-! ## One path: where to leave the gap -/

section OnePath

variable {θ P Q M p q r z X Y R x y : ℝ}

/-- The first of the two dearest links is cheap, the gap is at the second one: compared with every other gap. -/
theorem ladders_gap_far (hθ : 1 < θ) (hM : 0 < M) (hMp : M ≤ p) (hMQ : M ≤ Q) (hq : Q ≤ q) (hr : 0 ≤ r) (h : p ≤ (1 + θ) / 2 * Q) (hz : z ≤ r) (hz' : z ≤ θ * M) :
    r + p ≤ (1 + θ) / 2 * (r + q) ∧ r + p ≤ (1 + θ) / 2 * (r + p) ∧ r + p ≤ (1 + θ) / 2 * (r - z + p + q) := by
  have hd : 0 < θ - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hd.le hr, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + θ) (sub_nonneg.2 hq)]
  · nlinarith [mul_nonneg hd.le hr, mul_nonneg hd.le (hM.le.trans hMp)]
  · nlinarith [mul_nonneg hd.le (sub_nonneg.2 hz), mul_nonneg hd.le (sub_nonneg.2 hMp), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + θ) (sub_nonneg.2 (hMQ.trans hq))]

/-- The first of the two dearest links is dear, the gap is there: compared with every other gap. -/
theorem ladders_gap_near (hθ : 1 < θ) (hM : 0 < M) (hMQ : M ≤ Q) (hq : Q ≤ q) (hq' : q ≤ θ * Q) (hr : 0 ≤ r) (h : (1 + θ) / 2 * Q < p) (hz : z ≤ r) (hz' : z ≤ θ * M) :
    r + q ≤ (1 + θ) / 2 * (r + p) ∧ r + q ≤ (1 + θ) / 2 * (r + q) ∧ r + q ≤ (1 + θ) / 2 * (r - z + p + q) := by
  have hd : 0 < θ - 1 := by linarith
  have hQ : 0 < Q := hM.trans_le hMQ
  have hMp : M ≤ p := by nlinarith [mul_pos hd hQ]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hd.le hr, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + θ) (sub_nonneg.2 h.le), mul_nonneg (sq_nonneg (θ - 1)) hQ.le]
  · nlinarith [mul_nonneg hd.le hr, mul_nonneg hd.le (hQ.le.trans hq)]
  · nlinarith [mul_nonneg hd.le (sub_nonneg.2 hz), mul_nonneg hd.le (sub_nonneg.2 (hMQ.trans hq)), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + θ) (sub_nonneg.2 hMp)]

/-- The gap at the dearest link `x`, compared with a crossing. -/
theorem ladders_cross_x (hθ : 1 < θ) (h3 : θ ≤ 3) (hX : 0 < X) (hx : X ≤ x) (hy : y ≤ θ * Y) (hy0 : 0 ≤ y) (hr : r ≤ θ * R) (hr0 : 0 ≤ r) (hY : 0 ≤ Y) (hR : 0 ≤ R)
    (hN : R + Y < X) : 2 * (r + y) ≤ (1 + θ) / 2 * (r + y + x) ∧ 2 * (r + y) + θ * (X - (R + Y)) ≤ θ * (r + y + x) := by
  have hd : 0 < θ - 1 := by linarith
  have h3' : 0 ≤ 3 - θ := by linarith
  constructor
  · nlinarith [mul_nonneg h3' (sub_nonneg.2 hr), mul_nonneg h3' (sub_nonneg.2 hy), mul_nonneg (mul_nonneg h3' (by linarith : 0 ≤ θ)) (sub_nonneg.2 hN.le),
      mul_nonneg (sq_nonneg (θ - 1)) hX.le, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + θ) (sub_nonneg.2 hx)]
  · have h1 := mul_nonneg (by linarith : 0 ≤ θ) (sub_nonneg.2 hx)
    have h2 := mul_nonneg (mul_nonneg hd.le (by linarith : 0 ≤ θ)) (add_nonneg hR hY)
    have h4 := mul_nonneg (by linarith : 0 ≤ θ) (add_nonneg hR hY)
    rcases le_total θ 2 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hr), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hy)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) hr0, mul_nonneg (sub_nonneg.2 h) hy0]

/-- The gap at the second dearest link `y`, after the dearest link `x` was seen to be cheap: compared with a crossing. -/
theorem ladders_cross_y (hθ : 1 < θ) (h3 : θ ≤ 3) (hY : 0 < Y) (hx : X ≤ x) (hy : Y ≤ y) (hr : r ≤ θ * R) (hr0 : 0 ≤ r) (hR : 0 ≤ R)
    (hN : R + Y < X) (h : x ≤ (1 + θ) / 2 * Y) : 2 * (r + x) ≤ (1 + θ) / 2 * (r + x + y) ∧ 2 * (r + x) + θ * (X - (R + Y)) ≤ θ * (r + x + y) := by
  have hd : 0 < θ - 1 := by linarith
  have h0 : 0 ≤ θ := by linarith
  have h3' : 0 ≤ 3 - θ := by linarith
  constructor
  · nlinarith [mul_nonneg h3' (sub_nonneg.2 hr), mul_nonneg (mul_nonneg h3' h0) (sub_nonneg.2 hN.le), mul_nonneg (mul_nonneg h3' h0) (sub_nonneg.2 hx),
      mul_nonneg (mul_nonneg h3' (by linarith : (0 : ℝ) ≤ 1 + θ)) (sub_nonneg.2 h), mul_nonneg (pow_nonneg hd.le 3) hY.le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + θ) (sub_nonneg.2 hy)]
  · have h1 := mul_nonneg h0 (sub_nonneg.2 hx)
    have h2 := mul_nonneg h0 (sub_nonneg.2 hy)
    have h4 := mul_nonneg hd.le hY.le
    have h5 := mul_nonneg (mul_nonneg hd.le h0) hR
    have h6 := mul_nonneg h0 hR
    rcases le_total θ 2 with h' | h'
    · nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 hr)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h') hr0, mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 hx)]

/-- The gap at the second dearest link `y`, which comes first and was seen to be dear: compared with a crossing. -/
theorem ladders_cross_first (hθ : 1 < θ) (h3 : θ ≤ 3) (hX : 0 < X) (hx : X ≤ x) (hx' : x ≤ θ * X) (hy' : y ≤ θ * Y) (hr : r ≤ θ * R) (hr0 : 0 ≤ r)
    (hR : 0 ≤ R) (hN : R + Y < X) (h : (1 + θ) / 2 * X < y) :
    2 * (r + x) ≤ (1 + θ) / 2 * (r + x + y) ∧ 2 * (r + x) + θ * (X - (R + Y)) ≤ θ * (r + x + y) := by
  have hd : 0 < θ - 1 := by linarith
  have h0 : 0 ≤ θ := by linarith
  have h3' : 0 ≤ 3 - θ := by linarith
  constructor
  · nlinarith [mul_nonneg h3' (sub_nonneg.2 hr), mul_nonneg (mul_nonneg h3' h0) (sub_nonneg.2 hN.le), mul_nonneg h3' (sub_nonneg.2 hx'), mul_nonneg h3' (sub_nonneg.2 hy'),
      mul_nonneg (sq_nonneg (θ - 1)) hX.le]
  · have h5 := mul_nonneg (mul_nonneg hd.le h0) hR
    have h6 := mul_nonneg h0 hR
    rcases le_total θ 2 with h' | h'
    · nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 hr), mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 hx'), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + θ) (sub_nonneg.2 h.le),
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * θ - 1) hd.le) hX.le]
    · have h7 : 0 ≤ Y := by nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 + θ) hX]
      nlinarith [mul_nonneg (sub_nonneg.2 h') hr0, mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 hx), mul_nonneg h0 (sub_nonneg.2 h.le), mul_nonneg h0 h7,
        mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h')) hX.le]

/-- **One path served from both ends.**  `a` is its dearest link for the lower ends `l`.  The robot comes to the link `p`, sees its weight and leaves the gap at `p` or
at the later link `q`.  If `a` is longer than the rest, the price is at most `(1 + θ)/2` times the price of every other way to serve the path, and it leaves
room for the price of the change to a crossing. -/
theorem ladders_one (hθ : 1 < θ) (h3 : θ ≤ 3) {m : ℕ} (hm : 0 < m) {l : ℕ → ℝ} (hl : ∀ k < m, 0 < l k) :
    ∃ a p q : ℕ, ∃ τ : ℝ, a < m ∧ p ≤ q ∧ q < m ∧ (∀ k < m, l k ≤ l a) ∧ (∑ k ∈ Finset.range m, l k - l a < l a →
      ∀ d : ℕ → ℝ, (∀ k < m, l k ≤ d k ∧ d k ≤ θ * l k) → ∀ g, g = (if d p ≤ τ then q else p) →
        (∀ g' < m, 2 * (∑ k ∈ Finset.range m, d k - d g) ≤ (1 + θ) / 2 * (2 * (∑ k ∈ Finset.range m, d k - d g'))) ∧
        2 * (∑ k ∈ Finset.range m, d k - d g) ≤ (1 + θ) / 2 * ∑ k ∈ Finset.range m, d k ∧
        2 * (∑ k ∈ Finset.range m, d k - d g) + θ * (l a - (∑ k ∈ Finset.range m, l k - l a)) ≤ θ * ∑ k ∈ Finset.range m, d k) := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.range m) l ⟨0, Finset.mem_range.2 hm⟩
  rw [Finset.mem_range] at ha
  have hmax' : ∀ k < m, l k ≤ l a := fun k hk => hmax k (Finset.mem_range.2 hk)
  rcases (Finset.range m |>.erase a).eq_empty_or_nonempty with he | he
  · -- a single link
    have hr : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range m, f k = f a := fun f => by
      rw [← Finset.add_sum_erase _ f (Finset.mem_range.2 ha), he]; simp
    refine ⟨a, a, a, 0, ha, le_rfl, ha, hmax', fun _ d hd g hg => ?_⟩
    have hga : g = a := by rw [hg]; split_ifs <;> rfl
    have h1 := (hd a ha).1
    have h2 := hl a ha
    rw [hr d, hr l, hga]
    refine ⟨fun g' hg' => ?_, by nlinarith, by nlinarith⟩
    have : g' = a := by
      by_contra h
      exact Finset.notMem_empty g' (he ▸ Finset.mem_erase.2 ⟨h, Finset.mem_range.2 hg'⟩)
    rw [this]; simp
  · obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image _ l he
    obtain ⟨hba, hbm⟩ := Finset.mem_erase.1 hb
    rw [Finset.mem_range] at hbm
    let Z := ((Finset.range m).erase a).erase b
    have hs : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range m, f k = f a + (f b + ∑ k ∈ Z, f k) := fun f => by
      rw [Finset.add_sum_erase _ f hb, Finset.add_sum_erase _ f (Finset.mem_range.2 ha)]
    have hZ : ∀ k ∈ Z, k < m := fun k hk => Finset.mem_range.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
    have hY := hl b hbm
    have hYX := hmax' b hbm
    have hR : 0 ≤ ∑ k ∈ Z, l k := Finset.sum_nonneg fun k hk => (hl k (hZ k hk)).le
    refine ⟨a, min a b, max a b, (1 + θ) / 2 * l (max a b), ha, min_le_max, max_lt ha hbm, hmax', fun hN d hd g hg => ?_⟩
    have hx := hd a ha
    have hy := hd b hbm
    have hr1 : ∑ k ∈ Z, l k ≤ ∑ k ∈ Z, d k := Finset.sum_le_sum fun k hk => (hd k (hZ k hk)).1
    have hr2 : ∑ k ∈ Z, d k ≤ θ * ∑ k ∈ Z, l k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk => (hd k (hZ k hk)).2
    have hz : ∀ k ∈ Z, d k ≤ ∑ k ∈ Z, d k ∧ d k ≤ θ * l b := fun k hk =>
      ⟨Finset.single_le_sum (f := d) (fun k hk => (hl k (hZ k hk)).le.trans (hd k (hZ k hk)).1) hk,
        (hd k (hZ k hk)).2.trans (mul_le_mul_of_nonneg_left (hbmax k (Finset.mem_of_mem_erase hk)) (by linarith))⟩
    have hg3 : ∀ g' < m, g' = a ∨ g' = b ∨ g' ∈ Z := fun g' h => by
      by_cases h1 : g' = a
      · exact Or.inl h1
      by_cases h2 : g' = b
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_range.2 h⟩⟩))
    rw [hs l] at hN ⊢
    rw [hs d]
    generalize ∑ k ∈ Z, d k = r at *
    generalize ∑ k ∈ Z, l k = R at *
    have hX : 0 < l a := hY.trans_le hYX
    have hr0 := hR.trans hr1
    rcases lt_or_gt_of_ne hba with hab | hab
    · -- the second dearest link comes first
      rw [min_eq_right hab.le, max_eq_left hab.le] at hg
      by_cases h : d b ≤ (1 + θ) / 2 * l a
      · obtain rfl : g = a := by rw [hg, ite_eq_left h]
        obtain ⟨k1, k2⟩ := ladders_cross_x hθ h3 hX hx.1 hy.2 (hY.le.trans hy.1) hr2 hr0 hY.le hR (by linarith)
        refine ⟨fun g' hg' => ?_, by linarith, by linarith⟩
        rcases hg3 g' hg' with rfl | rfl | hk
        · have := (ladders_gap_far (z := 0) hθ hY hy.1 hYX hx.1 hr0 h hr0 (by nlinarith)).2.1; linarith
        · have := (ladders_gap_far (z := 0) hθ hY hy.1 hYX hx.1 hr0 h hr0 (by nlinarith)).1; linarith
        · have := (ladders_gap_far hθ hY hy.1 hYX hx.1 hr0 h (hz g' hk).1 (hz g' hk).2).2.2; linarith
      · obtain rfl : g = b := by rw [hg, ite_eq_right h]
        obtain ⟨k1, k2⟩ := ladders_cross_first hθ h3 hX hx.1 hx.2 hy.2 hr2 hr0 hR (by linarith) (not_le.1 h)
        refine ⟨fun g' hg' => ?_, by linarith, by linarith⟩
        rcases hg3 g' hg' with rfl | rfl | hk
        · have := (ladders_gap_near (z := 0) hθ hY hYX hx.1 hx.2 hr0 (not_le.1 h) hr0 (by nlinarith)).1; linarith
        · have := (ladders_gap_near (z := 0) hθ hY hYX hx.1 hx.2 hr0 (not_le.1 h) hr0 (by nlinarith)).2.1; linarith
        · have := (ladders_gap_near hθ hY hYX hx.1 hx.2 hr0 (not_le.1 h) (hz g' hk).1 (hz g' hk).2).2.2; linarith
    · rw [min_eq_left hab.le, max_eq_right hab.le] at hg
      by_cases h : d a ≤ (1 + θ) / 2 * l b
      · obtain rfl : g = b := by rw [hg, ite_eq_left h]
        obtain ⟨k1, k2⟩ := ladders_cross_y hθ h3 hY hx.1 hy.1 hr2 hr0 hR (by linarith) h
        refine ⟨fun g' hg' => ?_, by linarith, by linarith⟩
        rcases hg3 g' hg' with rfl | rfl | hk
        · have := (ladders_gap_far (z := 0) hθ hY (hYX.trans hx.1) le_rfl hy.1 hr0 h hr0 (by nlinarith)).1; linarith
        · have := (ladders_gap_far (z := 0) hθ hY (hYX.trans hx.1) le_rfl hy.1 hr0 h hr0 (by nlinarith)).2.1; linarith
        · have := (ladders_gap_far hθ hY (hYX.trans hx.1) le_rfl hy.1 hr0 h (hz g' hk).1 (hz g' hk).2).2.2; linarith
      · obtain rfl : g = a := by rw [hg, ite_eq_right h]
        obtain ⟨k1, k2⟩ := ladders_cross_x hθ h3 hX hx.1 hy.2 (hY.le.trans hy.1) hr2 hr0 hY.le hR (by linarith)
        refine ⟨fun g' hg' => ?_, by linarith, by linarith⟩
        rcases hg3 g' hg' with rfl | rfl | hk
        · have := (ladders_gap_near (z := 0) hθ hY le_rfl hy.1 hy.2 hr0 (not_le.1 h) hr0 (by nlinarith)).2.1; linarith
        · have := (ladders_gap_near (z := 0) hθ hY le_rfl hy.1 hy.2 hr0 (not_le.1 h) hr0 (by nlinarith)).1; linarith
        · have := (ladders_gap_near hθ hY le_rfl hy.1 hy.2 hr0 (not_le.1 h) (hz g' hk).1 (hz g' hk).2).2.2; linarith

end OnePath

/-! ## Sums over the paths -/

section Sums

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {f i₁ : ι} {t o M e : ι → ℝ} {θ β D : ℝ}

/-- **The spread case**: the paths other than `f` and `i₁` are served with ratio `β`, and `f` and `i₁` together with ratio `θ`. -/
theorem ladders_spread (hβ : β ≤ θ) (hθ : 0 ≤ θ) (hf : f ∈ I) (h1 : i₁ ∈ I) (ht : ∀ i ∈ I, i ≠ f → t i ≤ β * o i) (hM : ∀ i ∈ I, M i ≤ o i)
    (hsame : i₁ = f → t f ≤ θ * o f) (hne : i₁ ≠ f → t i₁ + θ * e i₁ ≤ θ * o i₁ ∧ t f ≤ θ * (M f + e f) ∧ e f ≤ e i₁)
    (hD : D ≤ ∑ i ∈ (I.erase f).erase i₁, M i) : ∑ i ∈ I, t i ≤ θ * ∑ i ∈ I, o i - (θ - β) * D := by
  have hsub : ∀ i ∈ (I.erase f).erase i₁, i ∈ I ∧ i ≠ f := fun i hi =>
    ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi), Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)⟩
  have a1 : ∑ i ∈ (I.erase f).erase i₁, t i ≤ θ * ∑ i ∈ (I.erase f).erase i₁, o i - (θ - β) * D := by
    have b1 : ∑ i ∈ (I.erase f).erase i₁, t i ≤ β * ∑ i ∈ (I.erase f).erase i₁, o i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => ht i (hsub i hi).1 (hsub i hi).2
    have b2 : ∑ i ∈ (I.erase f).erase i₁, M i ≤ ∑ i ∈ (I.erase f).erase i₁, o i := Finset.sum_le_sum fun i hi => hM i (hsub i hi).1
    nlinarith [mul_le_mul_of_nonneg_left (hD.trans b2) (sub_nonneg.2 hβ)]
  rw [← Finset.add_sum_erase I t hf, ← Finset.add_sum_erase I o hf]
  by_cases h : i₁ = f
  · have := hsame h
    rw [h, Finset.erase_eq_of_notMem (Finset.notMem_erase f I)] at a1
    linarith
  · obtain ⟨b1, b2, b3⟩ := hne h
    have h2 : i₁ ∈ I.erase f := Finset.mem_erase.2 ⟨h, h1⟩
    rw [← Finset.add_sum_erase _ t h2, ← Finset.add_sum_erase _ o h2]
    nlinarith [mul_le_mul_of_nonneg_left (hM f hf) hθ, mul_le_mul_of_nonneg_left b3 hθ]

end Sums

/-! ## Long paths between two nodes -/

section Paths

variable {V ι : Type} {G : SimpleGraph V} {B : Finset V} {u v : V} {I : Finset ι} {m : ι → ℕ} {c : ι → ℕ → V}

/-- The link number `k` of the path `i`. -/
def laddersEdge (c : ι → ℕ → V) (i : ι) (k : ℕ) : Sym2 V := s(c i k, c i (k + 1))

/-- **The block `B` consists of long paths between two hubs** `u ≠ v`: for every `i` in the finite set `I` a path `c i 0 = u, c i 1, …, c i (m i) = v`.  The paths
share only the hubs, and they contain all links of the block.  Their number and their lengths `m i ≥ 1` are arbitrary. -/
structure LaddersPaths (G : SimpleGraph V) (B : Finset V) (u v : V) (I : Finset ι) (m : ι → ℕ) (c : ι → ℕ → V) : Prop where
  ne : u ≠ v
  some : I.Nonempty
  pos : ∀ i ∈ I, 0 < m i
  left : ∀ i ∈ I, c i 0 = u
  right : ∀ i ∈ I, c i (m i) = v
  inner : ∀ i ∈ I, ∀ j ∈ I, ∀ a b, 0 < a → a < m i → b ≤ m j → c i a = c j b → i = j ∧ a = b
  single : ∀ i ∈ I, ∀ j ∈ I, m i = 1 → m j = 1 → i = j
  mem : ∀ x, x ∈ B ↔ ∃ i ∈ I, ∃ k ≤ m i, c i k = x
  link : ∀ a b, BranchLink G B a b ↔ ∃ i ∈ I, ∃ k < m i, (a = c i k ∧ b = c i (k + 1)) ∨ (a = c i (k + 1) ∧ b = c i k)

/-- The weight of the path `i`. -/
noncomputable def laddersSum (m : ι → ℕ) (c : ι → ℕ → V) (w : Sym2 V → ℝ) (i : ι) : ℝ := ∑ k ∈ Finset.range (m i), w (laddersEdge c i k)

/-- Two positions with the same node. -/
theorem LaddersPaths.same (H : LaddersPaths G B u v I m c) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) {a b : ℕ} (ha : a ≤ m i) (hb : b ≤ m j) (h : c i a = c j b) :
    (i = j ∧ a = b) ∨ (a = 0 ∧ b = 0) ∨ (a = m i ∧ b = m j) := by
  by_cases h1 : 0 < a ∧ a < m i
  · exact Or.inl (H.inner i hi j hj a b h1.1 h1.2 hb h)
  by_cases h2 : 0 < b ∧ b < m j
  · obtain ⟨e1, e2⟩ := H.inner j hj i hi b a h2.1 h2.2 ha h.symm
    exact Or.inl ⟨e1.symm, e2.symm⟩
  have h3 : a = 0 ∨ a = m i := by omega
  have h4 : b = 0 ∨ b = m j := by omega
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
  · exact Or.inr (Or.inl ⟨h3, h4⟩)
  · rw [h3, h4, H.left i hi, H.right j hj] at h; exact absurd h H.ne
  · rw [h3, h4, H.right i hi, H.left j hj] at h; exact absurd h.symm H.ne
  · exact Or.inr (Or.inr ⟨h3, h4⟩)

/-- All links are different. -/
theorem LaddersPaths.edge_inj (H : LaddersPaths G B u v I m c) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) {a b : ℕ} (ha : a < m i) (hb : b < m j)
    (h : laddersEdge c i a = laddersEdge c j b) : i = j ∧ a = b := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases H.same hi hj ha.le hb.le h1 with h3 | h3 | h3
    · exact h3
    · rcases H.same hi hj ha hb h2 with h4 | h4 | h4
      · exact ⟨h4.1, by omega⟩
      · omega
      · exact ⟨H.single i hi j hj (by omega) (by omega), by omega⟩
    · omega
  · rcases H.same hi hj ha.le hb h1 with ⟨h3, h3'⟩ | h3 | h3
    · subst h3
      rcases H.same hi hj ha hb.le h2 with h4 | h4 | h4 <;> omega
    · omega
    · omega

/-- The links of the paths are links of the block. -/
theorem LaddersPaths.step (H : LaddersPaths G B u v I m c) {i : ι} (hi : i ∈ I) {k : ℕ} (hk : k < m i) : BranchLink G B (c i k) (c i (k + 1)) :=
  (H.link _ _).2 ⟨i, hi, k, hk, Or.inl ⟨rfl, rfl⟩⟩

/-- Every link of the block is a link of a path. -/
theorem LaddersPaths.edge (H : LaddersPaths G B u v I m c) {a b : V} (h : BranchLink G B a b) : ∃ i ∈ I, ∃ k < m i, s(a, b) = laddersEdge c i k := by
  obtain ⟨i, hi, k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (H.link a b).1 h
  · exact ⟨i, hi, k, hk, rfl⟩
  · exact ⟨i, hi, k, hk, Sym2.eq_swap⟩

/-- The nodes of the paths are in the block. -/
theorem LaddersPaths.node (H : LaddersPaths G B u v I m c) {i : ι} (hi : i ∈ I) {k : ℕ} (hk : k ≤ m i) : c i k ∈ B := (H.mem _).2 ⟨i, hi, k, hk, rfl⟩

/-! ### Walks on the paths -/

/-- A way, read backwards. -/
theorem ladders_reverse {p q : V} {l : List V} (h : LooksWay G B p q l) : LooksWay G B q p l.reverse :=
  ⟨by rw [List.head?_reverse]; exact h.last, by rw [List.getLast?_reverse]; exact h.head,
    List.isChain_reverse.2 (h.chain.imp fun _ _ hab => looks_symm hab), fun x hx => h.sub x (List.mem_reverse.1 hx)⟩

/-- Along one path, forwards. -/
theorem LaddersPaths.up (H : LaddersPaths G B u v I m c) {i : ι} (hi : i ∈ I) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m i) :
    ∃ l, LooksWay G B (c i a) (c i b) l ∧ (∀ w, walkWeight w l = ∑ k ∈ Finset.Ico a b, w (laddersEdge c i k)) ∧ ∀ k, a ≤ k → k ≤ b → c i k ∈ l := by
  induction b, hab using Nat.le_induction with
  | base =>
    refine ⟨[c i a], ⟨rfl, rfl, List.isChain_singleton _, fun x hx => ?_⟩, fun w => by simp [walkWeight], fun k h1 h2 => ?_⟩
    · rw [List.mem_singleton.1 hx]; exact H.node hi hb
    · rw [show k = a by omega]; exact List.mem_singleton_self _
  | succ b hab ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih (by omega)
    have hs := H.step hi (show b < m i by omega)
    have h4 : LooksWay G B (c i b) (c i (b + 1)) [c i b, c i (b + 1)] :=
      ⟨rfl, rfl, List.isChain_pair.2 hs, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hs.2.1
        · rw [List.mem_singleton.1 hx]; exact hs.2.2⟩
    refine ⟨_, h1.glue h4, fun w => ?_, fun k k1 k2 => (looks_glue_mem h1.last h4.head _).2 ?_⟩
    · rw [looks_glue_weight w h1.last h4.head, h2, Finset.sum_Ico_succ_top hab]
      simp [walkWeight, laddersEdge]
    · rcases k2.lt_or_eq with h | rfl
      · exact Or.inl (h3 k k1 (by omega))
      · exact Or.inr (by simp)

/-- Along one path, backwards. -/
theorem LaddersPaths.down (H : LaddersPaths G B u v I m c) {i : ι} (hi : i ∈ I) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m i) :
    ∃ l, LooksWay G B (c i b) (c i a) l ∧ (∀ w, walkWeight w l = ∑ k ∈ Finset.Ico a b, w (laddersEdge c i k)) ∧ ∀ k, a ≤ k → k ≤ b → c i k ∈ l := by
  obtain ⟨l, h1, h2, h3⟩ := H.up hi hab hb
  exact ⟨l.reverse, ladders_reverse h1, fun w => by rw [looks_reverse, h2], fun k k1 k2 => List.mem_reverse.2 (h3 k k1 k2)⟩

/-- Round trips one after the other. -/
theorem ladders_loops {p : V} (hp : p ∈ B) (f : ι → (Sym2 V → ℝ) → ℝ) (Q : ι → V → Prop) : ∀ L : List ι,
    (∀ i ∈ L, ∃ l, LooksWay G B p p l ∧ (∀ w, walkWeight w l = f i w) ∧ ∀ x, Q i x → x ∈ l) →
      ∃ l, LooksWay G B p p l ∧ (∀ w, walkWeight w l = (L.map fun i => f i w).sum) ∧ ∀ i ∈ L, ∀ x, Q i x → x ∈ l
  | [], _ => ⟨[p], ⟨rfl, rfl, List.isChain_singleton _, fun x hx => by rw [List.mem_singleton.1 hx]; exact hp⟩, fun w => by simp [walkWeight], by simp⟩
  | i :: L, h => by
    obtain ⟨l, h1, h2, h3⟩ := h i List.mem_cons_self
    obtain ⟨l', h1', h2', h3'⟩ := ladders_loops hp f Q L fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine ⟨_, h1.glue h1', fun w => ?_, fun j hj x hx => (looks_glue_mem h1.last h1'.head x).2 ?_⟩
    · rw [looks_glue_weight w h1.last h1'.head, h2, h2']; simp
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact Or.inl (h3 x hx)
      · exact Or.inr (h3' j hj x hx)

/-- The hubs are in the block. -/
theorem LaddersPaths.hubs (H : LaddersPaths G B u v I m c) : u ∈ B ∧ v ∈ B := by
  obtain ⟨i, hi⟩ := H.some
  exact ⟨H.left i hi ▸ H.node hi (Nat.zero_le _), H.right i hi ▸ H.node hi le_rfl⟩

/-- Round trips from `u`, on every path up to the gap `g i`. -/
theorem LaddersPaths.loops_left (H : LaddersPaths G B u v I m c) (J : Finset ι) (hJ : J ⊆ I) (g : ι → ℕ) (hg : ∀ i ∈ J, g i ≤ m i) :
    ∃ l, LooksWay G B u u l ∧ (∀ w, walkWeight w l = ∑ i ∈ J, 2 * ∑ k ∈ Finset.range (g i), w (laddersEdge c i k)) ∧ ∀ i ∈ J, ∀ k ≤ g i, c i k ∈ l := by
  obtain ⟨l, h1, h2, h3⟩ := ladders_loops (G := G) H.hubs.1 (fun i w => 2 * ∑ k ∈ Finset.range (g i), w (laddersEdge c i k)) (fun i x => ∃ k ≤ g i, c i k = x) J.toList
    fun i hi => by
      have hi := Finset.mem_toList.1 hi
      obtain ⟨l, h1, h2, h3⟩ := H.up (hJ hi) (Nat.zero_le _) (hg i hi)
      obtain ⟨l', h1', h2', h3'⟩ := H.down (hJ hi) (Nat.zero_le _) (hg i hi)
      rw [H.left i (hJ hi)] at h1 h1'
      refine ⟨_, h1.glue h1', fun w => ?_, ?_⟩
      · rw [looks_glue_weight w h1.last h1'.head, h2, h2', Nat.Ico_zero_eq_range]; ring
      · rintro x ⟨k, hk, rfl⟩
        exact (looks_glue_mem h1.last h1'.head _).2 (Or.inl (h3 k (Nat.zero_le _) hk))
  exact ⟨l, h1, fun w => by rw [h2, Finset.sum_map_toList], fun i hi k hk => h3 i (Finset.mem_toList.2 hi) _ ⟨k, hk, rfl⟩⟩

/-- Round trips from `v`, on every path back to the gap `g i`. -/
theorem LaddersPaths.loops_right (H : LaddersPaths G B u v I m c) (J : Finset ι) (hJ : J ⊆ I) (g : ι → ℕ) (hg : ∀ i ∈ J, g i < m i) :
    ∃ l, LooksWay G B v v l ∧ (∀ w, walkWeight w l = ∑ i ∈ J, 2 * ∑ k ∈ Finset.Ico (g i + 1) (m i), w (laddersEdge c i k)) ∧
      ∀ i ∈ J, ∀ k, g i < k → k ≤ m i → c i k ∈ l := by
  obtain ⟨l, h1, h2, h3⟩ := ladders_loops (G := G) H.hubs.2 (fun i w => 2 * ∑ k ∈ Finset.Ico (g i + 1) (m i), w (laddersEdge c i k))
    (fun i x => ∃ k, g i < k ∧ k ≤ m i ∧ c i k = x) J.toList fun i hi => by
      have hi := Finset.mem_toList.1 hi
      obtain ⟨l, h1, h2, h3⟩ := H.down (hJ hi) (hg i hi) le_rfl
      obtain ⟨l', h1', h2', h3'⟩ := H.up (hJ hi) (hg i hi) le_rfl
      rw [H.right i (hJ hi)] at h1 h1'
      refine ⟨_, h1.glue h1', fun w => ?_, ?_⟩
      · rw [looks_glue_weight w h1.last h1'.head, h2, h2']; ring
      · rintro x ⟨k, hk, hk', rfl⟩
        exact (looks_glue_mem h1.last h1'.head _).2 (Or.inl (h3 k hk hk'))
  exact ⟨l, h1, fun w => by rw [h2, Finset.sum_map_toList], fun i hi k hk hk' => h3 i (Finset.mem_toList.2 hi) _ ⟨k, hk, hk', rfl⟩⟩

/-- Crossings one after the other, from the hub `b` (`false` for `u`, `true` for `v`). -/
theorem LaddersPaths.cross_list (H : LaddersPaths G B u v I m c) : ∀ (L : List ι) (b : Bool), (∀ i ∈ L, i ∈ I) →
    ∃ l, LooksWay G B (if b then v else u) (if (L.length + b.toNat) % 2 = 1 then v else u) l ∧ (∀ w, walkWeight w l = (L.map fun i => laddersSum m c w i).sum) ∧
      ∀ i ∈ L, ∀ k ≤ m i, c i k ∈ l
  | [], b, _ => by
    have h : (if (([] : List ι).length + b.toNat) % 2 = 1 then v else u) = if b then v else u := by cases b <;> simp
    rw [h]
    refine ⟨[if b then v else u], ⟨rfl, rfl, List.isChain_singleton _, fun x hx => ?_⟩, fun w => by simp [walkWeight], by simp⟩
    rw [List.mem_singleton.1 hx]
    cases b
    · exact H.hubs.1
    · exact H.hubs.2
  | i :: L, b, h => by
    have hi := h i List.mem_cons_self
    obtain ⟨l', h1', h2', h3'⟩ := H.cross_list L (!b) fun j hj => h j (List.mem_cons_of_mem _ hj)
    have he : (if ((i :: L).length + b.toNat) % 2 = 1 then v else u) = if (L.length + (!b).toNat) % 2 = 1 then v else u := by
      cases b <;> simp [Nat.add_assoc]
    rw [he]
    obtain ⟨l, h1, h2, h3⟩ : ∃ l, LooksWay G B (if b then v else u) (if !b then v else u) l ∧ (∀ w, walkWeight w l = laddersSum m c w i) ∧ ∀ k ≤ m i, c i k ∈ l := by
      cases b
      · obtain ⟨l, h1, h2, h3⟩ := H.up hi (Nat.zero_le _) le_rfl
        rw [H.left i hi, H.right i hi] at h1
        exact ⟨l, by simpa using h1, fun w => by rw [h2, Nat.Ico_zero_eq_range]; rfl, fun k hk => h3 k (Nat.zero_le _) hk⟩
      · obtain ⟨l, h1, h2, h3⟩ := H.down hi (Nat.zero_le _) le_rfl
        rw [H.left i hi, H.right i hi] at h1
        exact ⟨l, by simpa using h1, fun w => by rw [h2, Nat.Ico_zero_eq_range]; rfl, fun k hk => h3 k (Nat.zero_le _) hk⟩
    refine ⟨_, h1.glue h1', fun w => ?_, fun j hj k hk => (looks_glue_mem h1.last h1'.head _).2 ?_⟩
    · rw [looks_glue_weight w h1.last h1'.head, h2, h2']; simp
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact Or.inl (h3 k hk)
      · exact Or.inr (h3' j hj k hk)

variable [DecidableEq ι]

/-- **The end of the walk**: cross the paths of `J`, an odd number, from `u` to `v`, then serve the far parts of the others from `v`. -/
theorem LaddersPaths.finish (H : LaddersPaths G B u v I m c) {J : Finset ι} (hJ : J ⊆ I) (hodd : J.card % 2 = 1) (g : ι → ℕ) (hg : ∀ i ∈ I, g i < m i) :
    ∃ l, LooksWay G B u v l ∧ (∀ w, walkWeight w l = ∑ i ∈ J, laddersSum m c w i + ∑ i ∈ I \ J, 2 * ∑ k ∈ Finset.Ico (g i + 1) (m i), w (laddersEdge c i k)) ∧
      (∀ i ∈ J, ∀ k ≤ m i, c i k ∈ l) ∧ ∀ i ∈ I \ J, ∀ k, g i < k → k ≤ m i → c i k ∈ l := by
  obtain ⟨l, h1, h2, h3⟩ := H.cross_list J.toList false fun i hi => hJ (Finset.mem_toList.1 hi)
  have h1 : LooksWay G B u v l := by simpa [hodd] using h1
  obtain ⟨l', h1', h2', h3'⟩ := H.loops_right (I \ J) Finset.sdiff_subset g fun i hi => hg i (Finset.sdiff_subset hi)
  exact ⟨_, h1.glue h1', fun w => by rw [looks_glue_weight w h1.last h1'.head, h2, h2', Finset.sum_map_toList],
    fun i hi k hk => (looks_glue_mem h1.last h1'.head _).2 (Or.inl (h3 i (Finset.mem_toList.2 hi) k hk)),
    fun i hi k hk hk' => (looks_glue_mem h1.last h1'.head _).2 (Or.inr (h3' i hi k hk hk'))⟩

omit [DecidableEq ι] in
/-- The weight of a path, split at the gap. -/
theorem laddersSum_split (w : Sym2 V → ℝ) (i : ι) {g : ℕ} (hg : g < m i) : 2 * ∑ k ∈ Finset.range g, w (laddersEdge c i k) +
    2 * ∑ k ∈ Finset.Ico (g + 1) (m i), w (laddersEdge c i k) = 2 * (laddersSum m c w i - w (laddersEdge c i g)) := by
  have h1 := Finset.sum_range_add_sum_Ico (fun k => w (laddersEdge c i k)) (show g + 1 ≤ m i by omega)
  rw [Finset.sum_range_succ] at h1
  unfold laddersSum
  linarith

/-- **Every admissible choice of crossings and gaps is a walk.** -/
theorem LaddersPaths.walk (H : LaddersPaths G B u v I m c) {J : Finset ι} (hJ : J ⊆ I) (hodd : J.card % 2 = 1) (g : ι → ℕ) (hg : ∀ i ∈ I, g i < m i) :
    ∃ l, ModesTour G B u v l ∧ ∀ w, walkWeight w l = ∑ i ∈ I, if i ∈ J then laddersSum m c w i else 2 * (laddersSum m c w i - w (laddersEdge c i (g i))) := by
  obtain ⟨l, h1, h2, h3⟩ := H.loops_left (I \ J) Finset.sdiff_subset g fun i hi => (hg i (Finset.sdiff_subset hi)).le
  obtain ⟨l', h1', h2', h3', h4'⟩ := H.finish hJ hodd g hg
  refine ⟨_, (h1.glue h1').tour fun x hx => (looks_glue_mem h1.last h1'.head _).2 ?_, fun w => ?_⟩
  · obtain ⟨i, hi, k, hk, rfl⟩ := (H.mem x).1 hx
    by_cases hiJ : i ∈ J
    · exact Or.inr (h3' i hiJ k hk)
    · have hi' := Finset.mem_sdiff.2 ⟨hi, hiJ⟩
      rcases le_or_gt k (g i) with h | h
      · exact Or.inl (h3 i hi' k h)
      · exact Or.inr (h4' i hi' k h hk)
  · rw [looks_glue_weight w h1.last h1'.head, h2, h2', ← Finset.sum_sdiff hJ, add_left_comm, ← Finset.sum_add_distrib, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_sdiff.1 hi).2, laddersSum_split w i (hg i (Finset.sdiff_subset hi))]
    · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]

end Paths

/-! ## What an offline walk pays on every path -/

section Offline

variable {V ι : Type} [DecidableEq V] [DecidableEq ι] {G : SimpleGraph V} {B : Finset V} {u v : V} {I : Finset ι} {m : ι → ℕ} {c : ι → ℕ → V}

/-- **Parity**: if exactly the links of `Z` lead out of `S`, a walk uses them an odd number of times exactly if one of its ends is in `S`. -/
theorem ladders_parity {R : V → V → Prop} {S : V → Prop} {Z : Finset (Sym2 V)} (hS : ∀ a b, R a b → ((S a ↔ S b) ↔ s(a, b) ∉ Z)) (y : V) : ∀ (l : List V) (x : V),
    (x :: l).getLast? = some y → (x :: l).IsChain R → ((∑ E ∈ Z, modesUse E (x :: l)) % 2 = 0 ↔ (S x ↔ S y))
  | [], x, hl, _ => by
    obtain rfl : x = y := by simpa using hl
    simp [modesUse]
  | b :: l, x, hl, hc => by
    rw [List.getLast?_cons_cons] at hl
    have h' := List.isChain_cons_cons.1 hc
    have ih := ladders_parity hS y l b hl h'.2
    have hs := hS x b h'.1
    have e : ∑ E ∈ Z, modesUse E (x :: b :: l) = (if s(x, b) ∈ Z then 1 else 0) + ∑ E ∈ Z, modesUse E (b :: l) := by
      rw [← Finset.sum_ite_eq Z s(x, b) fun _ => 1, ← Finset.sum_add_distrib]
      rfl
    rw [e]
    by_cases h : s(x, b) ∈ Z
    · rw [ite_eq_left h]
      have h1 : ¬ (S x ↔ S b) := fun h2 => hs.1 h2 h
      have : (1 + ∑ E ∈ Z, modesUse E (b :: l)) % 2 = 0 ↔ ¬ (∑ E ∈ Z, modesUse E (b :: l)) % 2 = 0 := by omega
      rw [this, ih]; exact modes_flip h1
    · rw [ite_eq_right h, Nat.zero_add, ih, hs.2 h]

/-- A walk that uses no link out of `S` stays on one side. -/
theorem ladders_side {R : V → V → Prop} {S : V → Prop} {Z : Finset (Sym2 V)} (hS : ∀ a b, R a b → ((S a ↔ S b) ↔ s(a, b) ∉ Z)) : ∀ (l : List V) (x : V),
    (x :: l).IsChain R → (∀ E ∈ Z, modesUse E (x :: l) = 0) → ∀ y ∈ x :: l, (S x ↔ S y)
  | [], x, _, _, y, hy => by rw [List.mem_singleton.1 hy]
  | b :: l, x, hc, h0, y, hy => by
    have h' := List.isChain_cons_cons.1 hc
    have e : ∀ E, modesUse E (x :: b :: l) = (if s(x, b) = E then 1 else 0) + modesUse E (b :: l) := fun _ => rfl
    have h1 : s(x, b) ∉ Z := fun h => by have := h0 _ h; rw [e, ite_eq_left rfl] at this; omega
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Iff.rfl
    · exact ((hS x b h'.1).2 h1).trans (ladders_side hS l b h'.2 (fun E hE => by have := h0 E hE; rw [e] at this; omega) y hy)

/-- The price of a walk, link by link. -/
theorem ladders_weight {T : Finset (Sym2 V)} (w : Sym2 V → ℝ) : ∀ l : List V, chordsUsed l ⊆ T → walkWeight w l = ∑ E ∈ T, (modesUse E l : ℝ) * w E
  | [], _ => by simp [walkWeight, modesUse]
  | [_], _ => by simp [walkWeight, modesUse]
  | a :: b :: l, h => by
    have h1 : s(a, b) ∈ T := h (Finset.mem_insert_self _ _)
    have ih := ladders_weight w (b :: l) ((Finset.subset_insert _ _).trans h)
    have e1 : ∀ E ∈ T, (modesUse E (a :: b :: l) : ℝ) * w E = (if s(a, b) = E then w E else 0) + (modesUse E (b :: l) : ℝ) * w E := by
      intro E _
      have : modesUse E (a :: b :: l) = (if s(a, b) = E then 1 else 0) + modesUse E (b :: l) := rfl
      rw [this]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq, ite_eq_left h1]
    rfl

/-- The nodes between the links `j` and `k` of the path `i`. -/
def LaddersBetween (c : ι → ℕ → V) (i : ι) (j k : ℕ) (x : V) : Prop := ∃ a, j < a ∧ a ≤ k ∧ c i a = x

omit [DecidableEq V] [DecidableEq ι] in
/-- Whether a node lies between two links, by its position. -/
theorem LaddersPaths.between (H : LaddersPaths G B u v I m c) {i i' : ι} (hi : i ∈ I) (hi' : i' ∈ I) {j k b : ℕ} (hk : k < m i) (hb : b ≤ m i') :
    LaddersBetween c i j k (c i' b) ↔ i' = i ∧ j < b ∧ b ≤ k := by
  constructor
  · rintro ⟨a, h1, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := H.inner i hi i' hi' a b (by omega) (by omega) hb h3
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨b, h1, h2, rfl⟩

omit [DecidableEq ι] in
/-- Two links of a path cut out the nodes between them. -/
theorem LaddersPaths.cut (H : LaddersPaths G B u v I m c) {i : ι} (hi : i ∈ I) {j k : ℕ} (hjk : j < k) (hk : k < m i) (a b : V) (h : BranchLink G B a b) :
    (LaddersBetween c i j k a ↔ LaddersBetween c i j k b) ↔ s(a, b) ∉ ({laddersEdge c i j, laddersEdge c i k} : Finset (Sym2 V)) := by
  have key : ∀ i' ∈ I, ∀ q < m i', ((LaddersBetween c i j k (c i' q) ↔ LaddersBetween c i j k (c i' (q + 1))) ↔
      laddersEdge c i' q ∉ ({laddersEdge c i j, laddersEdge c i k} : Finset (Sym2 V))) := by
    intro i' hi' q hq
    rw [H.between hi hi' hk hq.le, H.between hi hi' hk (show q + 1 ≤ m i' from hq), Finset.mem_insert, Finset.mem_singleton]
    have e1 : laddersEdge c i' q = laddersEdge c i j ↔ i' = i ∧ q = j :=
      ⟨H.edge_inj hi' hi hq (by omega), by rintro ⟨rfl, rfl⟩; rfl⟩
    have e2 : laddersEdge c i' q = laddersEdge c i k ↔ i' = i ∧ q = k :=
      ⟨H.edge_inj hi' hi hq hk, by rintro ⟨rfl, rfl⟩; rfl⟩
    rw [e1, e2]
    by_cases hii : i' = i
    · simp only [hii, true_and]; omega
    · simp [hii]
  obtain ⟨i', hi', q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (H.link a b).1 h
  · exact key i' hi' q hq
  · rw [Iff.comm (a := LaddersBetween c i j k _), Sym2.eq_swap]; exact key i' hi' q hq

/-- **What an offline walk from `u` to `v` pays.**  There is an odd set `J` of paths that it crosses; on each of the others it leaves out at most one link and uses the
rest at least twice. -/
theorem LaddersPaths.offline (H : LaddersPaths G B u v I m c) {w : Sym2 V → ℝ} (hw : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) {R : List V} (hR : ModesTour G B u v R) :
    ∃ J ⊆ I, J.card % 2 = 1 ∧ ∃ g : ι → ℕ, (∀ i ∈ I, g i < m i) ∧
      (∑ i ∈ I, if i ∈ J then laddersSum m c w i else 2 * (laddersSum m c w i - w (laddersEdge c i (g i)))) ≤ walkWeight w R := by
  obtain ⟨hh, hl, hc, hmem⟩ := hR
  cases R with
  | nil => simp at hh
  | cons x l =>
    obtain rfl : x = u := by simpa using hh
    let n : ι → ℕ → ℕ := fun i k => modesUse (laddersEdge c i k) (x :: l)
    have hv : ∀ i ∈ I, ∀ j k, k < m i → ¬ LaddersBetween c i j k v := fun i hi j k hk h => by
      rw [← H.right i hi, H.between hi hi hk le_rfl] at h; omega
    have hu : ∀ i ∈ I, ∀ j k, k < m i → ¬ LaddersBetween c i j k x := fun i hi j k hk h => by
      rw [← H.left i hi, H.between hi hi hk (Nat.zero_le _)] at h; omega
    have hpar : ∀ i ∈ I, ∀ k < m i, n i k % 2 = n i 0 % 2 := fun i hi k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rfl
      have h1 := (ladders_parity (H.cut hi hk0 hk) v l x hl hc).2 ⟨fun h => absurd h (hu i hi _ _ hk), fun h => absurd h (hv i hi _ _ hk)⟩
      rw [Finset.sum_pair (fun h => by have := (H.edge_inj hi hi (by omega) hk h).2; omega)] at h1
      show modesUse _ _ % 2 = modesUse _ _ % 2
      omega
    have htwo : ∀ i ∈ I, ∀ j < m i, ∀ k < m i, j < k → n i j = 0 → n i k = 0 → False := fun i hi j hj k hk hjk h1 h2 => by
      refine hu i hi j k hk ((ladders_side (H.cut hi hjk hk) l x hc (fun E hE => ?_) (c i k) ((hmem _).2 (H.node hi hk.le))).2
        ⟨k, hjk, le_rfl, rfl⟩)
      rcases Finset.mem_insert.1 hE with rfl | hE
      · exact h1
      · rw [Finset.mem_singleton.1 hE]; exact h2
    have hodd : (∑ i ∈ I, n i 0) % 2 = 1 := by
      have hinj : Set.InjOn (fun i => laddersEdge c i 0) (I : Set ι) := fun i hi j hj h =>
        (H.edge_inj hi hj (H.pos i hi) (H.pos j hj) h).1
      have hS : ∀ a b, BranchLink G B a b → ((a = x ↔ b = x) ↔ s(a, b) ∉ I.image fun i => laddersEdge c i 0) := by
        have key : ∀ i ∈ I, ∀ k < m i, ((c i k = x ↔ c i (k + 1) = x) ↔ laddersEdge c i k ∉ I.image fun i => laddersEdge c i 0) := fun i hi k hk => by
          have e1 : c i k = x ↔ k = 0 := ⟨fun h => by
            rw [← H.left i hi] at h
            rcases H.same hi hi hk.le (Nat.zero_le _) h with h | h | h <;> omega, fun h => by rw [h, H.left i hi]⟩
          have e2 : c i (k + 1) ≠ x := fun h => by
            rw [← H.left i hi] at h
            rcases H.same hi hi hk (Nat.zero_le _) h with h | h | h <;> omega
          have e3 : laddersEdge c i k ∈ (I.image fun i => laddersEdge c i 0) ↔ k = 0 := by
            rw [Finset.mem_image]
            constructor
            · rintro ⟨j, hj, h⟩; exact (H.edge_inj hj hi (H.pos j hj) hk h).2.symm
            · rintro rfl; exact ⟨i, hi, rfl⟩
          rw [e1, e3]; simp [e2]
        intro a b h
        obtain ⟨i, hi, k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (H.link a b).1 h
        · exact key i hi k hk
        · rw [Iff.comm (a := c i (k + 1) = x), Sym2.eq_swap]; exact key i hi k hk
      have h1 := ladders_parity (S := fun a => a = x) hS v l x hl hc
      rw [Finset.sum_image hinj] at h1
      have h2 : ¬ ((x = x) ↔ (v = x)) := fun h => H.ne (h.1 rfl).symm
      have h3 := mt h1.1 h2
      show (∑ i ∈ I, modesUse (laddersEdge c i 0) (x :: l)) % 2 = 1
      omega
    have hw' : ∀ i ∈ I, ∀ k ∈ Finset.range (m i), 0 ≤ w (laddersEdge c i k) := fun i hi k hk => hw _ _ (H.step hi (Finset.mem_range.1 hk))
    have hgap : ∀ i, ∃ g, i ∈ I → g < m i ∧ (n i 0 % 2 = 0 → 2 * (laddersSum m c w i - w (laddersEdge c i g)) ≤ ∑ k ∈ Finset.range (m i), (n i k : ℝ) * w (laddersEdge c i k)) :=
      fun i => by
        by_cases hi : i ∈ I
        · by_cases h0 : n i 0 % 2 = 0
          · obtain ⟨g, hg, h2⟩ := modes_pick (S := Finset.range (m i)) (n i) ⟨0, Finset.mem_range.2 (H.pos i hi)⟩
              (fun k hk => by rw [hpar i hi k (Finset.mem_range.1 hk), h0])
              (fun j hj k hk hjk => htwo i hi j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk) hjk)
            exact ⟨g, fun _ => ⟨Finset.mem_range.1 hg, fun _ => modes_arc_even _ (n i) _ (hw' i hi) hg h2⟩⟩
          · exact ⟨0, fun _ => ⟨H.pos i hi, fun h => absurd h h0⟩⟩
        · exact ⟨0, fun h => absurd h hi⟩
    choose g hg using hgap
    refine ⟨I.filter fun i => n i 0 % 2 = 1, Finset.filter_subset _ _, ?_, g, fun i hi => (hg i hi).1, ?_⟩
    · have h1 : (I.filter fun i => n i 0 % 2 = 1).card = ∑ i ∈ I, n i 0 % 2 := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
      rw [h1, ← Finset.sum_nat_mod, hodd]
    · have hT : chordsUsed (x :: l) ⊆ I.biUnion fun i => (Finset.range (m i)).image fun k => laddersEdge c i k := fun E hE => by
        have h1 := chordsUsed_sub _ hc hE
        induction E using Sym2.ind with
        | _ a b =>
          obtain ⟨i, hi, k, hk, h⟩ := H.edge (chordsLinks_mk.1 h1)
          exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, h.symm⟩⟩
      rw [ladders_weight w _ hT, Finset.sum_biUnion fun i hi j hj hij => Finset.disjoint_left.2 fun E h1 h2 => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨k', hk', h⟩ := Finset.mem_image.1 h2
        exact hij (H.edge_inj hj hi (Finset.mem_range.1 hk') (Finset.mem_range.1 hk) h).1.symm]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.sum_image fun k hk k' hk' h => (H.edge_inj hi hi (Finset.mem_range.1 hk) (Finset.mem_range.1 hk') h).2]
      by_cases h : n i 0 % 2 = 1
      · rw [ite_eq_left (Finset.mem_filter.2 ⟨hi, h⟩)]
        exact modes_arc_odd _ (n i) _ (hw' i hi) fun k hk => by have := hpar i hi k (Finset.mem_range.1 hk); omega
      · have h' : i ∉ I.filter fun i => n i 0 % 2 = 1 := fun h' => h (Finset.mem_filter.1 h').2
        rw [ite_eq_right h']
        exact (hg i hi).2 (by omega)

end Offline

/-! ## A few of the paths -/

section Few

variable {V ι : Type} {G : SimpleGraph V} {B : Finset V} {u v : V} {I E : Finset ι} {m : ι → ℕ} {c : ι → ℕ → V}

/-- The links of the paths in `E` only. -/
def laddersSub (G : SimpleGraph V) (m : ι → ℕ) (c : ι → ℕ → V) (E : Finset ι) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ∃ i ∈ E, ∃ k < m i, (a = c i k ∧ b = c i (k + 1)) ∨ (a = c i (k + 1) ∧ b = c i k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by obtain ⟨i, hi, k, hk, h⟩ := h.2; exact ⟨i, hi, k, hk, by tauto⟩⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

/-- The nodes of the paths in `E`. -/
noncomputable def laddersPart (B : Finset V) (m : ι → ℕ) (c : ι → ℕ → V) (E : Finset ι) : Finset V :=
  @Finset.filter V (fun x => ∃ i ∈ E, ∃ k ≤ m i, c i k = x) (Classical.decPred _) B

/-- Membership in the part. -/
theorem ladders_part {x : V} : x ∈ laddersPart B m c E ↔ x ∈ B ∧ ∃ i ∈ E, ∃ k ≤ m i, c i k = x := by
  unfold laddersPart; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- **Some of the paths are again such a block.** -/
theorem LaddersPaths.sub (H : LaddersPaths G B u v I m c) (hE : E ⊆ I) (hne : E.Nonempty) :
    LaddersPaths (laddersSub G m c E) (laddersPart B m c E) u v E m c where
  ne := H.ne
  some := hne
  pos i hi := H.pos i (hE hi)
  left i hi := H.left i (hE hi)
  right i hi := H.right i (hE hi)
  inner i hi j hj := H.inner i (hE hi) j (hE hj)
  single i hi j hj := H.single i (hE hi) j (hE hj)
  mem x := by
    rw [ladders_part]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨i, hi, k, hk, rfl⟩ := h; exact H.node (hE hi) hk, h⟩⟩
  link a b := by
    refine ⟨fun h => h.1.2, fun h => ?_⟩
    have hG : BranchLink G B a b := (H.link a b).2 (by obtain ⟨i, hi, h⟩ := h; exact ⟨i, hE hi, h⟩)
    have hm : a ∈ laddersPart B m c E ∧ b ∈ laddersPart B m c E := by
      rw [ladders_part, ladders_part]
      obtain ⟨i, hi, k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · exact ⟨⟨hG.2.1, i, hi, k, hk.le, rfl⟩, hG.2.2, i, hi, k + 1, hk, rfl⟩
      · exact ⟨⟨hG.2.1, i, hi, k + 1, hk, rfl⟩, hG.2.2, i, hi, k, hk.le, rfl⟩
    exact ⟨⟨hG.1, h⟩, hm.1, hm.2⟩

/-- Links of the part are links of the block. -/
theorem ladders_sub_link {a b : V} (h : BranchLink (laddersSub G m c E) (laddersPart B m c E) a b) : BranchLink G B a b :=
  ⟨h.1.1, (ladders_part.1 h.2.1).1, (ladders_part.1 h.2.2).1⟩

variable [DecidableEq V]

/-- **At most three paths have few links.** -/
theorem LaddersPaths.few (H : LaddersPaths G B u v I m c) (hI : I.card ≤ 3) : (chordsLinks G B).card ≤ B.card + 1 := by
  have h1 : (chordsLinks G B).card ≤ ∑ i ∈ I, m i := by
    have hsub : chordsLinks G B ⊆ (I.sigma fun i => Finset.range (m i)).image fun x => laddersEdge c x.1 x.2 := fun E hE => by
      induction E using Sym2.ind with
      | _ a b =>
        obtain ⟨i, hi, k, hk, h⟩ := H.edge (chordsLinks_mk.1 hE)
        exact Finset.mem_image.2 ⟨⟨i, k⟩, Finset.mem_sigma.2 ⟨hi, Finset.mem_range.2 hk⟩, h.symm⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_sigma]; simp
  have h2 : ∑ i ∈ I, (m i - 1) + 2 ≤ B.card := by
    let N := (I.sigma fun i => Finset.Ioo 0 (m i)).image fun x => c x.1 x.2
    have hN : N.card = ∑ i ∈ I, (m i - 1) := by
      rw [Finset.card_image_of_injOn, Finset.card_sigma]
      · simp
      · rintro ⟨i, a⟩ ha ⟨j, b⟩ hb h
        have ha := Finset.mem_sigma.1 ha
        have hb := Finset.mem_sigma.1 hb
        obtain ⟨a1, a2⟩ := Finset.mem_Ioo.1 ha.2
        obtain ⟨b1, b2⟩ := Finset.mem_Ioo.1 hb.2
        obtain ⟨h3, h4⟩ := H.inner i ha.1 j hb.1 a b a1 a2 b2.le h
        subst h3; subst h4; rfl
    have hd : Disjoint N {u, v} := Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨⟨i, a⟩, ha, rfl⟩ := Finset.mem_image.1 hx
      have ha := Finset.mem_sigma.1 ha
      obtain ⟨a1, a2⟩ := Finset.mem_Ioo.1 ha.2
      simp only at a1 a2 hx' ha
      rcases Finset.mem_insert.1 hx' with h | h
      · rw [← H.left i ha.1] at h; have := (H.inner i ha.1 i ha.1 a 0 a1 a2 (Nat.zero_le _) h).2; omega
      · have := (H.inner i ha.1 i ha.1 a (m i) a1 a2 le_rfl ((Finset.mem_singleton.1 h).trans (H.right i ha.1).symm)).2; omega
    rw [← hN, ← Finset.card_pair H.ne, ← Finset.card_union_of_disjoint hd]
    refine Finset.card_le_card (Finset.union_subset (fun x hx => ?_) fun x hx => ?_)
    · obtain ⟨⟨i, a⟩, ha, rfl⟩ := Finset.mem_image.1 hx
      have ha := Finset.mem_sigma.1 ha
      exact H.node ha.1 (Finset.mem_Ioo.1 ha.2).2.le
    · rcases Finset.mem_insert.1 hx with rfl | h
      · exact H.hubs.1
      · rw [Finset.mem_singleton.1 h]; exact H.hubs.2
  have h3 : ∑ i ∈ I, m i = ∑ i ∈ I, (m i - 1) + I.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by have := H.pos i hi; omega
  omega

/-- **The plan for at most three paths** is the one of `looks_plan`. -/
theorem LaddersPaths.few_plan [Fintype V] (H : LaddersPaths G B u v I m c) (hI : I.card ≤ 3) {θ : ℝ} (hθ : 1 < θ) {lo : Sym2 V → ℝ}
    (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B u v (θ - looksGain θ) W := by
  classical
  obtain ⟨i, hi⟩ := H.some
  obtain ⟨l, h, -⟩ := H.walk (J := {i}) (Finset.singleton_subset_iff.2 hi) (by simp) (fun _ => 0) H.pos
  exact looks_plan hθ (H.few hI) H.hubs.1 ⟨l, h⟩ hlo

end Few

/-! ## Online walks that choose the gaps on the way -/

section Online

variable {V ι : Type} [DecidableEq V] [DecidableEq ι] {G : SimpleGraph V} {B : Finset V} {u v e : V} {I : Finset ι} {m : ι → ℕ} {c : ι → ℕ → V}

/-- The gap that the robot chooses on the path `i`, when it sees the link `p i`. -/
noncomputable def laddersGap (c : ι → ℕ → V) (p q : ι → ℕ) (τ : ι → ℝ) (w : Sym2 V → ℝ) (i : ι) : ℕ := if w (laddersEdge c i (p i)) ≤ τ i then q i else p i

/-- **The near parts of the paths in `L`**, one after the other: on each the robot walks to the link `p i`, sees it, chooses the gap and returns.  The rest `F` of the
walk may depend on these gaps. -/
theorem LaddersPaths.tails (H : LaddersPaths G B u v I m c) {p q : ι → ℕ} {τ : ι → ℝ} (hpq : ∀ i ∈ I, p i ≤ q i ∧ q i < m i) : ∀ (L : List ι), (∀ i ∈ L, i ∈ I) →
    ∀ F : (ι → ℕ) → List V, (∀ g, LooksWay G B u e (F g)) → (∀ g g' : ι → ℕ, (∀ i ∈ L, g i = g' i) → F g = F g') →
      ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B u e (W w)) ∧ ∀ w,
        walkWeight w (W w) = (L.map fun i => 2 * ∑ k ∈ Finset.range (laddersGap c p q τ w i), w (laddersEdge c i k)).sum + walkWeight w (F (laddersGap c p q τ w)) ∧
        (∀ x ∈ F (laddersGap c p q τ w), x ∈ W w) ∧ ∀ i ∈ L, ∀ k ≤ laddersGap c p q τ w i, c i k ∈ W w
  | [], _, F, hF, hF' => by
    have h : ∀ g, F g = F fun _ => 0 := fun g => hF' _ _ (by simp)
    exact ⟨fun _ => F fun _ => 0, modes_online_const _, fun _ => hF _, fun w => ⟨by simp [h (laddersGap c p q τ w)], fun x hx => by rwa [h] at hx, by simp⟩⟩
  | i :: L, hL, F, hF, hF' => by
    have hi := hL i List.mem_cons_self
    obtain ⟨l, h1, h2, h3⟩ := H.up hi (Nat.zero_le (p i)) ((hpq i hi).1.trans (hpq i hi).2.le)
    rw [H.left i hi] at h1
    refine looks_step (e := e) h1 (fun _ => 0) (Good := fun w l' =>
      walkWeight w l' = ((i :: L).map fun i => 2 * ∑ k ∈ Finset.range (laddersGap c p q τ w i), w (laddersEdge c i k)).sum + walkWeight w (F (laddersGap c p q τ w)) ∧
        (∀ x ∈ F (laddersGap c p q τ w), x ∈ l') ∧ ∀ i' ∈ i :: L, ∀ k ≤ laddersGap c p q τ w i', c i' k ∈ l') fun ν => ?_
    obtain ⟨a, ha⟩ : ∃ a, a = if ν (laddersEdge c i (p i)) ≤ τ i then q i else p i := ⟨_, rfl⟩
    have hpa : p i ≤ a ∧ a ≤ m i := by
      have := hpq i hi
      rw [ha]; split_ifs <;> omega
    obtain ⟨l₁, a1, a2, a3⟩ := H.up hi hpa.1 hpa.2
    obtain ⟨l₂, b1, b2, b3⟩ := H.down hi (Nat.zero_le a) hpa.2
    rw [H.left i hi] at b1
    obtain ⟨W, k1, k2, k3⟩ := H.tails hpq L (fun j hj => hL j (List.mem_cons_of_mem _ hj)) (fun g => F (Function.update g i a)) (fun g => hF _) fun g g' h =>
      hF' _ _ fun j hj => by
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
          exact h j ((List.mem_cons.1 hj).resolve_left hji)
    have d1 := a1.glue b1
    refine ⟨fun w => (l₁.dropLast ++ l₂).dropLast ++ W w, looks_online d1.last (fun _ => 0) (W := fun _ => W) (fun _ => k1) fun _ w => (k2 w).head,
      fun w => d1.glue (k2 w), fun w hw => ?_⟩
    have hga : laddersGap c p q τ w i = a := by
      have : ν (laddersEdge c i (p i)) = w (laddersEdge c i (p i)) := by
        rw [← hw]; exact looks_seen (h3 (p i) (Nat.zero_le _) le_rfl) (Sym2.mem_mk_left _ _)
      rw [ha, this]; rfl
    have hup : Function.update (laddersGap c p q τ w) i a = laddersGap c p q τ w := by rw [← hga]; exact Function.update_eq_self _ _
    obtain ⟨m1, m2, m3⟩ := k3 w
    have hF2 : F (Function.update (laddersGap c p q τ w) i a) = F (laddersGap c p q τ w) := congrArg F hup
    rw [hF2] at m1 m2
    have d2 := d1.glue (k2 w)
    refine ⟨?_, fun x hx => (looks_glue_mem h1.last d2.head x).2 (Or.inr ((looks_glue_mem d1.last (k2 w).head x).2 (Or.inr (m2 x hx)))), fun j hj k hk => ?_⟩
    · rw [looks_glue_weight w h1.last d2.head, looks_glue_weight w d1.last (k2 w).head, looks_glue_weight w a1.last b1.head, h2, a2, b2, m1, List.map_cons, List.sum_cons, hga]
      have := Finset.sum_Ico_consecutive (fun k => w (laddersEdge c i k)) (Nat.zero_le (p i)) hpa.1
      rw [Nat.Ico_zero_eq_range] at this ⊢
      rw [Nat.Ico_zero_eq_range] at this ⊢
      linarith
    · refine (looks_glue_mem h1.last d2.head _).2 (Or.inr ((looks_glue_mem d1.last (k2 w).head _).2 ?_))
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [hga] at hk
        exact Or.inl ((looks_glue_mem a1.last b1.head _).2 (Or.inr (b3 k (Nat.zero_le _) hk)))
      · exact Or.inr (m3 j hj k hk)

/-- **The plan with fixed crossings `J`** and gaps that are chosen on the way. -/
theorem LaddersPaths.modes (H : LaddersPaths G B u v I m c) {p q : ι → ℕ} {τ : ι → ℝ} (hpq : ∀ i ∈ I, p i ≤ q i ∧ q i < m i) {J : Finset ι} (hJ : J ⊆ I)
    (hodd : J.card % 2 = 1) : ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B u v (W w)) ∧ ∀ w,
      walkWeight w (W w) = ∑ i ∈ I, if i ∈ J then laddersSum m c w i else 2 * (laddersSum m c w i - w (laddersEdge c i (laddersGap c p q τ w i))) := by
  let cl : (ι → ℕ) → ι → ℕ := fun g i => if i ∈ I \ J then min (g i) (m i - 1) else 0
  have hcl : ∀ g, ∀ i ∈ I, cl g i < m i := fun g i hi => by
    have := H.pos i hi
    simp only [cl]; split_ifs <;> omega
  have hgap : ∀ w, ∀ i ∈ I, laddersGap c p q τ w i < m i := fun w i hi => by
    have := hpq i hi
    unfold laddersGap; split_ifs <;> omega
  have hex : ∀ g : ι → ℕ, ∃ l, (∀ i ∈ I, g i < m i) → LooksWay G B u v l ∧
      (∀ w, walkWeight w l = ∑ i ∈ J, laddersSum m c w i + ∑ i ∈ I \ J, 2 * ∑ k ∈ Finset.Ico (g i + 1) (m i), w (laddersEdge c i k)) ∧
      (∀ i ∈ J, ∀ k ≤ m i, c i k ∈ l) ∧ ∀ i ∈ I \ J, ∀ k, g i < k → k ≤ m i → c i k ∈ l := fun g => by
    by_cases h : ∀ i ∈ I, g i < m i
    · obtain ⟨l, hl⟩ := H.finish hJ hodd g h
      exact ⟨l, fun _ => hl⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose F hF using hex
  obtain ⟨W, k1, k2, k3⟩ := H.tails (τ := τ) hpq (I \ J).toList (fun i hi => Finset.sdiff_subset (Finset.mem_toList.1 hi)) (fun g => F (cl g))
      (fun g => (hF _ (hcl g)).1) fun g g' h => by
    have : cl g = cl g' := funext fun i => by
      simp only [cl]
      split_ifs with hi
      · rw [h i (Finset.mem_toList.2 hi)]
      · rfl
    simp only [this]
  have hc : ∀ w, ∀ i ∈ I \ J, cl (laddersGap c p q τ w) i = laddersGap c p q τ w i := fun w i hi => by
    have := hgap w i (Finset.sdiff_subset hi)
    simp only [cl]; rw [ite_eq_left hi]; omega
  refine ⟨W, k1, fun w => (k2 w).tour fun x hx => ?_, fun w => ?_⟩
  · obtain ⟨m1, m2, m3⟩ := k3 w
    obtain ⟨i, hi, k, hk, rfl⟩ := (H.mem x).1 hx
    by_cases hiJ : i ∈ J
    · exact m2 _ ((hF _ (hcl _)).2.2.1 i hiJ k hk)
    · have hi' := Finset.mem_sdiff.2 ⟨hi, hiJ⟩
      rcases le_or_gt k (laddersGap c p q τ w i) with h | h
      · exact m3 i (Finset.mem_toList.2 hi') k h
      · exact m2 _ ((hF _ (hcl _)).2.2.2 i hi' k (by rw [hc w i hi']; exact h) hk)
  · rw [(k3 w).1, (hF _ (hcl _)).2.1, Finset.sum_map_toList, ← Finset.sum_sdiff hJ, add_left_comm, ← Finset.sum_add_distrib, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_right (Finset.mem_sdiff.1 hi).2, hc w i hi, laddersSum_split w i (hgap w i (Finset.sdiff_subset hi))]
    · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]

/-- **Few paths carry the weight.**  The robot looks at one link `x j` of every path outside `E`, takes the path `z` with the cheapest of them as a third path, and
follows the plan for at most three paths.  What it pays more is at most a multiple of the rest of the paths outside `E`. -/
theorem LaddersPaths.peek [Fintype V] (H : LaddersPaths G B u v I m c) {E : Finset ι} (hE : E ⊆ I) (hcard : E.card ≤ 2) (hO : (I \ E).Nonempty) {x : ι → ℕ}
    (hx : ∀ i ∈ I, x i < m i) {θ : ℝ} (hθ : 1 < θ) {lo : Sym2 V → ℝ} (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B u v (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ R, ModesTour G B u v R →
      walkWeight w (W w) ≤ (θ - looksGain θ) * (walkWeight w R + 2 * ∑ i ∈ I \ E, (laddersSum m c w i - w (laddersEdge c i (x i)))) +
        2 * ∑ i ∈ I \ E, (laddersSum m c w i - w (laddersEdge c i (x i))) := by
  have hβ : 0 ≤ θ - looksGain θ := by linarith [looksRatio_ge hθ.le, looksRatio_le hθ]
  have hOI : I \ E ⊆ I := Finset.sdiff_subset
  obtain ⟨l, h1, h2, h3⟩ := H.loops_left (I \ E) hOI x fun i hi => (hx i (hOI hi)).le
  obtain ⟨l', h1', h2', h3'⟩ := H.loops_right (I \ E) hOI x fun i hi => hx i (hOI hi)
  suffices h : ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B u v (W w)) ∧ ∀ w, (∀ y ∈ B, y ∈ W w) ∧ (ChordsOk G B lo θ w → ∀ R, ModesTour G B u v R →
      walkWeight w (W w) ≤ (θ - looksGain θ) * (walkWeight w R + 2 * ∑ i ∈ I \ E, (laddersSum m c w i - w (laddersEdge c i (x i)))) +
        2 * ∑ i ∈ I \ E, (laddersSum m c w i - w (laddersEdge c i (x i)))) by
    obtain ⟨W, a1, a2, a3⟩ := h
    exact ⟨W, a1, fun w => (a2 w).tour (a3 w).1, fun w => (a3 w).2⟩
  refine looks_step h1 (fun _ => 0) (Good := fun w l => (∀ y ∈ B, y ∈ l) ∧ (ChordsOk G B lo θ w → ∀ R, ModesTour G B u v R →
      walkWeight w l ≤ (θ - looksGain θ) * (walkWeight w R + 2 * ∑ i ∈ I \ E, (laddersSum m c w i - w (laddersEdge c i (x i)))) +
        2 * ∑ i ∈ I \ E, (laddersSum m c w i - w (laddersEdge c i (x i))))) fun ν => ?_
  obtain ⟨z, hz, hzmin⟩ := Finset.exists_min_image (I \ E) (fun i => ν (laddersEdge c i (x i))) hO
  have hzE := (Finset.mem_sdiff.1 hz).2
  have hE' : insert z E ⊆ I := Finset.insert_subset (hOI hz) hE
  have K := H.sub hE' (Finset.insert_nonempty z E)
  obtain ⟨W, hW⟩ := K.few_plan ((Finset.card_insert_le z E).trans (by omega)) hθ (lo := lo) fun a b hab => hlo a b (ladders_sub_link hab)
  have hway : ∀ w, LooksWay G B u v (W w) := fun w => by
    have := looks_way (hW.tour w)
    exact ⟨this.head, this.last, this.chain.imp fun _ _ => ladders_sub_link, fun y hy => (ladders_part.1 (this.sub y hy)).1⟩
  refine ⟨fun w => (W w).dropLast ++ l', ?_, fun w => (hway w).glue h1', fun w hν => ⟨fun y hy => ?_, fun hok R hR => ?_⟩⟩
  · have e1 : ∀ w, (W w).dropLast ++ [v] = W w := fun w => by
      obtain ⟨A, T', a1, -, a3⟩ := looks_glue (hway w).last (T := [v]) rfl
      rw [a3, a1]
      have : T' = [] := by
        obtain ⟨A', T'', b1, b2, b3⟩ := looks_glue (hway w).last (T := [v]) rfl
        rw [a1] at a3; simpa using a3
      rw [this]
    obtain ⟨T, hT⟩ : ∃ T, l' = v :: T := by
      have := h1'.head
      cases l' with
      | nil => simp at this
      | cons a T => exact ⟨T, by simpa using this⟩
    rw [hT]
    exact modes_online_append (A := fun w => (W w).dropLast) (T := fun _ => T) (by simp only [e1]; exact hW.online) (modes_online_const _)
  · have d := (hway w).glue h1'
    refine (looks_glue_mem h1.last d.head y).2 ?_
    obtain ⟨i, hi, k, hk, rfl⟩ := (H.mem y).1 hy
    by_cases hiE : i ∈ E
    · exact Or.inr ((looks_glue_mem (hway w).last h1'.head _).2 (Or.inl (((hW.tour w).mem _).2 (K.node (Finset.mem_insert_of_mem hiE) hk))))
    · have hi' := Finset.mem_sdiff.2 ⟨hi, hiE⟩
      rcases le_or_gt k (x i) with h | h
      · exact Or.inl (h3 i hi' k h)
      · exact Or.inr ((looks_glue_mem (hway w).last h1'.head _).2 (Or.inr (h3' i hi' k h hk)))
  · have hw0 : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b) := fun a b hab => (hlo a b hab).le.trans (hok a b hab).1
    have hsum : ∀ i ∈ I, ∀ k < m i, w (laddersEdge c i k) ≤ laddersSum m c w i := fun i hi k hk =>
      Finset.single_le_sum (f := fun k => w (laddersEdge c i k)) (fun j hj => hw0 _ _ (H.step hi (Finset.mem_range.1 hj))) (Finset.mem_range.2 hk)
    have hs0 : ∀ i ∈ I, 0 ≤ laddersSum m c w i := fun i hi => Finset.sum_nonneg fun j hj => hw0 _ _ (H.step hi (Finset.mem_range.1 hj))
    obtain ⟨J, hJ, hodd, g, hg, hle⟩ := H.offline hw0 hR
    have hseen : ∀ i ∈ I \ E, ν (laddersEdge c i (x i)) = w (laddersEdge c i (x i)) := fun i hi => by
      rw [← hν]; exact looks_seen (h3 i hi (x i) le_rfl) (Sym2.mem_mk_left _ _)
    -- the price of `R` outside `E`
    let o : ι → ℝ := fun i => if i ∈ J then laddersSum m c w i else 2 * (laddersSum m c w i - w (laddersEdge c i (g i)))
    have ho : ∀ i ∈ I, 0 ≤ o i := fun i hi => by
      simp only [o]; split_ifs
      · exact hs0 i hi
      · linarith [hsum i hi (g i) (hg i hi)]
    have hNz := hsum z (hOI hz) (x z) (hx z (hOI hz))
    -- the same walk with `z` for all paths outside `E`
    obtain ⟨J', hJ', hodd', hJE, hzo⟩ : ∃ J' ⊆ insert z E, J'.card % 2 = 1 ∧ (∀ i ∈ E, i ∈ J' ↔ i ∈ J) ∧
        (z ∈ J' → ∃ j ∈ I \ E, j ∈ J) := by
      have hsplit : (J ∩ E).card + (J \ E).card = J.card := Finset.card_inter_add_card_sdiff J E
      by_cases h : (J \ E).card % 2 = 1
      · refine ⟨insert z (J ∩ E), Finset.insert_subset_insert _ Finset.inter_subset_right, ?_, fun i hi => ?_, fun _ => ?_⟩
        · rw [Finset.card_insert_of_notMem fun h' => hzE (Finset.mem_inter.1 h').2]; omega
        · have : i ≠ z := fun h => hzE (h ▸ hi)
          simp [this, hi]
        · obtain ⟨j, hj⟩ : (J \ E).Nonempty := Finset.card_pos.1 (by omega)
          obtain ⟨j1, j2⟩ := Finset.mem_sdiff.1 hj
          exact ⟨j, Finset.mem_sdiff.2 ⟨hJ j1, j2⟩, j1⟩
      · exact ⟨J ∩ E, Finset.inter_subset_right.trans (Finset.subset_insert _ _), by omega, fun i hi => by simp [hi],
          fun h' => absurd (Finset.mem_inter.1 h').2 hzE⟩
    obtain ⟨R', r1, r2⟩ := K.walk hJ' hodd' (fun i => if i ∈ E then g i else x i) fun i hi => by
      by_cases hiE : i ∈ E
      · rw [ite_eq_left hiE]; exact hg i (hE hiE)
      · rw [ite_eq_right hiE]; exact hx i (hE' hi)
    have hR' : walkWeight w R' ≤ walkWeight w R + 2 * (laddersSum m c w z - w (laddersEdge c z (x z))) := by
      rw [r2, Finset.sum_insert hzE]
      have e1 : ∑ i ∈ E, (if i ∈ J' then laddersSum m c w i else 2 * (laddersSum m c w i - w (laddersEdge c i (if i ∈ E then g i else x i)))) = ∑ i ∈ E, o i :=
        Finset.sum_congr rfl fun i hi => by simp only [o, hJE i hi, ite_eq_left hi]
      rw [e1, ite_eq_right hzE]
      have e2 : ∑ i ∈ I \ E, o i + ∑ i ∈ E, o i ≤ walkWeight w R := by rw [Finset.sum_sdiff hE]; exact hle
      have e3 : 0 ≤ ∑ i ∈ I \ E, o i := Finset.sum_nonneg fun i hi => ho i (hOI hi)
      split_ifs with hzJ
      · obtain ⟨j, hj, hjJ⟩ := hzo hzJ
        have e4 : o j ≤ ∑ i ∈ I \ E, o i := Finset.single_le_sum (fun i hi => ho i (hOI hi)) hj
        have e5 : o j = laddersSum m c w j := ite_eq_left hjJ
        have e6 := hsum j (hOI hj) (x j) (hx j (hOI hj))
        have e7 := hzmin j hj
        rw [hseen j hj, hseen z hz] at e7
        linarith
      · linarith
    have hrest : laddersSum m c w z - w (laddersEdge c z (x z)) ≤ ∑ i ∈ I \ E, (laddersSum m c w i - w (laddersEdge c i (x i))) :=
      Finset.single_le_sum (f := fun i => laddersSum m c w i - w (laddersEdge c i (x i))) (fun i hi => by linarith [hsum i (hOI hi) (x i) (hx i (hOI hi))]) hz
    have hcost := hW.cost w (fun a b hab => hok a b (ladders_sub_link hab)) R' r1
    have d := (hway w).glue h1'
    have hsp : ∑ i ∈ I \ E, 2 * ∑ k ∈ Finset.range (x i), w (laddersEdge c i k) + ∑ i ∈ I \ E, 2 * ∑ k ∈ Finset.Ico (x i + 1) (m i), w (laddersEdge c i k) =
        2 * ∑ i ∈ I \ E, (laddersSum m c w i - w (laddersEdge c i (x i))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => laddersSum_split w i (hx i (hOI hi))
    rw [looks_glue_weight w h1.last d.head, looks_glue_weight w (hway w).last h1'.head, h2, h2']
    have := mul_le_mul_of_nonneg_left (show walkWeight w R' ≤ walkWeight w R + 2 * ∑ i ∈ I \ E, (laddersSum m c w i - w (laddersEdge c i (x i))) by linarith) hβ
    linarith

end Online

/-! ## The plan for any number of long paths -/

section Plan

/-- **The gain on long paths between two hubs.**  It depends on `θ` only. -/
noncomputable def laddersGain (θ : ℝ) : ℝ := (θ - 1) * looksGain θ / (64 * θ ^ 2)

variable {θ : ℝ}

/-- The defining equation. -/
theorem laddersGain_eq (hθ : 1 < θ) : laddersGain θ * (64 * θ ^ 2) = (θ - 1) * looksGain θ := div_mul_cancel₀ _ (by positivity)

/-- The gain is positive. -/
theorem laddersGain_pos (hθ : 1 < θ) : 0 < laddersGain θ := div_pos (mul_pos (by linarith) (looksGain_pos hθ)) (by positivity)

/-- The gain is at most half of `looksGain`, and at most `(θ - 1)/2`. -/
theorem laddersGain_le (hθ : 1 < θ) : laddersGain θ ≤ looksGain θ / 2 ∧ laddersGain θ ≤ (θ - 1) / 2 := by
  have h1 := looksGain_pos hθ
  have h2 : looksGain θ ≤ θ - 1 := by linarith [looksRatio_ge hθ.le, looksRatio_le hθ]
  have h3 : 0 < 64 * θ ^ 2 := by positivity
  constructor
  · refine (div_le_iff₀ h3).2 ?_
    nlinarith [mul_pos h1 (by linarith : 0 < θ - 1), mul_nonneg h1.le (sq_nonneg (θ - 1))]
  · refine (div_le_iff₀ h3).2 ?_
    have : looksGain θ ≤ 32 * θ ^ 2 := by nlinarith [sq_nonneg (θ - 1)]
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ θ - 1)]

/-- Without the link `k` a larger weight function gives a larger sum. -/
theorem ladders_rest {m : ℕ} {f h : ℕ → ℝ} (hfh : ∀ j < m, f j ≤ h j) {k : ℕ} (hk : k < m) :
    ∑ j ∈ Finset.range m, f j - f k ≤ ∑ j ∈ Finset.range m, h j - h k := by
  have h1 := Finset.add_sum_erase (Finset.range m) f (Finset.mem_range.2 hk)
  have h2 := Finset.add_sum_erase (Finset.range m) h (Finset.mem_range.2 hk)
  have h3 : ∑ j ∈ (Finset.range m).erase k, f j ≤ ∑ j ∈ (Finset.range m).erase k, h j :=
    Finset.sum_le_sum fun j hj => hfh j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
  linarith

variable {S S₀ X N sg st sa t t' o M e : ℝ} {P Q : Prop} [Decidable P] [Decidable Q]

/-- **One path in its natural way.**  `S`, `S₀` are its true and its lower weight, `X` its dearest link for the lower ends and `N = S₀ - X` the rest.  It is crossed (`P`) if
`X ≤ N`.  The offline walk crosses it (`Q`) or leaves a gap of weight `sg`. -/
theorem ladders_share (hθ : 1 < θ) (hN : S₀ = N + X) (hN0 : 0 ≤ N) (hX : 0 ≤ X) (h1 : S₀ ≤ S) (h2 : S ≤ θ * S₀) (h4 : N ≤ S - sg) (h4' : sg ≤ θ * X)
    (h5 : S - sa ≤ θ * N) (hk : N < X → 2 * (S - st) ≤ (1 + θ) / 2 * (2 * (S - sg)) ∧ 2 * (S - st) ≤ (1 + θ) / 2 * (2 * (S - sa)) ∧
      2 * (S - st) ≤ (1 + θ) / 2 * S ∧ 2 * (S - st) + θ * (X - N) ≤ θ * S) (hP : P ↔ X ≤ N) (ht : t = if P then S else 2 * (S - st))
    (ho : o = if Q then S else 2 * (S - sg)) (hM : M = if P then N + X else 2 * N) (he : e = |X - N|) :
    t ≤ (1 + θ) / 2 * o ∧ M ≤ o ∧ t ≤ (1 + θ) / 2 * (θ * M) ∧ ((Q ↔ ¬ P) → t + θ * e ≤ θ * o ∧ M + e ≤ o) := by
  have hd : 0 < θ - 1 := by linarith
  have h0 : 0 < θ := by linarith
  have hS0 : 0 ≤ S := by linarith
  by_cases hp : P
  · have hXN := hP.1 hp
    rw [ite_eq_left hp] at ht hM
    rw [abs_of_nonpos (by linarith)] at he
    have a1 := mul_le_mul_of_nonneg_left hXN h0.le
    have a2 := mul_le_mul_of_nonneg_left h4 h0.le
    have a3 : t ≤ (1 + θ) / 2 * (θ * M) := by
      rw [ht, hM, ← hN]; nlinarith [mul_nonneg hd.le (hS0.trans h2)]
    by_cases hq : Q
    · rw [ite_eq_left hq] at ho
      refine ⟨by rw [ht, ho]; nlinarith, by linarith, a3, fun h => absurd hp (h.1 hq)⟩
    · rw [ite_eq_right hq] at ho
      refine ⟨by rw [ht, ho]; linarith, by linarith, a3, fun _ => ⟨?_, by linarith⟩⟩
      rw [ht, ho, he]; rw [hN] at h2; linarith
  · have hXN : N < X := not_le.1 fun h => hp (hP.2 h)
    obtain ⟨k1, k2, k3, k4⟩ := hk hXN
    rw [ite_eq_right hp] at ht hM
    rw [abs_of_pos (by linarith)] at he
    have a3 : t ≤ (1 + θ) / 2 * (θ * M) := by
      rw [ht, hM]; refine k2.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    by_cases hq : Q
    · rw [ite_eq_left hq] at ho
      exact ⟨by rw [ht, ho]; exact k3, by linarith, a3, fun _ => ⟨by rw [ht, ho, he]; exact k4, by linarith⟩⟩
    · rw [ite_eq_right hq] at ho
      exact ⟨by rw [ht, ho]; exact k1, by linarith, a3, fun h => absurd (h.2 hp) hq⟩

/-- **The path that is served in the other way** to correct the parity. -/
theorem ladders_flip (hθ : 1 < θ) (hN : S₀ = N + X) (h2 : S ≤ θ * S₀) (h4 : N ≤ S - sg) (h5 : S - sa ≤ θ * N) (hS0 : 0 ≤ S) (hP : P ↔ X ≤ N)
    (ht : t' = if P then 2 * (S - sa) else S) (ho : o = if Q then S else 2 * (S - sg)) (hM : M = if P then N + X else 2 * N) (he : e = |X - N|) :
    t' ≤ θ * (M + e) ∧ ((Q ↔ ¬ P) → t' ≤ θ * o) := by
  have h0 : 0 < θ := by linarith
  by_cases hp : P
  · rw [ite_eq_left hp] at ht hM
    rw [abs_of_nonpos (by linarith [hP.1 hp])] at he
    refine ⟨by rw [ht, hM, he]; linarith, fun h => ?_⟩
    rw [ite_eq_right fun hq => h.1 hq hp] at ho
    rw [ht, ho]; nlinarith [mul_le_mul_of_nonneg_left h4 h0.le]
  · have hXN : N < X := not_le.1 fun h => hp (hP.2 h)
    rw [ite_eq_right hp] at ht hM
    rw [abs_of_pos (by linarith)] at he
    refine ⟨by rw [ht, hM, he]; rw [hN] at h2; linarith, fun h => ?_⟩
    rw [ite_eq_left (h.2 hp)] at ho
    rw [ht, ho]; nlinarith

variable {V ι : Type} [DecidableEq V] [DecidableEq ι] {G : SimpleGraph V} {B : Finset V} {u v : V} {I : Finset ι} {m : ι → ℕ} {c : ι → ℕ → V}

/-- **The plan for any number of long paths**, from one hub to the other: the ratio is at most `θ - laddersGain θ`, for `1 < θ ≤ 3`. -/
theorem LaddersPaths.plan [Fintype V] (H : LaddersPaths G B u v I m c) (hθ : 1 < θ) (h3 : θ ≤ 3) {lo : Sym2 V → ℝ} (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B u v (θ - laddersGain θ) W := by
  have h0 : 0 < θ := by linarith
  have hg0 := looksGain_pos hθ
  have hg1 : looksGain θ ≤ θ - 1 := by linarith [looksRatio_ge hθ.le, looksRatio_le hθ]
  obtain ⟨hG1, hG2⟩ := laddersGain_le hθ
  have hG0 := laddersGain_pos hθ
  rcases le_or_gt I.card 3 with hI | hI
  · obtain ⟨W, hW⟩ := H.few_plan hI hθ hlo
    exact ⟨W, looks_mono hlo (by linarith) hW⟩
  -- the dearest link `a i` and the rule for the gap on every path
  have hone : ∀ i, ∃ a p q : ℕ, ∃ τ : ℝ, i ∈ I → a < m i ∧ p ≤ q ∧ q < m i ∧ (∀ k < m i, lo (laddersEdge c i k) ≤ lo (laddersEdge c i a)) ∧
      (laddersSum m c lo i - lo (laddersEdge c i a) < lo (laddersEdge c i a) → ∀ d : ℕ → ℝ, (∀ k < m i, lo (laddersEdge c i k) ≤ d k ∧ d k ≤ θ * lo (laddersEdge c i k)) →
        ∀ g, g = (if d p ≤ τ then q else p) →
        (∀ g' < m i, 2 * (∑ k ∈ Finset.range (m i), d k - d g) ≤ (1 + θ) / 2 * (2 * (∑ k ∈ Finset.range (m i), d k - d g'))) ∧
        2 * (∑ k ∈ Finset.range (m i), d k - d g) ≤ (1 + θ) / 2 * ∑ k ∈ Finset.range (m i), d k ∧
        2 * (∑ k ∈ Finset.range (m i), d k - d g) + θ * (lo (laddersEdge c i a) - (laddersSum m c lo i - lo (laddersEdge c i a))) ≤ θ * ∑ k ∈ Finset.range (m i), d k) :=
    fun i => by
      by_cases hi : i ∈ I
      · obtain ⟨a, p, q, τ, h⟩ := ladders_one hθ h3 (H.pos i hi) (l := fun k => lo (laddersEdge c i k)) fun k hk => hlo _ _ (H.step hi hk)
        exact ⟨a, p, q, τ, fun _ => h⟩
      · exact ⟨0, 0, 0, 0, fun h => absurd h hi⟩
  choose a p q τ hone using hone
  obtain ⟨X, hXd⟩ : ∃ X : ι → ℝ, ∀ i, X i = lo (laddersEdge c i (a i)) := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : ι → ℝ, ∀ i, N i = laddersSum m c lo i - X i := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : ι → ℝ, ∀ i, M i = if X i ≤ N i then N i + X i else 2 * N i := ⟨_, fun _ => rfl⟩
  obtain ⟨e, hed⟩ : ∃ e : ι → ℝ, ∀ i, e i = |X i - N i| := ⟨_, fun _ => rfl⟩
  have hX0 : ∀ i ∈ I, 0 < X i := fun i hi => by rw [hXd]; exact hlo _ _ (H.step hi (hone i hi).1)
  have hN0 : ∀ i ∈ I, 0 ≤ N i := fun i hi => by
    have := ladders_rest (f := fun _ => 0) (h := fun k => lo (laddersEdge c i k)) (fun k hk => (hlo _ _ (H.step hi hk)).le) (hone i hi).1
    rw [hNd, hXd]
    simpa [laddersSum] using this
  have hNM : ∀ i ∈ I, N i ≤ M i := fun i hi => by
    have := hN0 i hi; have := hX0 i hi
    rw [hMd]; split_ifs <;> linarith
  -- the true weights against the lower ends
  have hw1 : ∀ w, ChordsOk G B lo θ w → ∀ i ∈ I, ∀ k < m i, lo (laddersEdge c i k) ≤ w (laddersEdge c i k) ∧ w (laddersEdge c i k) ≤ θ * lo (laddersEdge c i k) :=
    fun w hw i hi k hk => hw _ _ (H.step hi hk)
  have hw2 : ∀ w, ChordsOk G B lo θ w → ∀ i ∈ I, laddersSum m c lo i ≤ laddersSum m c w i ∧ laddersSum m c w i ≤ θ * laddersSum m c lo i := fun w hw i hi =>
    ⟨Finset.sum_le_sum fun k hk => (hw1 w hw i hi k (Finset.mem_range.1 hk)).1, by
      unfold laddersSum; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk => (hw1 w hw i hi k (Finset.mem_range.1 hk)).2⟩
  have hw3 : ∀ w, ChordsOk G B lo θ w → ∀ i ∈ I, ∀ k < m i, N i ≤ laddersSum m c w i - w (laddersEdge c i k) ∧ w (laddersEdge c i k) ≤ θ * X i := fun w hw i hi k hk => by
    have h1 := ladders_rest (f := fun k => lo (laddersEdge c i k)) (h := fun k => w (laddersEdge c i k)) (fun j hj => (hw1 w hw i hi j hj).1) hk
    have h2 := (hone i hi).2.2.2.1 k hk
    refine ⟨?_, (hw1 w hw i hi k hk).2.trans (by rw [hXd]; exact mul_le_mul_of_nonneg_left h2 h0.le)⟩
    rw [hNd, hXd]
    unfold laddersSum at *
    linarith
  have hw4 : ∀ w, ChordsOk G B lo θ w → ∀ i ∈ I, laddersSum m c w i - w (laddersEdge c i (a i)) ≤ θ * N i := fun w hw i hi => by
    have h1 := ladders_rest (f := fun k => w (laddersEdge c i k)) (h := fun k => θ * lo (laddersEdge c i k)) (fun j hj => (hw1 w hw i hi j hj).2) (hone i hi).1
    rw [← Finset.mul_sum] at h1
    rw [hNd, hXd]
    unfold laddersSum at *
    linarith
  have hS0 : ∀ i, laddersSum m c lo i = N i + X i := fun i => by rw [hNd]; ring
  have hpq : ∀ i ∈ I, p i ≤ q i ∧ q i < m i := fun i hi => ⟨(hone i hi).2.1, (hone i hi).2.2.1⟩
  let C := I.filter fun i => X i ≤ N i
  have hCI : C ⊆ I := Finset.filter_subset _ _
  have hCm : ∀ i ∈ I, (i ∈ C ↔ X i ≤ N i) := fun i hi => by simp [C, hi]
  -- every path in its natural way
  have share : ∀ w, ChordsOk G B lo θ w → ∀ (J : Finset ι) (g : ι → ℕ), (∀ i ∈ I, g i < m i) → ∀ i ∈ I, ∀ t o : ℝ,
      t = (if i ∈ C then laddersSum m c w i else 2 * (laddersSum m c w i - w (laddersEdge c i (laddersGap c p q τ w i)))) →
      o = (if i ∈ J then laddersSum m c w i else 2 * (laddersSum m c w i - w (laddersEdge c i (g i)))) →
      t ≤ (1 + θ) / 2 * o ∧ M i ≤ o ∧ t ≤ (1 + θ) / 2 * (θ * M i) ∧ ((i ∈ J ↔ ¬ i ∈ C) → t + θ * e i ≤ θ * o ∧ M i + e i ≤ o) := by
    intro w hw J g hg i hi t o ht ho
    refine ladders_share (sg := w (laddersEdge c i (g i))) (st := w (laddersEdge c i (laddersGap c p q τ w i))) (sa := w (laddersEdge c i (a i))) hθ (hS0 i) (hN0 i hi)
      (hX0 i hi).le (hw2 w hw i hi).1 (hw2 w hw i hi).2 (hw3 w hw i hi _ (hg i hi)).1 (hw3 w hw i hi _ (hg i hi)).2 (hw4 w hw i hi) (fun h => ?_) (hCm i hi) ht ho
      (by rw [hMd]; simp only [hCm i hi]) (hed i)
    obtain ⟨k1, k2, k3⟩ := (hone i hi).2.2.2.2 (by rw [← hXd, ← hNd]; exact h) (fun k => w (laddersEdge c i k)) (hw1 w hw i hi) (laddersGap c p q τ w i) rfl
    rw [← hXd, ← hNd] at k3
    exact ⟨k1 _ (hg i hi), k1 _ (hone i hi).1, k2, k3⟩
  have hw0 : ∀ w, ChordsOk G B lo θ w → ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b) := fun w hw a b hab => (hlo a b hab).le.trans (hw a b hab).1
  by_cases hpar : C.card % 2 = 1
  · -- the parity is right
    obtain ⟨W, k1, k2, k3⟩ := H.modes (τ := τ) hpq hCI hpar
    refine ⟨W, k1, k2, fun w hw R hR => ?_⟩
    obtain ⟨J, hJ, hodd, g, hg, hle⟩ := H.offline (hw0 w hw) hR
    have hR0 := walkWeight_nonneg (hw0 w hw) R hR.chain
    rw [k3]
    have h1 : _ ≤ ∑ i ∈ I, (1 + θ) / 2 * (if i ∈ J then laddersSum m c w i else 2 * (laddersSum m c w i - w (laddersEdge c i (g i)))) :=
      Finset.sum_le_sum fun i hi => (share w hw J g hg i hi _ _ rfl rfl).1
    rw [← Finset.mul_sum] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hle (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) hR0))
  -- the parity is wrong: `f` is the path that is cheapest to change
  obtain ⟨f, hf, hfmin⟩ := Finset.exists_min_image I e H.some
  have hdiff : ∀ J ⊆ I, J.card % 2 = 1 → ∃ i₁ ∈ I, (i₁ ∈ J ↔ ¬ i₁ ∈ C) := fun J hJ hodd => by
    by_contra hc
    push Not at hc
    have : J = C := by
      ext i
      constructor
      · intro hi
        rcases hc i (hJ hi) with h | h
        · exact h.2
        · exact absurd hi h.1
      · intro hi
        rcases hc i (hCI hi) with h | h
        · exact h.1
        · exact absurd hi h.2
    exact hpar (this ▸ hodd)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = looksGain θ / (8 * θ ^ 2) := ⟨_, rfl⟩
  have hκ' : κ * (8 * θ ^ 2) = looksGain θ := by rw [hκ]; exact div_mul_cancel₀ _ (by positivity)
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκG : (θ - 1) / 2 * κ / 4 = laddersGain θ := by rw [hκ, laddersGain]; field_simp; ring
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ i ∈ I, M i + e f := ⟨_, rfl⟩
  have hLR : ∀ w, ChordsOk G B lo θ w → ∀ R, ModesTour G B u v R → L ≤ walkWeight w R := fun w hw R hR => by
    obtain ⟨J, hJ, hodd, g, hg, hle⟩ := H.offline (hw0 w hw) hR
    obtain ⟨i₁, h1, h2⟩ := hdiff J hJ hodd
    refine le_trans ?_ hle
    rw [hL, ← Finset.add_sum_erase I M h1, ← Finset.add_sum_erase I (fun i => if i ∈ J then _ else _) h1]
    have h4 := ((share w hw J g hg i₁ h1 _ _ rfl rfl).2.2.2 h2).2
    have h5 := hfmin i₁ h1
    have h6 : ∑ i ∈ I.erase i₁, M i ≤ ∑ i ∈ I.erase i₁, (if i ∈ J then laddersSum m c w i else 2 * (laddersSum m c w i - w (laddersEdge c i (g i)))) :=
      Finset.sum_le_sum fun i hi => (share w hw J g hg i (Finset.mem_of_mem_erase hi) _ _ rfl rfl).2.1
    linarith
  by_cases hfew : ∃ i₀ ∈ I, ∑ i ∈ (I.erase f).erase i₀, M i ≤ κ * L
  · -- two paths carry nearly all the weight
    obtain ⟨i₀, hi₀, hsmall⟩ := hfew
    have hE : ({f, i₀} : Finset ι) ⊆ I := Finset.insert_subset hf (Finset.singleton_subset_iff.2 hi₀)
    have hEc : I \ {f, i₀} = (I.erase f).erase i₀ := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]; tauto
    obtain ⟨W, k1, k2, k3⟩ := H.peek hE Finset.card_le_two (Finset.card_pos.1 (by
      have := Finset.card_sdiff_add_card_eq_card hE
      have := Finset.card_le_two (a := f) (b := i₀)
      omega)) (x := a) (fun i hi => (hone i hi).1) hθ hlo
    refine ⟨W, k1, k2, fun w hw R hR => (k3 w hw R hR).trans ?_⟩
    have hr : ∑ i ∈ I \ {f, i₀}, (laddersSum m c w i - w (laddersEdge c i (a i))) ≤ θ * (κ * L) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsmall h0.le)
      rw [hEc, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        have hi := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
        exact (hw4 w hw i hi).trans (mul_le_mul_of_nonneg_left (hNM i hi) h0.le)
    have hr0 : 0 ≤ ∑ i ∈ I \ {f, i₀}, (laddersSum m c w i - w (laddersEdge c i (a i))) := Finset.sum_nonneg fun i hi => by
      have hi := Finset.sdiff_subset hi
      linarith [(hw3 w hw i hi _ (hone i hi).1).1, hN0 i hi]
    have hLR' := hLR w hw R hR
    have hR0 := walkWeight_nonneg (hw0 w hw) R hR.chain
    generalize ∑ i ∈ I \ {f, i₀}, (laddersSum m c w i - w (laddersEdge c i (a i))) = ρ at hr hr0
    generalize walkWeight w R = r at hLR' hR0
    have e1 : 2 * ρ * (θ - looksGain θ + 1) ≤ 4 * θ * ρ := by nlinarith
    have e2 : 4 * θ * ρ ≤ looksGain θ / 2 * L := by
      have := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 4 * θ)
      rw [← hκ']; linarith
    have e3 := mul_le_mul_of_nonneg_left hLR' (by linarith : 0 ≤ looksGain θ / 2)
    have e4 := mul_le_mul_of_nonneg_right hG1 hR0
    linarith
  -- the weight is spread over the paths: change `f`
  push Not at hfew
  let J' := if f ∈ C then C.erase f else insert f C
  have hJ'I : J' ⊆ I := by
    simp only [J']; split_ifs
    · exact (Finset.erase_subset _ _).trans hCI
    · exact Finset.insert_subset hf hCI
  have hJ'c : J'.card % 2 = 1 := by
    simp only [J']; split_ifs with h
    · have := Finset.card_erase_add_one h; omega
    · rw [Finset.card_insert_of_notMem h]; omega
  have hJ'f : f ∈ J' ↔ ¬ f ∈ C := by simp only [J']; split_ifs with h <;> simp [h]
  have hJ'i : ∀ i, i ≠ f → (i ∈ J' ↔ i ∈ C) := fun i hi => by simp only [J']; split_ifs <;> simp [hi]
  obtain ⟨W, k1, k2, k3⟩ := H.modes (p := Function.update p f (a f)) (q := Function.update q f (a f)) (τ := τ) (fun i hi => by
    by_cases h : i = f
    · subst h; simp [(hone i hi).1]
    · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hpq i hi) hJ'I hJ'c
  refine ⟨W, k1, k2, fun w hw R hR => ?_⟩
  have hgf : laddersGap c (Function.update p f (a f)) (Function.update q f (a f)) τ w f = a f := by unfold laddersGap; simp
  have hgi : ∀ i, i ≠ f → laddersGap c (Function.update p f (a f)) (Function.update q f (a f)) τ w i = laddersGap c p q τ w i := fun i hi => by
    unfold laddersGap; rw [Function.update_of_ne hi, Function.update_of_ne hi]
  obtain ⟨J, hJ, hodd, g, hg, hle⟩ := H.offline (hw0 w hw) hR
  obtain ⟨i₁, h1, h2⟩ := hdiff J hJ hodd
  have hR0 := walkWeight_nonneg (hw0 w hw) R hR.chain
  rw [k3]
  let t : ι → ℝ := fun i => if i ∈ J' then laddersSum m c w i else
    2 * (laddersSum m c w i - w (laddersEdge c i (laddersGap c (Function.update p f (a f)) (Function.update q f (a f)) τ w i)))
  let o : ι → ℝ := fun i => if i ∈ J then laddersSum m c w i else 2 * (laddersSum m c w i - w (laddersEdge c i (g i)))
  have ht : ∀ i, i ≠ f → t i = if i ∈ C then laddersSum m c w i else 2 * (laddersSum m c w i - w (laddersEdge c i (laddersGap c p q τ w i))) := fun i hi => by
    simp only [t, hJ'i i hi, hgi i hi]
  have htf : t f = if f ∈ C then 2 * (laddersSum m c w f - w (laddersEdge c f (a f))) else laddersSum m c w f := by
    simp only [t, hJ'f, hgf]; split_ifs <;> tauto
  obtain ⟨f1, f2⟩ := ladders_flip (Q := f ∈ J) (M := M f) (o := o f) (sg := w (laddersEdge c f (g f))) hθ (hS0 f) (hw2 w hw f hf).2 (hw3 w hw f hf _ (hg f hf)).1 (hw4 w hw f hf)
    (by linarith [(hw2 w hw f hf).1, hS0 f, hN0 f hf, hX0 f hf]) (hCm f hf) htf rfl (by rw [hMd]; simp only [hCm f hf]) (hed f)
  have hspread := ladders_spread (I := I) (t := t) (o := o) (M := M) (e := e) (θ := θ) (β := (1 + θ) / 2) (D := κ * L) (by linarith) h0.le hf h1
    (fun i hi hne => (share w hw J g hg i hi _ _ (ht i hne) rfl).1) (fun i hi => (share w hw J g hg i hi _ _ rfl rfl).2.1)
    (fun h => f2 (h ▸ h2)) (fun h => ⟨((share w hw J g hg i₁ h1 _ _ (ht i₁ h) rfl).2.2.2 h2).1, f1, hfmin i₁ h1⟩) (hfew i₁ h1).le
  have hT : ∑ i ∈ I, t i ≤ (1 + θ) / 2 * (θ * L) := by
    rw [hL, ← Finset.add_sum_erase I t hf, ← Finset.add_sum_erase I M hf]
    have a1 : ∑ i ∈ I.erase f, t i ≤ (1 + θ) / 2 * (θ * ∑ i ∈ I.erase f, M i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => (share w hw J g hg i (Finset.mem_of_mem_erase hi) _ _ (ht i (Finset.ne_of_mem_erase hi)) rfl).2.2.1
    have a2 : 0 ≤ θ * (M f + e f) := mul_nonneg h0.le (add_nonneg ((hN0 f hf).trans (hNM f hf)) (by rw [hed]; exact abs_nonneg _))
    nlinarith
  have hL0 : 0 ≤ L := by
    rw [hL]; exact add_nonneg (Finset.sum_nonneg fun i hi => (hN0 i hi).trans (hNM i hi)) (by rw [hed]; exact abs_nonneg _)
  show ∑ i ∈ I, t i ≤ _
  have hle : ∑ i ∈ I, o i ≤ walkWeight w R := hle
  generalize ∑ i ∈ I, t i = T at hspread hT
  generalize ∑ i ∈ I, o i = O at hspread hle
  generalize walkWeight w R = r at hle hR0
  have b1 : T ≤ θ * r - (θ - 1) / 2 * κ * L := by
    have := mul_le_mul_of_nonneg_left hle h0.le
    have e : (θ - (1 + θ) / 2) * (κ * L) = (θ - 1) / 2 * κ * L := by ring
    linarith
  rcases le_total r (4 * L) with h | h
  · have b2 := mul_le_mul_of_nonneg_left h hG0.le
    have b3 : laddersGain θ * (4 * L) = (θ - 1) / 2 * κ * L := by rw [← hκG]; ring
    linarith
  · have b2 : (1 + θ) / 2 * (θ * L) ≤ 2 * (θ * L) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h0.le hL0)
    have b3 := mul_le_mul_of_nonneg_left h h0.le
    have b4 := mul_le_mul_of_nonneg_right hG2 hR0
    nlinarith

end Plan

/-! ## All instances: one rule -/

section Rule

variable {K : Known}

/-- **A plan for long paths from `s` to `t`**, for any number of paths and any lengths. -/
theorem ladders_global {ι : Type} {I : Finset ι} {m : ι → ℕ} {c : ι → ℕ → Fin K.n} (H : LaddersPaths K.G Finset.univ K.s K.t I m c) (hθ : 1 < K.vartheta)
    (h3 : K.vartheta ≤ 3) : ∃ W, ModesGlobal K (K.vartheta - laddersGain K.vartheta) W := by
  classical
  obtain ⟨W, hW⟩ := H.plan (lo := K.lo) hθ h3 fun a b hab => K.lo_pos _ hab.1
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  refine ⟨W, hW.online, fun w => ?_, fun w hw P hP => hW.cost w (fun a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul K hab.1)⟩) P
    ⟨hP.1, hP.2.1, by rw [hR]; exact hP.2.2.1, fun v => by simp [hP.2.2.2 v]⟩⟩
  have := hW.tour w
  exact ⟨this.head, this.last, hR ▸ this.chain, fun v => (this.mem v).2 (Finset.mem_univ v)⟩

/-- **A good block**: at most two nodes or one link, or a 2-connected part with at most `|B| + 1` links, or long paths from the entry to the exit. -/
def LaddersBlock (G : SimpleGraph (Fin K.n)) (B : Finset (Fin K.n)) (g e : Fin K.n) : Prop :=
  ((∃ a b, G.Adj a b ∧ B = {a, b}) ∨ B.card ≤ 1) ∨ (ChordsTwo G B ∧ (chordsLinks G B).card ≤ B.card + 1) ∨
    ∃ (I : Finset ℕ) (m : ℕ → ℕ) (c : ℕ → ℕ → Fin K.n), LaddersPaths G B g e I m c

/-- **Trees of good blocks** have a plan with the same ratio. -/
theorem ladders_layout {C : BranchLayout K.n} (hC : BranchTree K C) (hθ : 1 < K.vartheta) (h3 : K.vartheta ≤ 3)
    (h : ∀ j, LaddersBlock (K := K) K.G (C.block j) (C.gate j) (C.exit K.s K.t j)) : ∃ W, ModesGlobal K (K.vartheta - laddersGain K.vartheta) W := by
  obtain ⟨g1, g2⟩ := laddersGain_le hθ
  have hβ : 1 ≤ K.vartheta - laddersGain K.vartheta := by linarith
  refine modes_compose hC (by linarith) fun j => ?_
  have hg := C.gate_mem j
  have he := hC.exit_mem j
  have hlo : ∀ a b, BranchLink K.G (C.block j) a b → 0 < K.lo s(a, b) := fun a b hab => K.lo_pos _ hab.1
  have big : (∃ W, ModesPlan K.G (ChordsOk K.G (C.block j) K.lo K.vartheta) (C.block j) (C.gate j) (C.exit K.s K.t j) (K.vartheta - laddersGain K.vartheta) W) →
      ∃ W, ModesPlan K.G (fun w => ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) (C.block j) (C.gate j) (C.exit K.s K.t j) (K.vartheta - laddersGain K.vartheta) W :=
    fun ⟨W, hW⟩ => ⟨W, hW.online, hW.tour, fun w hw => hW.cost w fun a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul K hab.1)⟩⟩
  rcases h j with hs | ⟨hB, hk⟩ | ⟨I, m, c, H⟩
  · exact chords_small (chords_tour_small hs hg he) hg (by
      rcases hs with ⟨a, b, -, hs⟩ | hs
      · rw [hs]; exact Finset.card_le_two
      · omega) hβ fun w hw a b hab => (K.lo_pos _ hab.1).trans_le (hw _ hab.1).1
  · obtain ⟨W, hW⟩ := looks_plan hθ hk hg (chords_tour hB.2.1 hg he) hlo
    exact big ⟨W, looks_mono hlo (by linarith [looksGain_pos hθ]) hW⟩
  · exact big (H.plan hθ h3 hlo)

open Classical in
/-- **The rule**: follow a plan with ratio `ϑ - laddersGain ϑ` if there is one, otherwise `looksRule`. -/
noncomputable def laddersRule : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K (K.vartheta - laddersGain K.vartheta) W then modesFollow K (Classical.choose h) v else looksRule.next K v

variable {I : Instance}

/-- With such a plan the rule has at most its ratio. -/
theorem laddersRule_of_plan (hθ : 1 < I.known.vartheta) (h : ∃ W, ModesGlobal I.known (I.known.vartheta - laddersGain I.known.vartheta) W) :
    Solves laddersRule I ∧ ratio laddersRule I ≤ I.known.vartheta - laddersGain I.known.vartheta := by
  have hW := Classical.choose_spec h
  obtain ⟨h1, h2⟩ := modes_follow (A := laddersRule) hW.online (hW.tour I.w) fun v => by
    simp only [laddersRule]; exact dite_eq_left h
  exact ⟨h1, lowTheta_ratio_of_tours (by linarith [(laddersGain_le hθ).2]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **The rule explores every instance, with ratio at most `ϑ`.** -/
theorem laddersRule_solves (I : Instance) : Solves laddersRule I ∧ ratio laddersRule I ≤ I.known.vartheta := by
  by_cases h : ∃ W, ModesGlobal I.known (I.known.vartheta - laddersGain I.known.vartheta) W
  · rcases (chords_one_le I.known).eq_or_lt with h1 | h1
    · have hW := Classical.choose_spec h
      obtain ⟨k1, k2⟩ := modes_follow (A := laddersRule) hW.online (hW.tour I.w) fun v => by
        simp only [laddersRule]; exact dite_eq_left h
      have e : I.known.vartheta - laddersGain I.known.vartheta = I.known.vartheta := by rw [← h1]; norm_num [laddersGain]
      exact ⟨k1, lowTheta_ratio_of_tours (by linarith) fun P hP => k2.trans ((hW.cost I.w I.w_mem P hP).trans_eq (by rw [e]))⟩
    · exact ⟨(laddersRule_of_plan h1 h).1, (laddersRule_of_plan h1 h).2.trans (by linarith [laddersGain_pos h1])⟩
  · have hr : run laddersRule I = run looksRule I := lowTheta_run_eq fun v => by
      simp only [laddersRule]; exact dite_eq_right h
    exact ⟨(lowTheta_same hr).1.2 (looksRule_solves I).1, by rw [(lowTheta_same hr).2]; exact (looksRule_solves I).2⟩

/-- **Long paths between `s` and `t`**, any number and any lengths: the ratio is at most `ϑ - laddersGain ϑ`, for `1 < ϑ ≤ 3`. -/
theorem laddersRule_paths {ι : Type} {J : Finset ι} {m : ι → ℕ} {c : ι → ℕ → Fin I.known.n} (H : LaddersPaths I.known.G Finset.univ I.known.s I.known.t J m c)
    (h1 : 1 < I.known.vartheta) (h3 : I.known.vartheta ≤ 3) : ratio laddersRule I ≤ I.known.vartheta - laddersGain I.known.vartheta :=
  (laddersRule_of_plan h1 (ladders_global H h1 h3)).2

/-- Trees of blocks, each with few links or made of long paths from its entry to its exit: the same ratio. -/
theorem laddersRule_tree {C : BranchLayout I.known.n} (hC : BranchTree I.known C) (h1 : 1 < I.known.vartheta) (h3 : I.known.vartheta ≤ 3)
    (h : ∀ j, LaddersBlock (K := I.known) I.known.G (C.block j) (C.gate j) (C.exit I.known.s I.known.t j)) :
    ratio laddersRule I ≤ I.known.vartheta - laddersGain I.known.vartheta := (laddersRule_of_plan h1 (ladders_layout hC h1 h3 h)).2

/-- The gain is at least `1/40000` for `5/3 ≤ θ ≤ 2`. -/
theorem laddersGain_ge {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) : 1 / 40000 ≤ laddersGain θ := by
  refine (le_div_iff₀ (by positivity)).2 ?_
  have h3 := looksGain_ge h1
  nlinarith [mul_le_mul (by linarith : (2 : ℝ) / 3 ≤ θ - 1) h3 (by norm_num) (by linarith)]

/-- **`r` paths between two nodes `s` and `t`**: the paths are different, share only `s` and `t`, and contain every link.  Any number `r`, any lengths; this is
`ChordsTheta r` with the two nodes at `s` and `t`. -/
def LaddersTheta {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) (s t : Fin n) : Prop :=
  ∃ p : Fin r → G.Walk s t, Function.Injective p ∧ (∀ i, (p i).IsPath) ∧ (∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∈ (p j).support → x = s ∨ x = t) ∧
    ∀ E ∈ G.edgeSet, ∃ i, E ∈ (p i).edges

/-- A link of a walk, by its position. -/
theorem ladders_edge_pos {V : Type} {G : SimpleGraph V} {E : Sym2 V} : ∀ {a b : V} (p : G.Walk a b), E ∈ p.edges → ∃ k < p.length, E = s(p.getVert k, p.getVert (k + 1))
  | _, _, .nil, h => by simp at h
  | _, _, .cons hab p, h => by
    rw [SimpleGraph.Walk.edges_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := ladders_edge_pos p h
      exact ⟨k + 1, by simpa using hk, by simp⟩

/-- The two descriptions of long paths agree. -/
theorem ladders_theta {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) {s t : Fin n} (hst : s ≠ t) (h : LaddersTheta r G s t) :
    ∃ (m : Fin r → ℕ) (c : Fin r → ℕ → Fin n), LaddersPaths G Finset.univ s t Finset.univ m c := by
  obtain ⟨p, hinj, h1, h2, h3⟩ := h
  have hpos : ∀ i, 0 < (p i).length := fun i => Nat.pos_of_ne_zero fun h => hst (SimpleGraph.Walk.eq_of_length_eq_zero h)
  have hnt : Nontrivial (Fin n) := ⟨⟨s, t, hst⟩⟩
  have hedge : ∀ a b, G.Adj a b → ∃ i, ∃ k < (p i).length, (a = (p i).getVert k ∧ b = (p i).getVert (k + 1)) ∨ (a = (p i).getVert (k + 1) ∧ b = (p i).getVert k) :=
    fun a b hab => by
      obtain ⟨i, hi⟩ := h3 s(a, b) hab
      obtain ⟨k, hk, h⟩ := ladders_edge_pos (p i) hi
      exact ⟨i, k, hk, Sym2.eq_iff.1 h⟩
  refine ⟨fun i => (p i).length, fun i k => (p i).getVert k, hst, ?_, fun i _ => hpos i, fun i _ => (p i).getVert_zero, fun i _ => (p i).getVert_length,
    fun i _ j _ a b ha ha' hb hab => ?_, fun i _ j _ hi hj => ?_, fun x => ⟨fun _ => ?_, fun _ => Finset.mem_univ x⟩, fun a b => ⟨fun hab => ?_, ?_⟩⟩
  · obtain ⟨b, hb⟩ := hG.preconnected.exists_adj_of_nontrivial s
    obtain ⟨i, -⟩ := hedge s b hb
    exact ⟨i, Finset.mem_univ i⟩
  · by_cases hij : i = j
    · subst hij
      exact ⟨rfl, (h1 i).getVert_injOn ha'.le hb hab⟩
    · exfalso
      rcases h2 i j hij _ ((p i).getVert_mem_support a) (by rw [hab]; exact (p j).getVert_mem_support b) with h | h
      · have := (h1 i).getVert_injOn (show a ≤ (p i).length from ha'.le) (show 0 ≤ (p i).length from Nat.zero_le _) (h.trans (p i).getVert_zero.symm)
        omega
      · have := (h1 i).getVert_injOn (show a ≤ (p i).length from ha'.le) (show (p i).length ≤ (p i).length from le_rfl) (h.trans (p i).getVert_length.symm)
        omega
  · refine hinj (SimpleGraph.Walk.ext_getVert_le_length (hi.trans hj.symm) fun k hk => ?_)
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · have e1 : k = (p i).length := by omega
      have e2 : k = (p j).length := by omega
      conv_lhs => rw [e1, SimpleGraph.Walk.getVert_length]
      rw [e2, SimpleGraph.Walk.getVert_length]
  · obtain ⟨b, hb⟩ := hG.preconnected.exists_adj_of_nontrivial x
    obtain ⟨i, k, hk, ⟨h, -⟩ | ⟨h, -⟩⟩ := hedge x b hb
    · exact ⟨i, Finset.mem_univ i, k, hk.le, h.symm⟩
    · exact ⟨i, Finset.mem_univ i, k + 1, hk, h.symm⟩
  · obtain ⟨i, k, hk, h⟩ := hedge a b hab.1
    exact ⟨i, Finset.mem_univ i, k, hk, h⟩
  · rintro ⟨i, -, k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(p i).adj_getVert_succ hk, Finset.mem_univ _, Finset.mem_univ _⟩
    · exact ⟨((p i).adj_getVert_succ hk).symm, Finset.mem_univ _, Finset.mem_univ _⟩

/-- **`r` long paths between `s` and `t`, for every `r`**: at least `1/40000` below `min(ϑ, 2)` for all `5/3 ≤ ϑ ≤ 2`.  The gain depends neither on `r` nor on the
lengths. -/
theorem laddersRule_theta {r : ℕ} (hG : LaddersTheta r I.known.G I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio laddersRule I ≤ min I.known.vartheta 2 - 1 / 40000 := by
  obtain ⟨m, c, H⟩ := ladders_theta I.known.connected I.known.s_ne_t hG
  rw [min_eq_left h2]
  linarith [laddersRule_paths H (by linarith) (by linarith), laddersGain_ge h1 h2]

/-- The same for all `1 < ϑ ≤ 3`, with the exact gain. -/
theorem laddersRule_theta_gain {r : ℕ} (hG : LaddersTheta r I.known.G I.known.s I.known.t) (h1 : 1 < I.known.vartheta) (h3 : I.known.vartheta ≤ 3) :
    ratio laddersRule I ≤ I.known.vartheta - laddersGain I.known.vartheta := by
  obtain ⟨m, c, H⟩ := ladders_theta I.known.connected I.known.s_ne_t hG
  exact laddersRule_paths H h1 h3

end Rule

/-! ## The instances exist, for every number of paths and every length -/

section Book

variable (r ℓ : ℕ)

/-- The node number `k` of the path `i`: `0` and `1` are the hubs, and every path has `ℓ + 1` other nodes. -/
def laddersPos (i k : ℕ) : ℕ := if k = 0 then 0 else if k = ℓ + 2 then 1 else i * (ℓ + 1) + k + 1

/-- The nodes of the paths. -/
def laddersNode (i : Fin (r + 1)) (k : ℕ) : Fin ((r + 1) * (ℓ + 1) + 2) := Fin.ofNat _ (laddersPos ℓ i k)

variable {r ℓ}

/-- The value of a node. -/
theorem laddersNode_val (i : Fin (r + 1)) {k : ℕ} (hk : k ≤ ℓ + 2) : (laddersNode r ℓ i k).val = laddersPos ℓ i k := by
  refine Nat.mod_eq_of_lt ?_
  have h1 : (i.val + 1) * (ℓ + 1) ≤ (r + 1) * (ℓ + 1) := Nat.mul_le_mul_right _ i.2
  rw [Nat.add_mul, Nat.one_mul] at h1
  unfold laddersPos
  split_ifs <;> omega

/-- Two positions with the same node. -/
theorem laddersNode_inj {i j : Fin (r + 1)} {a b : ℕ} (ha : 0 < a) (ha' : a < ℓ + 2) (hb : b ≤ ℓ + 2) (h : laddersNode r ℓ i a = laddersNode r ℓ j b) : i = j ∧ a = b := by
  have h := congrArg Fin.val h
  rw [laddersNode_val i ha'.le, laddersNode_val j hb] at h
  unfold laddersPos at h
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
  by_cases hb0 : b = 0
  · rw [ite_eq_left hb0] at h; omega
  by_cases hb1 : b = ℓ + 2
  · rw [ite_eq_right hb0, ite_eq_left hb1] at h; omega
  · rw [ite_eq_right hb0, ite_eq_right hb1] at h
    have key : ∀ x y a b : ℕ, 0 < b → a < ℓ + 2 → x * (ℓ + 1) + a = y * (ℓ + 1) + b → y ≤ x := fun x y a b hb ha h => by
      by_contra hc
      have : (x + 1) * (ℓ + 1) ≤ y * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have e : i.val = j.val := le_antisymm (key j i b a ha (by omega) (by omega)) (key i j a b (by omega) ha' (by omega))
    refine ⟨Fin.ext e, ?_⟩
    rw [e] at h; omega

variable (r ℓ)

/-- **`r + 1` paths with `ℓ + 2` links each** between the nodes `0` and `1`. -/
def laddersGraph : SimpleGraph (Fin ((r + 1) * (ℓ + 1) + 2)) where
  Adj a b := a ≠ b ∧ ∃ i, ∃ k < ℓ + 2, (a = laddersNode r ℓ i k ∧ b = laddersNode r ℓ i (k + 1)) ∨ (a = laddersNode r ℓ i (k + 1) ∧ b = laddersNode r ℓ i k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by obtain ⟨i, k, hk, h⟩ := h.2; exact ⟨i, k, hk, h.symm.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Neighbouring positions are different nodes, joined by a link. -/
theorem laddersGraph_step (i : Fin (r + 1)) {k : ℕ} (hk : k < ℓ + 2) : (laddersGraph r ℓ).Adj (laddersNode r ℓ i k) (laddersNode r ℓ i (k + 1)) := by
  refine ⟨fun h => ?_, i, k, hk, Or.inl ⟨rfl, rfl⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · have := (laddersNode_inj (Nat.one_pos) (by omega) (by omega) h.symm).2; omega
  · have := (laddersNode_inj h0 hk hk h).2; omega

/-- Every node is on a path. -/
theorem laddersGraph_node (x : Fin ((r + 1) * (ℓ + 1) + 2)) : ∃ i, ∃ k ≤ ℓ + 2, laddersNode r ℓ i k = x := by
  rcases lt_or_ge x.val 2 with h | h
  · rcases Nat.lt_or_ge x.val 1 with h' | h'
    · exact ⟨0, 0, by omega, Fin.ext (by rw [laddersNode_val _ (by omega)]; simp [laddersPos]; omega)⟩
    · exact ⟨0, ℓ + 2, le_rfl, Fin.ext (by rw [laddersNode_val _ le_rfl]; simp [laddersPos]; omega)⟩
  · have h1 := Nat.div_add_mod (x.val - 2) (ℓ + 1)
    have h2 := Nat.mod_lt (x.val - 2) (Nat.succ_pos ℓ)
    have h3 : (x.val - 2) / (ℓ + 1) < r + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < ℓ + 1)).2 (by have := x.2; omega)
    refine ⟨⟨_, h3⟩, (x.val - 2) % (ℓ + 1) + 1, by simp only [Nat.succ_eq_add_one] at h2; omega, Fin.ext ?_⟩
    rw [laddersNode_val _ (by simp only [Nat.succ_eq_add_one] at h2; omega)]
    unfold laddersPos
    simp only [Nat.succ_eq_add_one] at h2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.mul_comm]
    simp only
    omega

/-- **The graphs consist of long paths.** -/
theorem laddersGraph_paths : LaddersPaths (laddersGraph r ℓ) Finset.univ (laddersNode r ℓ 0 0) (laddersNode r ℓ 0 (ℓ + 2)) Finset.univ (fun _ => ℓ + 2) (laddersNode r ℓ) where
  ne h := by
    have := congrArg Fin.val h
    rw [laddersNode_val _ (by omega), laddersNode_val _ le_rfl] at this
    simp [laddersPos] at this
  some := ⟨0, Finset.mem_univ 0⟩
  pos _ _ := by omega
  left i _ := Fin.ext (by rw [laddersNode_val _ (by omega), laddersNode_val _ (by omega)]; simp [laddersPos])
  right i _ := Fin.ext (by rw [laddersNode_val _ le_rfl, laddersNode_val _ le_rfl]; simp [laddersPos])
  inner i _ j _ a b h1 h2 h3 h := laddersNode_inj h1 h2 h3 h
  single i _ j _ h := by omega
  mem x := ⟨fun _ => by obtain ⟨i, k, hk, h⟩ := laddersGraph_node r ℓ x; exact ⟨i, Finset.mem_univ i, k, hk, h⟩, fun _ => Finset.mem_univ x⟩
  link a b := by
    constructor
    · rintro ⟨⟨-, i, k, hk, h⟩, -⟩; exact ⟨i, Finset.mem_univ i, k, hk, h⟩
    · rintro ⟨i, -, k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨laddersGraph_step r ℓ i hk, Finset.mem_univ _, Finset.mem_univ _⟩
      · exact ⟨(laddersGraph_step r ℓ i hk).symm, Finset.mem_univ _, Finset.mem_univ _⟩

/-- The graphs are connected. -/
theorem laddersGraph_connected : (laddersGraph r ℓ).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨laddersNode r ℓ 0 0, fun x => ?_⟩
  obtain ⟨i, k, hk, rfl⟩ := laddersGraph_node r ℓ x
  induction k with
  | zero => rw [(laddersGraph_paths r ℓ).left i (Finset.mem_univ i)]
  | succ k ih => exact (ih (by omega)).trans (laddersGraph_step r ℓ i hk).reachable

/-- `r + 1` paths with `ℓ + 2` links each, from hub to hub, with the interval `[1, θ]` on every link. -/
noncomputable def laddersKnown (θ : ℝ) (hθ : 1 ≤ θ) : Known where
  n := (r + 1) * (ℓ + 1) + 2
  G := laddersGraph r ℓ
  connected := laddersGraph_connected r ℓ
  lo := fun _ => 1
  hi := fun _ => θ
  lo_pos := fun _ _ => one_pos
  lo_le_hi := fun _ _ => hθ
  s := laddersNode r ℓ 0 0
  t := laddersNode r ℓ 0 (ℓ + 2)
  s_ne_t := (laddersGraph_paths r ℓ).ne

/-- **Non-vacuity**: for every number of paths, every length and every `θ ≥ 1` there is such an instance with `ϑ = θ`. -/
theorem laddersKnown_vartheta (θ : ℝ) (hθ : 1 ≤ θ) : (laddersKnown r ℓ θ hθ).vartheta = θ ∧
    LaddersPaths (laddersKnown r ℓ θ hθ).G Finset.univ (laddersKnown r ℓ θ hθ).s (laddersKnown r ℓ θ hθ).t Finset.univ (fun _ => ℓ + 2) (laddersNode r ℓ) := by
  refine ⟨?_, laddersGraph_paths r ℓ⟩
  have : Nonempty (laddersKnown r ℓ θ hθ).G.edgeSet := ⟨⟨s(_, _), laddersGraph_step r ℓ 0 (k := 0) (by omega)⟩⟩
  have h1 : ∀ e : (laddersKnown r ℓ θ hθ).G.edgeSet, (laddersKnown r ℓ θ hθ).hi e / (laddersKnown r ℓ θ hθ).lo e = θ := fun _ => div_one θ
  simp only [Known.vartheta, h1, ciSup_const]

end Book

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesLadders
