module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesBranches
public import Mathlib.Combinatorics.SimpleGraph.Circulant

@[expose] public section

/-!
# Online exploration, variant `estimates`: a rule with ratio below `min(ϑ, 2)` on all cycles and all cactus graphs

Hub task #7511, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  This file gives a robot
strategy that stays below `min(ϑ, 2)` on cactus graphs, not on all instances.

**Result.**  One rule, `modesRule`, explores every instance with ratio at most `ϑ`.  On every **cactus graph** (`ModesCactus`: every block is a
cycle or a single link), for every start `s`, every end `t` and all announced intervals, its ratio is at most `(1 + 4 ϑ)/5` if
`5/3 ≤ ϑ ≤ 9/4` (`modesRule_cactus`).  This is below `min(ϑ, 2)` for `5/3 ≤ ϑ < 9/4` (`modesRule_lt`).  All cycles are included
(`modesRule_cycles`): any number of nodes, `s` and `t` anywhere, links of very different sizes.  At `ϑ = 2` the bound is `9/5`.

## The argument

*Offline walks on a cycle* (`ModesRing.open_lower`, `ModesRing.closed_lower`).  Two links cut the cycle, so a walk uses them together an odd
number of times exactly if its ends lie on different sides (`ModesRing.parity`).  Hence a walk from `s` to `t` uses all links of one arc between
`s` and `t` an odd number of times, and all links of the other arc an even number of times, at most one of them never.  So it costs at least one
arc plus twice the other arc without one link.  A round trip costs at least one turn, or twice all links but one.

*Three plans for `s ≠ t`* (`modes_cases`, `ModesRing.open_plan`).  Let `e` and `f` be the links with the largest lower end on the two arcs.

1. Leave out `e`, for all weights.
2. Leave out `f`, for all weights.
3. Walk to `e`, go back and walk to `f`.  Now both weights are known.  If `f` is not dearer than `e`, cross `f` and leave out `e`; this is plan 1
   and nothing is lost.  Otherwise go back, cross `e`, and leave out `f`; the way to `e` has been walked twice too often.

If plan 1 fails against leaving out another link of its own arc, this arc has two dear links and the rest is short, and then plan 2 is good
(`modes_fail_same`, `modes_fail_cross`; here `ϑ ≥ 5/3` is used).  If plans 1 and 2 both fail against the other arc, all links but `e` and `f`
together are short (`modes_small`), so the look costs little and plan 3 is good (`modes_look_good`).  Which plan is used depends on the
lower ends of the intervals only.

*One plan for `s = t`* (`ModesRing.closed_plan`): once round, or twice all links but the one with the largest lower end.

*Online plans* (`ModesOnline`).  A strategy is written as a walk for every weight function, such that two walks differ only after a link on which
the two weight functions differ has been revealed.  Such a plan can be followed by an `Algorithm` (`modes_run`, `modes_follow`).

*Composition for any plans* (`modes_compose`).  Plans with ratio `β` for the blocks of a tree of blocks (`BranchTree`) give a plan with
ratio `β` for the graph: the blocks on the way to `t` one after the other, every side branch at the first visit of its entry.
`branch_follows_ratio` of `EstimatesBranches` is the case of one fixed rule, the nearest-node rule, in all blocks; it does not apply to the
plans here.  The offline side is the same projection (`sparse_project`).

*Every cactus graph is a tree of blocks from every `s`* (`modes_layout`).  `EstimatesBranches` assumed a layout.  Here it is proved: `ModesCactus` asks
only that the links are covered by blocks `B` with `∑ (|B| - 1) ≤ n - 1`.  Add blocks from `s` outwards; the count forces every new block to
meet the old ones in one node.

## Numerical search (before the proofs, not used in them; about 6 CPU-minutes)

* Best strategy against the best adversary on cycles with 4, 5, 6 nodes, `ϑ = 2`, three (6 nodes: two) weights per link, local search over
  the intervals: 1.400, 1.441, 1.498.  These are values of restricted games, not upper limits.
* Without estimates (all weights `≥ 0`) the adversary forces a ratio above 2 on the 6-cycle with `s` and `t` opposite (2.059), so
  the lower ends of the intervals are needed.
* The three plans above (the look in the better of the two orders), worst case over the intervals (local search), cycles with 3 to 7 nodes,
  `ϑ = 2`: 1.686, against `9/5` proved here.

## Status

| source | Lean | status |
|---|---|---|
| (none) offline walks on a cycle, `s ≠ t` and `s = t` | `ModesRing.open_lower`, `ModesRing.closed_lower` | PROVED (hypotheses: `ModesRing`, weights `≥ 0`) |
| (none) a plan for one cycle, `s ≠ t`, ratio `1 + 4 t` for `ϑ = 1 + 5 t` | `ModesRing.open_plan` | PROVED (hypotheses: `ModesRing`, lower ends `> 0`, `2/15 ≤ t ≤ 1/4`) |
| (none) the same for `s = t` | `ModesRing.closed_plan` | PROVED (hypotheses: `ModesRing`, lower ends `> 0`, `0 ≤ t`) |
| (none) a block that is a cycle, a link or a node, any entry and exit | `modes_block` | PROVED (hypotheses: `ModesKind`, lower ends `> 0`, `2/15 ≤ t ≤ 1/4`) |
| (none) composition for any plans | `modes_compose` | PROVED (hypotheses: `BranchTree`, `β ≥ 0`, a plan with ratio `β` for every block) |
| (none) every cactus graph has a layout from every `s` | `modes_layout` | PROVED (hypothesis: `ModesCactus`; the graph of a `Known` is connected) |
| (none) an online plan can be followed | `modes_run`, `modes_follow` | PROVED (hypotheses: `ModesOnline`, the walk is feasible) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `modesRule` | `modesRule_solves`, `modesRule_ratio_le_vartheta` | PROVED (no hypothesis: every instance) |
| (none) ratio at most `(1 + 4 ϑ)/5` on cactus graphs | `modesRule_cactus` | PROVED (hypotheses: `ModesCactus`, `5/3 ≤ ϑ ≤ 9/4`) |
| (none) ratio below `min(ϑ, 2)` on cactus graphs | `modesRule_lt` | PROVED (hypotheses: `ModesCactus`, `5/3 ≤ ϑ < 9/4`) |
| (none) both on all cycles | `modesRule_cycles` | PROVED (hypotheses: the graph is isomorphic to `cycleGraph (m + 3)`, `5/3 ≤ ϑ < 9/4`) |
| (none) cycles with every `ϑ ≥ 1`, all `s ≠ t` exist | `modesCycle`, `modesCycle_vartheta` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Item (1) of the brief, a lower bound above the known ones: not attempted here, and no new search was made for it.  (The searches of #7482 and
  #7488 over sets of modes of a two-port chain, with any number of modes, had found no gain; a finite game whose nodes are components is untried.)
* Item (3) of the brief, a strategy below `min(ϑ, 2)` on ALL instances for some `ϑ`: not reached.  By `modes_compose` it is enough to have plans
  for 2-connected graphs and a layout (`BranchTree`) of every graph by its blocks; `modes_layout` gives the layout for cactus graphs only.  Missing are all 2-connected graphs that are not cycles, except the classes of `EstimatesLowTheta`, `EstimatesSparse` and
  `EstimatesBranches`.
* Trees of blocks that mix cycles with complete blocks: `modes_compose` applies, but the nearest-node rule of `EstimatesBranches` is not
  written as a plan here.
* `ModesCactus` is the count above.  That it agrees with "two cycles share at most one node" is a known fact of graph theory; it is NOT proved.
* `ϑ < 5/3` and `ϑ ≥ 9/4` on cactus graphs, and whether `(1 + 4 ϑ)/5` is best possible there.
* `modesRule` may be worse than `branchesRule` on instances where both have a bound; no comparison is proved.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches

/-! ## The inequalities -/

section Real

variable {t e₀ f₀ g₀ h₀ X₀ Y₀ e f g h X Y x : ℝ}

/-- Leaving out the dearest announced link of an arc, against leaving out another link of the same arc. -/
theorem modes_same (ht : 0 ≤ t) (h1 : 2 * (1 + 5 * t) * g₀ ≤ 2 * (1 + 4 * t) * e₀ + 4 * t * (2 * (X₀ - g₀) + Y₀ + f₀))
    (hg : g ≤ (1 + 5 * t) * g₀) (he : e₀ ≤ e) (hX : X₀ - g₀ ≤ X) (hY : Y₀ ≤ Y) (hf : f₀ ≤ f) :
    2 * (X + g) + Y + f ≤ (1 + 4 * t) * (2 * X + 2 * e + Y + f) := by
  nlinarith [mul_nonneg ht (sub_nonneg.2 he), mul_nonneg ht (sub_nonneg.2 hX), mul_nonneg ht (sub_nonneg.2 hY),
    mul_nonneg ht (sub_nonneg.2 hf)]

/-- Leaving out a link of one arc, against leaving out any link `h` of the other arc; `Z` is what `h` and the rest pay. -/
theorem modes_cross (ht : 0 ≤ t) (ht4 : t ≤ 1 / 4)
    (h2 : (1 - 4 * t) * (1 + 5 * t) * X₀ + (1 + 5 * t) * f₀ ≤ (1 + 4 * t) * e₀ + (1 + 8 * t) * Y₀)
    (hf : f ≤ (1 + 5 * t) * f₀) (he : e₀ ≤ e) (hX : X ≤ (1 + 5 * t) * X₀) (hY : Y₀ ≤ Y) :
    2 * X + Y + f ≤ (1 + 4 * t) * (X + e + 2 * Y) := by
  nlinarith [mul_nonneg ht (sub_nonneg.2 he), mul_nonneg (by linarith : 0 ≤ 1 - 4 * t) (sub_nonneg.2 hX),
    mul_nonneg ht (sub_nonneg.2 hY)]

/-- If leaving out `e` fails inside its own arc, the other arc is short. -/
theorem modes_fail_short (ht : 2 / 15 ≤ t) (hge : g₀ ≤ e₀)
    (h1 : 2 * (1 + 4 * t) * e₀ + 4 * t * (2 * (X₀ - g₀) + Y₀ + f₀) < 2 * (1 + 5 * t) * g₀) :
    2 * (2 * (X₀ - g₀) + Y₀ + f₀) ≤ e₀ := by
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.2 hc.le), mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.2 hge)]

/-- Then leaving out `f` is good inside the arc of `f`. -/
theorem modes_fail_same (ht : 2 / 15 ≤ t) (hge : g₀ ≤ e₀) (hgX : g₀ ≤ X₀) (hhf : h₀ ≤ f₀) (hhY : h₀ ≤ Y₀) (h0 : 0 ≤ h₀)
    (h1 : 2 * (1 + 4 * t) * e₀ + 4 * t * (2 * (X₀ - g₀) + Y₀ + f₀) < 2 * (1 + 5 * t) * g₀) :
    2 * (1 + 5 * t) * h₀ ≤ 2 * (1 + 4 * t) * f₀ + 4 * t * (2 * (Y₀ - h₀) + X₀ + e₀) := by
  have hs := modes_fail_short ht hge h1
  have ht0 : 0 ≤ t := by linarith
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 hhf), mul_nonneg ht0 (sub_nonneg.2 hhY), mul_nonneg ht0 (sub_nonneg.2 hs),
    mul_nonneg ht0 (sub_nonneg.2 hgX), mul_nonneg ht0 h0, mul_nonneg ht0 (sub_nonneg.2 hge)]

/-- Then leaving out `f` is good against the other arc. -/
theorem modes_fail_cross (ht : 2 / 15 ≤ t) (hge : g₀ ≤ e₀) (hgX : g₀ ≤ X₀) (hf : 0 ≤ f₀) (hY : 0 ≤ Y₀)
    (h1 : 2 * (1 + 4 * t) * e₀ + 4 * t * (2 * (X₀ - g₀) + Y₀ + f₀) < 2 * (1 + 5 * t) * g₀) :
    (1 - 4 * t) * (1 + 5 * t) * Y₀ + (1 + 5 * t) * e₀ ≤ (1 + 4 * t) * f₀ + (1 + 8 * t) * X₀ := by
  have hs := modes_fail_short ht hge h1
  have ht0 : 0 ≤ t := by linarith
  have hYe : 2 * Y₀ ≤ e₀ := by linarith
  have he : 0 ≤ e₀ := by linarith
  have a1 : (1 + 4 * t) * e₀ + 2 * t * Y₀ ≤ (1 + 5 * t) * g₀ := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 hgX), mul_nonneg ht0 hf]
  have a2 : (1 + 8 * t) * ((1 + 4 * t) * e₀ + 2 * t * Y₀) ≤ (1 + 8 * t) * ((1 + 5 * t) * X₀) :=
    mul_le_mul_of_nonneg_left (a1.trans (mul_le_mul_of_nonneg_left hgX (by linarith))) (by linarith)
  have hc : (1 - 4 * t) * (1 + 5 * t) ^ 2 - 2 * t * (1 + 8 * t) ≤ 2 * (2 * t + 7 * t ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ht), mul_nonneg ht0 (mul_nonneg ht0 ht0), mul_nonneg ht0 (sub_nonneg.2 ht)]
  have a3 : ((1 - 4 * t) * (1 + 5 * t) ^ 2 - 2 * t * (1 + 8 * t)) * Y₀ ≤ 2 * (2 * t + 7 * t ^ 2) * Y₀ :=
    mul_le_mul_of_nonneg_right hc hY
  have a4 : (2 * t + 7 * t ^ 2) * (2 * Y₀) ≤ (2 * t + 7 * t ^ 2) * e₀ := mul_le_mul_of_nonneg_left hYe (by positivity)
  have a5 : (1 + 5 * t) * ((1 - 4 * t) * (1 + 5 * t) * Y₀ + (1 + 5 * t) * e₀) ≤ (1 + 5 * t) * ((1 + 8 * t) * X₀) := by nlinarith
  have a6 := le_of_mul_le_mul_left a5 (by linarith)
  nlinarith [mul_nonneg ht0 hf]

/-- **If both fixed plans fail**, everything but the two dear links is small: against `e`. -/
theorem modes_small (ht : 2 / 15 ≤ t) (ht4 : t ≤ 1 / 4) (he : 0 ≤ e₀) (hX : 0 ≤ X₀) (hY : 0 ≤ Y₀)
    (h1 : (1 + 4 * t) * e₀ + (1 + 8 * t) * Y₀ ≤ (1 - 4 * t) * (1 + 5 * t) * X₀ + (1 + 5 * t) * f₀)
    (h2 : (1 + 4 * t) * f₀ + (1 + 8 * t) * X₀ ≤ (1 - 4 * t) * (1 + 5 * t) * Y₀ + (1 + 5 * t) * e₀) :
    (1 + 5 * t) * X₀ ≤ 9 / 25 * e₀ ∧ (1 + 5 * t) * Y₀ ≤ 2 / 5 * e₀ := by
  have ht0 : 0 < t := by linarith
  have a1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + 4 * t)
  have a2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + 5 * t)
  have a3 : t * ((1 + 5 * t) * X₀ * (8 + 16 * t) + Y₀ * (6 + 47 * t + 100 * t ^ 2)) ≤ t * ((2 + 9 * t) * e₀) := by nlinarith
  have a4 := le_of_mul_le_mul_left a3 ht0
  have hX' : 0 ≤ (1 + 5 * t) * X₀ := by positivity
  have c1 : 0 ≤ Y₀ * (6 + 47 * t + 100 * t ^ 2) := by positivity
  have c2 : 0 ≤ (1 + 5 * t) * X₀ * (8 + 16 * t) := by positivity
  constructor
  · have b1 : (2 + 9 * t) * e₀ ≤ (8 + 16 * t) * (9 / 25 * e₀) := by nlinarith [mul_nonneg (sub_nonneg.2 ht4) he]
    exact le_of_mul_le_mul_left (by linarith : (8 + 16 * t) * ((1 + 5 * t) * X₀) ≤ (8 + 16 * t) * (9 / 25 * e₀)) (by linarith)
  · have hp : (1 + 5 * t) * (2 + 9 * t) ≤ 2 / 5 * (6 + 47 * t + 100 * t ^ 2) := by nlinarith
    have b1 := mul_le_mul_of_nonneg_right hp he
    have b2 := mul_le_mul_of_nonneg_left (by linarith : Y₀ * (6 + 47 * t + 100 * t ^ 2) ≤ (2 + 9 * t) * e₀) (by linarith : 0 ≤ 1 + 5 * t)
    exact le_of_mul_le_mul_left (by linarith : (6 + 47 * t + 100 * t ^ 2) * ((1 + 5 * t) * Y₀) ≤ (6 + 47 * t + 100 * t ^ 2) * (2 / 5 * e₀))
      (by positivity)

/-- The look at both dear links, `f` is not dearer: against leaving out `f`. -/
theorem modes_look_f (ht : 2 / 15 ≤ t) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hX : X ≤ 9 / 25 * e) (hfe : f ≤ e) :
    2 * X + Y + f ≤ (1 + 4 * t) * (X + e + 2 * Y) := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ t) hY0, mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.2 hX), mul_nonneg (by linarith : 0 ≤ t) hX0]

/-- The same against leaving out another link `h` of the arc of `f`. -/
theorem modes_look_h (ht : 2 / 15 ≤ t) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hf : 0 ≤ f) (hX : X ≤ 9 / 25 * e) (hh : h ≤ 9 / 25 * f)
    : 2 * X + (Y + h) + f ≤ (1 + 4 * t) * (X + e + 2 * Y + 2 * f) := by
  have ht0 : 0 ≤ t := by linarith
  nlinarith [mul_nonneg ht0 hY0, mul_nonneg ht0 hX0, mul_nonneg ht0 hf, mul_nonneg ht0 (by linarith : 0 ≤ e)]

/-- `e` is not dearer, so the robot goes back and has paid `2 x` too much: against leaving out `f`. -/
theorem modes_back_f (ht : 2 / 15 ≤ t) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hx : x ≤ X) (hX : X ≤ 9 / 25 * e) :
    2 * Y + X + e + 2 * x ≤ (1 + 4 * t) * (X + e + 2 * Y) := by
  have ht0 : 0 ≤ t := by linarith
  nlinarith [mul_nonneg ht0 hY0, mul_nonneg (sub_nonneg.2 ht) hX0, mul_nonneg (sub_nonneg.2 ht) (by linarith : 0 ≤ e)]

/-- The same against leaving out another link `h` of the arc of `f`. -/
theorem modes_back_h (ht : 2 / 15 ≤ t) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hx : x ≤ X) (hX : X ≤ 9 / 25 * e) (hh : h ≤ 9 / 25 * f) (hef : e ≤ f) :
    2 * (Y + h) + X + e + 2 * x ≤ (1 + 4 * t) * (X + e + 2 * Y + 2 * f) := by
  have ht0 : 0 ≤ t := by linarith
  nlinarith [mul_nonneg ht0 hY0, mul_nonneg ht0 hX0, mul_nonneg ht0 (by linarith : 0 ≤ e), mul_nonneg ht0 (by linarith : 0 ≤ f)]

/-- The same against leaving out `e`. -/
theorem modes_back_e (ht : 2 / 15 ≤ t) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hx : x ≤ X) (hY : Y ≤ 9 / 25 * f) (hef : e ≤ f) :
    2 * Y + X + e + 2 * x ≤ (1 + 4 * t) * (2 * X + Y + f) := by
  have ht0 : 0 ≤ t := by linarith
  nlinarith [mul_nonneg ht0 hY0, mul_nonneg (sub_nonneg.2 ht) hX0, mul_nonneg (sub_nonneg.2 ht) (by linarith : 0 ≤ f)]

/-- The same against leaving out another link `g` of the arc of `e`. -/
theorem modes_back_g (ht : 2 / 15 ≤ t) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hx : x ≤ X + g) (hg : g ≤ 9 / 25 * e) (he : 0 ≤ e)
    (hY : Y ≤ 9 / 25 * f) (hef : e ≤ f) :
    2 * Y + (X + g) + e + 2 * x ≤ (1 + 4 * t) * (2 * X + 2 * e + Y + f) := by
  have ht0 : 0 ≤ t := by linarith
  nlinarith [mul_nonneg ht0 hY0, mul_nonneg (sub_nonneg.2 ht) hX0, mul_nonneg (sub_nonneg.2 ht) (by linarith : 0 ≤ f), mul_nonneg ht0 he]

/-- **Closed walk, once round the cycle**, against leaving out a link `g`; `X` is the rest. -/
theorem modes_round (ht : 0 ≤ t) (h1 : (1 + 5 * t) * e₀ ≤ (1 + 8 * t) * X₀) (hge : g₀ ≤ e₀) (hg : g ≤ (1 + 5 * t) * g₀)
    (hX : X₀ + e₀ - g₀ ≤ X) : X + g ≤ (1 + 4 * t) * (2 * X) := by
  nlinarith [mul_nonneg ht (sub_nonneg.2 hge), mul_nonneg ht (sub_nonneg.2 hX)]

/-- **Closed walk that leaves out the dear link `e`**, against once round. -/
theorem modes_skip_round (ht : 0 ≤ t) (h1 : (1 + 8 * t) * X₀ ≤ (1 + 5 * t) * e₀) (he : e₀ ≤ e) (hX : X ≤ (1 + 5 * t) * X₀) (h0 : 0 ≤ X₀)
    (hX0 : 0 ≤ X) : 2 * X ≤ (1 + 4 * t) * (X + e) := by
  have a1 : (1 + 8 * t) * X ≤ (1 + 5 * t) * ((1 + 5 * t) * e₀) := by nlinarith
  have he0 : 0 ≤ e₀ := by nlinarith
  have a2 : (1 + 8 * t) * ((1 - 4 * t) * X) ≤ (1 + 8 * t) * ((1 + 4 * t) * e₀) := by
    have : (1 + 8 * t) * ((1 - 4 * t) * X) ≤ (1 + 8 * t) * X := by nlinarith [mul_nonneg ht hX0, mul_nonneg ht (mul_nonneg ht hX0)]
    nlinarith [mul_nonneg ht he0, mul_nonneg ht (mul_nonneg ht he0)]
  have a3 := le_of_mul_le_mul_left a2 (by linarith)
  nlinarith

/-- The same against leaving out another link `g`; `X` is the rest without both. -/
theorem modes_skip_other (ht : 0 ≤ t) (h1 : (1 + 8 * t) * X₀ ≤ (1 + 5 * t) * e₀) (he : e₀ ≤ e) (hg : g ≤ (1 + 5 * t) * g₀) (hgX : g₀ ≤ X₀)
    (h0 : 0 ≤ g₀) (hX0 : 0 ≤ X) : 2 * (X + g) ≤ (1 + 4 * t) * (2 * (X + e)) := by
  have he0 : 0 ≤ e₀ := by nlinarith
  have a1 : (1 + 8 * t) * g ≤ (1 + 5 * t) * ((1 + 5 * t) * e₀) := by
    have b1 : (1 + 8 * t) * g₀ ≤ (1 + 5 * t) * e₀ := by nlinarith
    have b2 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ 1 + 5 * t)
    have b3 := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1 + 8 * t)
    linarith
  have a2 : (1 + 8 * t) * g ≤ (1 + 8 * t) * ((1 + 4 * t) * e₀) := by
    nlinarith [mul_nonneg ht he0, mul_nonneg ht (mul_nonneg ht he0)]
  have a3 := le_of_mul_le_mul_left a2 (by linarith)
  nlinarith [mul_nonneg ht hX0]

end Real

/-! ## Plans that read only revealed weights -/

section Plan

variable {V : Type}

/-- **An online plan**: a walk for every weight function, such that two walks differ only after a link on which the two weight functions
differ has been revealed, that is after a visit of one of its ends. -/
def ModesOnline (W : (Sym2 V → ℝ) → List V) : Prop :=
  ∀ w w', W w = W w' ∨ ∃ p e, p <+: W w ∧ p <+: W w' ∧ (∃ x ∈ p, x ∈ e) ∧ w e ≠ w' e

/-- **A walk of the block `B`** from `g` to `e` along links of the block, through all its nodes. -/
structure ModesTour (G : SimpleGraph V) (B : Finset V) (g e : V) (l : List V) : Prop where
  head : l.head? = some g
  last : l.getLast? = some e
  chain : l.IsChain (BranchLink G B)
  mem : ∀ v, v ∈ l ↔ v ∈ B

/-- **A plan for the block `B`** with ratio `β`, for all weights with the property `Ok`. -/
structure ModesPlan (G : SimpleGraph V) (Ok : (Sym2 V → ℝ) → Prop) (B : Finset V) (g e : V) (β : ℝ) (W : (Sym2 V → ℝ) → List V) : Prop where
  online : ModesOnline W
  tour : ∀ w, ModesTour G B g e (W w)
  cost : ∀ w, Ok w → ∀ P, ModesTour G B g e P → walkWeight w (W w) ≤ β * walkWeight w P

/-- A walk with a detour: the prices add up. -/
theorem modes_splice_weight (w : Sym2 V → ℝ) (A B T : List V) (g : V) (h1 : (g :: T).getLast? = some g) :
    walkWeight w (A ++ g :: (T ++ B)) = walkWeight w (A ++ g :: B) + walkWeight w (g :: T) := by
  have key : ∀ (T : List V) (a b : V), (a :: T).getLast? = some b → ∀ B, walkWeight w (a :: (T ++ B)) = walkWeight w (a :: T) + walkWeight w (b :: B) := by
    intro T
    induction T with
    | nil => intro a b h B; obtain rfl : a = b := by simpa using h
             simp [walkWeight]
    | cons c T ih =>
      intro a b h B
      rw [List.getLast?_cons_cons] at h
      have := ih c b h B
      simp only [List.cons_append, walkWeight] at this ⊢
      linarith
  induction A with
  | nil => simp only [List.nil_append]; rw [key T g g h1 B]; ring
  | cons a A ih => cases A with
    | nil => simp only [List.cons_append, List.nil_append, walkWeight] at ih ⊢; linarith
    | cons b A => simp only [List.cons_append, walkWeight] at ih ⊢; linarith

/-- A walk that is continued: the prices add up. -/
theorem modes_append_weight (w : Sym2 V → ℝ) (A T : List V) (g : V) :
    walkWeight w (A ++ g :: T) = walkWeight w (A ++ [g]) + walkWeight w (g :: T) := by
  induction A with
  | nil => simp [walkWeight]
  | cons a A ih => cases A with
    | nil => simp only [List.cons_append, List.nil_append, walkWeight] at ih ⊢; linarith
    | cons b A => simp only [List.cons_append, walkWeight] at ih ⊢; linarith

/-- A list is a prefix of a longer list with a common continuation. -/
theorem modes_prefix_of_mem [DecidableEq V] {p A B : List V} {g : V} (hp : p <+: A ++ g :: B) (hA : g ∉ A) (hg : g ∈ p) :
    ∃ q, p = A ++ g :: q := by
  obtain ⟨r, hr⟩ := hp
  rcases List.append_eq_append_iff.1 hr with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · exact absurd (h1 ▸ List.mem_append_left _ hg) hA
  · cases a with
    | nil => rw [List.append_nil] at h1; exact absurd (h1 ▸ hg) hA
    | cons b a =>
      rw [List.cons_append] at h2
      obtain ⟨rfl, -⟩ := List.cons.inj h2
      exact ⟨a, h1⟩

/-- **Detours keep the plan online**: at the first visit of `g` the robot makes the round trip `g :: T w`. -/
theorem modes_online_splice [DecidableEq V] {W : (Sym2 V → ℝ) → List V} {A B T : (Sym2 V → ℝ) → List V} {g : V} (hW : ModesOnline W)
    (hs : ∀ w, W w = A w ++ g :: B w) (hA : ∀ w, g ∉ A w) (hT : ModesOnline fun w => g :: T w) :
    ModesOnline fun w => A w ++ g :: (T w ++ B w) := by
  have cut : ∀ {a b a' b' : List V}, g ∉ a → g ∉ a' → a ++ g :: b = a' ++ g :: b' → a = a' ∧ b = b' := by
    intro a b a' b' h h' he
    obtain ⟨q, hq⟩ := modes_prefix_of_mem (p := a ++ [g]) (A := a') (B := b') (g := g)
      (by rw [← he]; exact ⟨b, by simp⟩) h' (by simp)
    obtain ⟨q', hq'⟩ := modes_prefix_of_mem (p := a' ++ [g]) (A := a) (B := b) (g := g)
      (by rw [he]; exact ⟨b', by simp⟩) h (by simp)
    have l1 := congrArg List.length hq
    have l2 := congrArg List.length hq'
    simp only [List.length_append, List.length_cons, List.length_nil] at l1 l2
    exact ⟨(List.append_inj he (by omega)).1, (List.cons.inj (List.append_inj he (by omega)).2).2⟩
  have common : ∀ w w' q, A w = A w' → q <+: g :: T w → q ≠ [] → A w ++ q <+: A w ++ g :: (T w ++ B w) := by
    rintro w w' q - ⟨r, hr⟩ -
    exact ⟨r ++ B w, by rw [List.append_assoc, ← List.append_assoc q, hr]; simp⟩
  intro w w'
  rcases hW w w' with h | ⟨p, e, h1, h2, h3, h4⟩
  · rw [hs, hs] at h
    obtain ⟨a1, a2⟩ := cut (hA w) (hA w') h
    rcases hT w w' with k | ⟨q, e, k1, k2, ⟨x, hx, hxe⟩, k4⟩
    · left; simp only [a1, a2, (List.cons.inj k).2]
    · right
      have hq : q ≠ [] := List.ne_nil_of_mem hx
      exact ⟨A w ++ q, e, common w w' q a1 k1 hq, by rw [a1]; exact common w' w q a1.symm k2 hq,
        ⟨x, List.mem_append_right _ hx, hxe⟩, k4⟩
  · right
    rw [hs] at h1 h2
    by_cases hg : g ∈ p
    · obtain ⟨q, hq⟩ := modes_prefix_of_mem h1 (hA w) hg
      obtain ⟨q', hq'⟩ := modes_prefix_of_mem h2 (hA w') hg
      obtain ⟨a1, a2⟩ := cut (hA w) (hA w') (hq.symm.trans hq')
      subst a2
      rcases hT w w' with k | ⟨r, e', k1, k2, ⟨x, hx, hxe⟩, k4⟩
      · have kT := (List.cons.inj k).2
        refine ⟨A w ++ g :: (T w ++ q), e, ?_, ?_, ?_, h4⟩
        · rw [hq] at h1
          have := (List.cons_prefix_cons.1 ((List.prefix_append_right_inj _).1 h1)).2
          simpa [List.prefix_append_right_inj] using this
        · rw [hq', ] at h2
          have := (List.cons_prefix_cons.1 ((List.prefix_append_right_inj _).1 h2)).2
          rw [a1, kT]
          simpa [List.prefix_append_right_inj] using this
        · obtain ⟨x, hx, hxe⟩ := h3
          refine ⟨x, ?_, hxe⟩
          rw [hq] at hx
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          tauto
      · have hr : r ≠ [] := List.ne_nil_of_mem hx
        exact ⟨A w ++ r, e', common w w' r a1 k1 hr, by rw [a1]; exact common w' w r a1.symm k2 hr,
          ⟨x, List.mem_append_right _ hx, hxe⟩, k4⟩
    · have pre : ∀ {a b c : List V}, p <+: a ++ g :: b → p <+: a ++ g :: c := by
        rintro a b c ⟨r, hr⟩
        rcases List.append_eq_append_iff.1 hr with ⟨z, z1, z2⟩ | ⟨z, z1, z2⟩
        · exact ⟨z ++ g :: c, by rw [← List.append_assoc, ← z1]⟩
        · cases z with
          | nil => rw [List.append_nil] at z1; exact ⟨g :: c, by rw [z1]⟩
          | cons b' z =>
            rw [List.cons_append] at z2
            exact absurd (z1 ▸ (List.cons.inj z2).1 ▸ (by simp)) hg
      exact ⟨p, e, pre h1, pre h2, h3, h4⟩

/-- **A continuation keeps the plan online.** -/
theorem modes_online_append {A T : (Sym2 V → ℝ) → List V} {g : V} (hW : ModesOnline fun w => A w ++ [g])
    (hT : ModesOnline fun w => g :: T w) : ModesOnline fun w => A w ++ g :: T w := by
  intro w w'
  have pre : ∀ w, A w ++ [g] <+: A w ++ g :: T w := fun w => ⟨T w, by simp⟩
  rcases hW w w' with h | ⟨p, e, h1, h2, h3, h4⟩
  · have h : A w = A w' := (List.append_inj' h rfl).1
    rcases hT w w' with k | ⟨q, e, k1, k2, ⟨x, hx, hxe⟩, k4⟩
    · left; simp only [h, (List.cons.inj k).2]
    · right
      exact ⟨A w ++ q, e, (List.prefix_append_right_inj _).2 k1, by rw [h]; exact (List.prefix_append_right_inj _).2 k2,
        ⟨x, List.mem_append_right _ hx, hxe⟩, k4⟩
  · exact Or.inr ⟨p, e, h1.trans (pre w), h2.trans (pre w'), h3, h4⟩

/-- A plan that chooses between two walks by comparing weights that are revealed on their common beginning `p`. -/
theorem modes_online_ite (D : (Sym2 V → ℝ) → Prop) [DecidablePred D] {p l l' : List V} (hl : p <+: l) (hl' : p <+: l')
    (hD : ∀ w w', (∀ e, (∃ x ∈ p, x ∈ e) → w e = w' e) → D w → D w') : ModesOnline fun w => if D w then l else l' := by
  intro w w'
  by_cases hall : ∀ e, (∃ x ∈ p, x ∈ e) → w e = w' e
  · left
    have : D w ↔ D w' := ⟨hD w w' hall, hD w' w fun e he => (hall e he).symm⟩
    simp only [this]
  · push Not at hall
    obtain ⟨e, h1, h2⟩ := hall
    refine Or.inr ⟨p, e, ?_, ?_, h1, h2⟩ <;> dsimp only <;> split_ifs <;> assumption

/-- A fixed walk is an online plan. -/
theorem modes_online_const (l : List V) : ModesOnline fun _ => l := fun _ _ => Or.inl rfl

end Plan

/-! ## Cycles -/

section Ring

variable {V : Type} [DecidableEq V]

/-- **The block `B` is a cycle** with `m ≥ 3` nodes `c 0, …, c (m - 1)`; `c` goes round for ever.  The links of the graph inside `B` are
exactly the `m` links between consecutive nodes. -/
structure ModesRing (G : SimpleGraph V) (B : Finset V) (m : ℕ) (c : ℕ → V) : Prop where
  three : 3 ≤ m
  per : ∀ i, c (i + m) = c i
  inj : ∀ i < m, ∀ j < m, c i = c j → i = j
  mem : ∀ v, v ∈ B ↔ ∃ i, c i = v
  link : ∀ a b, BranchLink G B a b ↔ ∃ i, (a = c i ∧ b = c (i + 1)) ∨ (a = c (i + 1) ∧ b = c i)

variable {G : SimpleGraph V} {B : Finset V} {m : ℕ} {c : ℕ → V}

omit [DecidableEq V] in
/-- Whole turns do not matter. -/
theorem ModesRing.turns (H : ModesRing G B m c) (i : ℕ) : ∀ k, c (i + k * m) = c i
  | 0 => by simp
  | k + 1 => by rw [Nat.succ_mul, ← Nat.add_assoc, H.per, H.turns i k]

omit [DecidableEq V] in
/-- Positions count modulo `m`. -/
theorem ModesRing.mod (H : ModesRing G B m c) (i : ℕ) : c i = c (i % m) := by
  conv_lhs => rw [← Nat.mod_add_div i m, Nat.mul_comm]
  exact H.turns _ _

omit [DecidableEq V] in
/-- **A cycle may be read from any of its nodes.** -/
theorem ModesRing.rotate (H : ModesRing G B m c) (r : ℕ) : ModesRing G B m fun i => c (i + r) := by
  have hm : 0 < m := by have := H.three; omega
  have shift : ∀ i, ∃ j, c (j + r) = c i ∧ c (j + 1 + r) = c (i + 1) := fun i => by
    have h1 : i + r * m - r + r = i + r * m := Nat.sub_add_cancel (by nlinarith)
    refine ⟨i + r * m - r, by rw [h1, H.turns], ?_⟩
    rw [show i + r * m - r + 1 + r = (i + 1) + r * m by omega, H.turns]
  refine ⟨H.three, fun i => by rw [show i + m + r = (i + r) + m by omega, H.per], fun i hi j hj h => ?_, fun v => ?_, fun a b => ?_⟩
  · rw [H.mod (i + r), H.mod (j + r)] at h
    have h1 : (i + r) % m = (j + r) % m := H.inj _ (Nat.mod_lt _ hm) _ (Nat.mod_lt _ hm) h
    have h2 : i % m = j % m := Nat.ModEq.add_right_cancel' r h1
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  · rw [H.mem]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, h, -⟩ := shift i
      exact ⟨j, h⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rw [H.link]
    constructor
    · rintro ⟨i, h⟩
      obtain ⟨j, h1, h2⟩ := shift i
      exact ⟨j, by rwa [h1, h2]⟩
    · rintro ⟨i, h⟩
      exact ⟨i + r, by rwa [show i + r + 1 = i + 1 + r by omega]⟩

/-- The link from position `i` to the next one. -/
def modesEdge (c : ℕ → V) (i : ℕ) : Sym2 V := s(c i, c (i + 1))

/-- The weight of the first `x` links. -/
def modesSum (c : ℕ → V) (w : Sym2 V → ℝ) (x : ℕ) : ℝ := ∑ i ∈ Finset.range x, w (modesEdge c i)

omit [DecidableEq V] in
/-- One more link. -/
theorem modesSum_succ (c : ℕ → V) (w : Sym2 V → ℝ) (x : ℕ) : modesSum c w (x + 1) = modesSum c w x + w (modesEdge c x) :=
  Finset.sum_range_succ _ _

omit [DecidableEq V] in
/-- The second turn costs what the first one costs. -/
theorem ModesRing.sum_turn (H : ModesRing G B m c) (w : Sym2 V → ℝ) (x : ℕ) :
    modesSum c w (m + x) = modesSum c w m + modesSum c w x := by
  unfold modesSum
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold modesEdge
  rw [Nat.add_comm m i, H.per, show i + m + 1 = (i + 1) + m by omega, H.per]

omit [DecidableEq V] in
/-- Every link of the block, from a position below `m`. -/
theorem ModesRing.link_lt (H : ModesRing G B m c) {a b : V} (h : BranchLink G B a b) :
    ∃ i < m, (a = c i ∧ b = c (i + 1)) ∨ (a = c (i + 1) ∧ b = c i) := by
  have hm : 0 < m := by have := H.three; omega
  obtain ⟨i, h⟩ := (H.link a b).1 h
  have h1 : c i = c (i % m) := H.mod i
  have h2 : c (i + 1) = c (i % m + 1) := by
    conv_lhs => rw [← Nat.mod_add_div i m, Nat.mul_comm, show i % m + i / m * m + 1 = (i % m + 1) + i / m * m by omega]
    exact H.turns _ _
  exact ⟨i % m, Nat.mod_lt _ hm, by rwa [← h1, ← h2]⟩

omit [DecidableEq V] in
/-- The `m` links are different. -/
theorem ModesRing.edge_inj (H : ModesRing G B m c) {i j : ℕ} (hi : i < m) (hj : j < m) (h : modesEdge c i = modesEdge c j) : i = j := by
  have h3 := H.three
  have h0 : c m = c 0 := by have := H.per 0; rwa [Nat.zero_add] at this
  have key : ∀ i < m, ∀ j < m, c i = c (j + 1) → i = j + 1 ∨ (i = 0 ∧ j + 1 = m) := by
    intro i hi j hj h
    by_cases h1 : j + 1 < m
    · exact Or.inl (H.inj _ hi _ h1 h)
    · have h2 : j + 1 = m := by omega
      rw [h2, h0] at h
      exact Or.inr ⟨H.inj _ hi _ (by omega) h, h2⟩
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact H.inj _ hi _ hj h1
  · have a1 := key i hi j hj h1
    have a2 := key j hj i hi h2.symm
    omega

/-- How often a walk uses the link `E`. -/
def modesUse (E : Sym2 V) : List V → ℕ
  | a :: b :: l => (if s(a, b) = E then 1 else 0) + modesUse E (b :: l)
  | _ => 0

/-- A step uses exactly one of the `m` links. -/
theorem ModesRing.step_use (H : ModesRing G B m c) {a b : V} (h : BranchLink G B a b) :
    ∃ i < m, s(a, b) = modesEdge c i ∧ (∀ k < m, (if s(a, b) = modesEdge c k then 1 else 0) = if i = k then 1 else 0) ∧
      ((a = c i ∧ b = c (i + 1)) ∨ (a = c (i + 1) ∧ b = c i)) := by
  obtain ⟨i, hi, h⟩ := H.link_lt h
  have he : s(a, b) = modesEdge c i := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  refine ⟨i, hi, he, fun k hk => ?_, h⟩
  rw [he]
  by_cases hik : i = k
  · simp [hik]
  · rw [ite_eq_right hik, ite_eq_right (fun h => hik (H.edge_inj hi hk h))]

/-- **The price of a walk, link by link.** -/
theorem ModesRing.weight_use (H : ModesRing G B m c) (w : Sym2 V → ℝ) : ∀ l : List V, l.IsChain (BranchLink G B) →
    walkWeight w l = ∑ k ∈ Finset.range m, (modesUse (modesEdge c k) l : ℝ) * w (modesEdge c k)
  | [], _ => by simp [walkWeight, modesUse]
  | [_], _ => by simp [walkWeight, modesUse]
  | a :: b :: l, h => by
    have h' := List.isChain_cons_cons.1 h
    obtain ⟨i, hi, he, hu, -⟩ := H.step_use h'.1
    have ih := H.weight_use w (b :: l) h'.2
    have e1 : ∀ k ∈ Finset.range m, (modesUse (modesEdge c k) (a :: b :: l) : ℝ) * w (modesEdge c k) =
        (if i = k then w (modesEdge c k) else 0) + (modesUse (modesEdge c k) (b :: l) : ℝ) * w (modesEdge c k) := by
      intro k hk
      have : modesUse (modesEdge c k) (a :: b :: l) = (if i = k then 1 else 0) + modesUse (modesEdge c k) (b :: l) := by
        rw [← hu k (Finset.mem_range.1 hk)]; rfl
      rw [this]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hi), ← he]
    rfl

/-- The nodes between the links `j` and `k`. -/
def ModesBetween (c : ℕ → V) (j k : ℕ) (v : V) : Prop := ∃ i, j < i ∧ i ≤ k ∧ c i = v

omit [DecidableEq V] in
/-- Whether a node lies between two links, by its position. -/
theorem ModesRing.between (H : ModesRing G B m c) {j k i : ℕ} (hk : k < m) (hi : i ≤ m) : ModesBetween c j k (c i) ↔ j < i ∧ i ≤ k := by
  have h0 : c m = c 0 := by have := H.per 0; rwa [Nat.zero_add] at this
  constructor
  · rintro ⟨i', h1, h2, h3⟩
    rcases hi.lt_or_eq with h | rfl
    · rw [← H.inj _ (by omega) _ h h3]; exact ⟨h1, h2⟩
    · rw [h0] at h3
      have := H.inj _ (by omega) _ (by omega) h3
      omega
  · exact fun h => ⟨i, h.1, h.2, rfl⟩

omit [DecidableEq V] in
/-- Changing sides once. -/
theorem modes_flip {p q r : Prop} (h : ¬ (p ↔ q)) : ¬ (q ↔ r) ↔ (p ↔ r) := by
  by_cases p <;> by_cases q <;> by_cases r <;> simp_all

/-- A step changes sides exactly if it uses one of the two links. -/
theorem ModesRing.step_side (H : ModesRing G B m c) {j k : ℕ} (hjk : j < k) (hk : k < m) {a b : V} (h : BranchLink G B a b) :
    ∃ i, (∀ q < m, (if s(a, b) = modesEdge c q then 1 else 0) = if i = q then 1 else 0) ∧
      ((ModesBetween c j k a ↔ ModesBetween c j k b) ↔ ¬ (i = j ∨ i = k)) := by
  obtain ⟨i, hi, -, hu, hab⟩ := H.step_use h
  have b1 := H.between (j := j) hk hi.le
  have b2 := H.between (j := j) hk (show i + 1 ≤ m by omega)
  refine ⟨i, hu, ?_⟩
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [b1, b2] <;> constructor <;> intro h <;> omega

/-- **Two links cut the cycle**: a walk uses them an odd number of times together exactly if its ends lie on different sides. -/
theorem ModesRing.parity (H : ModesRing G B m c) {j k : ℕ} (hjk : j < k) (hk : k < m) (y : V) : ∀ (l : List V) (x : V),
    (x :: l).getLast? = some y → (x :: l).IsChain (BranchLink G B) →
      ((modesUse (modesEdge c j) (x :: l) + modesUse (modesEdge c k) (x :: l)) % 2 = 0 ↔ (ModesBetween c j k x ↔ ModesBetween c j k y))
  | [], x, hl, _ => by
    obtain rfl : x = y := by simpa using hl
    simp [modesUse]
  | b :: l, x, hl, hc => by
    rw [List.getLast?_cons_cons] at hl
    have h' := List.isChain_cons_cons.1 hc
    have ih := H.parity hjk hk y l b hl h'.2
    obtain ⟨i, hu, hstep⟩ := H.step_side hjk hk h'.1
    have e : ∀ q < m, modesUse (modesEdge c q) (x :: b :: l) = (if i = q then 1 else 0) + modesUse (modesEdge c q) (b :: l) :=
      fun q hq => by rw [← hu q hq]; rfl
    rw [e j (by omega), e k hk]
    by_cases h1 : i = j
    · have h2 : i ≠ k := by omega
      rw [ite_eq_left h1, ite_eq_right h2]
      have h3 : ¬ (ModesBetween c j k x ↔ ModesBetween c j k b) := fun h => hstep.1 h (Or.inl h1)
      have : (1 + modesUse (modesEdge c j) (b :: l) + (0 + modesUse (modesEdge c k) (b :: l))) % 2 = 0 ↔
          ¬ (modesUse (modesEdge c j) (b :: l) + modesUse (modesEdge c k) (b :: l)) % 2 = 0 := by omega
      rw [this, ih]; exact modes_flip h3
    · by_cases h2 : i = k
      · rw [ite_eq_right h1, ite_eq_left h2]
        have h3 : ¬ (ModesBetween c j k x ↔ ModesBetween c j k b) := fun h => hstep.1 h (Or.inr h2)
        have : (0 + modesUse (modesEdge c j) (b :: l) + (1 + modesUse (modesEdge c k) (b :: l))) % 2 = 0 ↔
            ¬ (modesUse (modesEdge c j) (b :: l) + modesUse (modesEdge c k) (b :: l)) % 2 = 0 := by omega
        rw [this, ih]; exact modes_flip h3
      · rw [ite_eq_right h1, ite_eq_right h2, Nat.zero_add, Nat.zero_add, ih]
        have h3 : ModesBetween c j k x ↔ ModesBetween c j k b := hstep.2 (fun h => h.elim h1 h2)
        rw [h3]

/-- A walk that uses neither of two links stays on one side. -/
theorem ModesRing.side (H : ModesRing G B m c) {j k : ℕ} (hjk : j < k) (hk : k < m) : ∀ (l : List V) (x : V),
    (x :: l).IsChain (BranchLink G B) → modesUse (modesEdge c j) (x :: l) = 0 → modesUse (modesEdge c k) (x :: l) = 0 →
      ∀ v ∈ x :: l, (ModesBetween c j k x ↔ ModesBetween c j k v)
  | [], x, _, _, _, v, hv => by rw [List.mem_singleton.1 hv]
  | b :: l, x, hc, h1, h2, v, hv => by
    have h' := List.isChain_cons_cons.1 hc
    obtain ⟨i, hu, hstep⟩ := H.step_side hjk hk h'.1
    have e : ∀ q < m, modesUse (modesEdge c q) (x :: b :: l) = (if i = q then 1 else 0) + modesUse (modesEdge c q) (b :: l) :=
      fun q hq => by rw [← hu q hq]; rfl
    rw [e j (by omega)] at h1
    rw [e k hk] at h2
    have hij : i ≠ j := fun h => by rw [ite_eq_left h] at h1; omega
    have hik : i ≠ k := fun h => by rw [ite_eq_left h] at h2; omega
    have hstep := hstep.2 (fun h => h.elim hij hik)
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Iff.rfl
    · exact hstep.trans (H.side hjk hk l b h'.2 (by omega) (by omega) v hv)

/-- **A walk through all nodes leaves out at most one link.** -/
theorem ModesRing.one_unused (H : ModesRing G B m c) {e : V} {P : List V} (hP : ModesTour G B (c 0) e P) {j k : ℕ} (hjk : j < k) (hk : k < m)
    (h1 : modesUse (modesEdge c j) P = 0) (h2 : modesUse (modesEdge c k) P = 0) : False := by
  obtain ⟨hh, -, hc, hm⟩ := hP
  cases P with
  | nil => simp at hh
  | cons x l =>
    obtain rfl : x = c 0 := by simpa using hh
    have h := H.side hjk hk l _ hc h1 h2 (c k) ((hm _).2 ((H.mem _).2 ⟨k, rfl⟩))
    rw [H.between hk (Nat.zero_le _), H.between hk hk.le] at h
    omega

omit [DecidableEq V] in
/-- An arc on which every link but one is used at least twice. -/
theorem modes_arc_even (S : Finset ℕ) (n : ℕ → ℕ) (d : ℕ → ℝ) (hd : ∀ k ∈ S, 0 ≤ d k) {k₀ : ℕ} (h0 : k₀ ∈ S)
    (hn : ∀ k ∈ S, k ≠ k₀ → 2 ≤ n k) : 2 * (∑ k ∈ S, d k - d k₀) ≤ ∑ k ∈ S, (n k : ℝ) * d k := by
  rw [← Finset.add_sum_erase S d h0, ← Finset.add_sum_erase S _ h0]
  have : ∑ k ∈ S.erase k₀, 2 * d k ≤ ∑ k ∈ S.erase k₀, (n k : ℝ) * d k := Finset.sum_le_sum fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hk
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn k h2 h1) (hd k h2)
  rw [← Finset.mul_sum] at this
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n k₀)) (hd k₀ h0)
  linarith

omit [DecidableEq V] in
/-- An arc on which every link is used. -/
theorem modes_arc_odd (S : Finset ℕ) (n : ℕ → ℕ) (d : ℕ → ℝ) (hd : ∀ k ∈ S, 0 ≤ d k) (hn : ∀ k ∈ S, 1 ≤ n k) :
    ∑ k ∈ S, d k ≤ ∑ k ∈ S, (n k : ℝ) * d k := Finset.sum_le_sum fun k hk => by
  have : (1 : ℝ) ≤ n k := by exact_mod_cast hn k hk
  nlinarith [hd k hk]

omit [DecidableEq V] in
/-- If all numbers are even and at most one is zero, then all but one are at least two. -/
theorem modes_pick {S : Finset ℕ} (n : ℕ → ℕ) (hS : S.Nonempty) (he : ∀ k ∈ S, n k % 2 = 0)
    (h1 : ∀ j ∈ S, ∀ k ∈ S, j < k → n j = 0 → n k = 0 → False) : ∃ k₀ ∈ S, ∀ k ∈ S, k ≠ k₀ → 2 ≤ n k := by
  by_cases h : ∃ k ∈ S, n k = 0
  · obtain ⟨k₀, h2, h3⟩ := h
    refine ⟨k₀, h2, fun k hk hne => ?_⟩
    have h4 := he k hk
    rcases Nat.lt_or_gt_of_ne hne with h5 | h5
    · have : n k ≠ 0 := fun h => h1 k hk k₀ h2 h5 h h3
      omega
    · have : n k ≠ 0 := fun h => h1 k₀ h2 k hk h5 h3 h
      omega
  · push Not at h
    obtain ⟨k₀, h2⟩ := hS
    exact ⟨k₀, h2, fun k hk _ => by have := h k hk; have := he k hk; omega⟩

omit [DecidableEq V] in
/-- The two arcs. -/
theorem modes_split (f : ℕ → ℝ) {T m : ℕ} (h : T ≤ m) :
    ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.range T, f i + ∑ i ∈ Finset.Ico T m, f i := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive f (Nat.zero_le _) h]

/-- **Offline walks between two different nodes** of a cycle: one arc is walked once, the other one twice up to one link. -/
theorem ModesRing.open_lower (H : ModesRing G B m c) {T : ℕ} (hT : 0 < T) (hTm : T < m) {P : List V} (hP : ModesTour G B (c 0) (c T) P)
    {w : Sym2 V → ℝ} (hw : ∀ k < m, 0 ≤ w (modesEdge c k)) :
    (∃ k ∈ Finset.range T, 2 * (∑ i ∈ Finset.range T, w (modesEdge c i) - w (modesEdge c k)) + ∑ i ∈ Finset.Ico T m, w (modesEdge c i) ≤ walkWeight w P) ∨
      ∃ k ∈ Finset.Ico T m, 2 * (∑ i ∈ Finset.Ico T m, w (modesEdge c i) - w (modesEdge c k)) + ∑ i ∈ Finset.range T, w (modesEdge c i) ≤ walkWeight w P := by
  have hpar : ∀ k, 0 < k → k < m → ((modesUse (modesEdge c 0) P + modesUse (modesEdge c k) P) % 2 = 0 ↔ k < T) := by
    intro k h0 hk
    obtain ⟨hh, hl, hc, -⟩ := hP
    cases P with
    | nil => simp at hh
    | cons x l =>
      obtain rfl : x = c 0 := by simpa using hh
      rw [H.parity h0 hk _ l _ hl hc, H.between hk (Nat.zero_le _), H.between hk hTm.le]
      omega
  have hone := fun j k hjk hk => H.one_unused hP (j := j) (k := k) hjk hk
  have hwt := H.weight_use w P hP.chain
  rw [modes_split _ hTm.le] at hwt
  rw [hwt]
  have hdP : ∀ k ∈ Finset.range T, 0 ≤ w (modesEdge c k) := fun k hk => hw k (by have := Finset.mem_range.1 hk; omega)
  have hdQ : ∀ k ∈ Finset.Ico T m, 0 ≤ w (modesEdge c k) := fun k hk => hw k (Finset.mem_Ico.1 hk).2
  rcases Nat.mod_two_eq_zero_or_one (modesUse (modesEdge c 0) P) with h0 | h0
  · left
    have hodd := modes_arc_odd (Finset.Ico T m) (fun k => modesUse (modesEdge c k) P) _ hdQ (fun k hk => by
      obtain ⟨k1, k2⟩ := Finset.mem_Ico.1 hk
      have := hpar k (by omega) k2
      omega)
    obtain ⟨k₀, hk₀, hn⟩ := modes_pick (S := Finset.range T) (fun k => modesUse (modesEdge c k) P) ⟨0, Finset.mem_range.2 hT⟩
      (fun k hk => by
        have h1 := Finset.mem_range.1 hk
        rcases Nat.eq_zero_or_pos k with rfl | h2
        · exact h0
        · have := hpar k h2 (by omega)
          omega)
      (fun j hj k hk hjk => hone j k hjk (by have := Finset.mem_range.1 hk; omega))
    exact ⟨k₀, hk₀, add_le_add (modes_arc_even _ _ _ hdP hk₀ hn) hodd⟩
  · right
    have hodd := modes_arc_odd (Finset.range T) (fun k => modesUse (modesEdge c k) P) _ hdP (fun k hk => by
      have h1 := Finset.mem_range.1 hk
      rcases Nat.eq_zero_or_pos k with rfl | h2
      · omega
      · have := hpar k h2 (by omega)
        omega)
    obtain ⟨k₀, hk₀, hn⟩ := modes_pick (S := Finset.Ico T m) (fun k => modesUse (modesEdge c k) P) ⟨T, Finset.mem_Ico.2 ⟨le_rfl, hTm⟩⟩
      (fun k hk => by
        obtain ⟨k1, k2⟩ := Finset.mem_Ico.1 hk
        have := hpar k (by omega) k2
        omega)
      (fun j hj k hk hjk => hone j k hjk (Finset.mem_Ico.1 hk).2)
    refine ⟨k₀, hk₀, ?_⟩
    rw [add_comm (∑ k ∈ Finset.range T, _)]
    exact add_le_add (modes_arc_even _ _ _ hdQ hk₀ hn) hodd

/-- **Offline round trips** on a cycle: once round, or twice over all links but one. -/
theorem ModesRing.closed_lower (H : ModesRing G B m c) {P : List V} (hP : ModesTour G B (c 0) (c 0) P)
    {w : Sym2 V → ℝ} (hw : ∀ k < m, 0 ≤ w (modesEdge c k)) :
    ∑ i ∈ Finset.range m, w (modesEdge c i) ≤ walkWeight w P ∨
      ∃ k ∈ Finset.range m, 2 * (∑ i ∈ Finset.range m, w (modesEdge c i) - w (modesEdge c k)) ≤ walkWeight w P := by
  have h3 := H.three
  have hpar : ∀ k, 0 < k → k < m → (modesUse (modesEdge c 0) P + modesUse (modesEdge c k) P) % 2 = 0 := by
    intro k h0 hk
    obtain ⟨hh, hl, hc, -⟩ := hP
    cases P with
    | nil => simp at hh
    | cons x l =>
      obtain rfl : x = c 0 := by simpa using hh
      rw [H.parity h0 hk _ l _ hl hc]
  have hone := fun j k hjk hk => H.one_unused hP (j := j) (k := k) hjk hk
  rw [H.weight_use w P hP.chain]
  have hd : ∀ k ∈ Finset.range m, 0 ≤ w (modesEdge c k) := fun k hk => hw k (Finset.mem_range.1 hk)
  rcases Nat.mod_two_eq_zero_or_one (modesUse (modesEdge c 0) P) with h0 | h0
  · right
    obtain ⟨k₀, hk₀, hn⟩ := modes_pick (S := Finset.range m) (fun k => modesUse (modesEdge c k) P) ⟨0, Finset.mem_range.2 (by omega)⟩
      (fun k hk => by
        rcases Nat.eq_zero_or_pos k with rfl | h2
        · exact h0
        · have := hpar k h2 (Finset.mem_range.1 hk)
          omega)
      (fun j hj k hk hjk => hone j k hjk (Finset.mem_range.1 hk))
    exact ⟨k₀, hk₀, modes_arc_even _ _ _ hd hk₀ hn⟩
  · left
    refine modes_arc_odd (Finset.range m) (fun k => modesUse (modesEdge c k) P) _ hd (fun k hk => ?_)
    rcases Nat.eq_zero_or_pos k with rfl | h2
    · omega
    · have := hpar k h2 (Finset.mem_range.1 hk)
      omega

end Ring

/-! ## Walks on a cycle by their turning points -/

section Trip

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {m : ℕ} {c : ℕ → V}

/-- The positions after `a` on `k` steps forwards. -/
def modesUp (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => modesUp a k ++ [a + k + 1]

/-- The positions after `a` on `k` steps backwards. -/
def modesDown (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => modesDown a k ++ [a - (k + 1)]

/-- The positions passed forwards. -/
theorem modes_mem_up {a i : ℕ} : ∀ {k : ℕ}, i ∈ modesUp a k ↔ a < i ∧ i ≤ a + k
  | 0 => by simp only [modesUp, List.not_mem_nil, false_iff]; omega
  | k + 1 => by rw [modesUp, List.mem_append, modes_mem_up, List.mem_singleton]; omega

/-- The positions passed backwards. -/
theorem modes_mem_down {a i : ℕ} : ∀ {k : ℕ}, k ≤ a → (i ∈ modesDown a k ↔ a - k ≤ i ∧ i < a)
  | 0, _ => by simp only [modesDown, List.not_mem_nil, false_iff]; omega
  | k + 1, h => by rw [modesDown, List.mem_append, modes_mem_down (by omega), List.mem_singleton]; omega

/-- A way backwards in two parts. -/
theorem modes_down_add (a j : ℕ) : ∀ k, modesDown a (j + k) = modesDown a j ++ modesDown (a - j) k
  | 0 => by simp [modesDown]
  | k + 1 => by
    rw [← Nat.add_assoc, modesDown, modesDown, modes_down_add a j k, List.append_assoc]
    congr 3
    omega

/-- **A walk along positions** from `a` to `b` with price `C`, a function of the weights. -/
structure ModesTrip (c : ℕ → V) (a : ℕ) (p : List ℕ) (b : ℕ) (C : (Sym2 V → ℝ) → ℝ) : Prop where
  head : p.head? = some a
  last : p.getLast? = some b
  chain : p.IsChain fun i j => j = i + 1 ∨ i = j + 1
  cost : ∀ w, walkWeight w (p.map c) = C w

/-- The walk that has not moved. -/
theorem modesTrip_start (c : ℕ → V) (a : ℕ) : ModesTrip c a [a] a fun _ => 0 := ⟨rfl, rfl, List.isChain_singleton _, fun _ => rfl⟩

/-- One more step. -/
theorem ModesTrip.step {a b b' : ℕ} {p : List ℕ} {C : (Sym2 V → ℝ) → ℝ} (h : ModesTrip c a p b C) (hb : b' = b + 1 ∨ b = b' + 1) :
    ModesTrip c a (p ++ [b']) b' fun w => C w + w s(c b, c b') := by
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.1 h.last
  refine ⟨?_, by simp, ?_, fun w => ?_⟩
  · have := h.head
    cases q <;> simpa using this
  · refine List.isChain_append.2 ⟨h.chain, List.isChain_singleton _, ?_⟩
    simpa using hb
  · have := h.cost w
    rw [List.map_append] at this ⊢
    rw [List.map_append, List.map_singleton, List.map_singleton, walkWeight_snoc, ← this]
    rfl

/-- Forwards. -/
theorem ModesTrip.up {a b : ℕ} {p : List ℕ} {C : (Sym2 V → ℝ) → ℝ} (h : ModesTrip c a p b C) : ∀ k,
    ModesTrip c a (p ++ modesUp b k) (b + k) fun w => C w + (modesSum c w (b + k) - modesSum c w b)
  | 0 => by simpa [modesUp] using h
  | k + 1 => by
    have h1 := (h.up k).step (b' := b + k + 1) (Or.inl rfl)
    rw [modesUp, ← List.append_assoc]
    refine ⟨h1.head, h1.last, h1.chain, fun w => ?_⟩
    rw [h1.cost, ← Nat.add_assoc, modesSum_succ]
    unfold modesEdge
    ring

/-- Backwards. -/
theorem ModesTrip.down {a b : ℕ} {p : List ℕ} {C : (Sym2 V → ℝ) → ℝ} (h : ModesTrip c a p b C) : ∀ k, k ≤ b →
    ModesTrip c a (p ++ modesDown b k) (b - k) fun w => C w + (modesSum c w b - modesSum c w (b - k))
  | 0, _ => by simpa [modesDown] using h
  | k + 1, hk => by
    have h1 := (h.down k (by omega)).step (b' := b - (k + 1)) (Or.inr (by omega))
    rw [modesDown, ← List.append_assoc]
    refine ⟨h1.head, h1.last, h1.chain, fun w => ?_⟩
    have e : b - k = b - (k + 1) + 1 := by omega
    rw [h1.cost, e, modesSum_succ]
    unfold modesEdge
    rw [Sym2.eq_swap (a := c (b - (k + 1) + 1))]
    ring

/-- A walk along positions that passes every node of the cycle is a walk of the block. -/
theorem ModesTrip.tour (H : ModesRing G B m c) {a b : ℕ} {p : List ℕ} {C : (Sym2 V → ℝ) → ℝ} (h : ModesTrip c a p b C)
    (hall : ∀ i < m, ∃ j ∈ p, c j = c i) : ModesTour G B (c a) (c b) (p.map c) := by
  refine ⟨by rw [List.head?_map, h.head]; rfl, by rw [List.getLast?_map, h.last]; rfl, ?_, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · rw [List.isChain_map]
    refine h.chain.imp fun i j hij => ?_
    rw [H.link]
    rcases hij with rfl | rfl
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨j, Or.inr ⟨rfl, rfl⟩⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    exact (H.mem _).2 ⟨i, rfl⟩
  · obtain ⟨i, rfl⟩ := (H.mem v).1 hv
    obtain ⟨j, h1, h2⟩ := hall (i % m) (Nat.mod_lt _ (by have := H.three; omega))
    exact List.mem_map.2 ⟨j, h1, h2.trans (H.mod i).symm⟩

/-- The common beginning: to the link `e` on one arc, then to the link `f` on the other arc.  The walk starts at position `m`. -/
def modesLook (m e f : ℕ) : List ℕ := ([m] ++ modesUp m e) ++ modesDown (m + e) (m + e - (f + 1))

/-- **The plan that leaves out the link `e`** of the first arc; `T` is the position of the exit. -/
def modesFirst (m T e : ℕ) : List ℕ :=
  ((([m] ++ modesUp m e) ++ modesDown (m + e) (m + e - T)) ++ modesDown T (T - (e + 1))) ++ modesUp (e + 1) (T - (e + 1))

/-- The end of a plan that crosses to the exit over the first arc and leaves out the link `f` of the second arc. -/
def modesEnd (m T f : ℕ) : List ℕ := (modesUp (f + 1) (m + T - (f + 1)) ++ modesUp (m + T) (f - T)) ++ modesDown (m + f) (f - T)

/-- **The plan that leaves out the link `f`** of the second arc. -/
def modesSecond (m T f : ℕ) : List ℕ := ([m] ++ modesDown m (m - (f + 1))) ++ modesEnd m T f

/-- **The plan that has looked at both links** and leaves out `f`. -/
def modesBack (m T e f : ℕ) : List ℕ := modesLook m e f ++ modesEnd m T f

/-- The look is the beginning of the first plan too. -/
theorem modes_look_prefix {m T e f : ℕ} (hf : T ≤ f) (hfm : f < m) : modesLook m e f <+: modesFirst m T e := by
  have h1 : m + e - T = (m + e - (f + 1)) + (f + 1 - T) := by omega
  refine ⟨(modesDown (m + e - (m + e - (f + 1))) (f + 1 - T) ++ modesDown T (T - (e + 1))) ++ modesUp (e + 1) (T - (e + 1)), ?_⟩
  unfold modesLook modesFirst
  rw [h1, modes_down_add]
  simp only [List.append_assoc]

variable [DecidableEq V]

omit [DecidableEq V] in
/-- The first plan: a walk of the block, and its price. -/
theorem ModesRing.first (H : ModesRing G B m c) {T e : ℕ} (hT : T < m) (he : e < T) :
    ModesTour G B (c 0) (c T) ((modesFirst m T e).map c) ∧ ∀ w, walkWeight w ((modesFirst m T e).map c) =
      2 * modesSum c w e + (modesSum c w m - modesSum c w T) + 2 * (modesSum c w T - modesSum c w (e + 1)) := by
  have h0 : c m = c 0 := by have := H.per 0; rwa [Nat.zero_add] at this
  have h := ((modesTrip_start c m).up e).down (m + e - T) (by omega)
  rw [show m + e - (m + e - T) = T by omega] at h
  have h1 := (h.down (T - (e + 1)) (by omega)).up (T - (e + 1))
  rw [show T - (T - (e + 1)) = e + 1 by omega, show e + 1 + (T - (e + 1)) = T by omega] at h1
  refine ⟨?_, fun w => ?_⟩
  · rw [← h0]
    refine h1.tour H fun i hi => ?_
    by_cases hie : i ≤ e
    · refine ⟨i + m, ?_, H.per i⟩
      simp only [List.mem_append, List.mem_singleton, modes_mem_up]
      omega
    · refine ⟨i, ?_, rfl⟩
      simp only [List.mem_append, List.mem_singleton, modes_mem_up, modes_mem_down (show m + e - T ≤ m + e by omega),
        modes_mem_down (show T - (e + 1) ≤ T by omega)]
      omega
  · unfold modesFirst
    rw [h1.cost, H.sum_turn]
    ring

omit [DecidableEq V] in
/-- The end of the second plan, after a walk to the link `f`. -/
theorem ModesRing.finish (H : ModesRing G B m c) {T f : ℕ} (hf : T ≤ f) (hfm : f < m) {p : List ℕ} {C : (Sym2 V → ℝ) → ℝ}
    (h : ModesTrip c m p (f + 1) C) :
    ModesTour G B (c 0) (c T) ((p ++ modesEnd m T f).map c) ∧ ∀ w, walkWeight w ((p ++ modesEnd m T f).map c) =
      C w + (modesSum c w m + modesSum c w T - modesSum c w (f + 1)) + 2 * (modesSum c w f - modesSum c w T) := by
  have h0 : c m = c 0 := by have := H.per 0; rwa [Nat.zero_add] at this
  have h1 := h.up (m + T - (f + 1))
  rw [show f + 1 + (m + T - (f + 1)) = m + T by omega] at h1
  have h2 := h1.up (f - T)
  rw [show m + T + (f - T) = m + f by omega] at h2
  have h3 := h2.down (f - T) (by omega)
  rw [show m + f - (f - T) = T + m by omega] at h3
  have he : p ++ modesEnd m T f = ((p ++ modesUp (f + 1) (m + T - (f + 1))) ++ modesUp (m + T) (f - T)) ++ modesDown (m + f) (f - T) := by
    unfold modesEnd
    simp only [List.append_assoc]
  rw [he]
  refine ⟨?_, fun w => ?_⟩
  · rw [← h0, ← H.per T]
    refine h3.tour H fun i hi => ?_
    have hl : f + 1 ∈ p := List.mem_of_getLast? h.last
    by_cases hif : i ≤ f
    · refine ⟨i + m, ?_, H.per i⟩
      by_cases h4 : i + m = f + 1
      · rw [h4]; simp [hl]
      simp only [List.mem_append, modes_mem_up]
      omega
    · refine ⟨i, ?_, rfl⟩
      by_cases h4 : i = f + 1
      · rw [h4]; simp [hl]
      simp only [List.mem_append, modes_mem_up]
      omega
  · rw [h3.cost, H.sum_turn, H.sum_turn, Nat.add_comm T m, H.sum_turn]
    ring

omit [DecidableEq V] in
/-- The second plan: a walk of the block, and its price. -/
theorem ModesRing.second (H : ModesRing G B m c) {T f : ℕ} (hf : T ≤ f) (hfm : f < m) :
    ModesTour G B (c 0) (c T) ((modesSecond m T f).map c) ∧ ∀ w, walkWeight w ((modesSecond m T f).map c) =
      2 * (modesSum c w m - modesSum c w (f + 1)) + modesSum c w T + 2 * (modesSum c w f - modesSum c w T) := by
  have h := (modesTrip_start c m).down (m - (f + 1)) (by omega)
  rw [show m - (m - (f + 1)) = f + 1 by omega] at h
  obtain ⟨h1, h2⟩ := H.finish hf hfm h
  refine ⟨h1, fun w => ?_⟩
  unfold modesSecond
  rw [h2]
  ring

omit [DecidableEq V] in
/-- The plan that has looked at both links: a walk of the block, and its price. -/
theorem ModesRing.back (H : ModesRing G B m c) {T e f : ℕ} (hf : T ≤ f) (hfm : f < m) :
    ModesTour G B (c 0) (c T) ((modesBack m T e f).map c) ∧ ∀ w, walkWeight w ((modesBack m T e f).map c) =
      2 * modesSum c w e + 2 * (modesSum c w m - modesSum c w (f + 1)) + modesSum c w T + 2 * (modesSum c w f - modesSum c w T) := by
  have h := ((modesTrip_start c m).up e).down (m + e - (f + 1)) (by omega)
  rw [show m + e - (m + e - (f + 1)) = f + 1 by omega] at h
  obtain ⟨h1, h2⟩ := H.finish hf hfm h
  refine ⟨h1, fun w => ?_⟩
  unfold modesBack modesLook
  rw [h2, H.sum_turn]
  ring

omit [DecidableEq V] in
/-- Once round the cycle. -/
theorem ModesRing.round (H : ModesRing G B m c) :
    ModesTour G B (c 0) (c 0) (([m] ++ modesUp m m).map c) ∧ ∀ w, walkWeight w (([m] ++ modesUp m m).map c) = modesSum c w m := by
  have h0 : c m = c 0 := by have := H.per 0; rwa [Nat.zero_add] at this
  have h := (modesTrip_start c m).up m
  refine ⟨?_, fun w => ?_⟩
  · have := h.tour H fun i hi => ⟨i + m, by simp only [List.mem_append, List.mem_singleton, modes_mem_up]; omega, H.per i⟩
    rwa [H.per, h0] at this
  · rw [h.cost, H.sum_turn]
    ring

omit [DecidableEq V] in
/-- A round trip that leaves out the link `e`. -/
theorem ModesRing.skip (H : ModesRing G B m c) {e : ℕ} (he : e < m) :
    ModesTour G B (c 0) (c 0) (((([m] ++ modesUp m e) ++ modesDown (m + e) (m - 1)) ++ modesUp (e + 1) (m - (e + 1))).map c) ∧
      ∀ w, walkWeight w (((([m] ++ modesUp m e) ++ modesDown (m + e) (m - 1)) ++ modesUp (e + 1) (m - (e + 1))).map c) =
        2 * (modesSum c w m - w (modesEdge c e)) := by
  have h0 : c m = c 0 := by have := H.per 0; rwa [Nat.zero_add] at this
  have h := ((modesTrip_start c m).up e).down (m - 1) (by omega)
  rw [show m + e - (m - 1) = e + 1 by omega] at h
  have h1 := h.up (m - (e + 1))
  rw [show e + 1 + (m - (e + 1)) = m by omega] at h1
  refine ⟨?_, fun w => ?_⟩
  · have := h1.tour H fun i hi => ?_
    · rwa [h0] at this
    by_cases hie : i ≤ e
    · refine ⟨i + m, ?_, H.per i⟩
      simp only [List.mem_append, List.mem_singleton, modes_mem_up]
      omega
    · refine ⟨i, ?_, rfl⟩
      simp only [List.mem_append, List.mem_singleton, modes_mem_up, modes_mem_down (show m - 1 ≤ m + e by omega)]
      omega
  · rw [h1.cost, H.sum_turn, modesSum_succ]
    ring

end Trip

/-! ## The plans for one block -/

section Arcs

variable {S S' : Finset ℕ} {ℓ d : ℕ → ℝ} {t : ℝ} {e f : ℕ}

/-- The weight of an arc without its dearest announced link `e`, and without one more link. -/
theorem modes_rest (he : e ∈ S) (h0 : ∀ k ∈ S, 0 ≤ ℓ k) (hd : ∀ k ∈ S, ℓ k ≤ d k ∧ d k ≤ (1 + 5 * t) * ℓ k) :
    0 ≤ ∑ k ∈ S, ℓ k - ℓ e ∧ ∑ k ∈ S, ℓ k - ℓ e ≤ ∑ k ∈ S, d k - d e ∧ ∑ k ∈ S, d k - d e ≤ (1 + 5 * t) * (∑ k ∈ S, ℓ k - ℓ e) ∧
      ∀ k ∈ S, k ≠ e → ℓ k ≤ ∑ k ∈ S, ℓ k - ℓ e ∧ (∑ k ∈ S, ℓ k - ℓ e) - ℓ k ≤ (∑ k ∈ S, d k - d e) - d k := by
  have h0' : ∀ k ∈ S.erase e, 0 ≤ ℓ k := fun k hk => h0 k (Finset.mem_of_mem_erase hk)
  have hd' : ∀ k ∈ S.erase e, ℓ k ≤ d k ∧ d k ≤ (1 + 5 * t) * ℓ k := fun k hk => hd k (Finset.mem_of_mem_erase hk)
  rw [← Finset.add_sum_erase S ℓ he, ← Finset.add_sum_erase S d he, add_sub_cancel_left, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg h0', Finset.sum_le_sum fun k hk => (hd' k hk).1, ?_, fun k hk hke => ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => (hd' k hk).2
  · have hk' := Finset.mem_erase.2 ⟨hke, hk⟩
    refine ⟨Finset.single_le_sum h0' hk', ?_⟩
    rw [← Finset.add_sum_erase _ ℓ hk', ← Finset.add_sum_erase _ d hk', add_sub_cancel_left, add_sub_cancel_left]
    exact Finset.sum_le_sum fun j hj => (hd' j (Finset.mem_of_mem_erase hj)).1

/-- **Condition inside the arc `S`** for the plan that leaves out `e`. -/
def ModesIn (t : ℝ) (ℓ : ℕ → ℝ) (S S' : Finset ℕ) (e : ℕ) : Prop :=
  ∀ k ∈ S, k ≠ e → 2 * (1 + 5 * t) * ℓ k ≤ 2 * (1 + 4 * t) * ℓ e + 4 * t * (2 * ((∑ k ∈ S, ℓ k - ℓ e) - ℓ k) + ∑ k ∈ S', ℓ k)

/-- **Condition against the other arc `S'`** with dearest link `f`. -/
def ModesOver (t : ℝ) (ℓ : ℕ → ℝ) (S S' : Finset ℕ) (e f : ℕ) : Prop :=
  (1 - 4 * t) * (1 + 5 * t) * (∑ k ∈ S, ℓ k - ℓ e) + (1 + 5 * t) * ℓ f ≤ (1 + 4 * t) * ℓ e + (1 + 8 * t) * (∑ k ∈ S', ℓ k - ℓ f)

/-- A plan with price `C` is good against every offline walk. -/
def ModesGood (t : ℝ) (d : ℕ → ℝ) (S S' : Finset ℕ) (C : ℝ) : Prop :=
  (∀ k ∈ S, C ≤ (1 + 4 * t) * (2 * (∑ k ∈ S, d k - d k) + ∑ k ∈ S', d k)) ∧
    ∀ k ∈ S', C ≤ (1 + 4 * t) * (2 * (∑ k ∈ S', d k - d k) + ∑ k ∈ S, d k)

/-- **The first plan is good** under the two conditions. -/
theorem modes_first_good (ht : 2 / 15 ≤ t) (ht4 : t ≤ 1 / 4) (he : e ∈ S) (hf : f ∈ S') (h0 : ∀ k ∈ S, 0 ≤ ℓ k) (h0' : ∀ k ∈ S', 0 ≤ ℓ k)
    (hd : ∀ k ∈ S, ℓ k ≤ d k ∧ d k ≤ (1 + 5 * t) * ℓ k) (hd' : ∀ k ∈ S', ℓ k ≤ d k ∧ d k ≤ (1 + 5 * t) * ℓ k)
    (hmf : ∀ k ∈ S', ℓ k ≤ ℓ f) (h1 : ModesIn t ℓ S S' e) (h2 : ModesOver t ℓ S S' e f) :
    ModesGood t d S S' (2 * (∑ k ∈ S, d k - d e) + ∑ k ∈ S', d k) := by
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨a1, a2, a3, a4⟩ := modes_rest he h0 hd
  obtain ⟨b1, b2, b3, b4⟩ := modes_rest hf h0' hd'
  unfold ModesIn at h1
  unfold ModesOver at h2
  have e1 := hd e he
  have f1 := hd' f hf
  have e0 := h0 e he
  have f0 := h0' f hf
  constructor
  · intro k hk
    by_cases hke : k = e
    · subst hke
      nlinarith [mul_nonneg ht0 (a1.trans a2), mul_nonneg ht0 (b1.trans b2), mul_nonneg ht0 (f0.trans f1.1)]
    · obtain ⟨c1, c2⟩ := a4 k hk hke
      have := modes_same (Y₀ := ∑ k ∈ S', ℓ k - ℓ f) (f₀ := ℓ f) (Y := ∑ k ∈ S', d k - d f) (f := d f) ht0
        (by have := h1 k hk hke; linarith) (hd k hk).2 e1.1 c2 b2 f1.1
      nlinarith
  · intro k hk
    by_cases hkf : k = f
    · subst hkf
      have := modes_cross ht0 ht4 h2 f1.2 e1.1 a3 b2
      nlinarith
    · obtain ⟨c1, c2⟩ := b4 k hk hkf
      have h3 := modes_cross (f := d k) (Y := (∑ k ∈ S', d k - d f) - d k + d f) ht0 ht4 h2
        ((hd' k hk).2.trans (mul_le_mul_of_nonneg_left (hmf k hk) (by linarith))) e1.1 a3 (by have := hmf k hk; linarith)
      nlinarith

/-- **The plan that looks at both links is good** if both conditions against the other arc fail. -/
theorem modes_look_good (ht : 2 / 15 ≤ t) (ht4 : t ≤ 1 / 4) (he : e ∈ S) (hf : f ∈ S') (h0 : ∀ k ∈ S, 0 ≤ ℓ k) (h0' : ∀ k ∈ S', 0 ≤ ℓ k)
    (hd : ∀ k ∈ S, ℓ k ≤ d k ∧ d k ≤ (1 + 5 * t) * ℓ k) (hd' : ∀ k ∈ S', ℓ k ≤ d k ∧ d k ≤ (1 + 5 * t) * ℓ k)
    (h1 : ModesIn t ℓ S S' e) (h2 : ¬ ModesOver t ℓ S S' e f) (h3 : ¬ ModesOver t ℓ S' S f e) :
    (d f ≤ d e → ModesGood t d S S' (2 * (∑ k ∈ S, d k - d e) + ∑ k ∈ S', d k)) ∧
      (d e ≤ d f → ∀ x ≤ ∑ k ∈ S, d k - d e, ModesGood t d S S' (2 * x + (2 * (∑ k ∈ S', d k - d f) + ∑ k ∈ S, d k))) := by
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨a1, a2, a3, a4⟩ := modes_rest he h0 hd
  obtain ⟨b1, b2, b3, b4⟩ := modes_rest hf h0' hd'
  unfold ModesOver at h2 h3
  push Not at h2 h3
  have e1 := hd e he
  have f1 := hd' f hf
  have e0 := h0 e he
  have f0 := h0' f hf
  obtain ⟨s1, -⟩ := modes_small ht ht4 e0 a1 b1 h2.le h3.le
  obtain ⟨s2, -⟩ := modes_small ht ht4 f0 b1 a1 h3.le h2.le
  have hX0 := a1.trans a2
  have hY0 := b1.trans b2
  have hX : ∑ k ∈ S, d k - d e ≤ 9 / 25 * d e := by linarith
  have hY : ∑ k ∈ S', d k - d f ≤ 9 / 25 * d f := by linarith
  have hg : ∀ k ∈ S, k ≠ e → d k ≤ 9 / 25 * d e ∧ 0 ≤ (∑ k ∈ S, d k - d e) - d k := fun k hk hke => by
    obtain ⟨c1, c2⟩ := a4 k hk hke
    have := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ 1 + 5 * t)
    exact ⟨by linarith [(hd k hk).2], by linarith⟩
  have hh : ∀ k ∈ S', k ≠ f → d k ≤ 9 / 25 * d f ∧ 0 ≤ (∑ k ∈ S', d k - d f) - d k := fun k hk hkf => by
    obtain ⟨c1, c2⟩ := b4 k hk hkf
    have := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ 1 + 5 * t)
    exact ⟨by linarith [(hd' k hk).2], by linarith⟩
  refine ⟨fun hfe => ⟨fun k hk => ?_, fun k hk => ?_⟩, fun hef x hx => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
  · by_cases hke : k = e
    · subst hke
      nlinarith [mul_nonneg ht0 hX0, mul_nonneg ht0 hY0, mul_nonneg ht0 (f0.trans f1.1)]
    · obtain ⟨c1, c2⟩ := a4 k hk hke
      have := modes_same (Y₀ := ∑ k ∈ S', ℓ k - ℓ f) (f₀ := ℓ f) (Y := ∑ k ∈ S', d k - d f) (f := d f) ht0
        (by have := h1 k hk hke; linarith) (hd k hk).2 e1.1 c2 b2 f1.1
      nlinarith
  · by_cases hkf : k = f
    · subst hkf
      have := modes_look_f ht hX0 hY0 hX hfe
      nlinarith
    · obtain ⟨c1, c2⟩ := hh k hk hkf
      have := modes_look_h ht hX0 c2 (f0.trans f1.1) hX c1
      nlinarith
  · by_cases hke : k = e
    · subst hke
      have := modes_back_e ht hX0 hY0 hx hY hef
      nlinarith
    · obtain ⟨c1, c2⟩ := hg k hk hke
      have := modes_back_g (x := x) ht c2 hY0 (by linarith) c1 (e0.trans e1.1) hY hef
      nlinarith
  · by_cases hkf : k = f
    · subst hkf
      have := modes_back_f ht hX0 hY0 hx hX
      nlinarith
    · obtain ⟨c1, c2⟩ := hh k hk hkf
      have := modes_back_h ht hX0 c2 hx hX c1 hef
      nlinarith

/-- **One of the three plans is good.**  If the condition inside an arc fails, that arc has two dear links and the other arc is short. -/
theorem modes_cases (ht : 2 / 15 ≤ t) (he : e ∈ S) (hf : f ∈ S') (h0 : ∀ k ∈ S, 0 ≤ ℓ k) (h0' : ∀ k ∈ S', 0 ≤ ℓ k)
    (hme : ∀ k ∈ S, ℓ k ≤ ℓ e) (hmf : ∀ k ∈ S', ℓ k ≤ ℓ f) (h1 : ¬ ModesIn t ℓ S S' e) : ModesIn t ℓ S' S f ∧ ModesOver t ℓ S' S f e := by
  unfold ModesIn at h1
  push Not at h1
  obtain ⟨g, hg, hge, h1⟩ := h1
  have same : ∀ {R : Finset ℕ}, (∀ k ∈ R, 0 ≤ ℓ k) → ∀ k ∈ R, ℓ k ≤ ℓ k ∧ ℓ k ≤ (1 + 5 * t) * ℓ k := fun h k hk =>
    ⟨le_rfl, by nlinarith [h k hk]⟩
  obtain ⟨a1, -, -, a4⟩ := modes_rest he h0 (same h0)
  obtain ⟨b1, -, -, b4⟩ := modes_rest hf h0' (same h0')
  have h2 : 2 * (1 + 4 * t) * ℓ e + 4 * t * (2 * ((∑ k ∈ S, ℓ k - ℓ e) - ℓ g) + (∑ k ∈ S', ℓ k - ℓ f) + ℓ f) < 2 * (1 + 5 * t) * ℓ g := by
    linarith
  refine ⟨fun k hk hkf => ?_, ?_⟩
  · have := modes_fail_same ht (hme g hg) (a4 g hg hge).1 (hmf k hk) (b4 k hk hkf).1 (h0' k hk) h2
    linarith
  · exact modes_fail_cross ht (hme g hg) (a4 g hg hge).1 (h0' f hf) b1 h2

end Arcs

section Block

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {m : ℕ} {c : ℕ → V} {t : ℝ} {lo : Sym2 V → ℝ}

/-- The weights lie in the announced intervals of the block, with factor `1 + 5 t`. -/
def ModesOk (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (t : ℝ) (w : Sym2 V → ℝ) : Prop :=
  ∀ a b, BranchLink G B a b → lo s(a, b) ≤ w s(a, b) ∧ w s(a, b) ≤ (1 + 5 * t) * lo s(a, b)

/-- **A plan for a cycle, entry and exit different.** -/
theorem ModesRing.open_plan (H : ModesRing G B m c) (ht : 2 / 15 ≤ t) (ht4 : t ≤ 1 / 4) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b))
    {T : ℕ} (hT : 0 < T) (hTm : T < m) : ∃ W, ModesPlan G (ModesOk G B lo t) B (c 0) (c T) (1 + 4 * t) W := by
  have hL : ∀ k, BranchLink G B (c k) (c (k + 1)) := fun k => (H.link _ _).2 ⟨k, Or.inl ⟨rfl, rfl⟩⟩
  have h0 : ∀ k, 0 ≤ lo (modesEdge c k) := fun k => (hlo _ _ (hL k)).le
  have hd : ∀ w, ModesOk G B lo t w → ∀ k, lo (modesEdge c k) ≤ w (modesEdge c k) ∧ w (modesEdge c k) ≤ (1 + 5 * t) * lo (modesEdge c k) :=
    fun w hw k => hw _ _ (hL k)
  obtain ⟨e, he, hme⟩ := Finset.exists_max_image (Finset.range T) (fun k => lo (modesEdge c k)) ⟨0, Finset.mem_range.2 hT⟩
  obtain ⟨f, hf, hmf⟩ := Finset.exists_max_image (Finset.Ico T m) (fun k => lo (modesEdge c k)) ⟨T, Finset.mem_Ico.2 ⟨le_rfl, hTm⟩⟩
  have heT := Finset.mem_range.1 he
  obtain ⟨hTf, hfm⟩ := Finset.mem_Ico.1 hf
  -- a good price gives the ratio
  have fin : ∀ w, ModesOk G B lo t w → ∀ C, ModesGood t (fun k => w (modesEdge c k)) (Finset.range T) (Finset.Ico T m) C →
      ∀ P, ModesTour G B (c 0) (c T) P → C ≤ (1 + 4 * t) * walkWeight w P := by
    intro w hw C hC P hP
    rcases H.open_lower hT hTm hP (w := w) (fun k _ => (h0 k).trans (hd w hw k).1) with ⟨k, hk, h⟩ | ⟨k, hk, h⟩
    · exact (hC.1 k hk).trans (mul_le_mul_of_nonneg_left h (by linarith))
    · exact (hC.2 k hk).trans (mul_le_mul_of_nonneg_left h (by linarith))
  have sQ : ∀ w : Sym2 V → ℝ, ∑ k ∈ Finset.Ico T m, w (modesEdge c k) = modesSum c w m - modesSum c w T := fun w => by
    have := modes_split (fun k => w (modesEdge c k)) hTm.le
    unfold modesSum
    linarith
  have sP : ∀ w : Sym2 V → ℝ, ∑ k ∈ Finset.range T, w (modesEdge c k) = modesSum c w T := fun _ => rfl
  have p1 : ∀ w : Sym2 V → ℝ, walkWeight w ((modesFirst m T e).map c) =
      2 * (∑ k ∈ Finset.range T, w (modesEdge c k) - w (modesEdge c e)) + ∑ k ∈ Finset.Ico T m, w (modesEdge c k) := fun w => by
    rw [(H.first hTm heT).2, sQ, sP, modesSum_succ]; ring
  have p2 : ∀ w : Sym2 V → ℝ, walkWeight w ((modesSecond m T f).map c) =
      2 * (∑ k ∈ Finset.Ico T m, w (modesEdge c k) - w (modesEdge c f)) + ∑ k ∈ Finset.range T, w (modesEdge c k) := fun w => by
    rw [(H.second hTf hfm).2, sQ, sP, modesSum_succ]; ring
  have p3 : ∀ w : Sym2 V → ℝ, walkWeight w ((modesBack m T e f).map c) = 2 * modesSum c w e +
      (2 * (∑ k ∈ Finset.Ico T m, w (modesEdge c k) - w (modesEdge c f)) + ∑ k ∈ Finset.range T, w (modesEdge c k)) := fun w => by
    rw [(H.back hTf hfm).2, sQ, sP, modesSum_succ]; ring
  have swap : ∀ {d C}, ModesGood t d (Finset.Ico T m) (Finset.range T) C → ModesGood t d (Finset.range T) (Finset.Ico T m) C :=
    fun h => ⟨h.2, h.1⟩
  have second : ModesIn t (fun k => lo (modesEdge c k)) (Finset.Ico T m) (Finset.range T) f →
      ModesOver t (fun k => lo (modesEdge c k)) (Finset.Ico T m) (Finset.range T) f e →
      ∃ W, ModesPlan G (ModesOk G B lo t) B (c 0) (c T) (1 + 4 * t) W := fun h1 h2 =>
    ⟨fun _ => (modesSecond m T f).map c, modes_online_const _, fun _ => (H.second hTf hfm).1, fun w hw P hP => by
      rw [p2]
      exact fin w hw _ (swap (modes_first_good ht ht4 hf he (fun k _ => h0 k) (fun k _ => h0 k) (fun k _ => hd w hw k) (fun k _ => hd w hw k)
        hme h1 h2)) P hP⟩
  have first : ModesIn t (fun k => lo (modesEdge c k)) (Finset.range T) (Finset.Ico T m) e →
      ModesOver t (fun k => lo (modesEdge c k)) (Finset.range T) (Finset.Ico T m) e f →
      ∃ W, ModesPlan G (ModesOk G B lo t) B (c 0) (c T) (1 + 4 * t) W := fun h1 h2 =>
    ⟨fun _ => (modesFirst m T e).map c, modes_online_const _, fun _ => (H.first hTm heT).1, fun w hw P hP => by
      rw [p1]
      exact fin w hw _ (modes_first_good ht ht4 he hf (fun k _ => h0 k) (fun k _ => h0 k) (fun k _ => hd w hw k) (fun k _ => hd w hw k)
        hmf h1 h2) P hP⟩
  by_cases h1 : ModesIn t (fun k => lo (modesEdge c k)) (Finset.range T) (Finset.Ico T m) e
  swap
  · obtain ⟨h2, h3⟩ := modes_cases ht he hf (fun k _ => h0 k) (fun k _ => h0 k) hme hmf h1
    exact second h2 h3
  by_cases h2 : ModesIn t (fun k => lo (modesEdge c k)) (Finset.Ico T m) (Finset.range T) f
  swap
  · obtain ⟨h3, h4⟩ := modes_cases ht hf he (fun k _ => h0 k) (fun k _ => h0 k) hmf hme h2
    exact first h3 h4
  by_cases h3 : ModesOver t (fun k => lo (modesEdge c k)) (Finset.range T) (Finset.Ico T m) e f
  · exact first h1 h3
  by_cases h4 : ModesOver t (fun k => lo (modesEdge c k)) (Finset.Ico T m) (Finset.range T) f e
  · exact second h2 h4
  classical
  refine ⟨fun w => if w (modesEdge c f) ≤ w (modesEdge c e) then (modesFirst m T e).map c else (modesBack m T e f).map c,
    modes_online_ite (p := (modesLook m e f).map c) _ ((modes_look_prefix hTf hfm).map c)
      ((List.prefix_append _ _).map c) (fun w w' h hle => ?_), fun w => ?_, fun w hw P hP => ?_⟩
  · have q1 : w (modesEdge c e) = w' (modesEdge c e) := h _ ⟨c e, List.mem_map.2 ⟨e + m, by
      simp only [modesLook, List.mem_append, List.mem_singleton, modes_mem_up]; omega, H.per e⟩, by simp [modesEdge]⟩
    have q2 : w (modesEdge c f) = w' (modesEdge c f) := h _ ⟨c (f + 1), List.mem_map.2 ⟨f + 1, by
      simp only [modesLook, List.mem_append, List.mem_singleton, modes_mem_up, modes_mem_down (show m + e - (f + 1) ≤ m + e by omega)]
      omega, rfl⟩, by simp [modesEdge]⟩
    rwa [← q1, ← q2]
  · split_ifs
    · exact (H.first hTm heT).1
    · exact (H.back hTf hfm).1
  · obtain ⟨g1, g2⟩ := modes_look_good (d := fun k => w (modesEdge c k)) ht ht4 he hf (fun k _ => h0 k) (fun k _ => h0 k)
      (fun k _ => hd w hw k) (fun k _ => hd w hw k) h1 h3 h4
    split_ifs with hle
    · rw [p1]; exact fin w hw _ (g1 hle) P hP
    · rw [p3]
      refine fin w hw _ (g2 (not_le.1 hle).le _ ?_) P hP
      have h5 : modesSum c w (e + 1) ≤ modesSum c w T := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono heT)
        fun k _ _ => (h0 k).trans (hd w hw k).1
      rw [modesSum_succ] at h5
      show modesSum c w e ≤ modesSum c w T - w (modesEdge c e)
      linarith

/-- **A plan for a cycle, entry and exit equal**: once round, or twice over all links but the dearest announced one. -/
theorem ModesRing.closed_plan (H : ModesRing G B m c) (ht : 0 ≤ t) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ModesOk G B lo t) B (c 0) (c 0) (1 + 4 * t) W := by
  have h3 := H.three
  have hL : ∀ k, BranchLink G B (c k) (c (k + 1)) := fun k => (H.link _ _).2 ⟨k, Or.inl ⟨rfl, rfl⟩⟩
  have h0 : ∀ k, 0 ≤ lo (modesEdge c k) := fun k => (hlo _ _ (hL k)).le
  have hd : ∀ w, ModesOk G B lo t w → ∀ k, lo (modesEdge c k) ≤ w (modesEdge c k) ∧ w (modesEdge c k) ≤ (1 + 5 * t) * lo (modesEdge c k) :=
    fun w hw k => hw _ _ (hL k)
  obtain ⟨e, he, hme⟩ := Finset.exists_max_image (Finset.range m) (fun k => lo (modesEdge c k)) ⟨0, Finset.mem_range.2 (by omega)⟩
  have hem := Finset.mem_range.1 he
  have fin : ∀ w, ModesOk G B lo t w → ∀ C, C ≤ (1 + 4 * t) * modesSum c w m →
      (∀ k ∈ Finset.range m, C ≤ (1 + 4 * t) * (2 * (modesSum c w m - w (modesEdge c k)))) →
      ∀ P, ModesTour G B (c 0) (c 0) P → C ≤ (1 + 4 * t) * walkWeight w P := by
    intro w hw C h1 h2 P hP
    rcases H.closed_lower hP (w := w) (fun k _ => (h0 k).trans (hd w hw k).1) with h | ⟨k, hk, h⟩
    · exact h1.trans (mul_le_mul_of_nonneg_left h (by linarith))
    · exact (h2 k hk).trans (mul_le_mul_of_nonneg_left h (by linarith))
  by_cases hc : (1 + 5 * t) * lo (modesEdge c e) ≤ (1 + 8 * t) * (modesSum c lo m - lo (modesEdge c e))
  · refine ⟨fun _ => ([m] ++ modesUp m m).map c, modes_online_const _, fun _ => H.round.1, fun w hw P hP => ?_⟩
    rw [H.round.2]
    obtain ⟨a1, a2, a3, a4⟩ := modes_rest (d := fun k => w (modesEdge c k)) he (fun k _ => h0 k) (fun k _ => hd w hw k)
    have a5 := hd w hw e
    have a6 := h0 e
    have hs : 0 ≤ modesSum c w m := by unfold modesSum; linarith
    refine fin w hw _ (by nlinarith) (fun k hk => ?_) P hP
    have h5 : modesSum c lo m - lo (modesEdge c k) ≤ modesSum c w m - w (modesEdge c k) := by
      by_cases hke : k = e
      · rw [hke]; exact a2
      · obtain ⟨-, a7⟩ := a4 k hk hke
        unfold modesSum
        linarith
    have := modes_round (X := modesSum c w m - w (modesEdge c k)) ht hc (hme k hk) (hd w hw k).2 (by linarith)
    linarith
  · push Not at hc
    refine ⟨fun _ => ((([m] ++ modesUp m e) ++ modesDown (m + e) (m - 1)) ++ modesUp (e + 1) (m - (e + 1))).map c, modes_online_const _,
      fun _ => (H.skip hem).1, fun w hw P hP => ?_⟩
    rw [(H.skip hem).2]
    obtain ⟨a1, a2, a3, a4⟩ := modes_rest (d := fun k => w (modesEdge c k)) he (fun k _ => h0 k) (fun k _ => hd w hw k)
    have a5 := hd w hw e
    refine fin w hw _ ?_ (fun k hk => ?_) P hP
    · have := modes_skip_round ht hc.le a5.1 a3 a1 (a1.trans a2)
      rwa [sub_add_cancel] at this
    · by_cases hke : k = e
      · rw [hke]
        have := mul_nonneg ht (a1.trans a2)
        unfold modesSum
        linarith
      · obtain ⟨a7, a8⟩ := a4 k hk hke
        have := modes_skip_other (X := modesSum c w m - w (modesEdge c e) - w (modesEdge c k)) ht hc.le a5.1 (hd w hw k).2 a7 (h0 k)
          (by unfold modesSum; linarith)
        linarith

/-- **The blocks of a cactus graph**: a cycle, or at most two nodes, linked if there are two. -/
def ModesKind (G : SimpleGraph V) (B : Finset V) : Prop :=
  (∃ m c, ModesRing G B m c) ∨ (B.card ≤ 2 ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b)

/-- **Every block of a cactus graph has a plan** with ratio `1 + 4 t`, for every entry and every exit. -/
theorem modes_block (hk : ModesKind G B) {g e : V} (hg : g ∈ B) (he : e ∈ B) (ht : 2 / 15 ≤ t) (ht4 : t ≤ 1 / 4)
    (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) : ∃ W, ModesPlan G (ModesOk G B lo t) B g e (1 + 4 * t) W := by
  have ht0 : 0 ≤ t := by linarith
  rcases hk with ⟨m, c, H⟩ | ⟨h2, hadj⟩
  · obtain ⟨r, rfl⟩ := (H.mem g).1 hg
    have H' := H.rotate r
    have hm : 0 < m := by have := H.three; omega
    obtain ⟨i, hi⟩ := (H'.mem e).1 he
    have hi' := (H'.mod i).symm.trans hi
    rw [show c r = (fun i => c (i + r)) 0 by simp, ← hi']
    rcases Nat.eq_zero_or_pos (i % m) with h | h
    · rw [h]; exact H'.closed_plan ht0 hlo
    · exact H'.open_plan ht ht4 hlo h (Nat.mod_lt _ hm)
  -- walks in a small block are as long as they must be
  have pos : ∀ w, ModesOk G B lo t w → ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b) := fun w hw a b h => (hlo a b h).le.trans (hw a b h).1
  have two : ∀ x ∈ B, x ≠ g → ∀ v, v ∈ B → v = g ∨ v = x := by
    intro x hx hxg v hv
    by_contra hc
    push Not at hc
    have h3 : ({g, x, v} : Finset V) ⊆ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card h3
    rw [Finset.card_eq_three.2 ⟨g, x, v, hxg.symm, hc.1.symm, hc.2.symm, rfl⟩] at this
    omega
  by_cases hs : ∃ x ∈ B, x ≠ g
  · obtain ⟨x, hx, hxg⟩ := hs
    have hB := two x hx hxg
    have l1 : BranchLink G B g x := ⟨hadj g hg x hx hxg.symm, hg, hx⟩
    -- the first step of an offline walk goes to `x`
    have start : ∀ {y P}, ModesTour G B g y P → ∃ l, P = g :: x :: l := by
      intro y P hP
      obtain ⟨h1, -, h3, h4⟩ := hP
      cases P with
      | nil => simp at h1
      | cons a P =>
        obtain rfl : a = g := by simpa using h1
        cases P with
        | nil => exact absurd (List.mem_singleton.1 ((h4 x).2 hx)) hxg
        | cons b l =>
          have h5 := (List.isChain_cons_cons.1 h3).1
          obtain rfl := (hB b h5.2.2).resolve_left h5.1.ne'
          exact ⟨l, rfl⟩
    rcases hB e he with rfl | rfl
    · refine ⟨fun _ => [e, x, e], modes_online_const _, fun _ => ⟨rfl, rfl, ?_, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩, fun w hw P hP => ?_⟩
      · exact List.isChain_cons_cons.2 ⟨l1, List.isChain_cons_cons.2 ⟨l1.symm, List.isChain_singleton _⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      · rcases hB v hv with rfl | rfl <;> simp
      · obtain ⟨l, rfl⟩ := start hP
        have h1 := (List.isChain_cons_cons.1 hP.chain).2
        cases l with
        | nil => exact absurd (by simpa using hP.last) hxg
        | cons y l =>
          have h5 := (List.isChain_cons_cons.1 h1).1
          have hy : y = e := (hB y h5.2.2).resolve_right h5.1.ne'
          subst hy
          have h6 := walkWeight_nonneg (pos w hw) _ (List.isChain_cons_cons.1 h1).2
          have h7 := pos w hw _ _ l1
          have h8 : s(x, y) = s(y, x) := Sym2.eq_swap
          simp only [walkWeight, h8] at h6 ⊢
          nlinarith
    · refine ⟨fun _ => [g, e], modes_online_const _, fun _ => ⟨rfl, rfl, ?_, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩, fun w hw P hP => ?_⟩
      · exact List.isChain_cons_cons.2 ⟨l1, List.isChain_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> assumption
      · rcases hB v hv with rfl | rfl <;> simp
      · obtain ⟨l, rfl⟩ := start hP
        have h6 := walkWeight_nonneg (pos w hw) _ (List.isChain_cons_cons.1 hP.chain).2
        have h7 := pos w hw _ _ l1
        simp only [walkWeight] at h6 ⊢
        nlinarith
  · push Not at hs
    obtain rfl := hs e he
    refine ⟨fun _ => [e], modes_online_const _, fun _ => ⟨rfl, rfl, List.isChain_singleton _, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩,
      fun w hw P hP => ?_⟩
    · rw [List.mem_singleton.1 hv]; exact he
    · rw [hs v hv]; simp
    · have := walkWeight_nonneg (pos w hw) P hP.chain
      simp only [walkWeight]
      positivity

end Block

/-! ## Plans on a tree of blocks -/

section Lists

variable {V : Type}

/-- A chain with a marked node. -/
theorem modes_chain_mid {R : V → V → Prop} (A X : List V) (g : V) :
    (A ++ g :: X).IsChain R ↔ (A ++ [g]).IsChain R ∧ (g :: X).IsChain R := by
  induction A with
  | nil => simp
  | cons a A ih => cases A with
    | nil => simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    | cons b A => simp only [List.cons_append, List.isChain_cons_cons] at ih ⊢; rw [ih]; tauto

/-- A chain with a second part that starts at the end of the first one. -/
theorem modes_chain_app {R : V → V → Prop} {b : V} (B : List V) : ∀ (T : List V) (a : V), (a :: T).getLast? = some b →
    ((a :: (T ++ B)).IsChain R ↔ (a :: T).IsChain R ∧ (b :: B).IsChain R)
  | [], a, h => by obtain rfl : a = b := by simpa using h
                   simp
  | c :: T, a, h => by
    rw [List.getLast?_cons_cons] at h
    rw [List.cons_append, List.isChain_cons_cons, modes_chain_app B T c h, List.isChain_cons_cons]
    tauto

/-- The last node of such a walk. -/
theorem modes_last_app {b : V} (B : List V) : ∀ (T : List V) (a : V), (a :: T).getLast? = some b →
    (a :: (T ++ B)).getLast? = (b :: B).getLast?
  | [], a, h => by obtain rfl : a = b := by simpa using h
                   simp
  | c :: T, a, h => by
    rw [List.getLast?_cons_cons] at h
    rw [List.cons_append, List.getLast?_cons_cons, modes_last_app B T c h]

/-- The last node of a walk with a marked node. -/
theorem modes_last_mid (A X : List V) (g : V) : (A ++ g :: X).getLast? = (g :: X).getLast? :=
  List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)

/-- The first node of a walk with a marked node. -/
theorem modes_head_mid (A X Y : List V) (g : V) : (A ++ g :: X).head? = (A ++ g :: Y).head? := by
  cases A <;> simp

end Lists

section Compose

variable {K : Known} {C : BranchLayout K.n} {t : Fin K.n} {L : Fin K.n → (Sym2 (Fin K.n) → ℝ) → List (Fin K.n)}

/-- **A plan for the blocks in `J`**, which ends at `v`: it visits them all, and costs what the plans `L j` of these blocks cost. -/
structure ModesPart (K : Known) (C : BranchLayout K.n) (L : Fin K.n → (Sym2 (Fin K.n) → ℝ) → List (Fin K.n)) (J : Finset (Fin K.n)) (v : Fin K.n)
    (W : (Sym2 (Fin K.n) → ℝ) → List (Fin K.n)) : Prop where
  online : ModesOnline W
  head : ∀ w, (W w).head? = some K.s
  last : ∀ w, (W w).getLast? = some v
  chain : ∀ w, (W w).IsChain K.G.Adj
  mem : ∀ w, ∀ j ∈ J, ∀ z ∈ C.block j, z ∈ W w
  cost : ∀ w, walkWeight w (W w) = ∑ j ∈ J, walkWeight w (L j w)

/-- What the plans of the single blocks have to satisfy. -/
def ModesParts (K : Known) (C : BranchLayout K.n) (L : Fin K.n → (Sym2 (Fin K.n) → ℝ) → List (Fin K.n)) : Prop :=
  ∀ j, ModesOnline (L j) ∧ ∀ w, ModesTour K.G (C.block j) (C.gate j) (C.exit K.s K.t j) (L j w)

/-- The plan of a block starts at its entry. -/
theorem ModesParts.cons (hL : ModesParts K C L) (j : Fin K.n) : ∀ w, L j w = C.gate j :: (L j w).tail := fun w => by
  have h := ((hL j).2 w).head
  cases h1 : L j w with
  | nil => rw [h1] at h; simp at h
  | cons a l => rw [h1] at h; obtain rfl : a = C.gate j := by simpa using h
                rfl

/-- **The blocks on the way to `t`**, one after the other. -/
theorem modes_main (hC : BranchTree K C) (hL : ModesParts K C L) : ∀ v, (∀ j, C.proj K.s j v ≠ C.gate j → C.proj K.s j K.t = C.proj K.s j v) →
    ∃ W J, ModesPart K C L J v W ∧ ∀ j, j ∈ J ↔ C.proj K.s j v ≠ C.gate j := by
  refine hC.induct fun v ih hv => ?_
  by_cases hs : v = K.s
  · subst hs
    refine ⟨fun _ => [K.s], ∅, ⟨modes_online_const _, fun _ => rfl, fun _ => rfl, fun _ => List.isChain_singleton _, fun _ _ h => ?_, fun _ => ?_⟩,
      fun j => ?_⟩
    · exact absurd h (Finset.notMem_empty _)
    · simp [walkWeight]
    · simp [hC.proj_start]
  have hvg : v ≠ C.gate (C.par v) := fun h => hs (hC.eq_start h.symm)
  have hoff : ∀ j, j ≠ C.par v → C.proj K.s j v = C.proj K.s j (C.gate (C.par v)) := fun j hj => hC.proj_gate_par (Ne.symm hj)
  obtain ⟨W, J, H, hJ⟩ := ih hs fun j hj => by
    have h1 : j ≠ C.par v := by rintro rfl; exact hj (hC.proj_gate _)
    rw [← hoff j h1]
    exact hv j (by rwa [hoff j h1])
  have hi : C.par v ∉ J := fun h => (hJ _).1 h (hC.proj_gate _)
  have hexit : C.exit K.s K.t (C.par v) = v := by
    unfold BranchLayout.exit
    rw [hv _ (by rwa [hC.proj_par]), hC.proj_par]
  have hW : ∀ w, W w = (W w).dropLast ++ [C.gate (C.par v)] := fun w => by
    obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.1 (H.last w)
    rw [hq, List.dropLast_concat]
  have hT := hL.cons (C.par v)
  have tour := (hL (C.par v)).2
  refine ⟨fun w => (W w).dropLast ++ C.gate (C.par v) :: (L (C.par v) w).tail, insert (C.par v) J, ⟨?_, fun w => ?_, fun w => ?_, fun w => ?_,
    fun w j hj z hz => ?_, fun w => ?_⟩, fun j => ?_⟩
  · refine modes_online_append ?_ ?_
    · have := H.online
      rwa [show W = fun w => (W w).dropLast ++ [C.gate (C.par v)] from funext hW] at this
    · have := (hL (C.par v)).1
      rwa [show L (C.par v) = fun w => C.gate (C.par v) :: (L (C.par v) w).tail from funext hT] at this
  · rw [modes_head_mid _ _ [], ← hW]; exact H.head w
  · rw [modes_last_mid, ← hT, (tour w).last, hexit]
  · rw [modes_chain_mid, ← hW, ← hT]
    exact ⟨H.chain w, (tour w).chain.imp fun _ _ h => h.1⟩
  · rw [List.mem_append]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · right; rw [← hT]; exact ((tour w).mem z).2 hz
    · have := H.mem w j hj z hz
      rw [hW, List.mem_append, List.mem_singleton] at this
      rcases this with h | rfl
      · exact Or.inl h
      · exact Or.inr List.mem_cons_self
  · rw [modes_append_weight, ← hW, ← hT, H.cost, Finset.sum_insert hi, add_comm]
  · rw [Finset.mem_insert]
    by_cases hj : j = C.par v
    · subst hj
      simpa [hC.proj_par] using hvg
    · rw [hoff j hj, ← hJ]
      simp [hj]

/-- **The side branches**: one after the other, each at the first visit of its entry. -/
theorem modes_sides (hC : BranchTree K C) (hL : ModesParts K C L) : ∀ (k : ℕ) (J : Finset (Fin K.n)) (W : (Sym2 (Fin K.n) → ℝ) → List (Fin K.n)),
    (Finset.univ \ J).card = k → (∀ j, j ∉ J → C.exit K.s K.t j = C.gate j) → ModesPart K C L J K.t W →
      ∃ W', ModesPart K C L Finset.univ K.t W'
  | 0, J, W, hk, _, H => by
    have : J = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
      exact Finset.univ_subset_iff.1 hk
    exact ⟨W, this ▸ H⟩
  | k + 1, J, W, hk, hJ, H => by
    classical
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ \ J) (fun j => C.dep (C.gate j)) (Finset.card_pos.1 (by omega))
    have hiJ : i ∉ J := (Finset.mem_sdiff.1 hi).2
    -- the entry has been visited
    have hg : ∀ w, C.gate i ∈ W w := fun w => by
      by_cases hs : C.gate i = K.s
      · rw [hs]; exact List.mem_of_head? (H.head w)
      · refine H.mem w (C.par (C.gate i)) ?_ _ (C.par_mem _)
        by_contra hn
        exact absurd (hmin _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hn⟩)) (not_le.2 (hC.dep_gate _ hs))
    have hcut : ∀ w, ∃ q : List (Fin K.n) × List (Fin K.n), W w = q.1 ++ C.gate i :: q.2 ∧ C.gate i ∉ q.1 := fun w => by
      obtain ⟨A, B, h1, h2⟩ := List.eq_append_cons_of_mem (hg w)
      exact ⟨(A, B), h1, h2⟩
    choose q hq1 hq2 using hcut
    have hT := hL.cons i
    have tour := (hL i).2
    have hlastT : ∀ w, (C.gate i :: (L i w).tail).getLast? = some (C.gate i) := fun w => by
      rw [← hT, (tour w).last, hJ i hiJ]
    refine modes_sides hC hL k (insert i J) (fun w => (q w).1 ++ C.gate i :: ((L i w).tail ++ (q w).2)) ?_ (fun j hj => hJ j fun h => hj (Finset.mem_insert_of_mem h)) ?_
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem hi]; omega
    refine ⟨modes_online_splice H.online hq1 hq2 ?_, fun w => ?_, fun w => ?_, fun w => ?_, fun w j hj z hz => ?_, fun w => ?_⟩
    · have := (hL i).1
      rwa [show L i = fun w => C.gate i :: (L i w).tail from funext hT] at this
    · rw [modes_head_mid _ _ (q w).2, ← hq1]; exact H.head w
    · rw [modes_last_mid, modes_last_app _ _ _ (hlastT w), ← modes_last_mid (q w).1, ← hq1]; exact H.last w
    · have h1 := H.chain w
      rw [hq1, modes_chain_mid] at h1
      rw [modes_chain_mid, modes_chain_app _ _ _ (hlastT w), ← hT]
      exact ⟨h1.1, (tour w).chain.imp fun _ _ h => h.1, h1.2⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · have h1 := ((tour w).mem z).2 hz
        rw [hT] at h1
        simp only [List.mem_append, List.mem_cons] at h1 ⊢
        tauto
      · have h1 := H.mem w j hj z hz
        rw [hq1] at h1
        simp only [List.mem_append, List.mem_cons] at h1 ⊢
        tauto
    · rw [modes_splice_weight _ _ _ _ _ (hlastT w), ← hq1, ← hT, H.cost, Finset.sum_insert hiJ, add_comm]

/-- **What an offline walk pays in the blocks**: its projections to the blocks are walks of the blocks, and their prices add up to at most its price
(`sparse_project`). -/
theorem modes_offline (hC : BranchTree K C) {w : Sym2 (Fin K.n) → ℝ} (hw : ∀ a b, K.G.Adj a b → 0 ≤ w s(a, b)) {P : List (Fin K.n)}
    (hP : IsTour K P) : ∃ R : Fin K.n → List (Fin K.n), (∀ j, ModesTour K.G (C.block j) (C.gate j) (C.exit K.s K.t j) (R j)) ∧
      ∑ j, walkWeight w (R j) ≤ walkWeight w P := by
  classical
  obtain ⟨l, rfl, -⟩ := lowTheta_tour_cons hP
  obtain ⟨-, ht, hc, hallP⟩ := hP
  have hpart0 : ∀ j a b, K.G.Adj a b → 0 ≤ branchPart C w j s(a, b) := by
    intro j a b hab
    rw [branchPart_mk]
    split_ifs
    · exact hw a b hab
    · exact le_rfl
  have hproj : ∀ j a b, K.G.Adj a b → C.proj K.s j a ≠ C.proj K.s j b →
      BranchLink K.G (C.block j) (C.proj K.s j a) (C.proj K.s j b) ∧ w s(C.proj K.s j a, C.proj K.s j b) ≤ branchPart C w j s(a, b) := by
    intro j a b hab hne
    obtain ⟨i, ha, hb⟩ := hC.link a b hab
    obtain rfl : i = j := by
      by_contra hij
      exact hne (hC.proj_other hij ha hb)
    rw [hC.proj_self ha, hC.proj_self hb, branchPart_mk, ite_eq_left ⟨ha, hb⟩]
    exact ⟨⟨hab, ha, hb⟩, le_rfl⟩
  have h1 : ∀ j, ∃ R, ModesTour K.G (C.block j) (C.gate j) (C.exit K.s K.t j) R ∧ walkWeight w R ≤ walkWeight (branchPart C w j) (K.s :: l) := by
    intro j
    obtain ⟨l', q1, q2, q3, q4, q5⟩ := sparse_project (hpart0 j) (hproj j) K.t l K.s ht hc
    rw [hC.proj_start] at q1 q2 q3 q4 q5
    refine ⟨_, ⟨rfl, q1, q2, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩, q5⟩
    · obtain ⟨u, rfl⟩ := q4 v hv
      exact hC.proj_mem j u
    · have := q3 v (hallP v)
      rwa [hC.proj_self hv] at this
  choose R hR1 hR2 using h1
  refine ⟨R, hR1, (Finset.sum_le_sum fun j _ => hR2 j).trans ?_⟩
  rw [← sparse_walkWeight_sum]
  refine (walkWeight_le_mul (c := 1) (fun a b (hab : K.G.Adj a b) => ?_) _ hc).trans (one_mul _).le
  rw [one_mul]
  obtain ⟨i, ha, hb⟩ := hC.link a b hab
  rw [Finset.sum_eq_single i]
  · rw [branchPart_mk, ite_eq_left ⟨ha, hb⟩]
  · intro j _ hj
    rw [branchPart_mk, ite_eq_right]
    exact fun h => hj (hC.unique hab.ne h.1 h.2 ha hb)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **A plan for the whole graph** with ratio `β`, for all weights in the announced intervals. -/
structure ModesGlobal (K : Known) (β : ℝ) (W : (Sym2 (Fin K.n) → ℝ) → List (Fin K.n)) : Prop where
  online : ModesOnline W
  tour : ∀ w, IsTour K (W w)
  cost : ∀ w, (∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) → ∀ P, IsTour K P → walkWeight w (W w) ≤ β * walkWeight w P

/-- **Composition for any plans**: plans with ratio `β` for all blocks give a plan with ratio `β` for the tree of blocks. -/
theorem modes_compose (hC : BranchTree K C) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ j, ∃ W, ModesPlan K.G (fun w => ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) (C.block j) (C.gate j) (C.exit K.s K.t j) β W) :
    ∃ W, ModesGlobal K β W := by
  choose L hL' using h
  have hL : ModesParts K C L := fun j => ⟨(hL' j).online, (hL' j).tour⟩
  obtain ⟨W₀, J, H₀, hJ⟩ := modes_main hC hL K.t fun _ _ => rfl
  obtain ⟨W, H⟩ := modes_sides hC hL _ J W₀ rfl (fun j hj => by by_contra h; exact hj ((hJ j).2 h)) H₀
  refine ⟨W, H.online, fun w => ⟨H.head w, H.last w, H.chain w, fun v => H.mem w _ (Finset.mem_univ _) v (C.par_mem v)⟩, fun w hw P hP => ?_⟩
  obtain ⟨R, hR1, hR2⟩ := modes_offline hC (fun a b hab => (K.lo_pos _ hab).le.trans (hw _ hab).1) hP
  rw [H.cost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR2 hβ)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (hL' j).cost w hw _ (hR1 j)

end Compose

/-! ## Cactus graphs -/

section Cactus

/-- **A cactus graph**: every link lies in a block of the family `F`, every block is a cycle or a single link (or a single node), and the numbers
of nodes satisfy `∑ (|B| - 1) ≤ n - 1`.  For a connected graph the last condition says that the blocks form a tree.  Neither a start
node nor an order of the blocks is part of the definition. -/
def ModesCactus {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ F : Finset (Finset (Fin n)), (∀ B ∈ F, ModesKind G B) ∧ (∀ a b, G.Adj a b → ∃ B ∈ F, a ∈ B ∧ b ∈ B) ∧ ∑ B ∈ F, (B.card - 1) + 1 ≤ n

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A connected graph has a link out of every proper part. -/
theorem modes_exit (hG : G.Connected) {U : Finset (Fin n)} (hU : U.Nonempty) (hne : U ≠ Finset.univ) : ∃ a ∈ U, ∃ b, b ∉ U ∧ G.Adj a b := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := hU
  refine hne (Finset.eq_univ_iff_forall.2 fun b => ?_)
  obtain ⟨p⟩ := hG.preconnected a b
  induction p with
  | nil => exact ha
  | cons hab _ ih => 
    by_contra hb
    exact hb (ih (by by_contra hc; exact h _ ha _ hc hab))

/-- The union with a block that is met grows by at most the block without one node. -/
theorem modes_union_card {U B : Finset (Fin n)} {a : Fin n} (ha : a ∈ U) (hb : a ∈ B) : (U ∪ B).card + (U ∩ B).card = U.card + (B.card - 1) + 1 ∧
    1 ≤ (U ∩ B).card := by
  have h1 := Finset.card_union_add_card_inter U B
  have h2 : 0 < B.card := Finset.card_pos.2 ⟨a, hb⟩
  exact ⟨by omega, Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨ha, hb⟩⟩⟩

/-- **The rest of the blocks reaches all nodes**, so it is large enough. -/
theorem modes_reach (hG : G.Connected) {F : Finset (Finset (Fin n))} (hF : ∀ a b, G.Adj a b → ∃ B ∈ F, a ∈ B ∧ b ∈ B) :
    ∀ (k : ℕ) (S : Finset (Finset (Fin n))) (U : Finset (Fin n)), (F \ S).card = k → U.Nonempty → (∀ B ∈ S, B ⊆ U) →
      n ≤ U.card + ∑ B ∈ F \ S, (B.card - 1) := by
  intro k
  induction k with
  | zero =>
    intro S U hk hU hS
    by_cases h : U = Finset.univ
    · rw [h, Finset.card_univ, Fintype.card_fin]; omega
    · obtain ⟨a, ha, b, hb, hab⟩ := modes_exit hG hU h
      obtain ⟨B, hB, h1, h2⟩ := hF a b hab
      have : B ∈ F \ S := Finset.mem_sdiff.2 ⟨hB, fun h => hb (hS B h h2)⟩
      rw [Finset.card_eq_zero.1 hk] at this
      exact absurd this (Finset.notMem_empty _)
  | succ k ih =>
    intro S U hk hU hS
    by_cases h : U = Finset.univ
    · rw [h, Finset.card_univ, Fintype.card_fin]; omega
    · obtain ⟨a, ha, b, hb, hab⟩ := modes_exit hG hU h
      obtain ⟨B, hB, h1, h2⟩ := hF a b hab
      have hBS : B ∈ F \ S := Finset.mem_sdiff.2 ⟨hB, fun h => hb (hS B h h2)⟩
      have h3 := ih (insert B S) (U ∪ B) (by rw [Finset.sdiff_insert, Finset.card_erase_of_mem hBS]; omega)
        (hU.mono Finset.subset_union_left) (fun B' hB' => by
          rcases Finset.mem_insert.1 hB' with rfl | h
          · exact Finset.subset_union_right
          · exact (hS B' h).trans Finset.subset_union_left)
      rw [Finset.sdiff_insert] at h3
      have h4 := Finset.add_sum_erase _ (fun B => B.card - 1) hBS
      have h5 := modes_union_card ha h1
      omega

/-- **The layout after `k` blocks** have been added, seen from `s`: `U` are the nodes reached, `S` the blocks used, `p v` the number of the
block by which `v` was reached and `g i` the entry of block `i`. -/
structure ModesGrow (s : Fin n) (k : ℕ) (U : Finset (Fin n)) (S : Finset (Finset (Fin n))) (p : Fin n → ℕ) (g : ℕ → Fin n) : Prop where
  start : s ∈ U
  num : ∀ v ∈ U, p v ≤ k
  root : ∀ v ∈ U, p v = 0 ↔ v = s
  gate : ∀ i, 1 ≤ i → i ≤ k → g i ∈ U ∧ p (g i) < i ∧ ∃ B ∈ S, ∀ v, (v ∈ U ∧ p v = i ∨ v = g i) ↔ v ∈ B
  used : ∀ B ∈ S, ∃ i, 1 ≤ i ∧ i ≤ k ∧ ∀ v, (v ∈ U ∧ p v = i ∨ v = g i) ↔ v ∈ B
  size : U.card = 1 + ∑ B ∈ S, (B.card - 1)
  steps : k + 1 ≤ U.card

/-- **All nodes are reached**, block by block, and every new block meets the old ones in one node. -/
theorem modes_grow (hG : G.Connected) {F : Finset (Finset (Fin n))} (hF : ∀ a b, G.Adj a b → ∃ B ∈ F, a ∈ B ∧ b ∈ B)
    (hn : ∑ B ∈ F, (B.card - 1) + 1 ≤ n) (s : Fin n) : ∀ (r k : ℕ) (U : Finset (Fin n)) (S : Finset (Finset (Fin n))) (p : Fin n → ℕ) (g : ℕ → Fin n),
      (F \ S).card = r → S ⊆ F → ModesGrow s k U S p g → ∃ k S p g, S ⊆ F ∧ ModesGrow s k Finset.univ S p g := by
  intro r
  induction r with
  | zero =>
    intro k U S p g hr hS H
    by_cases h : U = Finset.univ
    · exact ⟨k, S, p, g, hS, h ▸ H⟩
    · exfalso
      obtain ⟨a, ha, b, hb, hab⟩ := modes_exit hG ⟨s, H.start⟩ h
      obtain ⟨B, hB, h1, h2⟩ := hF a b hab
      have hBS : B ∈ F \ S := Finset.mem_sdiff.2 ⟨hB, fun h => hb (by
        obtain ⟨i, i1, i2, h3⟩ := H.used B h
        rcases (h3 b).2 h2 with h4 | h4
        · exact h4.1
        · rw [h4]; exact (H.gate i i1 i2).1)⟩
      rw [Finset.card_eq_zero.1 hr] at hBS
      exact Finset.notMem_empty _ hBS
  | succ r ih =>
    intro k U S p g hr hS H
    by_cases h : U = Finset.univ
    · exact ⟨k, S, p, g, hS, h ▸ H⟩
    have hsub : ∀ B ∈ S, B ⊆ U := fun B hB v hv => by
      obtain ⟨i, i1, i2, h3⟩ := H.used B hB
      rcases (h3 v).2 hv with h4 | h4
      · exact h4.1
      · rw [h4]; exact (H.gate i i1 i2).1
    obtain ⟨a, ha, b, hb, hab⟩ := modes_exit hG ⟨s, H.start⟩ h
    obtain ⟨B, hB, h1, h2⟩ := hF a b hab
    have hBn : B ∉ S := fun h => hb (hsub B h h2)
    have hBS : B ∈ F \ S := Finset.mem_sdiff.2 ⟨hB, hBn⟩
    have hr' : (F \ insert B S).card = r := by rw [Finset.sdiff_insert, Finset.card_erase_of_mem hBS]; omega
    have hS' : insert B S ⊆ F := Finset.insert_subset hB hS
    have h3 := modes_reach hG hF _ (insert B S) (U ∪ B) rfl ⟨s, Finset.mem_union_left _ H.start⟩ (fun B' hB' => by
      rcases Finset.mem_insert.1 hB' with rfl | h
      · exact Finset.subset_union_right
      · exact (hsub B' h).trans Finset.subset_union_left)
    have h4 := Finset.sum_sdiff (f := fun B : Finset (Fin n) => B.card - 1) hS'
    rw [Finset.sum_insert hBn] at h4
    obtain ⟨h5, h6⟩ := modes_union_card ha h1
    have h7 := H.size
    have hone : (U ∩ B).card = 1 := by omega
    have hmeet : ∀ v, v ∈ U → v ∈ B → v = a := fun v hv hv' => by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hone
      have e1 : v ∈ U ∩ B := Finset.mem_inter.2 ⟨hv, hv'⟩
      have e2 : a ∈ U ∩ B := Finset.mem_inter.2 ⟨ha, h1⟩
      rw [hx, Finset.mem_singleton] at e1 e2
      rw [e1, e2]
    have hBU : ∀ v, v ∈ B → v ≠ a → v ∉ U := fun v hv hva hvU => hva (hmeet v hvU hv)
    have hblock : ∀ v, (v ∈ U ∪ B ∧ (if v ∈ U then p v else k + 1) = k + 1 ∨ v = a) ↔ v ∈ B := by
      intro v
      constructor
      · rintro (⟨hv, h⟩ | rfl)
        · by_cases hvU : v ∈ U
          · rw [ite_eq_left hvU] at h
            have := H.num v hvU
            omega
          · exact (Finset.mem_union.1 hv).resolve_left hvU
        · exact h1
      · intro hv
        by_cases hva : v = a
        · exact Or.inr hva
        · exact Or.inl ⟨Finset.mem_union_right _ hv, ite_eq_right (hBU v hv hva)⟩
    have hold : ∀ i, 1 ≤ i → i ≤ k → ∀ v, (v ∈ U ∪ B ∧ (if v ∈ U then p v else k + 1) = i ∨ v = g i) ↔ (v ∈ U ∧ p v = i ∨ v = g i) := by
      intro i i1 i2 v
      by_cases hvU : v ∈ U
      · simp [hvU]
      · rw [ite_eq_right hvU]
        have : k + 1 ≠ i := by omega
        simp [hvU, this]
    refine ih (k + 1) (U ∪ B) (insert B S) (fun v => if v ∈ U then p v else k + 1) (fun i => if i = k + 1 then a else g i) hr' hS' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_union_left _ H.start
    · intro v _
      split_ifs with hv
      · exact (H.num v hv).trans (Nat.le_succ k)
      · exact le_rfl
    · intro v _
      split_ifs with hv
      · exact H.root v hv
      · exact ⟨fun h => by simp at h, fun h => absurd (h ▸ H.start) hv⟩
    · intro i i1 i2
      by_cases hi : i = k + 1
      · rw [ite_eq_left hi, ite_eq_left ha, hi]
        exact ⟨Finset.mem_union_left _ ha, Nat.lt_succ_of_le (H.num a ha), B, Finset.mem_insert_self _ _, hblock⟩
      · rw [ite_eq_right hi]
        obtain ⟨g1, g2, B', g3, g4⟩ := H.gate i i1 (by omega)
        rw [ite_eq_left g1]
        exact ⟨Finset.mem_union_left _ g1, g2, B', Finset.mem_insert_of_mem g3, fun v => (hold i i1 (by omega) v).trans (g4 v)⟩
    · intro B' hB'
      rcases Finset.mem_insert.1 hB' with rfl | hB'
      · exact ⟨k + 1, by omega, le_rfl, fun v => by rw [ite_eq_left (c := k + 1 = k + 1) rfl]; exact hblock v⟩
      · obtain ⟨i, i1, i2, h⟩ := H.used B' hB'
        exact ⟨i, i1, by omega, fun v => by rw [ite_eq_right (show i ≠ k + 1 by omega)]; exact (hold i i1 i2 v).trans (h v)⟩
    · rw [Finset.sum_insert hBn]; omega
    · have h8 : 2 ≤ B.card := by
        rw [← Finset.card_pair (fun h : a = b => hb (h ▸ ha))]
        exact Finset.card_le_card (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      have := H.steps
      omega

/-- **Every cactus graph has a layout as a tree of blocks from every start node**, and every block is a cycle or a link or a node. -/
theorem modes_layout {K : Known} (h : ModesCactus K.G) : ∃ C : BranchLayout K.n, BranchTree K C ∧ ∀ j, ModesKind K.G (C.block j) := by
  obtain ⟨F, hF1, hF2, hF3⟩ := h
  obtain ⟨k, S, p, g, hS, H⟩ := modes_grow K.connected hF2 hF3 K.s _ 0 {K.s} ∅ (fun _ => 0) (fun _ => K.s) rfl (Finset.empty_subset _)
    ⟨by simp, by simp, by simp, fun i i1 i2 => by omega, by simp, by simp, by simp⟩
  have hsize := H.size
  have hkn := H.steps
  rw [Finset.card_univ, Fintype.card_fin] at hsize hkn
  have hp : ∀ v, p v < K.n := fun v => by have := H.num v (Finset.mem_univ v); omega
  have hp0 : ∀ v, p v = 0 ↔ v = K.s := fun v => H.root v (Finset.mem_univ v)
  let C : BranchLayout K.n := ⟨fun v => ⟨p v, hp v⟩, fun j => if 1 ≤ j.val ∧ j.val ≤ k then g j.val else K.s, fun v => ⟨p v, hp v⟩⟩
  have hin : ∀ j : Fin K.n, 1 ≤ j.val → j.val ≤ k → ∃ B ∈ S, C.block j = B := fun j j1 j2 => by
    obtain ⟨-, -, B, hB, h⟩ := H.gate j.val j1 j2
    refine ⟨B, hB, Finset.ext fun v => ?_⟩
    rw [C.mem_block, ← h v]
    show ((⟨p v, hp v⟩ : Fin K.n) = j ∨ v = if 1 ≤ j.val ∧ j.val ≤ k then g j.val else K.s) ↔ _
    rw [ite_eq_left ⟨j1, j2⟩, Fin.ext_iff]
    simp
  have hout : ∀ j : Fin K.n, ¬ (1 ≤ j.val ∧ j.val ≤ k) → ∀ v ∈ C.block j, v = K.s := fun j hj v hv => by
    rcases C.mem_block.1 hv with h | h
    · have h1 : p v = j.val := congrArg Fin.val h
      have := H.num v (Finset.mem_univ v)
      exact (hp0 v).1 (by omega)
    · exact h.trans (ite_eq_right hj)
  refine ⟨C, ⟨fun v hv => ?_, ?_, fun v hv => ?_, fun a b hab => ?_⟩, fun j => ?_⟩
  · have h1 : p v = p K.s := congrArg Fin.val hv
    exact (hp0 v).1 (h1.trans ((hp0 K.s).2 rfl))
  · have h1 : p K.s = 0 := (hp0 K.s).2 rfl
    exact ite_eq_right (fun h : 1 ≤ p K.s ∧ p K.s ≤ k => by omega)
  · have h1 : p v ≠ 0 := fun h => hv ((hp0 v).1 h)
    have h2 := H.num v (Finset.mem_univ v)
    have h3 : C.gate (C.par v) = g (p v) := ite_eq_left (show 1 ≤ p v ∧ p v ≤ k by omega)
    rw [h3]
    exact Fin.lt_def.2 (H.gate (p v) (by omega) h2).2.1
  · obtain ⟨B, hB, h1, h2⟩ := hF2 a b hab
    have hBS : B ∈ S := by
      by_contra hn
      have h4 := Finset.sum_sdiff (f := fun B : Finset (Fin K.n) => B.card - 1) hS
      have h5 := Finset.single_le_sum (f := fun B : Finset (Fin K.n) => B.card - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.2 ⟨hB, hn⟩)
      have h6 : 2 ≤ B.card := by
        rw [← Finset.card_pair hab.ne]
        exact Finset.card_le_card (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      omega
    obtain ⟨i, i1, i2, h⟩ := H.used B hBS
    have hblock : ∀ v, v ∈ B → v ∈ C.block ⟨i, by omega⟩ := fun v hv => by
      rw [C.mem_block]
      show ((⟨p v, hp v⟩ : Fin K.n) = ⟨i, _⟩ ∨ v = if 1 ≤ i ∧ i ≤ k then g i else K.s)
      rw [ite_eq_left ⟨i1, i2⟩, Fin.ext_iff]
      simpa using (h v).2 hv
    exact ⟨_, hblock a h1, hblock b h2⟩
  · by_cases hj : 1 ≤ j.val ∧ j.val ≤ k
    · obtain ⟨B, hB, h⟩ := hin j hj.1 hj.2
      rw [h]
      exact hF1 B (hS hB)
    · refine Or.inr ⟨(Finset.card_le_one.2 fun a ha b hb => (hout j hj a ha).trans (hout j hj b hb).symm).trans (by omega), fun a ha b hb hab => ?_⟩
      exact absurd ((hout j hj a ha).trans (hout j hj b hb).symm) hab

end Cactus

/-! ## The rule -/

/-- Follow the plan `W`: the next node of the walk for the revealed weights; weights that are not revealed are read as `0`. -/
noncomputable def modesFollow (K : Known) (W : (Sym2 (Fin K.n) → ℝ) → List (Fin K.n)) (v : View K) : Fin K.n :=
  (W fun e => (v.revealed e).getD 0).getD v.walk.length K.t

section Follow

variable {A : Algorithm} {I : Instance} {W : (Sym2 (Fin I.known.n) → ℝ) → List (Fin I.known.n)}

/-- **An online plan can be followed**: the unknown weights do not matter for the next node. -/
theorem modes_run (hW : ModesOnline W) (hT : IsTour I.known (W I.w)) (hA : ∀ v, A.next I.known v = modesFollow I.known W v) :
    ∀ k, k < (W I.w).length → run A I k = (W I.w).take (k + 1) := by
  classical
  obtain ⟨hs, -, hc, -⟩ := hT
  intro k
  induction k with
  | zero =>
    intro _
    simp [run, List.take_one, hs]
  | succ k ih =>
    intro hk
    have hk' : k < (W I.w).length := by omega
    have hrun := ih hk'
    have hlen : (run A I k).length = k + 1 := by
      rw [hrun, List.length_take]; omega
    have hnext : A.next I.known (view I (run A I k)) = (W I.w)[k + 1] := by
      rw [hA]
      show (W fun e => (revealed I (run A I k) e).getD 0).getD (run A I k).length I.known.t = _
      rw [hlen]
      rcases hW I.w (fun e => (revealed I (run A I k) e).getD 0) with h | ⟨p, e, h1, h2, ⟨x, hx, hxe⟩, h4⟩
      · rw [← h, List.getD_eq_getElem _ _ hk]
      · have hp : k + 1 < p.length := by
          by_contra hn
          have h5 : p <+: run A I k := by
            rw [hrun]
            exact List.prefix_take_iff.2 ⟨h1, by omega⟩
          refine h4 ?_
          unfold revealed
          rw [ite_eq_left ⟨x, h5.subset hx, hxe⟩]
          rfl
        rw [List.getD_eq_getElem _ _ (hp.trans_le h2.length_le), ← h2.getElem hp, h1.getElem hp]
    have hlast : (run A I k).getLastD I.known.s = (W I.w)[k] := by
      rw [hrun, List.getLastD_eq_getLast?, List.getLast?_take]
      simp [hk']
    have hadj : I.known.G.Adj (W I.w)[k] (W I.w)[k + 1] := List.IsChain.getElem hc k hk
    simp only [run]
    rw [hnext, hlast]
    simp only [hadj, ↓reduceIte]
    rw [hrun, List.take_add_one (i := k + 1), List.getElem?_eq_getElem hk]
    rfl

/-- **The plan explores the instance, and costs at most its walk.** -/
theorem modes_follow (hW : ModesOnline W) (hT : IsTour I.known (W I.w)) (hA : ∀ v, A.next I.known v = modesFollow I.known W v) :
    Solves A I ∧ travelled A I ≤ walkWeight I.w (W I.w) := by
  classical
  have hrun := modes_run hW hT hA
  have hpos : 0 < (W I.w).length := List.length_pos_of_ne_nil (by intro h; have := hT.1; simp [h] at this)
  have hdone : Done I.known (run A I ((W I.w).length - 1)) := by
    rw [hrun _ (by omega), Nat.sub_add_cancel hpos, List.take_length]
    refine ⟨?_, hT.2.2.2⟩
    rw [List.getLastD_eq_getLast?, hT.2.1]
    rfl
  have hs : ∃ k, Done I.known (run A I k) := ⟨_, hdone⟩
  refine ⟨hs, ?_⟩
  have hle := Nat.find_min' hs hdone
  unfold travelled
  rw [dite_eq_left hs]
  have key := walkWeight_take_le (fun x y h => (weight_pos I x y h).le) (W I.w) (Nat.find hs + 1) hT.2.2.1
  rw [← hrun (Nat.find hs) (by omega)] at key
  convert key

end Follow

open Classical in
/-- **The rule**: if `ϑ ≥ 5/3` and the graph has an online plan with ratio `(1 + 4 ϑ)/5`, follow such a plan; otherwise `branchesRule`. -/
noncomputable def modesRule : Algorithm where
  next K v := if h : 5 / 3 ≤ K.vartheta ∧ ∃ W, ModesGlobal K ((1 + 4 * K.vartheta) / 5) W then modesFollow K (Classical.choose h.2) v
    else branchesRule.next K v

/-- On every instance the rule follows a plan, or walks as `branchesRule`. -/
theorem modesRule_cases (I : Instance) :
    (5 / 3 ≤ I.known.vartheta ∧ Solves modesRule I ∧ ratio modesRule I ≤ (1 + 4 * I.known.vartheta) / 5) ∨
      ((¬ (5 / 3 ≤ I.known.vartheta ∧ ∃ W, ModesGlobal I.known ((1 + 4 * I.known.vartheta) / 5) W)) ∧ run modesRule I = run branchesRule I) := by
  by_cases h : 5 / 3 ≤ I.known.vartheta ∧ ∃ W, ModesGlobal I.known ((1 + 4 * I.known.vartheta) / 5) W
  · left
    have hW := Classical.choose_spec h.2
    have hf : ∀ v, modesRule.next I.known v = modesFollow I.known (Classical.choose h.2) v := fun v => by
      simp only [modesRule]; exact dite_eq_left h
    obtain ⟨h1, h2⟩ := modes_follow hW.online (hW.tour I.w) hf
    exact ⟨h.1, h1, lowTheta_ratio_of_tours (by linarith [h.1]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩
  · exact Or.inr ⟨h, lowTheta_run_eq (fun v => by simp only [modesRule]; exact dite_eq_right h)⟩

/-- **The rule explores every instance.** -/
theorem modesRule_solves (I : Instance) : Solves modesRule I := by
  rcases modesRule_cases I with ⟨-, h, -⟩ | ⟨-, h⟩
  · exact h
  · exact (lowTheta_same h).1.2 (branchesRule_solves I)

/-- **The rule has ratio at most `ϑ` on every instance.** -/
theorem modesRule_ratio_le_vartheta (I : Instance) : ratio modesRule I ≤ I.known.vartheta := by
  rcases modesRule_cases I with ⟨h1, -, h⟩ | ⟨-, h⟩
  · linarith
  · rw [(lowTheta_same h).2]; exact branchesRule_ratio_le_vartheta I

/-- **On every cactus graph** the ratio is at most `(1 + 4 ϑ)/5`, for all weights, all intervals and all `s` and `t`, if `5/3 ≤ ϑ ≤ 9/4`. -/
theorem modesRule_cactus {I : Instance} (hG : ModesCactus I.known.G) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 9 / 4) :
    ratio modesRule I ≤ (1 + 4 * I.known.vartheta) / 5 := by
  rcases modesRule_cases I with ⟨-, -, h⟩ | ⟨h, -⟩
  · exact h
  refine absurd ⟨h1, ?_⟩ h
  obtain ⟨C, hC, hk⟩ := modes_layout hG
  have e1 : 1 + 5 * ((I.known.vartheta - 1) / 5) = I.known.vartheta := by ring
  have e2 : 1 + 4 * ((I.known.vartheta - 1) / 5) = (1 + 4 * I.known.vartheta) / 5 := by ring
  refine modes_compose hC (by linarith) fun j => ?_
  obtain ⟨W, hW⟩ := modes_block (lo := I.known.lo) (t := (I.known.vartheta - 1) / 5) (hk j) (C.gate_mem j) (hC.exit_mem j) (by linarith) (by linarith)
    fun a b h => I.known.lo_pos _ h.1
  rw [e2] at hW
  refine ⟨W, hW.online, hW.tour, fun w hw => hW.cost w fun a b h => ?_⟩
  rw [e1]
  exact ⟨(hw _ h.1).1, (hw _ h.1).2.trans (hi_le_vartheta_mul I.known h.1)⟩

/-- **Below `min(ϑ, 2)` on every cactus graph**, for `5/3 ≤ ϑ < 9/4`. -/
theorem modesRule_lt {I : Instance} (hG : ModesCactus I.known.G) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta < 9 / 4) :
    ratio modesRule I < min I.known.vartheta 2 := by
  refine (modesRule_cactus hG h1 h2.le).trans_lt (lt_min ?_ ?_) <;> linarith

/-! ## Cycles -/

/-- A graph that is one cycle is a cactus graph. -/
theorem modesCactus_of_ring {n m : ℕ} {G : SimpleGraph (Fin n)} {c : ℕ → Fin n} (h : ModesRing G Finset.univ m c) : ModesCactus G := by
  refine ⟨{Finset.univ}, fun B hB => ?_, fun a b _ => ⟨_, Finset.mem_singleton_self _, Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
  · rw [Finset.mem_singleton.1 hB]; exact Or.inl ⟨m, c, h⟩
  · have : 0 < n := (c 0).pos
    rw [Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]
    omega

/-- **Every graph that is a cycle** in the sense of Mathlib is one block of this kind. -/
theorem modesRing_of_iso {n m : ℕ} {G : SimpleGraph (Fin n)} (f : SimpleGraph.cycleGraph (m + 3) ≃g G) :
    ModesRing G Finset.univ (m + 3) fun i => f (Fin.ofNat (m + 3) i) := by
  have hadj : ∀ a b : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).Adj a b ↔ b = a + 1 ∨ a = b + 1 := by
    intro a b
    rw [SimpleGraph.cycleGraph_adj]
    constructor
    · rintro (h | h)
      · exact Or.inr (by rw [← h]; abel)
      · exact Or.inl (by rw [← h]; abel)
    · rintro (rfl | rfl)
      · exact Or.inr (by abel)
      · exact Or.inl (by abel)
  have hsucc : ∀ i, Fin.ofNat (m + 3) (i + 1) = Fin.ofNat (m + 3) i + 1 := fun i => by
    apply Fin.ext
    simp [Fin.val_add, Fin.ofNat]
  have hsurj : ∀ a : Fin (m + 3), Fin.ofNat (m + 3) a.val = a := fun a => Fin.ext (Nat.mod_eq_of_lt a.isLt)
  refine ⟨by omega, fun i => ?_, fun i hi j hj h => ?_, fun v => ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩, fun a b => ?_⟩
  · exact congrArg f (Fin.ext (Nat.add_mod_right i (m + 3)))
  · have := congrArg Fin.val (f.injective h)
    simpa [Fin.ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  · obtain ⟨a, rfl⟩ := f.surjective v
    exact ⟨a.val, congrArg f (hsurj a)⟩
  · obtain ⟨a, rfl⟩ := f.surjective a
    obtain ⟨b, rfl⟩ := f.surjective b
    simp only [BranchLink, Finset.mem_univ, and_true, f.map_adj_iff, hadj, f.injective.eq_iff, hsucc]
    constructor
    · rintro (h | h)
      · exact ⟨a.val, Or.inl ⟨(hsurj a).symm, by rw [hsurj, h]⟩⟩
      · exact ⟨b.val, Or.inr ⟨by rw [hsurj, h], (hsurj b).symm⟩⟩
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- **All cycles**, with any number of nodes, any `s` and `t` and any intervals: ratio at most `(1 + 4 ϑ)/5 < min(ϑ, 2)` for `5/3 ≤ ϑ < 9/4`. -/
theorem modesRule_cycles {I : Instance} {m : ℕ} (hG : Nonempty (SimpleGraph.cycleGraph (m + 3) ≃g I.known.G)) (h1 : 5 / 3 ≤ I.known.vartheta)
    (h2 : I.known.vartheta < 9 / 4) : ratio modesRule I ≤ (1 + 4 * I.known.vartheta) / 5 ∧ (1 + 4 * I.known.vartheta) / 5 < min I.known.vartheta 2 := by
  obtain ⟨f⟩ := hG
  refine ⟨modesRule_cactus (modesCactus_of_ring (modesRing_of_iso f)) h1 h2.le, lt_min ?_ ?_⟩ <;> linarith

/-- The cycle with `m + 3` nodes, the interval `[1, θ]` on every link, start `s` and end `t`. -/
noncomputable def modesCycle (m : ℕ) (θ : ℝ) (hθ : 1 ≤ θ) (s t : Fin (m + 3)) (h : s ≠ t) : Known where
  n := m + 3
  G := SimpleGraph.cycleGraph (m + 3)
  connected := SimpleGraph.cycleGraph_connected
  lo := fun _ => 1
  hi := fun _ => θ
  lo_pos := fun _ _ => one_pos
  lo_le_hi := fun _ _ => hθ
  s := s
  t := t
  s_ne_t := h

/-- **The class is not empty**: these cycles are cactus graphs, and `ϑ = θ`. -/
theorem modesCycle_vartheta (m : ℕ) (θ : ℝ) (hθ : 1 ≤ θ) (s t : Fin (m + 3)) (h : s ≠ t) :
    ModesCactus (modesCycle m θ hθ s t h).G ∧ (modesCycle m θ hθ s t h).vartheta = θ := by
  refine ⟨modesCactus_of_ring (modesRing_of_iso (SimpleGraph.Iso.refl (G := SimpleGraph.cycleGraph (m + 3)))), ?_⟩
  have : Nonempty (modesCycle m θ hθ s t h).G.edgeSet :=
    ⟨⟨s(Fin.ofNat (m + 3) 0, Fin.ofNat (m + 3) (0 + 1)), (SimpleGraph.mem_edgeSet _).2
      (((modesRing_of_iso (SimpleGraph.Iso.refl (G := SimpleGraph.cycleGraph (m + 3)))).link _ _).2 ⟨0, Or.inl ⟨rfl, rfl⟩⟩).1⟩⟩
  have h1 : ∀ e : (modesCycle m θ hθ s t h).G.edgeSet, (modesCycle m θ hθ s t h).hi e / (modesCycle m θ hθ s t h).lo e = θ := fun _ => div_one θ
  simp only [Known.vartheta, h1, ciSup_const]

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
